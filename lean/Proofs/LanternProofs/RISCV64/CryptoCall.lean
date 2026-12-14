import LanternProofs.RISCV64.Contract
import LanternProofs.RISCV64.SailDataHelpers
import LanternReference.ExternalBridge
import Proofs.RISCV64.SailCall

/-!
External callee bridge for `crypto_sha256` on RISC-V RV64 (`asm-crypto@160e3959`).

Lifts `Crypto.RISCV64.SailPort.sha256_sail_call` from `Crypto.RISCV64.SailPort` into
`Lantern.Models.RISCV64.stepScalar`, `Lantern.Proofs.RISCV64.Contract.CPU`,
`Lantern.Proofs.RISCV64.SailData.StateAgrees`, LP64D register preservation (`ra`, `sp`,
`gp`, `tp`, `s0..s11`), `Lantern.Reference.HoldsBytes` (over `Lantern.Reference.EthLib`),
and the 480-byte stack + 32-byte output memory frame, without axioms or `sorry`.
-/
noncomputable section

namespace Lantern.Proofs.RISCV64.CryptoCall

open LeanRV64D LeanRV64D.Functions
open Lantern.Models.RISCV64
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData
open Lantern.Reference
open Lantern.Reference.ExternalBridge

/-- Convert a `Lantern.Proofs.RISCV64.Contract.CPU` + byte permission map to `Crypto.RISCV64.CPU`. -/
def toCryptoCPU (s : Lantern.Proofs.RISCV64.Contract.CPU)
    (perm : Addr → Option Arm64.Perm) : Crypto.RISCV64.CPU where
  pc := s.pc
  regs := Vector.ofFn (fun i : Fin 32 => s.reg (BitVec.ofNat 5 i.val))
  mem := Arm64.Memory.ofFn s.mem perm

/-- Convert a `Crypto.RISCV64.CPU` back to `Lantern.Proofs.RISCV64.Contract.CPU`. -/
def ofCryptoCPU (cs : Crypto.RISCV64.CPU) : Lantern.Proofs.RISCV64.Contract.CPU where
  pc := cs.pc
  regs := cs.reg
  mem := fun p => cs.mem.read8 p

@[simp] theorem ofCryptoCPU_pc (cs : Crypto.RISCV64.CPU) : (ofCryptoCPU cs).pc = cs.pc := rfl

@[simp] theorem ofCryptoCPU_reg (cs : Crypto.RISCV64.CPU) (r : Reg) :
    (ofCryptoCPU cs).reg r = cs.reg r := by
  by_cases hr : r = 0
  · subst hr
    simp [Lantern.Proofs.RISCV64.Contract.CPU.reg, Crypto.RISCV64.CPU.reg]
  · simp only [Lantern.Proofs.RISCV64.Contract.CPU.reg, ofCryptoCPU, hr, ↓reduceIte]

@[simp] theorem ofCryptoCPU_mem (cs : Crypto.RISCV64.CPU) (p : Addr) :
    (ofCryptoCPU cs).mem p = cs.mem.read8 p := rfl

@[simp] theorem toCryptoCPU_reg (s : Lantern.Proofs.RISCV64.Contract.CPU)
    (perm : Addr → Option Arm64.Perm) (r : Reg) :
    (toCryptoCPU s perm).reg r = s.reg r := by
  by_cases hr : r = 0
  · subst hr
    simp [Crypto.RISCV64.CPU.reg, Lantern.Proofs.RISCV64.Contract.CPU.reg]
  · simp only [Crypto.RISCV64.CPU.reg, Lantern.Proofs.RISCV64.Contract.CPU.reg,
      hr, ↓reduceIte, toCryptoCPU, Vector.getElem_ofFn, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- `Lantern.Proofs.RISCV64.SailData.ScalarBoard` matches `Crypto.RISCV64.SailPort.ScalarBoard`. -/
theorem scalarBoard_to_crypto {m : SailMachine} (b : SailData.ScalarBoard m) :
    Crypto.RISCV64.SailPort.ScalarBoard m :=
  ⟨b.misa, b.privilege, b.status, b.security, b.pmpConfig, b.pmpAddresses, b.htif, b.pma⟩

private theorem readGpr_eq (m : SailMachine) (r : Reg) :
    Crypto.RISCV64.SailPort.readGpr m r = Lantern.Proofs.RISCV64.Helpers.readGpr m r := by
  refine forall_reg (P := fun r =>
    Crypto.RISCV64.SailPort.readGpr m r = Lantern.Proofs.RISCV64.Helpers.readGpr m r) ?_ r
  intro n hn
  match n with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15
  | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 => rfl
  | n + 32 => omega

/-- Lift `Lantern.Proofs.RISCV64.SailData.StateAgrees` into `Crypto.RISCV64.SailPort.StateAgrees`. -/
theorem stateAgrees_to_crypto {canRead : Addr → Nat → Bool} {m : SailMachine}
    {s : Lantern.Proofs.RISCV64.Contract.CPU} {perm : Addr → Option Arm64.Perm}
    (h : SailData.StateAgrees canRead m s)
    (hperm : ∀ a : Addr, (perm a).isSome = true → canRead a 1 = true) :
    Crypto.RISCV64.SailPort.StateAgrees m (toCryptoCPU s perm) := by
  refine ⟨⟨h.regs.pc, fun r => ?_⟩, fun a ha => ?_⟩
  · rw [readGpr_eq]; simpa [toCryptoCPU_reg] using h.regs.gprs r
  · have hp : (perm a).isSome = true := by
      unfold toCryptoCPU Arm64.Memory.perm Arm64.Memory.ofFn at ha
      cases hpa : perm a <;> simp [hpa] at ha ⊢
    exact h.ram a (hperm a hp)

/-- Lift `Crypto.RISCV64.SailPort.StateAgrees` back into `Lantern.Proofs.RISCV64.SailData.StateAgrees`. -/
theorem stateAgrees_of_crypto {canRead : Addr → Nat → Bool} {m : SailMachine}
    {cs : Crypto.RISCV64.CPU}
    (h : Crypto.RISCV64.SailPort.StateAgrees m cs)
    (hperm : ∀ a : Addr, canRead a 1 = true → (cs.mem.perm a).isSome = true) :
    SailData.StateAgrees canRead m (ofCryptoCPU cs) := by
  refine ⟨⟨h.regs.pc, fun r => ?_⟩, fun a ha => ?_⟩
  · rw [← readGpr_eq]; simpa [ofCryptoCPU_reg] using h.regs.gprs r
  · exact h.ram a (hperm a ha)

private theorem run_bind_ok_inv {α β : Type} (a : SailM α) (f : α → SailM β)
    (m m' : SailMachine) (b : β)
    (h : (a >>= f).run m = .ok b m') :
    ∃ x m1, a.run m = .ok x m1 ∧ (f x).run m1 = .ok b m' := by
  rw [run_bind] at h
  cases ha : a.run m with
  | error e m1 =>
    rw [ha] at h
    cases h
  | ok x m1 =>
    exact ⟨x, m1, rfl, by simpa [ha] using h⟩

/-- `Crypto.RISCV64.SailPort.executeScalar` agrees with `Lantern.Models.RISCV64.executeScalar`
on every instruction it accepts (`Lantern` strictly extends `Crypto` with `DIV`/`REM`). -/
theorem executeScalar_lift {i : instruction} {act : SailM ExecutionResult}
    (h : Crypto.RISCV64.SailPort.executeScalar i = some act) :
    Lantern.Models.RISCV64.executeScalar i = some act := by
  cases i with
  | Make_instruction_U op =>
    cases op with
    | UTYPE _ => exact h
    | _ => simp [Crypto.RISCV64.SailPort.executeScalar] at h
  | Make_instruction_J op =>
    cases op with
    | JAL _ | JALR _ => exact h
  | Make_instruction_B op =>
    cases op with
    | BTYPE _ => exact h
    | _ => simp [Crypto.RISCV64.SailPort.executeScalar] at h
  | Make_instruction_I op =>
    cases op with
    | ITYPE _ => exact h
    | _ => simp [Crypto.RISCV64.SailPort.executeScalar] at h
  | Make_instruction_S op =>
    cases op with
    | SHIFTIOP _ | STORE _ | SHIFTIWOP _ => exact h
    | _ => simp [Crypto.RISCV64.SailPort.executeScalar] at h
  | Make_instruction_R op =>
    cases op with
    | RTYPE _ | RTYPEW _ => exact h
    | _ => simp [Crypto.RISCV64.SailPort.executeScalar] at h
  | Make_instruction_L op =>
    cases op with
    | LOAD _ => exact h
    | _ => simp [Crypto.RISCV64.SailPort.executeScalar] at h
  | Make_instruction_A op =>
    cases op with
    | ADDIW _ => exact h
    | _ => simp [Crypto.RISCV64.SailPort.executeScalar] at h
  | Make_instruction_M op =>
    cases op with
    | MUL _ => exact h
    | _ => simp [Crypto.RISCV64.SailPort.executeScalar] at h
  | Make_instruction_C op =>
    cases op <;>
      (simp only [Crypto.RISCV64.SailPort.executeScalar] at h
       first
       | (cases h; done)
       | (cases h; simp only [Lantern.Models.RISCV64.executeScalar]))
  | _ =>
    simp [Crypto.RISCV64.SailPort.executeScalar] at h

private theorem executeSupported_lift {i : instruction} {m m' : SailMachine}
    {res : ExecutionResult}
    (h : (Crypto.RISCV64.SailPort.executeSupported i).run m = .ok res m')
    (hne : res ≠ .Illegal_Instruction ()) :
    (Lantern.Models.RISCV64.executeSupported i).run m = .ok res m' := by
  cases hex : Crypto.RISCV64.SailPort.executeScalar i with
  | none =>
    simp only [Crypto.RISCV64.SailPort.executeSupported, hex, Option.getD_none, run_pure] at h
    cases h
    exact absurd rfl hne
  | some act =>
    have hl := executeScalar_lift hex
    simpa only [Crypto.RISCV64.SailPort.executeSupported, hex, Option.getD_some,
      Lantern.Models.RISCV64.executeSupported, hl] using h

/-- Lift `Crypto.RISCV64.SailPort.retireScalar` into `Lantern.Models.RISCV64.retireScalar`
whenever the step retires successfully (`true`). -/
theorem retireScalar_lift {bytes : Nat} {i : instruction} {m m' : SailMachine}
    (h : (Crypto.RISCV64.SailPort.retireScalar bytes i).run m = .ok true m') :
    (Lantern.Models.RISCV64.retireScalar bytes i).run m = .ok true m' := by
  unfold Crypto.RISCV64.SailPort.retireScalar at h
  unfold Lantern.Models.RISCV64.retireScalar
  obtain ⟨w, m1, hget, hrest1⟩ := run_bind_ok_inv _ _ m m' true h
  obtain ⟨_, m2, hset, hrest2⟩ := run_bind_ok_inv _ _ m1 m' true hrest1
  obtain ⟨res1, m3, hex1, hrest3⟩ := run_bind_ok_inv _ _ m2 m' true hrest2
  rw [run_bind, hget]; dsimp only
  rw [run_bind, hset]; dsimp only
  cases res1 with
  | Retire_Success _ =>
    have hex1' := executeSupported_lift hex1 (by intro hb; cases hb)
    rw [run_bind, hex1']; dsimp only
    exact hrest3
  | ExecuteAs expanded =>
    have hex1' := executeSupported_lift hex1 (by intro hb; cases hb)
    rw [run_bind, hex1']; dsimp only
    obtain ⟨res2, m4, hex2, hrest4⟩ := run_bind_ok_inv _ _ m3 m' true hrest3
    cases res2 with
    | Retire_Success _ =>
      have hex2' := executeSupported_lift hex2 (by intro hb; cases hb)
      rw [run_bind, hex2']; dsimp only
      exact hrest4
    | _ =>
      simp only [run_pure] at hrest4
      cases hrest4
  | _ =>
    rw [run_bind, run_pure] at hrest3
    dsimp only at hrest3
    simp only [run_pure] at hrest3
    cases hrest3

/-- Lift `Crypto.RISCV64.SailPort.stepScalar` into `Lantern.Models.RISCV64.stepScalar`. -/
theorem stepScalar_lift {m m' : SailMachine} {ast : instruction}
    (h : Crypto.RISCV64.SailPort.stepScalar.run m = .ok (some ast) m') :
    Lantern.Models.RISCV64.stepScalar.run m = .ok (some ast) m' := by
  unfold Crypto.RISCV64.SailPort.stepScalar at h
  unfold Lantern.Models.RISCV64.stepScalar
  obtain ⟨fr, m1, hfetch, hrest⟩ := run_bind_ok_inv _ _ m m' (some ast) h
  rw [run_bind, hfetch]; dsimp only
  cases fr with
  | F_RVC bits =>
    obtain ⟨en, m2, hen, hrest2⟩ := run_bind_ok_inv _ _ m1 m' (some ast) hrest
    rw [run_bind, hen]; dsimp only
    cases en with
    | false =>
      simp only [Bool.not_false, ↓reduceIte, run_pure] at hrest2
      cases hrest2
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrest2 ⊢
      obtain ⟨i, m3, hdec, hrest3⟩ := run_bind_ok_inv _ _ m2 m' (some ast) hrest2
      rw [run_bind, hdec]; dsimp only
      obtain ⟨ok, m4, hret, hpure⟩ := run_bind_ok_inv _ _ m3 m' (some ast) hrest3
      cases ok with
      | false => simp only [run_pure] at hpure; cases hpure
      | true =>
        have hast : i = ast := by
          simp only [↓reduceIte, run_pure, EStateM.Result.ok.injEq, Option.some.injEq] at hpure
          exact hpure.1
        subst hast
        have hret' := retireScalar_lift hret
        rw [run_bind, hret']; dsimp only
        exact hpure
  | F_Base bits =>
    obtain ⟨i, m2, hdec, hrest2⟩ := run_bind_ok_inv _ _ m1 m' (some ast) hrest
    rw [run_bind, hdec]; dsimp only
    obtain ⟨ok, m3, hret, hpure⟩ := run_bind_ok_inv _ _ m2 m' (some ast) hrest2
    cases ok with
    | false => simp only [run_pure] at hpure; cases hpure
    | true =>
      have hast : i = ast := by
        simp only [↓reduceIte, run_pure, EStateM.Result.ok.injEq, Option.some.injEq] at hpure
        exact hpure.1
      subst hast
      have hret' := retireScalar_lift hret
      rw [run_bind, hret']; dsimp only
      exact hpure
  | _ => exact hrest

/-- Bounded `runToReturn` evaluator using `Lantern.Models.RISCV64.stepScalar`. -/
def sailRunToReturn : Nat → SailM Bool
  | 0 => pure false
  | n + 1 => do
    match ← Lantern.Models.RISCV64.stepScalar with
    | none => return false
    | some ast =>
      if Crypto.RISCV64.SailPort.scalarOp ast = some .ret then return true
      sailRunToReturn n

/-- Lift `Crypto.RISCV64.SailPort.runToReturn` into `sailRunToReturn` on `Lantern.Models.RISCV64.stepScalar`. -/
theorem runToReturn_lift (n : Nat) (m final : SailMachine)
    (h : (Crypto.RISCV64.SailPort.runToReturn n).run m = .ok true final) :
    (sailRunToReturn n).run m = .ok true final := by
  induction n generalizing m with
  | zero => simp [Crypto.RISCV64.SailPort.runToReturn] at h
  | succ n ih =>
    unfold Crypto.RISCV64.SailPort.runToReturn at h
    unfold sailRunToReturn
    obtain ⟨o, m1, hs, hrest⟩ := run_bind_ok_inv _ _ m final true h
    cases o with
    | none => simp only [run_pure] at hrest; cases hrest
    | some ast =>
      have hs' := stepScalar_lift hs
      rw [run_bind, hs']; dsimp only
      by_cases hret : Crypto.RISCV64.SailPort.scalarOp ast = some .ret
      · simp only [hret, ↓reduceIte, run_pure] at hrest ⊢
        exact hrest
      · simp only [hret, ↓reduceIte] at hrest ⊢
        exact ih m1 hrest

private theorem preserved_regs (cs out : Crypto.RISCV64.CPU)
    (hsp : out.reg 2 = cs.reg 2)
    (hsaved : Crypto.RISCV64.savedRegisters out = Crypto.RISCV64.savedRegisters cs)
    (huntouched : ∀ r ∈ Crypto.RISCV64.untouchedABIRegs, out.reg r = cs.reg r) :
    ∀ r ∈ Lantern.Models.RISCV64.lp64dPreservedRegs,
      out.reg (BitVec.ofNat 5 r) = cs.reg (BitVec.ofNat 5 r) := by
  intro r hr
  have hs (i : Fin 8) : (Crypto.RISCV64.savedRegisters out)[i.val] =
      (Crypto.RISCV64.savedRegisters cs)[i.val] :=
    congrArg (fun v : Vector Crypto.RISCV64.Addr 8 => v[i.val]) hsaved
  simp only [Lantern.Models.RISCV64.lp64dPreservedRegs, List.mem_cons,
    List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hsp
  · exact huntouched 3 (by decide)
  · exact huntouched 4 (by decide)
  · exact hs 0
  · exact hs 1
  · exact hs 2
  · exact hs 3
  · exact hs 4
  · exact hs 5
  · exact hs 6
  · exact hs 7
  · exact huntouched 24 (by decide)
  · exact huntouched 25 (by decide)
  · exact huntouched 26 (by decide)
  · exact huntouched 27 (by decide)

/-- Summary of a verified `crypto_sha256` call in `Lantern.Proofs.RISCV64`. -/
structure Sha256CallResult (sail final : SailMachine)
    (s out : Lantern.Proofs.RISCV64.Contract.CPU)
    (outCrypto : Crypto.RISCV64.CPU) (m : Lantern.Reference.Memory)
    (inAddr outAddr : Nat) (perm : Addr → Option Arm64.Perm) : Prop where
  sailRun : (sailRunToReturn (Crypto.RISCV64.callSteps (Lantern.Reference.byteListBytes m inAddr).size)).run sail =
    .ok true final
  outEq : out = ofCryptoCPU outCrypto
  cryptoAgrees : Crypto.RISCV64.SailPort.StateAgrees final outCrypto
  regsAgree : RegistersAgree final out
  pc : out.pc = s.reg 1
  status : out.reg 10 = 0
  preserved : ∀ r ∈ Lantern.Models.RISCV64.lp64dPreservedRegs,
    out.reg (BitVec.ofNat 5 r) = s.reg (BitVec.ofNat 5 r)
  digest : Lantern.Reference.HoldsBytes out.mem outAddr
    (digestToBytes (EthLib.Cryptography.Hash.Sha256.hash32 (Lantern.Reference.byteListBytes m inAddr)))
  frame : Crypto.RISCV64.FrameResult (toCryptoCPU s perm) outCrypto

/-- Execute `crypto_sha256` at `base` via `Crypto.RISCV64.SailPort.sha256_sail_call` and lift
all postconditions into `Lantern.Models.RISCV64` and `Lantern.Proofs.RISCV64.Contract` guarantees. -/
theorem sha256_call {canRead : Addr → Nat → Bool}
    {base : Addr} {sail : SailMachine} {s : Lantern.Proofs.RISCV64.Contract.CPU}
    {m : Lantern.Reference.Memory} {inAddr outAddr extent : Nat}
    {perm : Addr → Option Arm64.Perm}
    (board : SailData.ScalarBoard sail)
    (view : SailData.StateAgrees canRead sail s)
    (hperm : ∀ a : Addr, (perm a).isSome = true → canRead a 1 = true)
    (hout : s.reg 11 = Lantern.Reference.addr outAddr)
    (hbound : (Lantern.Reference.byteListBytes m inAddr).size < 2 ^ 61)
    (entry : Crypto.RISCV64.CallerEntry base (toCryptoCPU s perm) (byteListAt m inAddr) extent)
    (place : Crypto.RISCV64.SailPort.CallerPlacement base (toCryptoCPU s perm) extent) :
    ∃ final out outCrypto,
      Sha256CallResult sail final s out outCrypto m inAddr outAddr perm := by
  obtain ⟨final, outCrypto, hrun, hagree, hres, hframe⟩ :=
    Crypto.RISCV64.SailPort.sha256_sail_call entry place (scalarBoard_to_crypto board)
      (stateAgrees_to_crypto view hperm)
  have hrun' := runToReturn_lift _ sail final hrun
  have hregsAgree : RegistersAgree final (ofCryptoCPU outCrypto) :=
    ⟨hagree.regs.pc, fun r => by rw [← readGpr_eq]; simpa [ofCryptoCPU_reg] using hagree.regs.gprs r⟩
  have hpc : (ofCryptoCPU outCrypto).pc = s.reg 1 := by
    simpa [ofCryptoCPU_pc, toCryptoCPU_reg] using hres.pc
  have hstatus : (ofCryptoCPU outCrypto).reg 10 = 0 := by
    have hs := hres.status
    rw [crypto_sha256_status] at hs
    simpa [ofCryptoCPU_reg] using hs
  have hpres : ∀ r ∈ Lantern.Models.RISCV64.lp64dPreservedRegs,
      (ofCryptoCPU outCrypto).reg (BitVec.ofNat 5 r) = s.reg (BitVec.ofNat 5 r) := by
    simpa [ofCryptoCPU_reg, toCryptoCPU_reg] using
      preserved_regs (toCryptoCPU s perm) outCrypto hres.sp hres.restored hres.untouched
  have hvec : Vector.ofFn (fun i : Fin 32 =>
      (byteAt (ofCryptoCPU outCrypto).mem (outAddr + i.val)).toBitVec) =
      (Crypto.Reference.sha256 (byteListAt m inAddr)).2.map UInt8.toBitVec := by
    have hd := hres.digest
    simp only [toCryptoCPU_reg, hout] at hd
    rw [← hd]
    apply Vector.ext
    intro i hi
    simp only [Crypto.ARM64.Imported.memoryBytes32, Vector.getElem_ofFn,
      ofCryptoCPU_mem, byteAt, addr, BitVec.ofNat_add]
  have hdigest : Lantern.Reference.HoldsBytes (ofCryptoCPU outCrypto).mem outAddr
      (digestToBytes (EthLib.Cryptography.Hash.Sha256.hash32 (Lantern.Reference.byteListBytes m inAddr))) := by
    have hb := holdsBytes_of_digestBytes32 (ofCryptoCPU outCrypto).mem outAddr
      (Crypto.Reference.sha256 (byteListAt m inAddr)).2 hvec
    rwa [crypto_sha256_digest_eq (byteListAt m inAddr) hbound, byteListAt_bytes] at hb
  exact ⟨final, ofCryptoCPU outCrypto, outCrypto,
    ⟨hrun', rfl, hagree, hregsAgree, hpc, hstatus, hpres, hdigest, hframe⟩⟩

end Lantern.Proofs.RISCV64.CryptoCall
