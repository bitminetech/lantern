import LanternReference.IsActiveValidator
import LanternModels.RISCV64
import LanternModels.RISCV64.lantern_is_active_validatorImage
import LanternProofs.RISCV64.Contract
import LanternProofs.RISCV64.lantern_is_active_validator.SailHelper

/-!
RV64GC / LP64D formal equivalence proof for `lantern_is_active_validator` (`fork` object).

Proves `equal`, `publicTrace`, and `nonVacuity` over the pinned `LeanRV64D` Sail model
via `SailPort` bridge lemmas, covering all 7 `ARCHITECTURE.md` §8 guarantee groups.
-/
noncomputable section

namespace Lantern.RISCV64.lantern_is_active_validator

open Lantern.Reference Lantern.Reference.IsActiveValidator
open Lantern.Contract Lantern.Models
open Lantern.Models.RISCV64
open Lantern.Models.RISCV64.lantern_is_active_validator
open Lantern.Proofs.RISCV64.Contract
open Lantern.RISCV64.lantern_is_active_validator.SailPort
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1

abbrev spec := Lantern.Reference.IsActiveValidator.spec

/-- Linked RV64GC code image: `bytes0` with `relocations0` (`⟨0x8, ".local+0x10", "R_RISCV_BRANCH"⟩`,
displacement `+8`) applied to `[8..11]` (`0x00e6e063` → `0x00e6e463`). -/
def imageBytes : ByteArray := ByteArray.mk #[
  0x94, 0x61, 0x38, 0x75, 0x3c, 0x79, 0x01, 0x48,
  0x63, 0xe4, 0xe6, 0x00,
  0x33, 0xb8, 0xf6, 0x00,
  0x23, 0x30, 0x06, 0x01, 0x01, 0x45, 0x82, 0x80
]

theorem relocation_spec :
    Lantern.Models.RISCV64.lantern_is_active_validator.relocations0 = [⟨0x8, ".local+0x10", "R_RISCV_BRANCH"⟩] ∧
    (∀ i < 24, i ≠ 8 → i ≠ 9 → i ≠ 10 → i ≠ 11 →
      imageBytes[i]! = Lantern.Models.RISCV64.lantern_is_active_validator.bytes0[i]!) ∧
    ((((imageBytes[11]!.toBitVec).append (imageBytes[10]!.toBitVec)).append
        (imageBytes[9]!.toBitVec)).append (imageBytes[8]!.toBitVec)) =
      (((((Lantern.Models.RISCV64.lantern_is_active_validator.bytes0[11]!.toBitVec).append
          (Lantern.Models.RISCV64.lantern_is_active_validator.bytes0[10]!.toBitVec)).append
          (Lantern.Models.RISCV64.lantern_is_active_validator.bytes0[9]!.toBitVec)).append
          (Lantern.Models.RISCV64.lantern_is_active_validator.bytes0[8]!.toBitVec)) ||| 0x00000400#32) := by
  refine ⟨rfl, fun i hi h8 h9 h10 h11 => ?_, by decide⟩
  match i with
  | 0|1|2|3|4|5|6|7|12|13|14|15|16|17|18|19|20|21|22|23 => decide
  | 8|9|10|11 => contradiction
  | n + 24 => omega

def inst0 : instruction := .Make_instruction_C (.C_LD (0#5, .Cregidx 3#3, .Cregidx 5#3))
def inst1 : instruction := .Make_instruction_C (.C_LD (0b01101#5, .Cregidx 2#3, .Cregidx 6#3))
def inst2 : instruction := .Make_instruction_C (.C_LD (0b01110#5, .Cregidx 2#3, .Cregidx 7#3))
def inst3 : instruction := .Make_instruction_C (.C_LI (0#6, .Regidx 16#5))
def inst4 : instruction := .Make_instruction_B (.BTYPE (8#13, .Regidx 14#5, .Regidx 13#5, .BLTU))
def inst5 : instruction := .Make_instruction_R (.RTYPE (.Regidx 15#5, .Regidx 13#5, .Regidx 16#5, .SLTU))
def inst6 : instruction := .Make_instruction_S (.STORE (0#12, .Regidx 16#5, .Regidx 12#5, 8))
def inst7 : instruction := .Make_instruction_C (.C_LI (0#6, .Regidx 10#5))
def inst8 : instruction := .Make_instruction_C (.C_JR (.Regidx 1#5))

structure StateAgrees (canRead : Addr → Nat → Bool) (m : SailMachine) (s : CPU) : Prop where
  regs : RegistersAgree m s
  ram : RAMAgrees canRead s.mem m

def store64Mem (m : Lantern.Reference.Memory) (a : Addr) (v : BitVec 64) :
    Lantern.Reference.Memory := fun p =>
  if p = a + 7#64 then v.extractLsb' 56 8
  else if p = a + 6#64 then v.extractLsb' 48 8
  else if p = a + 5#64 then v.extractLsb' 40 8
  else if p = a + 4#64 then v.extractLsb' 32 8
  else if p = a + 3#64 then v.extractLsb' 24 8
  else if p = a + 2#64 then v.extractLsb' 16 8
  else if p = a + 1#64 then v.extractLsb' 8 8
  else if p = a then v.extractLsb' 0 8
  else m p

def dataAccessesAt (s : CPU) : instruction → List DataAccess
  | .Make_instruction_C (.C_LD (0#5, .Cregidx 3#3, .Cregidx 5#3)) => [⟨false, s.reg 11#5, 8⟩]
  | .Make_instruction_C (.C_LD (0b01101#5, .Cregidx 2#3, .Cregidx 6#3)) => [⟨false, s.reg 10#5 + 104#64, 8⟩]
  | .Make_instruction_C (.C_LD (0b01110#5, .Cregidx 2#3, .Cregidx 7#3)) => [⟨false, s.reg 10#5 + 112#64, 8⟩]
  | .Make_instruction_S (.STORE (0#12, .Regidx 16#5, .Regidx 12#5, 8)) => [⟨true, s.reg 12#5, 8⟩]
  | _ => []

def cpuStep (s : CPU) : instruction → CPU
  | .Make_instruction_C (.C_LD (0#5, .Cregidx 3#3, .Cregidx 5#3)) =>
      cpuPut (cpuAdvance s 2) 13#5 (read64Mem s.mem (s.reg 11#5))
  | .Make_instruction_C (.C_LD (0b01101#5, .Cregidx 2#3, .Cregidx 6#3)) =>
      cpuPut (cpuAdvance s 2) 14#5 (read64Mem s.mem (s.reg 10#5 + 104#64))
  | .Make_instruction_C (.C_LD (0b01110#5, .Cregidx 2#3, .Cregidx 7#3)) =>
      cpuPut (cpuAdvance s 2) 15#5 (read64Mem s.mem (s.reg 10#5 + 112#64))
  | .Make_instruction_C (.C_LI (0#6, .Regidx d)) =>
      cpuPut (cpuAdvance s 2) d 0#64
  | .Make_instruction_B (.BTYPE (8#13, .Regidx 14#5, .Regidx 13#5, .BLTU)) =>
      if (s.reg 13#5).toNat < (s.reg 14#5).toNat then { s with pc := s.pc + 8#64 } else cpuAdvance s 4
  | .Make_instruction_R (.RTYPE (.Regidx 15#5, .Regidx 13#5, .Regidx 16#5, .SLTU)) =>
      cpuPut (cpuAdvance s 4) 16#5 (if (s.reg 13#5).toNat < (s.reg 15#5).toNat then 1#64 else 0#64)
  | .Make_instruction_S (.STORE (0#12, .Regidx 16#5, .Regidx 12#5, 8)) =>
      { cpuAdvance s 4 with mem := store64Mem s.mem (s.reg 12#5) (s.reg 16#5) }
  | .Make_instruction_C (.C_JR (.Regidx 1#5)) =>
      { s with pc := s.reg 1#5 &&& ~~~(1 : Addr) }
  | _ => s

inductive SailWalk (canRead : Addr → Nat → Bool) :
    SailMachine → CPU → SailMachine → CPU → List Event → Prop
  | last {m m' : SailMachine} {s s' : CPU} {i : instruction} :
      i = inst8 →
      stepScalar.run m = .ok (some i) m' →
      s' = cpuStep s i →
      StateAgrees canRead m' s' →
      SailWalk canRead m s m' s' [⟨s.pc, s.reg 2#5, dataAccessesAt s i, none⟩]
  | step {m m1 m' : SailMachine} {s s1 s' : CPU} {i : instruction} {evs : List Event} :
      i ≠ inst8 →
      stepScalar.run m = .ok (some i) m1 →
      s1 = cpuStep s i →
      StateAgrees canRead m1 s1 →
      SailWalk canRead m1 s1 m' s' evs →
      SailWalk canRead m s m' s' (⟨s.pc, s.reg 2#5, dataAccessesAt s i, none⟩ :: evs)

private theorem SailWalk.unique {canRead : Addr → Nat → Bool}
    {m m₁' m₂' : SailMachine} {s s₁' s₂' : CPU} {evs₁ evs₂ : List Event}
    (w₁ : SailWalk canRead m s m₁' s₁' evs₁) (w₂ : SailWalk canRead m s m₂' s₂' evs₂) :
    m₁' = m₂' ∧ s₁' = s₂' ∧ evs₁ = evs₂ := by
  induction w₁ generalizing m₂' s₂' evs₂ with
  | last hEq₁ hRun₁ hCpu₁ _ =>
    cases w₂ with
    | last _ hRun₂ hCpu₂ _ =>
      rw [hRun₁] at hRun₂
      obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      obtain rfl := (EStateM.Result.ok.inj hRun₂).2
      subst hCpu₁; subst hCpu₂
      exact ⟨rfl, rfl, rfl⟩
    | step hNe₂ hRun₂ _ _ _ =>
      rw [hRun₁] at hRun₂
      obtain hEq := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      exact absurd (hEq.symm.trans hEq₁) hNe₂
  | step hNe₁ hRun₁ hCpu₁ _ rest₁ ih =>
    cases w₂ with
    | last hEq₂ hRun₂ _ _ =>
      rw [hRun₁] at hRun₂
      obtain hEq := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      exact absurd (hEq.trans hEq₂) hNe₁
    | step _ hRun₂ hCpu₂ _ rest₂ =>
      rw [hRun₁] at hRun₂
      obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      obtain rfl := (EStateM.Result.ok.inj hRun₂).2
      subst hCpu₁; subst hCpu₂
      obtain ⟨hm, hs, hevs⟩ := ih rest₂
      exact ⟨hm, hs, by rw [hevs]⟩

def fixEnv (e : Env) : Prop :=
  e.textBytes = 24 ∧
  e.entryOffset = 0 ∧
  e.board = ScalarBoard e.sail ∧
  e.view = StateAgrees e.canRead e.sail e.cpu ∧
  e.placed = (RAMWindow e.base 24 ∧ e.base.toNat % 4 = 0 ∧
    ∀ i < 24, e.cpu.mem (e.base + BitVec.ofNat 64 i) = imageBytes[i]!.toBitVec) ∧
  e.imageRead = (∀ p, image e p → e.canRead p 1 = true) ∧
  (∀ a, e.canRead a 1 = true → RAMWindow a 1) ∧
  e.execRun = SailWalk e.canRead

def machine : Lantern.Contract.Machine Args :=
  Lantern.Proofs.RISCV64.Contract.machine spec argsList fixEnv

/-! ## Concrete Decode Proofs for `bytes0` -/

private theorem run_currentlyEnabled_pause (s : SailMachine) :
    (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
  simp [currentlyEnabled, hartSupports]

private theorem run_decode_register (word : BitVec 5) (s : SailMachine) :
    (encdec_reg_backwards word).run s = .ok (.Regidx (Sail.BitVec.extractLsb word 4 0)) s := rfl

private theorem decode_zero_reg : zreg = .Regidx 0#5 := rfl
private theorem decode_reg_bne (r q : BitVec 5) : ((.Regidx r : regidx) != .Regidx q) = (r != q) := rfl

private theorem dec0 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x6194#16).run s = .ok inst0 s := by
  unfold ext_decode_compressed encdec_compressed_backwards inst0
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_currentlyEnabled_zca s b.misa]

private theorem dec1 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x7538#16).run s = .ok inst1 s := by
  unfold ext_decode_compressed encdec_compressed_backwards inst1
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_currentlyEnabled_zca s b.misa]

private theorem dec2 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x793c#16).run s = .ok inst2 s := by
  unfold ext_decode_compressed encdec_compressed_backwards inst2
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_currentlyEnabled_zca s b.misa]

private theorem dec3 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x4801#16).run s = .ok inst3 s := by
  unfold ext_decode_compressed encdec_compressed_backwards inst3
  simp (config := {decide := true}) [run_andM, run_decode_register, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_currentlyEnabled_zca s b.misa]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec4 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode 0x00e6e463#32).run s = .ok inst4 s := by
  unfold ext_decode encdec_backwards inst4
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure,
    run_currentlyEnabled_pause, zicfilp_disabled_in_machine s b.privilege b.security,
    run_decode_register, Sail.BitVec.extractLsb, BitVec.extractLsb,
    ite_false, ite_true, encdec_bop_backwards]
  have h1 : BitVec.extractLsb' 12 (14 - 12 + 1) 0x00e6e463#32 = 6#3 := by decide
  rw [h1]; simp only [↓run_pure]; congr

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec5 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode 0x00f6b833#32).run s = .ok inst5 s := by
  unfold ext_decode encdec_backwards inst5
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure,
    run_currentlyEnabled_pause, zicfilp_disabled_in_machine s b.privilege b.security,
    run_decode_register, Sail.BitVec.extractLsb, BitVec.extractLsb,
    ite_false, ite_true]
  congr

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec6 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode 0x01063023#32).run s = .ok inst6 s := by
  unfold ext_decode encdec_backwards inst6
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure,
    run_currentlyEnabled_pause, zicfilp_disabled_in_machine s b.privilege b.security,
    run_decode_register, Sail.BitVec.extractLsb, BitVec.extractLsb,
    ite_false, ite_true]
  congr

private theorem dec7 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x4501#16).run s = .ok inst7 s := by
  unfold ext_decode_compressed encdec_compressed_backwards inst7
  simp (config := {decide := true}) [run_andM, run_decode_register, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_currentlyEnabled_zca s b.misa]

private theorem dec8 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x8082#16).run s = .ok inst8 s := by
  unfold ext_decode_compressed encdec_compressed_backwards inst8
  simp (config := {decide := true}) [run_andM, run_decode_register, decode_zero_reg,
    decode_reg_bne, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb,
    run_currentlyEnabled_zca s b.misa]

/-! ## Helper Lemmas for Memory, Fetch, and Stepping -/

private theorem addr_within_sub {base n off k : Nat} (hfit : Fits base n)
    (hoff : off + k ≤ n) {j : Nat} (hj : j < k) :
    Within base n (addr (base + off) + BitVec.ofNat 64 j) := by
  have h1 : (addr (base + off) + BitVec.ofNat 64 j).toNat = base + off + j := by
    simp only [addr, BitVec.toNat_add, BitVec.toNat_ofNat]
    have hb1 : base + off < 2 ^ 64 := by unfold Fits at hfit; omega
    have hb2 : j < 2 ^ 64 := by unfold Fits at hfit; omega
    have hb3 : base + off + j < 2 ^ 64 := by unfold Fits at hfit; omega
    rw [Nat.mod_eq_of_lt hb1, Nat.mod_eq_of_lt hb2, Nat.mod_eq_of_lt hb3]
  unfold Within; rw [h1]; omega

private theorem addr_add_nat (a b : Nat) :
    addr a + BitVec.ofNat 64 b = addr (a + b) := by
  apply BitVec.eq_of_toNat_eq
  simp [addr, BitVec.toNat_add, Nat.mod_add_mod]

private theorem canReadSpan_of {canRead : Addr → Nat → Bool} {a : Addr} :
    ∀ k, (∀ j < k, canRead (a + BitVec.ofNat 64 j) 1 = true) →
      canReadSpan canRead a k = true
  | 0, _ => rfl
  | k + 1, hb => by
    simp only [canReadSpan, Bool.and_eq_true]
    refine ⟨by simpa using hb 0 (by omega), canReadSpan_of k (fun j hj => ?_)⟩
    rw [BitVec.add_assoc, show (1#64 + BitVec.ofNat 64 j) = BitVec.ofNat 64 (j + 1) by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega]
    exact hb (j + 1) (by omega)

private theorem ramWindow8_of {canRead : Addr → Nat → Bool} {a : Addr}
    (hfit : a.toNat + 8 ≤ 2 ^ 64)
    (hrw : ∀ p, canRead p 1 = true → RAMWindow p 1)
    (hc : ∀ j < 8, canRead (a + BitVec.ofNat 64 j) 1 = true) :
    RAMWindow a 8 := by
  have w0 := hrw (a + 0#64) (hc 0 (by omega))
  have w7 := hrw (a + 7#64) (hc 7 (by omega))
  rw [BitVec.add_zero] at w0
  have h7 : (a + 7#64).toNat = a.toNat + 7 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  unfold RAMWindow at w0 w7 ⊢
  rw [h7] at w7
  omega

private theorem append8_toNat {k : Nat} (hi : BitVec k) (lo : BitVec 8) :
    (hi.append lo).toNat = lo.toNat + 256 * hi.toNat := by
  have heq : hi.append lo = hi +++ lo := rfl
  rw [heq, BitVec.toNat_append]
  let hi' : BitVec (k + 8) := hi.setWidth (k + 8) <<< 8
  let lo' : BitVec (k + 8) := lo.setWidth (k + 8)
  have hMulLe : hi.toNat * 2 ^ 8 + 2 ^ 8 ≤ 2 ^ (k + 8) := by
    have := Nat.mul_le_mul_right (2 ^ 8) (Nat.succ_le_of_lt hi.isLt)
    rw [Nat.succ_mul, ← Nat.pow_add] at this
    exact this
  have hHiToNat : hi'.toNat = hi.toNat <<< 8 := by
    simp only [hi', BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, Nat.shiftLeft_eq]
    rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hi.isLt (Nat.pow_le_pow_right (by decide) (by omega)))]
    exact Nat.mod_eq_of_lt (by omega)
  have hLoToNat : lo'.toNat = lo.toNat := by
    simp only [lo', BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le lo.isLt (Nat.pow_le_pow_right (by decide) (by omega)))
  have hAnd0 : hi' &&& lo' = 0 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hiLt
    rw [BitVec.getLsbD_and, show (0 : BitVec (k + 8)).getLsbD i = false by simp]
    by_cases h8 : i < 8
    · have : hi'.getLsbD i = false := by
        simp [hi', BitVec.getLsbD_shiftLeft, h8]
      rw [this, Bool.false_and]
    · have : lo'.getLsbD i = false := by
        have hge := BitVec.getLsbD_of_ge lo i (by omega)
        simp [lo', hiLt, hge]
      rw [this, Bool.and_false]
  have hAdd := BitVec.add_eq_or_of_and_eq_zero hi' lo' hAnd0
  have hOrToNat : (hi' ||| lo').toNat = hi.toNat <<< 8 ||| lo.toNat := by
    rw [BitVec.toNat_or, hHiToNat, hLoToNat]
  have hSumLt : hi.toNat * 2 ^ 8 + lo.toNat < 2 ^ (k + 8) := by
    have h2 := lo.isLt
    have h256 : (2 ^ 8 : Nat) = 256 := by decide
    omega
  rw [← hOrToNat, ← hAdd, BitVec.toNat_add, hHiToNat, hLoToNat, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt hSumLt, show (2 ^ 8 : Nat) = 256 by decide]
  omega

private theorem read64Mem_toNat_eq (m : Lantern.Reference.Memory) (a : Nat) :
    (read64Mem m (addr a)).toNat = u64At m a := by
  have hb (k : Nat) : m (addr a + BitVec.ofNat 64 k) = (byteAt m (a + k)).toBitVec := by
    rw [addr_add_nat]; rfl
  have hb0 : m (addr a) = (byteAt m a).toBitVec := rfl
  have ha2 : a + 1 + 1 = a + 2 := by omega
  have ha3 : a + 2 + 1 = a + 3 := by omega
  have ha4 : a + 3 + 1 = a + 4 := by omega
  have ha5 : a + 4 + 1 = a + 5 := by omega
  have ha6 : a + 5 + 1 = a + 6 := by omega
  have ha7 : a + 6 + 1 = a + 7 := by omega
  simp only [read64Mem, u64At, readLE, Nat.add_zero, Nat.mul_zero, hb0, hb 1, hb 2, hb 3, hb 4, hb 5, hb 6, hb 7,
    ha2, ha3, ha4, ha5, ha6, ha7, append8_toNat, UInt8.toNat_toBitVec]

private theorem store64Mem_outside (m : Lantern.Reference.Memory) (a : Nat) (v : BitVec 64)
    (hfit : Fits a 8) (p : Addr) (hnw : ¬Within a 8 p) :
    store64Mem m (addr a) v p = m p := by
  have hne : ∀ j < 8, p ≠ addr a + BitVec.ofNat 64 j := by
    intro j hj heq
    apply hnw
    rw [heq]
    exact addr_within_sub hfit (off := 0) (k := 8) (by omega) hj
  simp only [store64Mem, hne 7 (by omega), hne 6 (by omega), hne 5 (by omega), hne 4 (by omega),
    hne 3 (by omega), hne 2 (by omega), hne 1 (by omega),
    show p ≠ addr a from by simpa using hne 0 (by omega), ite_false]

private theorem store64Mem_byte (m : Lantern.Reference.Memory) (a : Nat) (v : BitVec 64)
    (hfit : Fits a 8) (j : Nat) (hj : j < 8) :
    store64Mem m (addr a) v (addr (a + j)) = v.extractLsb' (8 * j) 8 := by
  have heq (k : Nat) (hk : k < 8) : (addr (a + j) = addr a + BitVec.ofNat 64 k) ↔ j = k := by
    rw [addr_add_nat]
    constructor
    · intro h
      have ht := congrArg BitVec.toNat h
      simp only [addr, BitVec.toNat_ofNat] at ht
      have hj1 : a + j < 2 ^ 64 := by unfold Fits at hfit; omega
      have hk1 : a + k < 2 ^ 64 := by unfold Fits at hfit; omega
      rw [Nat.mod_eq_of_lt hj1, Nat.mod_eq_of_lt hk1] at ht
      omega
    · intro h; subst h; rfl
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp [store64Mem, heq]

private theorem mask1_eq_of_even (a : Addr) (heven : a.toNat % 2 = 0) :
    a &&& ~~~(1 : Addr) = a := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not]
  by_cases hi0 : i = 0
  · subst hi0
    have h0 : a[0] = false := by
      simpa [BitVec.getElem_eq_testBit_toNat] using Nat.mod_two_eq_zero_iff_testBit_zero.mp heven
    simp [h0]
  · simp [hi0, hi]

private theorem nextPC_writeGpr (m : SailMachine) (d : Reg) (v : Addr) :
    (writeGpr m d v).regs.get? .nextPC = m.regs.get? .nextPC := by
  unfold writeGpr; split
  · rfl
  · rw [Std.ExtDHashMap.get?_insert]
    have hne : (gpr d).val ≠ .nextPC := by
      have h : ∀ n : Nat, n < 32 → (gpr (BitVec.ofNat 5 n)).val ≠ .nextPC := fun n hn => by
        match n with
        | 0|1|2|3|4|5|6|7|8|9|10|11|12|13|14|15|16|17|18|19|20|21|22|23|24|25|26|27|28|29|30|31 => decide
        | n + 32 => omega
      simpa using h d.toNat d.isLt
    simp [hne]

private theorem cpuPut_advance_comm (s : CPU) (n : Nat) (d : Reg) (v : Addr) :
    cpuPut (cpuAdvance s n) d v = { cpuPut s d v with pc := s.pc + BitVec.ofNat 64 n } := by
  by_cases hd : d = 0#5 <;> simp [cpuPut, cpuAdvance, hd]

private theorem cpuPut_reg_ne {s : CPU} {d r : Reg} {v : Addr} (h : r ≠ d) :
    (cpuPut s d v).reg r = s.reg r := by
  rw [cpuReg_put]; simp [h]

private theorem cpuPut_reg_eq {s : CPU} {d : Reg} {v : Addr} (h : d ≠ 0#5) :
    (cpuPut s d v).reg d = v := by
  rw [cpuReg_put]; simp [h]

private theorem int_ofNat_tmod_zero (n k : Nat) (hk : n % k = 0) :
    (Int.ofNat n).tmod (k : Int) = 0 := by
  rw [Int.ofNat_eq_natCast, ← Int.ofNat_tmod, hk]; rfl

private theorem is_aligned_paddr_8 (a : Addr) (h : a.toNat % 8 = 0) :
    is_aligned_paddr (.Physaddr a) 8 = true := by
  simp only [is_aligned_paddr, Sail.BitVec.toNatInt, beq_iff_eq]
  exact int_ofNat_tmod_zero a.toNat 8 h

private theorem fetchAt_ok {canRead : Addr → Nat → Bool} (e : Env) (m : SailMachine) (s : CPU)
    (off : Nat) (hoff : off < 24) (heven : off % 2 = 0)
    (board : ScalarBoard m) (regs : RegistersAgree m s) (ram : RAMAgrees canRead s.mem m)
    (hpc : s.pc = e.base + BitVec.ofNat 64 off)
    (hText : e.textBytes = 24) (hBaseAlign : e.base.toNat % 4 = 0) (hWin : RAMWindow e.base 24)
    (hImgRead : ∀ p, image e p → canRead p 1 = true)
    (hEvenLen : off % 4 = 0 → off + 4 ≤ 24)
    (hOddLen : off % 4 ≠ 0 → isRVC (read16Mem s.mem (e.base + BitVec.ofNat 64 off)) = true) :
    (fetch ()).run m = .ok (instructionBits s.mem (e.base + BitVec.ofNat 64 off)) m := by
  have hRegPC : m.regs.get? .PC = some (e.base + BitVec.ofNat 64 off) := by
    rw [← hpc]; exact regs.pc
  have hFit : e.base.toNat + 24 ≤ 2 ^ 64 := by have := hWin.2; omega
  have hPcNat : (e.base + BitVec.ofNat 64 off).toNat = e.base.toNat + off := by
    have hlt1 : off < 2 ^ 64 := by omega
    have hlt2 : e.base.toNat + off < 2 ^ 64 := by omega
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2]
  have hHalf : Sail.BitVec.access (e.base + BitVec.ofNat 64 off) 0 = 0#1 :=
    halfwordAddress _ (by rw [hPcNat]; omega)
  have hSpan : ∀ k, off + k ≤ 24 → canReadSpan canRead (e.base + BitVec.ofNat 64 off) k = true := by
    intro k hk
    apply canReadSpan_of
    intro j hj
    apply hImgRead
    show Within e.base.toNat e.textBytes (e.base + BitVec.ofNat 64 off + BitVec.ofNat 64 j)
    rw [hText, BitVec.add_assoc, ← BitVec.ofNat_add]
    unfold Within
    have hlt1 : off + j < 2 ^ 64 := by omega
    have hlt2 : e.base.toNat + (off + j) < 2 ^ 64 := by omega
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2]
    omega
  refine fetch_RAM m s.mem (e.base + BitVec.ofNat 64 off) hRegPC hHalf board.compressed
    board.bare ram ?_ ?_ ?_
  · intro hAligned
    have hoff4 : off % 4 = 0 := by
      simp only [is_aligned_vaddr, Sail.BitVec.toNatInt, hPcNat, beq_iff_eq] at hAligned
      rw [Int.ofNat_eq_natCast, ← Int.ofNat_tmod] at hAligned
      have hmod : (e.base.toNat + off) % 4 = 0 := Int.ofNat.inj hAligned
      omega
    have h4 := hEvenLen hoff4
    have hWin4 := hWin.offset (k := off) (size := 4) h4 (by decide)
    have hAl4 : is_aligned_paddr (.Physaddr (e.base + BitVec.ofNat 64 off)) 4 = true := by
      simp only [is_aligned_paddr, Sail.BitVec.toNatInt, hPcNat, beq_iff_eq]
      exact int_ofNat_tmod_zero _ 4 (by omega)
    exact ⟨board.physical hWin4 hAl4 (Or.inr (Or.inr rfl)), (board.ordinary hWin4).1, hSpan 4 h4⟩
  · intro _
    have h2 : off + 2 ≤ 24 := by omega
    have hWin2 := hWin.offset (k := off) (size := 2) h2 (by decide)
    have hAl2 : is_aligned_paddr (.Physaddr (e.base + BitVec.ofNat 64 off)) 2 = true := by
      simp only [is_aligned_paddr, Sail.BitVec.toNatInt, hPcNat, beq_iff_eq]
      exact int_ofNat_tmod_zero _ 2 (by omega)
    exact ⟨board.physical hWin2 hAl2 (Or.inr (Or.inr rfl)), (board.ordinary hWin2).1, hSpan 2 h2⟩
  · intro hNotAligned hLong
    have hoff4 : off % 4 ≠ 0 := by
      intro h0
      have hAlV : is_aligned_vaddr (.Virtaddr (e.base + BitVec.ofNat 64 off)) 4 = true := by
        simp only [is_aligned_vaddr, Sail.BitVec.toNatInt, hPcNat, beq_iff_eq]
        exact int_ofNat_tmod_zero (e.base.toNat + off) 4 (by omega)
      rw [hAlV] at hNotAligned
      exact absurd hNotAligned (by decide)
    have hrvc : isRVC (read16Mem s.mem (e.base + BitVec.ofNat 64 off)) = true := hOddLen hoff4
    rw [hrvc] at hLong; exact absurd hLong (by decide)

private theorem read16Mem_code (s : CPU) (base : Addr) (off : Nat) (hoff : off + 1 < 24)
    (hMem : ∀ i < 24, s.mem (base + BitVec.ofNat 64 i) = imageBytes[i]!.toBitVec) :
    read16Mem s.mem (base + BitVec.ofNat 64 off) =
      ((imageBytes[off + 1]!.toBitVec).append (imageBytes[off]!.toBitVec)) := by
  have h0 := hMem off (by omega)
  have h1 := hMem (off + 1) hoff
  dsimp only [read16Mem]
  rw [show (base + BitVec.ofNat 64 off) + 1#64 = base + BitVec.ofNat 64 (off + 1) by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add], h0, h1]

private theorem read32Mem_code (s : CPU) (base : Addr) (off : Nat) (hoff : off + 3 < 24)
    (hMem : ∀ i < 24, s.mem (base + BitVec.ofNat 64 i) = imageBytes[i]!.toBitVec) :
    read32Mem s.mem (base + BitVec.ofNat 64 off) =
      ((((imageBytes[off + 3]!.toBitVec).append (imageBytes[off + 2]!.toBitVec)).append
        (imageBytes[off + 1]!.toBitVec)).append (imageBytes[off]!.toBitVec)) := by
  have h0 := hMem off (by omega)
  have h1 := hMem (off + 1) (by omega)
  have h2 := hMem (off + 2) (by omega)
  have h3 := hMem (off + 3) hoff
  dsimp only [read32Mem]
  rw [show (base + BitVec.ofNat 64 off) + 1#64 = base + BitVec.ofNat 64 (off + 1) by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add],
      show (base + BitVec.ofNat 64 off) + 2#64 = base + BitVec.ofNat 64 (off + 2) by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add],
      show (base + BitVec.ofNat 64 off) + 3#64 = base + BitVec.ofNat 64 (off + 3) by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add],
      h0, h1, h2, h3]

/-! ## Shared Tail Steps 6..8 (`sd a6, 0(a2)`, `c.li a0, 0`, `c.jr ra`) -/

private theorem exec_tail (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hEnt : spec.entry m a) (hFix : fixEnv e)
    (hAdm : Admissible (argsList a) (spec.stackBound .riscv64 m a)
      (spec.readable m a) (spec.writable m a) e m)
    (mTail : SailMachine) (sTail : CPU)
    (hB : ScalarBoard mTail) (hV : StateAgrees e.canRead mTail sTail)
    (hPc : sTail.pc = e.base + BitVec.ofNat 64 16)
    (hA2 : sTail.reg 12#5 = addr a.out)
    (hA6 : sTail.reg 16#5 = (if activeBool m a then 1#64 else 0#64))
    (hR1 : sTail.reg 1#5 = e.cpu.reg 1#5)
    (hR2 : sTail.reg 2#5 = e.cpu.reg 2#5)
    (hPres : ∀ r ∈ lp64dPreservedRegs, sTail.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r))
    (hMemEq : ∀ p, sTail.mem p = m p) :
    ∃ evs ms f, SailWalk e.canRead mTail sTail ms f evs ∧
      evs = [⟨sTail.pc, sTail.reg 2#5, dataAccessesAt sTail inst6, none⟩,
             ⟨e.base + 20#64, sTail.reg 2#5, [], none⟩,
             ⟨e.base + 22#64, sTail.reg 2#5, [], none⟩] ∧
      (f.reg 10#5).toNat = 0 ∧
      Returned e ⟨ms, f⟩ ∧
      (∀ p, ¬spec.writable m a p → f.mem p = m p) ∧
      HoldsU64 f.mem a.out (if activeBool m a then 1 else 0) := by
  rcases hEnt with ⟨_, _, _, _, hOAlign, hOFits, _, _⟩
  rcases hFix with ⟨hText, _, _, _, hPlacedEq, hImgReadEq, hCanReadWin, _⟩
  have ⟨hWinCode, hBaseAlign, hCodeBytes⟩ := hPlacedEq ▸ hAdm.placed
  have hImgRead : ∀ p, image e p → e.canRead p 1 = true := hImgReadEq ▸ hAdm.imageRead
  have hOutWrite : ∀ j < 8, spec.writable m a (addr a.out + BitVec.ofNat 64 j) := fun j hj => by
    show Within a.out 8 (addr a.out + BitVec.ofNat 64 j)
    simpa using addr_within_sub hOFits (off := 0) (k := 8) (by omega) hj
  have hWinOut : RAMWindow (addr a.out) 8 :=
    ramWindow8_of (by unfold Fits at hOFits; simp only [addr, BitVec.toNat_ofNat]; omega)
      hCanReadWin (fun j hj => (hAdm.writePerm _ (hOutWrite j hj)).1)
  have hAlOut : (addr a.out).toNat % 8 = 0 := by
    unfold Fits at hOFits; simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a.out < 2 ^ 64)]
    exact hOAlign
  have hCodeM : ∀ i < 24, m (e.base + BitVec.ofNat 64 i) = imageBytes[i]!.toBitVec := fun i hi => by
    rw [← hAdm.memory]; exact hCodeBytes i hi
  have hCodeTail : ∀ i < 24, sTail.mem (e.base + BitVec.ofNat 64 i) = imageBytes[i]!.toBitVec := fun i hi => by
    rw [hMemEq]; exact hCodeM i hi
  -- Step 6 (off 16): sd a6, 0(a2) -> 0x01063023#32
  have hF6 : (fetch ()).run mTail = .ok (.F_Base 0x01063023#32) mTail := by
    have hf := fetchAt_ok e mTail sTail 16 (by decide) (by decide) hB hV.regs hV.ram hPc
      hText hBaseAlign hWinCode hImgRead (fun _ => by decide) (fun h => absurd h (by decide))
    have hr32 := read32Mem_code sTail e.base 16 (by decide) hCodeTail
    have hr16 := read16Mem_code sTail e.base 16 (by decide) hCodeTail
    have hb32 : ((((imageBytes[19]!.toBitVec).append (imageBytes[18]!.toBitVec)).append
        (imageBytes[17]!.toBitVec)).append (imageBytes[16]!.toBitVec)) = 0x01063023#32 := by decide
    have hb16 : ((imageBytes[17]!.toBitVec).append (imageBytes[16]!.toBitVec)) = 0x3023#16 := by decide
    have hrvc : isRVC 0x3023#16 = false := by decide
    simp only [Nat.reduceAdd] at hr16 hr32
    dsimp only [instructionBits] at hf
    rw [hr16, hb16, hrvc, hr32, hb32] at hf
    simpa using hf
  let next6 := setNextPC mTail (sTail.pc + 4#64)
  have hBNext6 : ScalarBoard next6 := hB.of_system (SystemRegistersAgree.setNextPC mTail _)
  have hVNext6 : RegistersAgree next6 sTail := hV.regs.next _
  have hRNext6 : RAMAgrees e.canRead sTail.mem next6 := hV.ram.of_mem_eq rfl
  have ha6 : sTail.reg 12#5 + (0#12 : BitVec 12).signExtend 64 = addr a.out := by simp [hA2]
  have hExec6 := execute_STORE8_RAM next6 sTail 16#5 12#5 0#12 hBNext6.bare hVNext6 hRNext6
    (by rw [ha6]; exact scalarDataRAM8_of_aligned next6 _ hBNext6.security hAlOut)
    (by rw [ha6]; exact hBNext6.physical hWinOut (is_aligned_paddr_8 _ hAlOut) (Or.inr (Or.inl rfl)))
    (by rw [ha6]; exact (hBNext6.ordinary hWinOut).2)
  obtain ⟨m6raw, hRun6, hRegs6, hRam6raw⟩ := hExec6
  rw [ha6, hA6] at hRam6raw
  let resBit : BitVec 64 := if activeBool m a then 1#64 else 0#64
  have hMem6Eq : ∀ p, store64Mem sTail.mem (addr a.out) resBit p =
      if p = addr a.out + 7#64 then resBit.extractLsb' 56 8
      else if p = addr a.out + 6#64 then resBit.extractLsb' 48 8
      else if p = addr a.out + 5#64 then resBit.extractLsb' 40 8
      else if p = addr a.out + 4#64 then resBit.extractLsb' 32 8
      else if p = addr a.out + 3#64 then resBit.extractLsb' 24 8
      else if p = addr a.out + 2#64 then resBit.extractLsb' 16 8
      else if p = addr a.out + 1#64 then resBit.extractLsb' 8 8
      else if p = addr a.out then resBit.extractLsb' 0 8
      else sTail.mem p := fun _ => rfl
  let s7 := cpuStep sTail inst6
  let m7 := setPC m6raw (sTail.pc + 4#64)
  have hS7Eq : s7 = { cpuAdvance sTail 4 with mem := store64Mem sTail.mem (addr a.out) resBit } := by
    simp [s7, cpuStep, inst6, hA2, hA6, resBit]
  have hRun6' : (executeSupported inst6).run next6 = .ok (.Retire_Success ()) m6raw := by
    simpa [inst6, executeSupported, executeScalar] using hRun6
  have hRet6 : (retireScalar 4 inst6).run mTail = .ok true m7 :=
    run_retireScalar mTail m6raw sTail hV.regs 4 inst6 (sTail.pc + 4#64) hRun6'
      (by rw [hRegs6]; exact lookup_setNextPC mTail _)
  have hStep6 : stepScalar.run mTail = .ok (some inst6) m7 :=
    run_stepScalar_base mTail m7 0x01063023#32 inst6 hF6 (dec6 mTail hB) hRet6
  have hB7 : ScalarBoard m7 := hB.of_system
    (((SystemRegistersAgree.setNextPC mTail _).trans (fun _ _ => by rw [hRegs6])).trans
      (SystemRegistersAgree.setPC m6raw _))
  have hV7 : StateAgrees e.canRead m7 s7 := by
    refine ⟨?_, ?_⟩
    · have hReg7 := ((hVNext6.of_regs_eq hRegs6).setPC (sTail.pc + 4#64))
      refine ⟨by simpa [hS7Eq, cpuAdvance] using hReg7.pc, fun r => ?_⟩
      simpa [hS7Eq, cpuAdvance, CPU.reg] using hReg7.gprs r
    · refine RAMAgrees.of_mem_eq (before := m6raw) ?_ rfl
      intro p hp
      rw [hS7Eq]
      dsimp only [resBit] at hMem6Eq ⊢
      simpa only [hMem6Eq p] using hRam6raw p hp
  have hS7Pc : s7.pc = e.base + BitVec.ofNat 64 20 := by
    rw [hS7Eq, cpuAdvance, hPc, BitVec.add_assoc]; rfl
  have hCode7 : ∀ i < 24, s7.mem (e.base + BitVec.ofNat 64 i) = imageBytes[i]!.toBitVec := by
    intro i hi
    rw [hS7Eq]; dsimp only
    have hNotW : ¬Within a.out 8 (e.base + BitVec.ofNat 64 i) := by
      intro hw
      apply hAdm.dataApart (e.base + BitVec.ofNat 64 i) hw
      show Within e.base.toNat e.textBytes (e.base + BitVec.ofNat 64 i)
      rw [hText]; unfold Within
      have hFit : e.base.toNat + 24 ≤ 2 ^ 64 := by have := hWinCode.2; omega
      have hlt1 : i < 2 ^ 64 := by omega
      have hlt2 : e.base.toNat + i < 2 ^ 64 := by omega
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2]
      omega
    rw [store64Mem_outside sTail.mem a.out resBit hOFits _ hNotW]
    exact hCodeTail i hi
  -- Step 7 (off 20): c.li a0, 0 -> 0x4501#16
  have hF7 : (fetch ()).run m7 = .ok (.F_RVC 0x4501#16) m7 := by
    have hf := fetchAt_ok e m7 s7 20 (by decide) (by decide) hB7 hV7.regs hV7.ram hS7Pc
      hText hBaseAlign hWinCode hImgRead (fun _ => by decide) (fun h => absurd h (by decide))
    have hr16 := read16Mem_code s7 e.base 20 (by decide) hCode7
    have hb16 : ((imageBytes[21]!.toBitVec).append (imageBytes[20]!.toBitVec)) = 0x4501#16 := by decide
    have hrvc : isRVC 0x4501#16 = true := by decide
    simp only [Nat.reduceAdd] at hr16
    dsimp only [instructionBits] at hf
    rw [hr16, hb16, hrvc] at hf
    simpa using hf
  let next7 := setNextPC m7 (s7.pc + 2#64)
  have hVNext7 : RegistersAgree next7 s7 := hV7.regs.next _
  have hExp7 : (executeSupported inst7).run next7 =
      .ok (.ExecuteAs (.Make_instruction_I (.ITYPE (0#12, .Regidx 0#5, .Regidx 10#5, .ADDI)))) next7 := rfl
  have hExec7 : (executeSupported (.Make_instruction_I (.ITYPE (0#12, .Regidx 0#5, .Regidx 10#5, .ADDI)))).run next7 =
      .ok (.Retire_Success ()) (writeGpr next7 10#5 0#64) := by
    simpa [executeSupported, executeScalar, CPU.reg] using run_ADDI next7 s7 hVNext7 10#5 0#5 0#12
  let s8 := cpuStep s7 inst7
  let m8 := setPC (writeGpr next7 10#5 0#64) (s7.pc + 2#64)
  have hTarget7 : (writeGpr next7 10#5 0#64).regs.get? .nextPC = some (s7.pc + 2#64) :=
    (nextPC_writeGpr next7 10#5 0#64).trans (lookup_setNextPC m7 _)
  have hStep7 : stepScalar.run m7 = .ok (some inst7) m8 :=
    run_stepScalar_rvc m7 m8 0x4501#16 inst7 hF7 hB7.compressed (dec7 m7 hB7)
      (run_retireScalar_expanded m7 _ s7 hV7.regs 2 inst7 _ (s7.pc + 2#64) hExp7 hExec7 hTarget7)
  have hB8 : ScalarBoard m8 := hB7.of_system
    (((SystemRegistersAgree.setNextPC m7 _).trans (SystemRegistersAgree.writeGpr next7 10#5 0#64)).trans
      (SystemRegistersAgree.setPC _ _))
  have hS8Eq : s8 = cpuPut (cpuAdvance s7 2) 10#5 0#64 := rfl
  have hV8 : StateAgrees e.canRead m8 s8 := by
    refine ⟨(hVNext7.put 10#5 0#64).setPC (s7.pc + 2#64), ?_⟩
    exact hV7.ram.of_mem_eq (by simp [m8, setPC, writeGpr_mem, next7, setNextPC])
  have hS8Pc : s8.pc = e.base + BitVec.ofNat 64 22 := by
    rw [hS8Eq, cpuPc_put, cpuAdvance, hS7Pc, BitVec.add_assoc]; rfl
  have hCode8 : ∀ i < 24, s8.mem (e.base + BitVec.ofNat 64 i) = imageBytes[i]!.toBitVec := by
    intro i hi; rw [hS8Eq, cpuMem_put, cpuAdvance]; exact hCode7 i hi
  -- Step 8 (off 22): c.jr ra -> 0x8082#16
  have hF8 : (fetch ()).run m8 = .ok (.F_RVC 0x8082#16) m8 := by
    have hf := fetchAt_ok e m8 s8 22 (by decide) (by decide) hB8 hV8.regs hV8.ram hS8Pc
      hText hBaseAlign hWinCode hImgRead (fun h => absurd h (by decide)) (fun _ => by
        rw [read16Mem_code s8 e.base 22 (by decide) hCode8]; decide)
    have hr16 := read16Mem_code s8 e.base 22 (by decide) hCode8
    have hb16 : ((imageBytes[23]!.toBitVec).append (imageBytes[22]!.toBitVec)) = 0x8082#16 := by decide
    have hrvc : isRVC 0x8082#16 = true := by decide
    simp only [Nat.reduceAdd] at hr16
    dsimp only [instructionBits] at hf
    rw [hr16, hb16, hrvc] at hf
    simpa using hf
  let next8 := setNextPC m8 (s8.pc + 2#64)
  have hBNext8 : ScalarBoard next8 := hB8.of_system (SystemRegistersAgree.setNextPC m8 _)
  have hVNext8 : RegistersAgree next8 s8 := hV8.regs.next _
  have hExp8 : (executeSupported inst8).run next8 =
      .ok (.ExecuteAs (.Make_instruction_J (.JALR (0#12, .Regidx 1#5, .Regidx 0#5)))) next8 := rfl
  have hS7R1 : s7.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hS7Eq]; exact hR1
  have hS8R1 : s8.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hS8Eq, cpuPut_reg_ne (by decide), cpuReg_advance]; exact hS7R1
  have hS7R2 : s7.reg 2#5 = e.cpu.reg 2#5 := by
    rw [hS7Eq]; exact hR2
  have hS8R2 : s8.reg 2#5 = e.cpu.reg 2#5 := by
    rw [hS8Eq, cpuPut_reg_ne (by decide), cpuReg_advance]; exact hS7R2
  have hRetAddr : s8.reg 1#5 &&& ~~~(1 : Addr) = e.cpu.reg 1#5 := by
    rw [hS8R1]; exact mask1_eq_of_even _ hAdm.raEven
  have hExec8 : (executeSupported (.Make_instruction_J (.JALR (0#12, .Regidx 1#5, .Regidx 0#5)))).run next8 =
      .ok (.Retire_Success ()) (writeGpr (setNextPC next8 (e.cpu.reg 1#5)) 0#5 (s8.pc + 2#64)) := by
    have hj := run_JALR next8 s8 hVNext8 0#5 1#5 0#12 (s8.pc + 2#64) 0x800000000014112d
      (lookup_setNextPC m8 _) hBNext8.misa rfl
      (zicfilp_disabled_in_machine next8 hBNext8.privilege hBNext8.security)
    rw [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero, hRetAddr] at hj
    exact hj
  let s9 := cpuStep s8 inst8
  let written8 := writeGpr (setNextPC next8 (e.cpu.reg 1#5)) 0#5 (s8.pc + 2#64)
  let m9 := setPC written8 (e.cpu.reg 1#5)
  have hTarget8 : written8.regs.get? .nextPC = some (e.cpu.reg 1#5) :=
    (nextPC_writeGpr (setNextPC next8 (e.cpu.reg 1#5)) 0#5 (s8.pc + 2#64)).trans (lookup_setNextPC next8 _)
  have hStep8 : stepScalar.run m8 = .ok (some inst8) m9 :=
    run_stepScalar_rvc m8 m9 0x8082#16 inst8 hF8 hB8.compressed (dec8 m8 hB8)
      (run_retireScalar_expanded m8 written8 s8 hV8.regs 2 inst8 _ (e.cpu.reg 1#5) hExp8 hExec8 hTarget8)
  have hS9Eq : s9 = { s8 with pc := e.cpu.reg 1#5 } := by
    simp only [s9, cpuStep, inst8, hRetAddr]
  have hS9Mem : s9.mem = s8.mem := by rw [hS9Eq]
  have hV9 : StateAgrees e.canRead m9 s9 := by
    refine ⟨?_, ?_⟩
    · have hReg9 := ((hVNext8.next (e.cpu.reg 1#5)).put 0#5 (s8.pc + 2#64)).setPC (e.cpu.reg 1#5)
      have hPut0 : cpuPut s8 0#5 (s8.pc + 2#64) = s8 := by simp [cpuPut]
      rw [hPut0] at hReg9
      rw [hS9Eq]; exact hReg9
    · have hM9 : m9.mem = m8.mem := writeGpr_mem (setNextPC next8 (e.cpu.reg 1#5)) 0#5 (s8.pc + 2#64)
      have hr := hV8.ram.of_mem_eq hM9
      rw [hS9Mem]; exact hr
  have hWalk : SailWalk e.canRead mTail sTail m9 s9
      [⟨sTail.pc, sTail.reg 2#5, dataAccessesAt sTail inst6, none⟩,
       ⟨s7.pc, s7.reg 2#5, dataAccessesAt s7 inst7, none⟩,
       ⟨s8.pc, s8.reg 2#5, dataAccessesAt s8 inst8, none⟩] :=
    .step (by intro h; cases h) hStep6 rfl hV7
      (.step (by intro h; cases h) hStep7 rfl hV8
        (.last rfl hStep8 rfl hV9))
  refine ⟨_, m9, s9, hWalk, ?_, ?_, ?_, ?_, ?_⟩
  · simp [hS7Pc, hS8Pc, hS7R2, hS8R2, dataAccessesAt, inst7, inst8, hR2]
  · rw [hS9Eq]; change (s8.reg 10#5).toNat = 0; rw [hS8Eq, cpuPut_reg_eq (by decide)]; rfl
  · refine ⟨by rw [hS9Eq]; rfl, fun r hr => ?_⟩
    have hne10 : BitVec.ofNat 5 r ≠ 10#5 := by
      simp only [lp64dPreservedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hne0 : BitVec.ofNat 5 r ≠ 0#5 := by
      simp only [lp64dPreservedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have h8reg : s8.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      rw [hS8Eq, cpuReg_put]
      simp only [hne10, ne_eq, false_and, ↓reduceIte, cpuReg_advance, hS7Eq]
      simpa only [CPU.reg, hne0, ↓reduceIte, cpuAdvance] using hPres r hr
    rw [hS9Eq]
    exact h8reg
  · intro p hnw
    rw [hS9Eq, hS8Eq, cpuMem_put, cpuAdvance, hS7Eq]
    change store64Mem sTail.mem (addr a.out) resBit p = m p
    rw [store64Mem_outside sTail.mem a.out resBit hOFits p hnw, hMemEq p]
  · dsimp only [HoldsU64, u64At, readLE, Nat.add_zero, byteAt]
    have hMem9 : s9.mem = store64Mem sTail.mem (addr a.out) resBit := by
      rw [hS9Eq, hS8Eq, cpuMem_put, cpuAdvance, hS7Eq]
    rw [hMem9]
    have h2 : a.out + 1 + 1 = a.out + 2 := by omega
    have h3 : a.out + 1 + 1 + 1 = a.out + 3 := by omega
    have h4 : a.out + 1 + 1 + 1 + 1 = a.out + 4 := by omega
    have h5 : a.out + 1 + 1 + 1 + 1 + 1 = a.out + 5 := by omega
    have h6 : a.out + 1 + 1 + 1 + 1 + 1 + 1 = a.out + 6 := by omega
    have h7 : a.out + 1 + 1 + 1 + 1 + 1 + 1 + 1 = a.out + 7 := by omega
    have hb0 : store64Mem sTail.mem (addr a.out) resBit (addr a.out) = resBit.extractLsb' 0 8 := by
      simpa using store64Mem_byte sTail.mem a.out resBit hOFits 0 (by omega)
    have hbk (j : Nat) (hj : j < 8) :
        store64Mem sTail.mem (addr a.out) resBit (addr (a.out + j)) = resBit.extractLsb' (8 * j) 8 :=
      store64Mem_byte sTail.mem a.out resBit hOFits j hj
    by_cases hact : activeBool m a
    · simp only [resBit, hact, ite_true] at hb0 hbk ⊢
      rw [h7, h6, h5, h4, h3, h2, hb0,
        hbk 1 (by omega), hbk 2 (by omega), hbk 3 (by omega),
        hbk 4 (by omega), hbk 5 (by omega), hbk 6 (by omega), hbk 7 (by omega)]
      decide
    · simp only [resBit, hact, Bool.false_eq_true, ite_false] at hb0 hbk ⊢
      rw [h7, h6, h5, h4, h3, h2, hb0,
        hbk 1 (by omega), hbk 2 (by omega), hbk 3 (by omega),
        hbk 4 (by omega), hbk 5 (by omega), hbk 6 (by omega), hbk 7 (by omega)]
      decide

/-! ## Main Execution Summary (Steps 0..5 + Tail) -/

private theorem exec_summary (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hEnt : spec.entry m a) (hFix : fixEnv e)
    (hAdm : Admissible (argsList a) (spec.stackBound .riscv64 m a)
      (spec.readable m a) (spec.writable m a) e m) :
    ∃ evs ms f, SailWalk e.canRead e.sail e.cpu ms f evs ∧
      (evs.length = 8 ∨ evs.length = 9) ∧
      evs.length = (if u64At m a.epoch < u64At m (a.validator + 104) then 8 else 9) ∧
      (f.reg 10#5).toNat = 0 ∧
      Returned e ⟨ms, f⟩ ∧
      (∀ p, ¬spec.writable m a p → f.mem p = m p) ∧
      HoldsU64 f.mem a.out (if activeBool m a then 1 else 0) ∧
      (∀ ev ∈ evs, (e.cpu.reg 2#5 - ev.sp).toNat = 0) ∧
      (∀ ev ∈ evs, ∀ acc ∈ ev.accesses, ∀ p ∈ acc.addresses,
        stack e p ∨ (if acc.write then spec.writable m a p else spec.readable m a p)) ∧
      (project e f evs).reads =
        (([addr a.epoch, addr (a.validator + 104), addr (a.validator + 112)].flatMap
          fun base => (List.range 8).map fun j => base + BitVec.ofNat 64 j).filter
            fun p => !decide (stack e p) && !decide (image e p)) ∧
      (project e f evs).writes =
        (((List.range 8).map fun j => addr a.out + BitVec.ofNat 64 j).filter
          fun p => !decide (stack e p) && !decide (image e p)) ∧
      (project e f evs).calls = [] := by
  rcases hEnt with ⟨hVAlign, hVFits, hEAlign, hEFits, hOAlign, hOFits, hApartOV, hApartOE⟩
  rcases hFix with ⟨hText, hOff, hBoardEq, hViewEq, hPlacedEq, hImgReadEq, hCanReadWin, hExecEq⟩
  have hBoard0 : ScalarBoard e.sail := hBoardEq ▸ hAdm.board
  have hView0 : StateAgrees e.canRead e.sail e.cpu := hViewEq ▸ hAdm.view
  have hPlaced : RAMWindow e.base 24 ∧ e.base.toNat % 4 = 0 ∧
      ∀ i < 24, e.cpu.mem (e.base + BitVec.ofNat 64 i) = imageBytes[i]!.toBitVec :=
    hPlacedEq ▸ hAdm.placed
  rcases hPlaced with ⟨hWinCode, hBaseAlign, hCodeBytes⟩
  have hImgRead : ∀ p, image e p → e.canRead p 1 = true := hImgReadEq ▸ hAdm.imageRead
  have hMem0 : ∀ p, e.cpu.mem p = m p := hAdm.memory
  have hPc0 : e.cpu.pc = e.base + BitVec.ofNat 64 0 := by rw [hAdm.pc, hOff]
  have hA0 : e.cpu.reg 10#5 = addr a.validator := hAdm.argRegs 0 (by simp [argsList])
  have hA1 : e.cpu.reg 11#5 = addr a.epoch := hAdm.argRegs 1 (by simp [argsList])
  have hA2 : e.cpu.reg 12#5 = addr a.out := hAdm.argRegs 2 (by simp [argsList])
  have hEpochRead : ∀ j < 8, spec.readable m a (addr a.epoch + BitVec.ofNat 64 j) := fun j hj =>
    Or.inr (by simpa using addr_within_sub hEFits (off := 0) (k := 8) (by omega) hj)
  have hActRead : ∀ j < 8, spec.readable m a (addr (a.validator + 104) + BitVec.ofNat 64 j) := fun j hj =>
    Or.inl (addr_within_sub hVFits (off := 104) (k := 8) (by omega) hj)
  have hExRead : ∀ j < 8, spec.readable m a (addr (a.validator + 112) + BitVec.ofNat 64 j) := fun j hj =>
    Or.inl (addr_within_sub hVFits (off := 112) (k := 8) (by omega) hj)
  have hSpanEp : canReadSpan e.canRead (addr a.epoch) 8 = true :=
    canReadSpan_of 8 fun j hj => hAdm.readPerm _ (hEpochRead j hj)
  have hSpanAct : canReadSpan e.canRead (addr (a.validator + 104)) 8 = true :=
    canReadSpan_of 8 fun j hj => hAdm.readPerm _ (hActRead j hj)
  have hSpanEx : canReadSpan e.canRead (addr (a.validator + 112)) 8 = true :=
    canReadSpan_of 8 fun j hj => hAdm.readPerm _ (hExRead j hj)
  have hBaseFit : e.base.toNat + 24 ≤ 2 ^ 64 := by have := hWinCode.2; omega
  have hWinEp : RAMWindow (addr a.epoch) 8 :=
    ramWindow8_of (by unfold Fits at hEFits; simp only [addr, BitVec.toNat_ofNat]; omega)
      hCanReadWin (fun j hj => hAdm.readPerm _ (hEpochRead j hj))
  have hWinAct : RAMWindow (addr (a.validator + 104)) 8 :=
    ramWindow8_of (by unfold Fits at hVFits; simp only [addr, BitVec.toNat_ofNat]; omega)
      hCanReadWin (fun j hj => hAdm.readPerm _ (hActRead j hj))
  have hWinEx : RAMWindow (addr (a.validator + 112)) 8 :=
    ramWindow8_of (by unfold Fits at hVFits; simp only [addr, BitVec.toNat_ofNat]; omega)
      hCanReadWin (fun j hj => hAdm.readPerm _ (hExRead j hj))
  have hAlEp : (addr a.epoch).toNat % 8 = 0 := by
    unfold Fits at hEFits; simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a.epoch < 2 ^ 64)]
    exact hEAlign
  have hAlAct : (addr (a.validator + 104)).toNat % 8 = 0 := by
    unfold Fits at hVFits
    simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a.validator + 104 < 2 ^ 64)]
    omega
  have hAlEx : (addr (a.validator + 112)).toNat % 8 = 0 := by
    unfold Fits at hVFits
    simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a.validator + 112 < 2 ^ 64)]
    omega
  have h104 : addr a.validator + 104#64 = addr (a.validator + 104) := by
    simpa using addr_add_nat a.validator 104
  have h112 : addr a.validator + 112#64 = addr (a.validator + 112) := by
    simpa using addr_add_nat a.validator 112
  let epVal := read64Mem m (addr a.epoch)
  let actVal := read64Mem m (addr (a.validator + 104))
  let exVal := read64Mem m (addr (a.validator + 112))
  have hep_nat : epVal.toNat = u64At m a.epoch := read64Mem_toNat_eq m a.epoch
  have hact_nat : actVal.toNat = u64At m (a.validator + 104) := read64Mem_toNat_eq m (a.validator + 104)
  have hex_nat : exVal.toNat = u64At m (a.validator + 112) := read64Mem_toNat_eq m (a.validator + 112)
  let s0 := e.cpu
  let m0 := e.sail
  -- Step 0 (off 0): c.ld a3, 0(a1)
  have hF0 : (fetch ()).run m0 = .ok (.F_RVC 0x6194#16) m0 := by
    have hf := fetchAt_ok e m0 s0 0 (by decide) (by decide) hBoard0 hView0.regs hView0.ram hPc0
      hText hBaseAlign hWinCode hImgRead (fun _ => by decide) (fun h => absurd h (by decide))
    have hr16 := read16Mem_code s0 e.base 0 (by decide) hCodeBytes
    have hb16 : ((imageBytes[1]!.toBitVec).append (imageBytes[0]!.toBitVec)) = 0x6194#16 := by decide
    have hrvc : isRVC 0x6194#16 = true := by decide
    simp only [Nat.reduceAdd] at hr16
    dsimp only [instructionBits] at hf
    rw [hr16, hb16, hrvc] at hf
    simpa using hf
  let next0 := setNextPC m0 (s0.pc + 2#64)
  have hBNext0 : ScalarBoard next0 := hBoard0.of_system (SystemRegistersAgree.setNextPC m0 _)
  have hVNext0 : RegistersAgree next0 s0 := hView0.regs.next _
  have hRNext0 : RAMAgrees e.canRead s0.mem next0 := hView0.ram.of_mem_eq rfl
  have hExp0 : (executeSupported inst0).run next0 =
      .ok (.ExecuteAs (.Make_instruction_L (.LOAD (0#12, .Regidx 11#5, .Regidx 13#5, false, 8)))) next0 := rfl
  have hExec0 : (executeSupported (.Make_instruction_L (.LOAD (0#12, .Regidx 11#5, .Regidx 13#5, false, 8)))).run next0 =
      .ok (.Retire_Success ()) (writeGpr next0 13#5 epVal) := by
    have ha : s0.reg 11#5 + (0#12 : BitVec 12).signExtend 64 = addr a.epoch := by simp [s0, hA1]
    have hL := execute_LOAD8_RAM next0 s0 11#5 13#5 0#12 hBNext0.bare hVNext0 hRNext0
      (by rw [ha]; exact scalarDataRAM8_of_aligned next0 _ hBNext0.security hAlEp)
      (by rw [ha]; exact hBNext0.physical hWinEp (is_aligned_paddr_8 _ hAlEp) (Or.inl rfl))
      (by rw [ha]; exact (hBNext0.ordinary hWinEp).1)
      (by rw [ha]; exact hSpanEp)
    rw [ha] at hL
    have hEqM : read64Mem s0.mem (addr a.epoch) = epVal := by simp [epVal, read64Mem, s0, hMem0]
    simpa [executeSupported, executeScalar, hEqM] using hL
  let s1 := cpuStep s0 inst0
  let m1 := setPC (writeGpr next0 13#5 epVal) (s0.pc + 2#64)
  have hTarget0 : (writeGpr next0 13#5 epVal).regs.get? .nextPC = some (s0.pc + 2#64) :=
    (nextPC_writeGpr next0 13#5 epVal).trans (lookup_setNextPC m0 _)
  have hStep0 : stepScalar.run m0 = .ok (some inst0) m1 :=
    run_stepScalar_rvc m0 m1 0x6194#16 inst0 hF0 hBoard0.compressed (dec0 m0 hBoard0)
      (run_retireScalar_expanded m0 _ s0 hView0.regs 2 inst0 _ (s0.pc + 2#64) hExp0 hExec0 hTarget0)
  have hB1 : ScalarBoard m1 := hBoard0.of_system
    (((SystemRegistersAgree.setNextPC m0 _).trans (SystemRegistersAgree.writeGpr next0 13#5 epVal)).trans
      (SystemRegistersAgree.setPC _ _))
  have hS1Eq : s1 = cpuPut (cpuAdvance s0 2) 13#5 epVal := by
    simp [s1, cpuStep, inst0, epVal, read64Mem, s0, hA1, hMem0]
  have hS1Mem : s1.mem = s0.mem := by rw [hS1Eq, cpuMem_put, cpuAdvance]
  have hV1 : StateAgrees e.canRead m1 s1 := by
    refine ⟨?_, ?_⟩
    · rw [hS1Eq, cpuPut_advance_comm]; exact (hVNext0.put 13#5 epVal).setPC (s0.pc + 2#64)
    · have hM1 : m1.mem = m0.mem := writeGpr_mem next0 13#5 epVal
      have hr := hView0.ram.of_mem_eq hM1
      rw [hS1Mem]; exact hr
  have hPc1 : s1.pc = e.base + BitVec.ofNat 64 2 := by
    rw [hS1Eq, cpuPc_put, cpuAdvance, hPc0, BitVec.add_assoc]; rfl
  have hMem1 : ∀ p, s1.mem p = m p := fun p => by rw [hS1Eq, cpuMem_put, cpuAdvance, hMem0]
  have hCode1 : ∀ i < 24, s1.mem (e.base + BitVec.ofNat 64 i) = imageBytes[i]!.toBitVec := fun i hi => by
    rw [hMem1, ← hMem0]; exact hCodeBytes i hi
  -- Step 1 (off 2): c.ld a4, 104(a0) -> 0x7538#16
  have hF1 : (fetch ()).run m1 = .ok (.F_RVC 0x7538#16) m1 := by
    have hf := fetchAt_ok e m1 s1 2 (by decide) (by decide) hB1 hV1.regs hV1.ram hPc1
      hText hBaseAlign hWinCode hImgRead (fun h => absurd h (by decide)) (fun _ => by
        rw [read16Mem_code s1 e.base 2 (by decide) hCode1]; decide)
    have hr16 := read16Mem_code s1 e.base 2 (by decide) hCode1
    have hb16 : ((imageBytes[3]!.toBitVec).append (imageBytes[2]!.toBitVec)) = 0x7538#16 := by decide
    have hrvc : isRVC 0x7538#16 = true := by decide
    simp only [Nat.reduceAdd] at hr16
    dsimp only [instructionBits] at hf
    rw [hr16, hb16, hrvc] at hf
    simpa using hf
  let next1 := setNextPC m1 (s1.pc + 2#64)
  have hBNext1 : ScalarBoard next1 := hB1.of_system (SystemRegistersAgree.setNextPC m1 _)
  have hVNext1 : RegistersAgree next1 s1 := hV1.regs.next _
  have hRNext1 : RAMAgrees e.canRead s1.mem next1 := hV1.ram.of_mem_eq rfl
  have hExp1 : (executeSupported inst1).run next1 =
      .ok (.ExecuteAs (.Make_instruction_L (.LOAD (104#12, .Regidx 10#5, .Regidx 14#5, false, 8)))) next1 := rfl
  have hS1A0 : s1.reg 10#5 = addr a.validator := by
    rw [hS1Eq, cpuReg_put]; simp only [cpuReg_advance, hA0, s0]; rfl
  have hExec1 : (executeSupported (.Make_instruction_L (.LOAD (104#12, .Regidx 10#5, .Regidx 14#5, false, 8)))).run next1 =
      .ok (.Retire_Success ()) (writeGpr next1 14#5 actVal) := by
    have ha : s1.reg 10#5 + (104#12 : BitVec 12).signExtend 64 = addr (a.validator + 104) := by
      rw [hS1A0]; simpa [show (104#12 : BitVec 12).signExtend 64 = 104#64 by decide] using h104
    have hL := execute_LOAD8_RAM next1 s1 10#5 14#5 104#12 hBNext1.bare hVNext1 hRNext1
      (by rw [ha]; exact scalarDataRAM8_of_aligned next1 _ hBNext1.security hAlAct)
      (by rw [ha]; exact hBNext1.physical hWinAct (is_aligned_paddr_8 _ hAlAct) (Or.inl rfl))
      (by rw [ha]; exact (hBNext1.ordinary hWinAct).1)
      (by rw [ha]; exact hSpanAct)
    rw [ha] at hL
    have hEqM : read64Mem s1.mem (addr (a.validator + 104)) = actVal := by simp [actVal, read64Mem, hMem1]
    simpa [executeSupported, executeScalar, hEqM] using hL
  let s2 := cpuStep s1 inst1
  let m2 := setPC (writeGpr next1 14#5 actVal) (s1.pc + 2#64)
  have hTarget1 : (writeGpr next1 14#5 actVal).regs.get? .nextPC = some (s1.pc + 2#64) :=
    (nextPC_writeGpr next1 14#5 actVal).trans (lookup_setNextPC m1 _)
  have hStep1 : stepScalar.run m1 = .ok (some inst1) m2 :=
    run_stepScalar_rvc m1 m2 0x7538#16 inst1 hF1 hB1.compressed (dec1 m1 hB1)
      (run_retireScalar_expanded m1 _ s1 hV1.regs 2 inst1 _ (s1.pc + 2#64) hExp1 hExec1 hTarget1)
  have hB2 : ScalarBoard m2 := hB1.of_system
    (((SystemRegistersAgree.setNextPC m1 _).trans (SystemRegistersAgree.writeGpr next1 14#5 actVal)).trans
      (SystemRegistersAgree.setPC _ _))
  have hS2Eq : s2 = cpuPut (cpuAdvance s1 2) 14#5 actVal := by
    simp [s2, cpuStep, inst1, actVal, read64Mem, hS1A0, h104, hMem1]
  have hS2Mem : s2.mem = s1.mem := by rw [hS2Eq, cpuMem_put, cpuAdvance]
  have hV2 : StateAgrees e.canRead m2 s2 := by
    refine ⟨?_, ?_⟩
    · rw [hS2Eq, cpuPut_advance_comm]; exact (hVNext1.put 14#5 actVal).setPC (s1.pc + 2#64)
    · have hM2 : m2.mem = m1.mem := writeGpr_mem next1 14#5 actVal
      have hr := hV1.ram.of_mem_eq hM2
      rw [hS2Mem]; exact hr
  have hPc2 : s2.pc = e.base + BitVec.ofNat 64 4 := by
    rw [hS2Eq, cpuPc_put, cpuAdvance, hPc1, BitVec.add_assoc]; rfl
  have hMem2 : ∀ p, s2.mem p = m p := fun p => by rw [hS2Eq, cpuMem_put, cpuAdvance, hMem1]
  have hCode2 : ∀ i < 24, s2.mem (e.base + BitVec.ofNat 64 i) = imageBytes[i]!.toBitVec := fun i hi => by
    rw [hMem2, ← hMem0]; exact hCodeBytes i hi
  -- Step 2 (off 4): c.ld a5, 112(a0) -> 0x793c#16
  have hF2 : (fetch ()).run m2 = .ok (.F_RVC 0x793c#16) m2 := by
    have hf := fetchAt_ok e m2 s2 4 (by decide) (by decide) hB2 hV2.regs hV2.ram hPc2
      hText hBaseAlign hWinCode hImgRead (fun _ => by decide) (fun h => absurd h (by decide))
    have hr16 := read16Mem_code s2 e.base 4 (by decide) hCode2
    have hb16 : ((imageBytes[5]!.toBitVec).append (imageBytes[4]!.toBitVec)) = 0x793c#16 := by decide
    have hrvc : isRVC 0x793c#16 = true := by decide
    simp only [Nat.reduceAdd] at hr16
    dsimp only [instructionBits] at hf
    rw [hr16, hb16, hrvc] at hf
    simpa using hf
  let next2 := setNextPC m2 (s2.pc + 2#64)
  have hBNext2 : ScalarBoard next2 := hB2.of_system (SystemRegistersAgree.setNextPC m2 _)
  have hVNext2 : RegistersAgree next2 s2 := hV2.regs.next _
  have hRNext2 : RAMAgrees e.canRead s2.mem next2 := hV2.ram.of_mem_eq rfl
  have hExp2 : (executeSupported inst2).run next2 =
      .ok (.ExecuteAs (.Make_instruction_L (.LOAD (112#12, .Regidx 10#5, .Regidx 15#5, false, 8)))) next2 := rfl
  have hS2A0 : s2.reg 10#5 = addr a.validator := by
    rw [hS2Eq, cpuReg_put]; simp only [cpuReg_advance, hS1A0]; rfl
  have hExec2 : (executeSupported (.Make_instruction_L (.LOAD (112#12, .Regidx 10#5, .Regidx 15#5, false, 8)))).run next2 =
      .ok (.Retire_Success ()) (writeGpr next2 15#5 exVal) := by
    have ha : s2.reg 10#5 + (112#12 : BitVec 12).signExtend 64 = addr (a.validator + 112) := by
      rw [hS2A0]; simpa [show (112#12 : BitVec 12).signExtend 64 = 112#64 by decide] using h112
    have hL := execute_LOAD8_RAM next2 s2 10#5 15#5 112#12 hBNext2.bare hVNext2 hRNext2
      (by rw [ha]; exact scalarDataRAM8_of_aligned next2 _ hBNext2.security hAlEx)
      (by rw [ha]; exact hBNext2.physical hWinEx (is_aligned_paddr_8 _ hAlEx) (Or.inl rfl))
      (by rw [ha]; exact (hBNext2.ordinary hWinEx).1)
      (by rw [ha]; exact hSpanEx)
    rw [ha] at hL
    have hEqM : read64Mem s2.mem (addr (a.validator + 112)) = exVal := by simp [exVal, read64Mem, hMem2]
    simpa [executeSupported, executeScalar, hEqM] using hL
  let s3 := cpuStep s2 inst2
  let m3 := setPC (writeGpr next2 15#5 exVal) (s2.pc + 2#64)
  have hTarget2 : (writeGpr next2 15#5 exVal).regs.get? .nextPC = some (s2.pc + 2#64) :=
    (nextPC_writeGpr next2 15#5 exVal).trans (lookup_setNextPC m2 _)
  have hStep2 : stepScalar.run m2 = .ok (some inst2) m3 :=
    run_stepScalar_rvc m2 m3 0x793c#16 inst2 hF2 hB2.compressed (dec2 m2 hB2)
      (run_retireScalar_expanded m2 _ s2 hV2.regs 2 inst2 _ (s2.pc + 2#64) hExp2 hExec2 hTarget2)
  have hB3 : ScalarBoard m3 := hB2.of_system
    (((SystemRegistersAgree.setNextPC m2 _).trans (SystemRegistersAgree.writeGpr next2 15#5 exVal)).trans
      (SystemRegistersAgree.setPC _ _))
  have hS3Eq : s3 = cpuPut (cpuAdvance s2 2) 15#5 exVal := by
    simp [s3, cpuStep, inst2, exVal, read64Mem, hS2A0, h112, hMem2]
  have hS3Mem : s3.mem = s2.mem := by rw [hS3Eq, cpuMem_put, cpuAdvance]
  have hV3 : StateAgrees e.canRead m3 s3 := by
    refine ⟨?_, ?_⟩
    · rw [hS3Eq, cpuPut_advance_comm]; exact (hVNext2.put 15#5 exVal).setPC (s2.pc + 2#64)
    · have hM3 : m3.mem = m2.mem := writeGpr_mem next2 15#5 exVal
      have hr := hV2.ram.of_mem_eq hM3
      rw [hS3Mem]; exact hr
  have hPc3 : s3.pc = e.base + BitVec.ofNat 64 6 := by
    rw [hS3Eq, cpuPc_put, cpuAdvance, hPc2, BitVec.add_assoc]; rfl
  have hMem3 : ∀ p, s3.mem p = m p := fun p => by rw [hS3Eq, cpuMem_put, cpuAdvance, hMem2]
  have hCode3 : ∀ i < 24, s3.mem (e.base + BitVec.ofNat 64 i) = imageBytes[i]!.toBitVec := fun i hi => by
    rw [hMem3, ← hMem0]; exact hCodeBytes i hi
  -- Step 3 (off 6): c.li a6, 0 -> 0x4801#16
  have hF3 : (fetch ()).run m3 = .ok (.F_RVC 0x4801#16) m3 := by
    have hf := fetchAt_ok e m3 s3 6 (by decide) (by decide) hB3 hV3.regs hV3.ram hPc3
      hText hBaseAlign hWinCode hImgRead (fun h => absurd h (by decide)) (fun _ => by
        rw [read16Mem_code s3 e.base 6 (by decide) hCode3]; decide)
    have hr16 := read16Mem_code s3 e.base 6 (by decide) hCode3
    have hb16 : ((imageBytes[7]!.toBitVec).append (imageBytes[6]!.toBitVec)) = 0x4801#16 := by decide
    have hrvc : isRVC 0x4801#16 = true := by decide
    simp only [Nat.reduceAdd] at hr16
    dsimp only [instructionBits] at hf
    rw [hr16, hb16, hrvc] at hf
    simpa using hf
  let next3 := setNextPC m3 (s3.pc + 2#64)
  have hVNext3 : RegistersAgree next3 s3 := hV3.regs.next _
  have hExp3 : (executeSupported inst3).run next3 =
      .ok (.ExecuteAs (.Make_instruction_I (.ITYPE (0#12, .Regidx 0#5, .Regidx 16#5, .ADDI)))) next3 := rfl
  have hExec3 : (executeSupported (.Make_instruction_I (.ITYPE (0#12, .Regidx 0#5, .Regidx 16#5, .ADDI)))).run next3 =
      .ok (.Retire_Success ()) (writeGpr next3 16#5 0#64) := by
    have ha := run_ADDI next3 s3 hVNext3 16#5 0#5 0#12
    simpa [executeSupported, executeScalar, CPU.reg] using ha
  let s4 := cpuStep s3 inst3
  let m4 := setPC (writeGpr next3 16#5 0#64) (s3.pc + 2#64)
  have hTarget3 : (writeGpr next3 16#5 0#64).regs.get? .nextPC = some (s3.pc + 2#64) :=
    (nextPC_writeGpr next3 16#5 0#64).trans (lookup_setNextPC m3 _)
  have hStep3 : stepScalar.run m3 = .ok (some inst3) m4 :=
    run_stepScalar_rvc m3 m4 0x4801#16 inst3 hF3 hB3.compressed (dec3 m3 hB3)
      (run_retireScalar_expanded m3 _ s3 hV3.regs 2 inst3 _ (s3.pc + 2#64) hExp3 hExec3 hTarget3)
  have hB4 : ScalarBoard m4 := hB3.of_system
    (((SystemRegistersAgree.setNextPC m3 _).trans (SystemRegistersAgree.writeGpr next3 16#5 0#64)).trans
      (SystemRegistersAgree.setPC _ _))
  have hS4Eq : s4 = cpuPut (cpuAdvance s3 2) 16#5 0#64 := rfl
  have hS4Mem : s4.mem = s3.mem := by rw [hS4Eq, cpuMem_put, cpuAdvance]
  have hV4 : StateAgrees e.canRead m4 s4 := by
    refine ⟨?_, ?_⟩
    · rw [hS4Eq, cpuPut_advance_comm]; exact (hVNext3.put 16#5 0#64).setPC (s3.pc + 2#64)
    · have hM4 : m4.mem = m3.mem := writeGpr_mem next3 16#5 0#64
      have hr := hV3.ram.of_mem_eq hM4
      rw [hS4Mem]; exact hr
  have hPc4 : s4.pc = e.base + BitVec.ofNat 64 8 := by
    rw [hS4Eq, cpuPc_put, cpuAdvance, hPc3, BitVec.add_assoc]; rfl
  have hMem4 : ∀ p, s4.mem p = m p := fun p => by rw [hS4Eq, cpuMem_put, cpuAdvance, hMem3]
  have hCode4 : ∀ i < 24, s4.mem (e.base + BitVec.ofNat 64 i) = imageBytes[i]!.toBitVec := fun i hi => by
    rw [hMem4, ← hMem0]; exact hCodeBytes i hi
  -- Register values at s4
  have hS4_13 : s4.reg 13#5 = epVal := by
    rw [hS4Eq, cpuPut_reg_ne (by decide), cpuReg_advance,
      hS3Eq, cpuPut_reg_ne (by decide), cpuReg_advance,
      hS2Eq, cpuPut_reg_ne (by decide), cpuReg_advance,
      hS1Eq, cpuPut_reg_eq (by decide)]
  have hS4_14 : s4.reg 14#5 = actVal := by
    rw [hS4Eq, cpuPut_reg_ne (by decide), cpuReg_advance,
      hS3Eq, cpuPut_reg_ne (by decide), cpuReg_advance,
      hS2Eq, cpuPut_reg_eq (by decide)]
  have hS4_15 : s4.reg 15#5 = exVal := by
    rw [hS4Eq, cpuPut_reg_ne (by decide), cpuReg_advance,
      hS3Eq, cpuPut_reg_eq (by decide)]
  have hS4_16 : s4.reg 16#5 = 0#64 := by
    rw [hS4Eq, cpuPut_reg_eq (by decide)]
  have hS4_12 : s4.reg 12#5 = addr a.out := by
    rw [hS4Eq, cpuPut_reg_ne (by decide), cpuReg_advance,
      hS3Eq, cpuPut_reg_ne (by decide), cpuReg_advance,
      hS2Eq, cpuPut_reg_ne (by decide), cpuReg_advance,
      hS1Eq, cpuPut_reg_ne (by decide), cpuReg_advance]
    exact hA2
  have hS4_1 : s4.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hS4Eq, cpuPut_reg_ne (by decide), cpuReg_advance,
      hS3Eq, cpuPut_reg_ne (by decide), cpuReg_advance,
      hS2Eq, cpuPut_reg_ne (by decide), cpuReg_advance,
      hS1Eq, cpuPut_reg_ne (by decide), cpuReg_advance]
  have hS1_2 : s1.reg 2#5 = e.cpu.reg 2#5 := by
    rw [hS1Eq, cpuPut_reg_ne (by decide), cpuReg_advance]
  have hS2_2 : s2.reg 2#5 = e.cpu.reg 2#5 := by
    rw [hS2Eq, cpuPut_reg_ne (by decide), cpuReg_advance]; exact hS1_2
  have hS3_2 : s3.reg 2#5 = e.cpu.reg 2#5 := by
    rw [hS3Eq, cpuPut_reg_ne (by decide), cpuReg_advance]; exact hS2_2
  have hS4_2 : s4.reg 2#5 = e.cpu.reg 2#5 := by
    rw [hS4Eq, cpuPut_reg_ne (by decide), cpuReg_advance]; exact hS3_2
  have hS4_pres : ∀ r ∈ lp64dPreservedRegs, s4.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr
    simp only [lp64dPreservedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
    have h13 : BitVec.ofNat 5 r ≠ 13#5 := by
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have h14 : BitVec.ofNat 5 r ≠ 14#5 := by
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have h15 : BitVec.ofNat 5 r ≠ 15#5 := by
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have h16 : BitVec.ofNat 5 r ≠ 16#5 := by
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hS4Eq, cpuPut_reg_ne h16, cpuReg_advance,
      hS3Eq, cpuPut_reg_ne h15, cpuReg_advance,
      hS2Eq, cpuPut_reg_ne h14, cpuReg_advance,
      hS1Eq, cpuPut_reg_ne h13, cpuReg_advance]
  -- Step 4 (off 8): bltu a3, a4, +8 -> 0x00e6e463#32
  have hF4 : (fetch ()).run m4 = .ok (.F_Base 0x00e6e463#32) m4 := by
    have hf := fetchAt_ok e m4 s4 8 (by decide) (by decide) hB4 hV4.regs hV4.ram hPc4
      hText hBaseAlign hWinCode hImgRead (fun _ => by decide) (fun h => absurd h (by decide))
    have hr32 := read32Mem_code s4 e.base 8 (by decide) hCode4
    have hr16 := read16Mem_code s4 e.base 8 (by decide) hCode4
    have hb32 : ((((imageBytes[11]!.toBitVec).append (imageBytes[10]!.toBitVec)).append
        (imageBytes[9]!.toBitVec)).append (imageBytes[8]!.toBitVec)) = 0x00e6e463#32 := by decide
    have hb16 : ((imageBytes[9]!.toBitVec).append (imageBytes[8]!.toBitVec)) = 0xe463#16 := by decide
    have hrvc : isRVC 0xe463#16 = false := by decide
    simp only [Nat.reduceAdd] at hr16 hr32
    dsimp only [instructionBits] at hf
    rw [hr16, hb16, hrvc, hr32, hb32] at hf
    simpa using hf
  let next4 := setNextPC m4 (s4.pc + 4#64)
  have hBNext4 : ScalarBoard next4 := hB4.of_system (SystemRegistersAgree.setNextPC m4 _)
  have hVNext4 : RegistersAgree next4 s4 := hV4.regs.next _
  have hTarget4Aligned : Sail.BitVec.access (s4.pc + (8#13 : BitVec 13).signExtend 64) 0 = 0#1 := by
    have hTarget : s4.pc + (8#13 : BitVec 13).signExtend 64 = e.base + BitVec.ofNat 64 16 := by
      rw [hPc4, show (8#13 : BitVec 13).signExtend 64 = 8#64 by decide, BitVec.add_assoc]; rfl
    rw [hTarget]
    apply halfwordAddress
    have hlt1 : (16 : Nat) < 2 ^ 64 := by decide
    have hlt2 : e.base.toNat + 16 < 2 ^ 64 := by omega
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2]
    omega
  have hExec4 := run_BLTU next4 s4 hVNext4 13#5 14#5 8#13 0x800000000014112d hTarget4Aligned hBNext4.misa rfl
  rw [hS4_13, hS4_14] at hExec4
  -- Split on branch condition epVal < actVal (i.e. u64At m a.epoch < u64At m (a.validator + 104))
  by_cases hBranch : epVal.toNat < actVal.toNat
  · -- Branch A: taken (8 steps total)
    have hActFalse : activeBool m a = false := by
      rw [activeBool_eq, ← hep_nat, ← hact_nat]
      simp [show ¬(actVal.toNat ≤ epVal.toNat) by omega]
    let target4 := s4.pc + 8#64
    let m5a := setPC (setNextPC next4 target4) target4
    let s5a := cpuStep s4 inst4
    have hExec4a : (executeSupported inst4).run next4 = .ok (.Retire_Success ()) (setNextPC next4 target4) := by
      simpa [inst4, executeSupported, executeScalar, hBranch, show (8#13 : BitVec 13).signExtend 64 = 8#64 by decide] using hExec4
    have hStep4a : stepScalar.run m4 = .ok (some inst4) m5a :=
      run_stepScalar_base m4 m5a 0x00e6e463#32 inst4 hF4 (dec4 m4 hB4)
        (run_retireScalar m4 (setNextPC next4 target4) s4 hV4.regs 4 inst4 target4 hExec4a (lookup_setNextPC next4 target4))
    have hS5aEq : s5a = { s4 with pc := e.base + BitVec.ofNat 64 16 } := by
      simp [s5a, cpuStep, inst4, hS4_13, hS4_14, hBranch, hPc4, BitVec.add_assoc]
    have hB5a : ScalarBoard m5a := hBNext4.of_system
      ((SystemRegistersAgree.setNextPC next4 target4).trans (SystemRegistersAgree.setPC _ _))
    have hS5aMem : s5a.mem = s4.mem := by rw [hS5aEq]
    have hV5a : StateAgrees e.canRead m5a s5a := by
      refine ⟨?_, ?_⟩
      · have hReg5a := (hVNext4.next target4).setPC target4
        have hTgt : target4 = e.base + BitVec.ofNat 64 16 := by
          dsimp [target4]; rw [hPc4, BitVec.add_assoc]; rfl
        rw [hS5aEq, ← hTgt]; exact hReg5a
      · have hM5a : m5a.mem = m4.mem := by dsimp only [m5a, setPC, setNextPC, next4]
        have hr := hV4.ram.of_mem_eq hM5a
        rw [hS5aMem]; exact hr
    obtain ⟨evsTail, ms, f, hWalkTail, hEvsTail, hX10, hRet, hUnch, hOut⟩ :=
      exec_tail e m a ⟨hVAlign, hVFits, hEAlign, hEFits, hOAlign, hOFits, hApartOV, hApartOE⟩
        ⟨hText, hOff, hBoardEq, hViewEq, hPlacedEq, hImgReadEq, hCanReadWin, hExecEq⟩ hAdm
        m5a s5a hB5a hV5a (by rw [hS5aEq]) (by rw [hS5aEq]; exact hS4_12)
        (by rw [hS5aEq, hActFalse]; exact hS4_16) (by rw [hS5aEq]; exact hS4_1)
        (by rw [hS5aEq]; exact hS4_2) (fun r hr => by rw [hS5aEq]; exact hS4_pres r hr)
        (fun p => by rw [hS5aEq]; exact hMem4 p)
    let evs : List Event :=
      [⟨s0.pc, s0.reg 2#5, dataAccessesAt s0 inst0, none⟩,
       ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 inst1, none⟩,
       ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 inst2, none⟩,
       ⟨s3.pc, s3.reg 2#5, dataAccessesAt s3 inst3, none⟩,
       ⟨s4.pc, s4.reg 2#5, dataAccessesAt s4 inst4, none⟩] ++ evsTail
    have hS5a_12 : s5a.reg 12#5 = addr a.out := by rw [hS5aEq]; exact hS4_12
    have hS5a_2 : s5a.reg 2#5 = e.cpu.reg 2#5 := by rw [hS5aEq]; exact hS4_2
    have hWalk : SailWalk e.canRead m0 s0 ms f evs :=
      .step (by intro h; cases h) hStep0 rfl hV1
        (.step (by intro h; cases h) hStep1 rfl hV2
          (.step (by intro h; cases h) hStep2 rfl hV3
            (.step (by intro h; cases h) hStep3 rfl hV4
              (.step (by intro h; cases h) hStep4a rfl hV5a hWalkTail))))
    have hLen : evs.length = 8 := by simp [evs, hEvsTail]
    have hBranchU : u64At m a.epoch < u64At m (a.validator + 104) := by rw [← hep_nat, ← hact_nat]; exact hBranch
    refine ⟨evs, ms, f, hWalk, Or.inl hLen, by simp [hLen, hBranchU], hX10, hRet, hUnch, hOut, ?_, ?_, ?_, ?_, ?_⟩
    · intro ev hev
      simp only [evs, hEvsTail, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [s0, hS1_2, hS2_2, hS3_2, hS4_2, hS5a_2, BitVec.sub_self, BitVec.toNat_zero]
    · intro ev hev acc hacc p hp
      simp only [evs, hEvsTail, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp only [dataAccessesAt, inst0, s0, hA1, List.mem_singleton] at hacc
        subst hacc; simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
        rcases hp with ⟨j, hj, rfl⟩; exact Or.inr (hEpochRead j hj)
      · simp only [dataAccessesAt, inst1, hS1A0, h104, List.mem_singleton] at hacc
        subst hacc; simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
        rcases hp with ⟨j, hj, rfl⟩; exact Or.inr (hActRead j hj)
      · simp only [dataAccessesAt, inst2, hS2A0, h112, List.mem_singleton] at hacc
        subst hacc; simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
        rcases hp with ⟨j, hj, rfl⟩; exact Or.inr (hExRead j hj)
      · simp [dataAccessesAt, inst3] at hacc
      · simp [dataAccessesAt, inst4] at hacc
      · simp only [dataAccessesAt, inst6, hS5a_12, List.mem_singleton] at hacc
        subst hacc; simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
        rcases hp with ⟨j, hj, rfl⟩
        exact Or.inr (by show Within a.out 8 _; simpa using addr_within_sub hOFits (off := 0) (k := 8) (by omega) hj)
      · simp at hacc
      · simp at hacc
    · simp [project, dataBytes, evs, hEvsTail, dataAccessesAt,
        inst0, inst1, inst2, inst3, inst4, inst6, s0, hA1, hS1A0, hS2A0, hS5a_12, h104, h112,
        DataAccess.addresses]
    · simp [project, dataBytes, evs, hEvsTail, dataAccessesAt,
        inst0, inst1, inst2, inst3, inst4, inst6, s0, hA1, hS1A0, hS2A0, hS5a_12, h104, h112,
        DataAccess.addresses]
    · simp [project, calls, evs, hEvsTail]
  · -- Branch B: not taken (9 steps total)
    have hLe : actVal.toNat ≤ epVal.toNat := by omega
    let target4 := s4.pc + 4#64
    let m5b := setPC next4 target4
    let s5b := cpuStep s4 inst4
    have hExec4b : (executeSupported inst4).run next4 = .ok (.Retire_Success ()) next4 := by
      simpa [inst4, executeSupported, executeScalar, hBranch] using hExec4
    have hStep4b : stepScalar.run m4 = .ok (some inst4) m5b :=
      run_stepScalar_base m4 m5b 0x00e6e463#32 inst4 hF4 (dec4 m4 hB4)
        (run_retireScalar m4 next4 s4 hV4.regs 4 inst4 target4 hExec4b (lookup_setNextPC m4 target4))
    have hS5bEq : s5b = cpuAdvance s4 4 := by
      simp [s5b, cpuStep, inst4, hS4_13, hS4_14, hBranch, cpuAdvance]
    have hB5b : ScalarBoard m5b := hBNext4.of_system (SystemRegistersAgree.setPC next4 _)
    have hS5bMem : s5b.mem = s4.mem := by rw [hS5bEq, cpuMem_advance]
    have hV5b : StateAgrees e.canRead m5b s5b := by
      refine ⟨?_, ?_⟩
      · rw [hS5bEq]; exact hVNext4.setPC target4
      · have hM5b : m5b.mem = m4.mem := by dsimp only [m5b, setPC, next4, setNextPC]
        have hr := hV4.ram.of_mem_eq hM5b
        rw [hS5bMem]; exact hr
    have hPc5b : s5b.pc = e.base + BitVec.ofNat 64 12 := by
      rw [hS5bEq, cpuAdvance, hPc4, BitVec.add_assoc]; rfl
    have hMem5b : ∀ p, s5b.mem p = m p := fun p => by rw [hS5bEq, cpuAdvance, hMem4]
    have hCode5b : ∀ i < 24, s5b.mem (e.base + BitVec.ofNat 64 i) = imageBytes[i]!.toBitVec := fun i hi => by
      rw [hMem5b, ← hMem0]; exact hCodeBytes i hi
    -- Step 5 (off 12): sltu a6, a3, a5 -> 0x00f6b833#32
    have hF5 : (fetch ()).run m5b = .ok (.F_Base 0x00f6b833#32) m5b := by
      have hf := fetchAt_ok e m5b s5b 12 (by decide) (by decide) hB5b hV5b.regs hV5b.ram hPc5b
        hText hBaseAlign hWinCode hImgRead (fun _ => by decide) (fun h => absurd h (by decide))
      have hr32 := read32Mem_code s5b e.base 12 (by decide) hCode5b
      have hr16 := read16Mem_code s5b e.base 12 (by decide) hCode5b
      have hb32 : ((((imageBytes[15]!.toBitVec).append (imageBytes[14]!.toBitVec)).append
          (imageBytes[13]!.toBitVec)).append (imageBytes[12]!.toBitVec)) = 0x00f6b833#32 := by decide
      have hb16 : ((imageBytes[13]!.toBitVec).append (imageBytes[12]!.toBitVec)) = 0xb833#16 := by decide
      have hrvc : isRVC 0xb833#16 = false := by decide
      simp only [Nat.reduceAdd] at hr16 hr32
      dsimp only [instructionBits] at hf
      rw [hr16, hb16, hrvc, hr32, hb32] at hf
      simpa using hf
    let next5 := setNextPC m5b (s5b.pc + 4#64)
    have hVNext5 : RegistersAgree next5 s5b := hV5b.regs.next _
    let resBit : BitVec 64 := if activeBool m a then 1#64 else 0#64
    have hRes5 : (if (s5b.reg 13#5).toNat < (s5b.reg 15#5).toNat then (1#64 : BitVec 64) else 0#64) = resBit := by
      have h13 : s5b.reg 13#5 = epVal := by rw [hS5bEq, cpuReg_advance]; exact hS4_13
      have h15 : s5b.reg 15#5 = exVal := by rw [hS5bEq, cpuReg_advance]; exact hS4_15
      rw [h13, h15]
      dsimp only [resBit]
      rw [activeBool_eq, ← hep_nat, ← hact_nat, ← hex_nat]
      by_cases hlt : epVal.toNat < exVal.toNat <;>
        simp only [hLe, hlt, and_true, and_false, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true]
    have hExec5 : (executeSupported inst5).run next5 =
        .ok (.Retire_Success ()) (writeGpr next5 16#5 resBit) := by
      have hsl := run_SLTU next5 s5b hVNext5 16#5 13#5 15#5
      simpa [inst5, executeSupported, executeScalar, hRes5] using hsl
    let s6b := cpuStep s5b inst5
    let m6b := setPC (writeGpr next5 16#5 resBit) (s5b.pc + 4#64)
    have hTarget5 : (writeGpr next5 16#5 resBit).regs.get? .nextPC = some (s5b.pc + 4#64) :=
      (nextPC_writeGpr next5 16#5 resBit).trans (lookup_setNextPC m5b _)
    have hStep5 : stepScalar.run m5b = .ok (some inst5) m6b :=
      run_stepScalar_base m5b m6b 0x00f6b833#32 inst5 hF5 (dec5 m5b hB5b)
        (run_retireScalar m5b _ s5b hV5b.regs 4 inst5 (s5b.pc + 4#64) hExec5 hTarget5)
    have hB6b : ScalarBoard m6b := hB5b.of_system
      (((SystemRegistersAgree.setNextPC m5b _).trans (SystemRegistersAgree.writeGpr next5 16#5 resBit)).trans
        (SystemRegistersAgree.setPC _ _))
    have hS6bEq : s6b = cpuPut (cpuAdvance s5b 4) 16#5 resBit := by
      simp [s6b, cpuStep, inst5, hRes5]
    have hS6bMem : s6b.mem = s5b.mem := by rw [hS6bEq, cpuMem_put, cpuAdvance]
    have hV6b : StateAgrees e.canRead m6b s6b := by
      refine ⟨?_, ?_⟩
      · rw [hS6bEq, cpuPut_advance_comm]; exact (hVNext5.put 16#5 resBit).setPC (s5b.pc + 4#64)
      · have hM6b : m6b.mem = m5b.mem := writeGpr_mem next5 16#5 resBit
        have hr := hV5b.ram.of_mem_eq hM6b
        rw [hS6bMem]; exact hr
    have hPc6b : s6b.pc = e.base + BitVec.ofNat 64 16 := by
      rw [hS6bEq, cpuPc_put, cpuAdvance, hPc5b, BitVec.add_assoc]; rfl
    have hS5b_2 : s5b.reg 2#5 = e.cpu.reg 2#5 := by
      rw [hS5bEq, cpuReg_advance]; exact hS4_2
    have hS6b_12 : s6b.reg 12#5 = addr a.out := by
      rw [hS6bEq, cpuPut_reg_ne (by decide), cpuReg_advance, hS5bEq, cpuReg_advance]; exact hS4_12
    have hS6b_16 : s6b.reg 16#5 = resBit := by
      rw [hS6bEq, cpuPut_reg_eq (by decide)]
    have hS6b_1 : s6b.reg 1#5 = e.cpu.reg 1#5 := by
      rw [hS6bEq, cpuPut_reg_ne (by decide), cpuReg_advance, hS5bEq, cpuReg_advance]; exact hS4_1
    have hS6b_2 : s6b.reg 2#5 = e.cpu.reg 2#5 := by
      rw [hS6bEq, cpuPut_reg_ne (by decide), cpuReg_advance]; exact hS5b_2
    obtain ⟨evsTail, ms, f, hWalkTail, hEvsTail, hX10, hRet, hUnch, hOut⟩ :=
      exec_tail e m a ⟨hVAlign, hVFits, hEAlign, hEFits, hOAlign, hOFits, hApartOV, hApartOE⟩
        ⟨hText, hOff, hBoardEq, hViewEq, hPlacedEq, hImgReadEq, hCanReadWin, hExecEq⟩ hAdm
        m6b s6b hB6b hV6b hPc6b hS6b_12 hS6b_16 hS6b_1 hS6b_2
        (fun r hr => by
          have h16 : BitVec.ofNat 5 r ≠ 16#5 := by
            simp only [lp64dPreservedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
          rw [hS6bEq, cpuPut_reg_ne h16, cpuReg_advance, hS5bEq, cpuReg_advance]; exact hS4_pres r hr)
        (fun p => by rw [hS6bEq, cpuMem_put, cpuAdvance]; exact hMem5b p)
    let evs : List Event :=
      [⟨s0.pc, s0.reg 2#5, dataAccessesAt s0 inst0, none⟩,
       ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 inst1, none⟩,
       ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 inst2, none⟩,
       ⟨s3.pc, s3.reg 2#5, dataAccessesAt s3 inst3, none⟩,
       ⟨s4.pc, s4.reg 2#5, dataAccessesAt s4 inst4, none⟩,
       ⟨s5b.pc, s5b.reg 2#5, dataAccessesAt s5b inst5, none⟩] ++ evsTail
    have hWalk : SailWalk e.canRead m0 s0 ms f evs :=
      .step (by intro h; cases h) hStep0 rfl hV1
        (.step (by intro h; cases h) hStep1 rfl hV2
          (.step (by intro h; cases h) hStep2 rfl hV3
            (.step (by intro h; cases h) hStep3 rfl hV4
              (.step (by intro h; cases h) hStep4b rfl hV5b
                (.step (by intro h; cases h) hStep5 rfl hV6b hWalkTail)))))
    have hLen : evs.length = 9 := by simp [evs, hEvsTail]
    have hNotBranchU : ¬(u64At m a.epoch < u64At m (a.validator + 104)) := by
      rw [← hep_nat, ← hact_nat]; exact hBranch
    refine ⟨evs, ms, f, hWalk, Or.inr hLen, by simp [hLen, hNotBranchU], hX10, hRet, hUnch, hOut, ?_, ?_, ?_, ?_, ?_⟩
    · intro ev hev
      simp only [evs, hEvsTail, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [s0, hS1_2, hS2_2, hS3_2, hS4_2, hS5b_2, hS6b_2, BitVec.sub_self, BitVec.toNat_zero]
    · intro ev hev acc hacc p hp
      simp only [evs, hEvsTail, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp only [dataAccessesAt, inst0, s0, hA1, List.mem_singleton] at hacc
        subst hacc; simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
        rcases hp with ⟨j, hj, rfl⟩; exact Or.inr (hEpochRead j hj)
      · simp only [dataAccessesAt, inst1, hS1A0, h104, List.mem_singleton] at hacc
        subst hacc; simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
        rcases hp with ⟨j, hj, rfl⟩; exact Or.inr (hActRead j hj)
      · simp only [dataAccessesAt, inst2, hS2A0, h112, List.mem_singleton] at hacc
        subst hacc; simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
        rcases hp with ⟨j, hj, rfl⟩; exact Or.inr (hExRead j hj)
      · simp [dataAccessesAt, inst3] at hacc
      · simp [dataAccessesAt, inst4] at hacc
      · simp [dataAccessesAt, inst5] at hacc
      · simp only [dataAccessesAt, inst6, hS6b_12, List.mem_singleton] at hacc
        subst hacc; simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
        rcases hp with ⟨j, hj, rfl⟩
        exact Or.inr (by show Within a.out 8 _; simpa using addr_within_sub hOFits (off := 0) (k := 8) (by omega) hj)
      · simp at hacc
      · simp at hacc
    · simp [project, dataBytes, evs, hEvsTail, dataAccessesAt, inst0, inst1, inst2, inst3, inst4, inst5, inst6,
        s0, hA1, hS1A0, hS2A0, hS6b_12, h104, h112, DataAccess.addresses]
    · simp [project, dataBytes, evs, hEvsTail, dataAccessesAt, inst0, inst1, inst2, inst3, inst4, inst5, inst6,
        s0, hA1, hS1A0, hS2A0, hS6b_12, h104, h112, DataAccess.addresses]
    · simp [project, calls, evs, hEvsTail]

def stepBound : Lantern.Reference.Memory → Args → Nat := fun _ _ => 9

theorem equal : spec.Equal .riscv64 stepBound machine := by
  intro e m a hEnt ⟨hFix, hAdm⟩
  obtain ⟨evs, ms, f, hWalk, hLen, _, hX10, hRet, hUnch, hOut, hStk, hAcc, _, _, hCalls⟩ :=
    exec_summary e m a hEnt hFix hAdm
  have hExecEq := hFix.2.2.2.2.2.2.2
  refine ⟨⟨⟨ms, f⟩, project e f evs, evs, hExecEq.symm ▸ hWalk, rfl⟩, ?_⟩
  rintro f' run' ⟨evs', hWalk', hProj'⟩
  rw [hExecEq] at hWalk'
  obtain ⟨hm_eq, hf_eq, hevs_eq⟩ := SailWalk.unique hWalk hWalk'
  rw [← hf_eq, ← hevs_eq] at hProj'
  subst hProj'
  have hRet' : Returned e f' := by
    rcases f' with ⟨ms', fc'⟩
    dsimp only at hm_eq hf_eq
    rw [← hm_eq, ← hf_eq]
    exact hRet
  refine ⟨⟨⟨hX10, hOut⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩, hRet'⟩
  · intro p hp
    simp only [project, dataBytes, List.mem_filter, List.mem_flatMap, Bool.and_eq_true,
      Bool.not_eq_true'] at hp
    rcases hp with ⟨⟨acc, hAccMem, hpAcc⟩, hNotStk, _⟩
    have hWrite : acc.write = true := by
      have := hAccMem.2; cases hw : acc.write <;> simp_all
    rcases hAccMem.1 with ⟨ev, hev, hax⟩
    have hRes := hAcc ev hev acc hax p hpAcc
    rcases hRes with hS | hW
    · simp only [decide_eq_false_iff_not] at hNotStk; exact absurd hS hNotStk
    · rw [hWrite] at hW; exact Or.inl hW
  · intro p hp
    simp only [project, dataBytes, List.mem_filter, List.mem_flatMap, Bool.and_eq_true,
      Bool.not_eq_true'] at hp
    rcases hp with ⟨⟨acc, hAccMem, hpAcc⟩, hNotStk, _⟩
    have hWrite : acc.write = false := by
      have := hAccMem.2; cases hw : acc.write <;> simp_all
    rcases hAccMem.1 with ⟨ev, hev, hax⟩
    have hRes := hAcc ev hev acc hax p hpAcc
    rcases hRes with hS | hR
    · simp only [decide_eq_false_iff_not] at hNotStk; exact absurd hS hNotStk
    · rw [hWrite] at hR; exact Or.inl hR
  · intro p hnw _ _
    exact hUnch p hnw
  · intro hnz
    exact absurd hX10 hnz
  · intro _; rfl
  · intro c hc
    change c ∈ (project e f evs).calls at hc
    rw [hCalls] at hc
    cases hc
  · show stackUse e evs ≤ 0
    unfold stackUse
    have hFold : ∀ (l : List Event) (acc : Nat),
        acc ≤ 0 → (∀ ev ∈ l, (e.cpu.reg 2#5 - ev.sp).toNat = 0) →
        (l.map fun ev => (e.cpu.reg 2#5 - ev.sp).toNat).foldl max acc ≤ 0 := by
      intro l
      induction l with
      | nil => intro acc ha _; exact ha
      | cons hd tl ih =>
        intro acc ha hl
        apply ih
        · dsimp only; rw [hl hd (by simp)]; omega
        · intro ev hev; exact hl ev (List.mem_cons_of_mem _ hev)
    exact hFold _ 0 (by decide) hStk
  · show evs.length ≤ 9
    rcases hLen with h8 | h9 <;> omega

theorem publicTrace : spec.PublicTrace machine := by
  rintro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hEnt₁ hEnt₂ ⟨hFix₁, hAdm₁⟩ ⟨hFix₂, hAdm₂⟩
    hSame hAgree ⟨ev₁, hW₁, hP₁⟩ ⟨ev₂, hW₂, hP₂⟩
  change Env at e₁ e₂
  obtain ⟨evs₁, ms₁, fn₁, hw₁, _, hSteps₁, _, _, _, _, _, _, hrds₁, hwrs₁, hcls₁⟩ :=
    exec_summary e₁ m₁ a hEnt₁ hFix₁ hAdm₁
  obtain ⟨evs₂, ms₂, fn₂, hw₂, _, hSteps₂, _, _, _, _, _, _, hrds₂, hwrs₂, hcls₂⟩ :=
    exec_summary e₂ m₂ a hEnt₂ hFix₂ hAdm₂
  have hExecEq₁ := hFix₁.2.2.2.2.2.2.2
  have hExecEq₂ := hFix₂.2.2.2.2.2.2.2
  rw [hExecEq₁] at hW₁
  rw [hExecEq₂] at hW₂
  obtain ⟨hm₁, hf₁, hevs₁⟩ := SailWalk.unique hw₁ hW₁
  obtain ⟨hm₂, hf₂, hevs₂⟩ := SailWalk.unique hw₂ hW₂
  rw [← hf₁, ← hevs₁] at hP₁
  rw [← hf₂, ← hevs₂] at hP₂
  subst hP₁; subst hP₂
  obtain ⟨hBase, hText, _, hBound, _, _, hSp, _⟩ := hSame
  have hFilterEq : (l : List Lantern.Reference.Address) →
      l.filter (fun p => !decide (stack e₁ p) && !decide (image e₁ p)) =
      l.filter (fun p => !decide (stack e₂ p) && !decide (image e₂ p)) := by
    intro l
    apply List.filter_congr
    intro p _
    have hs : decide (stack e₁ p) = decide (stack e₂ p) := by
      have hiff : stack e₁ p ↔ stack e₂ p := by simp only [stack, hSp, hBound]
      cases h1 : decide (stack e₁ p) <;> cases h2 : decide (stack e₂ p)
      · rfl
      · exact absurd (hiff.mpr (of_decide_eq_true h2)) (of_decide_eq_false h1)
      · exact absurd (hiff.mp (of_decide_eq_true h1)) (of_decide_eq_false h2)
      · rfl
    have hi : decide (image e₁ p) = decide (image e₂ p) := by
      have hiff : image e₁ p ↔ image e₂ p := by simp [image, hBase, hText]
      cases h1 : decide (image e₁ p) <;> cases h2 : decide (image e₂ p)
      · rfl
      · exact absurd (hiff.mpr (of_decide_eq_true h2)) (of_decide_eq_false h1)
      · exact absurd (hiff.mp (of_decide_eq_true h1)) (of_decide_eq_false h2)
      · rfl
    rw [hs, hi]
  -- Non-secret memory agreement implies identical branch decision & step count
  have hReadCon : ∀ (k base : Nat),
      (∀ j < k, byteAt m₁ (base + j) = byteAt m₂ (base + j)) → readLE m₁ base k = readLE m₂ base k := by
    intro k
    induction k with
    | zero => intro _ _; rfl
    | succ k ih =>
      intro base hb
      simp only [readLE]
      have h0 : byteAt m₁ base = byteAt m₂ base := by simpa using hb 0 (by omega)
      have ht : readLE m₁ (base + 1) k = readLE m₂ (base + 1) k := ih (base + 1) fun j hj => by
        simpa [Nat.add_assoc, Nat.add_comm 1 j] using hb (j + 1) (by omega)
      rw [h0, ht]
  have hEpEq : u64At m₁ a.epoch = u64At m₂ a.epoch :=
    hReadCon 8 a.epoch fun j hj => by
      apply congrArg (fun b => (⟨b⟩ : UInt8))
      exact hAgree (addr (a.epoch + j))
        (Or.inr (by simpa [addr_add_nat] using addr_within_sub hEnt₁.2.2.2.1 (off := 0) (k := 8) (by omega) hj))
        id
  have hActEq : u64At m₁ (a.validator + 104) = u64At m₂ (a.validator + 104) :=
    hReadCon 8 (a.validator + 104) fun j hj => by
      apply congrArg (fun b => (⟨b⟩ : UInt8))
      exact hAgree (addr (a.validator + 104 + j))
        (Or.inl (by simpa [addr_add_nat] using addr_within_sub hEnt₁.2.1 (off := 104) (k := 8) (by omega) hj))
        id
  rw [hrds₁, hrds₂, hwrs₁, hwrs₂, hcls₁, hcls₂]
  refine ⟨hFilterEq _, hFilterEq _, rfl, rfl, ?_⟩
  show (project e₁ fn₁ evs₁).steps = (project e₂ fn₂ evs₂).steps
  simp only [project, hSteps₁, hSteps₂, hEpEq, hActEq]

section Witness

private def wBase : Addr := 0x80001000#64
private def wSp : Addr := 0x90000000#64
private def wRa : Addr := 0x80002000#64
private def wArgs : Args := ⟨0x80100000, 0x80200000, 0x80300000⟩

private def insertCode (m : Std.ExtHashMap Nat (BitVec 8)) (base : Nat) :
    Nat → Std.ExtHashMap Nat (BitVec 8)
  | 0 => m
  | n + 1 => (insertCode m base n).insert (base + n) (imageBytes[n]!.toBitVec)

private def insertZeros (m : Std.ExtHashMap Nat (BitVec 8)) (base : Nat) :
    Nat → Std.ExtHashMap Nat (BitVec 8)
  | 0 => m
  | n + 1 => (insertZeros m base n).insert (base + n) 0#8

private def wInitMem : Std.ExtHashMap Nat (BitVec 8) :=
  insertZeros (insertZeros (insertZeros (insertCode ∅ 0x80001000 24) 0x80100000 128) 0x80200000 8) 0x80300000 8

private def wCanRead (p : Addr) (n : Nat) : Bool :=
  (n == 1) &&
    ((0x80001000 ≤ p.toNat && p.toNat < 0x80001018) ||
     (0x80100000 ≤ p.toNat && p.toNat < 0x80100080) ||
     (0x80200000 ≤ p.toNat && p.toNat < 0x80200008) ||
     (0x80300000 ≤ p.toNat && p.toNat < 0x80300008))

private def wCanWrite (p : Addr) (n : Nat) : Bool :=
  (n == 1) && (0x80300000 ≤ p.toNat && p.toNat < 0x80300008)

private def wRefMem : Lantern.Reference.Memory := fun p =>
  if (p - wBase).toNat < 24 then imageBytes[(p - wBase).toNat]!.toBitVec else 0#8

private def wRegFn (r : Reg) : Addr :=
  if r = 1#5 then wRa
  else if r = 2#5 then wSp
  else if r = 10#5 then 0x80100000#64
  else if r = 11#5 then 0x80200000#64
  else if r = 12#5 then 0x80300000#64
  else 0#64

private def wCPU : CPU :=
  { pc := wBase
    regs := wRegFn
    mem := wRefMem }

private def initGprs (m : SailMachine) (f : Reg → Addr) : SailMachine :=
  (List.range 32).foldl (fun st i => writeGpr st (BitVec.ofNat 5 i) (f (BitVec.ofNat 5 i))) m

private def wSail : SailMachine :=
  setPC (initGprs { scalarBoardState with mem := wInitMem } wRegFn) wBase

private def wEnv : Env :=
  { sail := wSail
    cpu := wCPU
    base := wBase
    textBytes := 24
    entryOffset := 0
    bound := 0
    calleeName := fun _ => ""
    view := StateAgrees wCanRead wSail wCPU
    board := ScalarBoard wSail
    placed := RAMWindow wBase 24 ∧ wBase.toNat % 4 = 0 ∧
      ∀ i < 24, wCPU.mem (wBase + BitVec.ofNat 64 i) = imageBytes[i]!.toBitVec
    imageRead := ∀ p, Lantern.Reference.Within wBase.toNat 24 p → wCanRead p 1 = true
    canRead := wCanRead
    canWrite := wCanWrite
    execRun := SailWalk wCanRead }

private theorem insertCode_get (m : Std.ExtHashMap Nat (BitVec 8)) (base : Nat) :
    ∀ n k, (insertCode m base n)[k]? =
      if base ≤ k ∧ k < base + n then some (imageBytes[k - base]!.toBitVec) else m[k]?
  | 0, k => by
    simp only [insertCode]
    split
    · omega
    · rfl
  | n + 1, k => by
    simp only [insertCode, Std.ExtHashMap.getElem?_insert, insertCode_get m base n k]
    by_cases hk : base + n = k
    · have h1 : base ≤ k ∧ k < base + (n + 1) := by omega
      have h2 : k - base = n := by omega
      simp [hk, h1, h2]
    · have hiff : (base ≤ k ∧ k < base + (n + 1)) ↔ (base ≤ k ∧ k < base + n) := by omega
      simp [hk, hiff]

private theorem insertZeros_get (m : Std.ExtHashMap Nat (BitVec 8)) (base : Nat) :
    ∀ n k, (insertZeros m base n)[k]? =
      if base ≤ k ∧ k < base + n then some 0#8 else m[k]?
  | 0, k => by
    simp only [insertZeros]
    split
    · omega
    · rfl
  | n + 1, k => by
    simp only [insertZeros, Std.ExtHashMap.getElem?_insert, insertZeros_get m base n k]
    by_cases hk : base + n = k
    · have h1 : base ≤ k ∧ k < base + (n + 1) := by omega
      simp [hk, h1]
    · have hiff : (base ≤ k ∧ k < base + (n + 1)) ↔ (base ≤ k ∧ k < base + n) := by omega
      simp [hk, hiff]

private theorem wInitMem_get (p : Addr) (hp : wCanRead p 1 = true) :
    wInitMem.get? p.toNat = some (wRefMem p) := by
  change wInitMem[p.toNat]? = some (wRefMem p)
  simp only [wInitMem, insertZeros_get, insertCode_get]
  simp only [wCanRead, beq_self_eq_true, Bool.true_and, Bool.or_eq_true,
    Bool.and_eq_true, decide_eq_true_eq] at hp
  have hwb : wBase.toNat = 0x80001000 := by decide
  rcases hp with ((hCode | hVal) | hEp) | hOut
  · have hSub : (p - wBase).toNat = p.toNat - 0x80001000 := by
      rw [BitVec.toNat_sub_of_le (by simp [BitVec.le_def, hwb]; omega), hwb]
    have hLt : (p - wBase).toNat < 24 := by omega
    have hRef : wRefMem p = imageBytes[p.toNat - 0x80001000]!.toBitVec := by
      dsimp only [wRefMem]
      split
      · rw [hSub]
      · contradiction
    rw [hRef]
    have hCode' : 0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + 24 := by omega
    have hnOut : ¬(0x80300000 ≤ p.toNat ∧ p.toNat < 0x80300000 + 8) := by omega
    have hnEp : ¬(0x80200000 ≤ p.toNat ∧ p.toNat < 0x80200000 + 8) := by omega
    have hnVal : ¬(0x80100000 ≤ p.toNat ∧ p.toNat < 0x80100000 + 128) := by omega
    simp only [hCode'.1, hCode'.2, hnOut, hnEp, hnVal, and_self, ↓reduceIte]
  all_goals
  · have hNotCode : ¬((p - wBase).toNat < 24) := by
      rw [BitVec.toNat_sub_of_le (by simp [BitVec.le_def, hwb]; omega), hwb]; omega
    have hRef : wRefMem p = 0#8 := by
      dsimp only [wRefMem]
      split
      · contradiction
      · rfl
    rw [hRef]
    first
    | (have hVal' : 0x80100000 ≤ p.toNat ∧ p.toNat < 0x80100000 + 128 := by omega
       have hnOut : ¬(0x80300000 ≤ p.toNat ∧ p.toNat < 0x80300000 + 8) := by omega
       have hnEp : ¬(0x80200000 ≤ p.toNat ∧ p.toNat < 0x80200000 + 8) := by omega
       simp only [hVal'.1, hVal'.2, hnOut, hnEp, and_self, ↓reduceIte])
    | (have hEp' : 0x80200000 ≤ p.toNat ∧ p.toNat < 0x80200000 + 8 := by omega
       have hnOut : ¬(0x80300000 ≤ p.toNat ∧ p.toNat < 0x80300000 + 8) := by omega
       simp only [hEp'.1, hEp'.2, hnOut, and_self, ↓reduceIte])
    | (have hOut' : 0x80300000 ≤ p.toNat ∧ p.toNat < 0x80300000 + 8 := by omega
       simp only [hOut'.1, hOut'.2, and_self, ↓reduceIte])

private def wGprIndex : Register → Reg
  | .x1 => 1 | .x2 => 2 | .x3 => 3 | .x4 => 4 | .x5 => 5 | .x6 => 6 | .x7 => 7
  | .x8 => 8 | .x9 => 9 | .x10 => 10 | .x11 => 11 | .x12 => 12 | .x13 => 13
  | .x14 => 14 | .x15 => 15 | .x16 => 16 | .x17 => 17 | .x18 => 18 | .x19 => 19
  | .x20 => 20 | .x21 => 21 | .x22 => 22 | .x23 => 23 | .x24 => 24 | .x25 => 25
  | .x26 => 26 | .x27 => 27 | .x28 => 28 | .x29 => 29 | .x30 => 30 | .x31 => 31
  | _ => 0

private theorem wGpr_index (r : Reg) : wGprIndex (gpr r).val = r := by
  have h : ∀ n : Nat, n < 32 → wGprIndex (gpr (BitVec.ofNat 5 n)).val = BitVec.ofNat 5 n := fun n hn => by
    match n with
    | 0|1|2|3|4|5|6|7|8|9|10|11|12|13|14|15|16|17|18|19|20|21|22|23|24|25|26|27|28|29|30|31 => rfl
    | n + 32 => omega
  simpa using h r.toNat r.isLt

private theorem wGpr_injective {r s : Reg} (h : (gpr r).val = (gpr s).val) : r = s := by
  simpa only [wGpr_index] using congrArg wGprIndex h

private theorem wGpr_ne_pc (r : Reg) : (gpr r).val ≠ .PC := by
  have h : ∀ n : Nat, n < 32 → (gpr (BitVec.ofNat 5 n)).val ≠ .PC := fun n hn => by
    match n with
    | 0|1|2|3|4|5|6|7|8|9|10|11|12|13|14|15|16|17|18|19|20|21|22|23|24|25|26|27|28|29|30|31 => decide
    | n + 32 => omega
  simpa using h r.toNat r.isLt

private theorem systemRegs_foldl_writeGpr (l : List Nat) (m : SailMachine) (f : Reg → Addr) :
    SystemRegistersAgree m
      (l.foldl (fun st i => writeGpr st (BitVec.ofNat 5 i) (f (BitVec.ofNat 5 i))) m) := by
  induction l generalizing m with
  | nil => exact fun _ _ => rfl
  | cons i tl ih =>
    simp only [List.foldl_cons]
    exact (SystemRegistersAgree.writeGpr m (BitVec.ofNat 5 i) (f (BitVec.ofNat 5 i))).trans
      (ih (writeGpr m (BitVec.ofNat 5 i) (f (BitVec.ofNat 5 i))))

private theorem mem_foldl_writeGpr (l : List Nat) (m : SailMachine) (f : Reg → Addr) :
    (l.foldl (fun st i => writeGpr st (BitVec.ofNat 5 i) (f (BitVec.ofNat 5 i))) m).mem = m.mem := by
  induction l generalizing m with
  | nil => rfl
  | cons i tl ih =>
    simp only [List.foldl_cons]
    rw [ih, writeGpr_mem]

private theorem readGpr_writeGpr (m : SailMachine) (d r : Reg) (v : Addr) :
    readGpr (writeGpr m d v) r =
      if r = 0 then some 0 else if r = d then some v else readGpr m r := by
  by_cases hz : r = 0
  · subst hz; simp only [readGpr, ↓reduceIte]
  by_cases hd : d = 0
  · subst hd; simp only [writeGpr, hz, ↓reduceIte]
  by_cases hr : r = d
  · subst hr; simp only [readGpr, writeGpr, hz, ↓reduceIte, Std.ExtDHashMap.get?_insert_self,
      Option.map_some, cast_cast, cast_eq]
  · simp only [hz, ↓reduceIte, hr, writeGpr, hd, readGpr]
    have hkey : (gpr d).val ≠ (gpr r).val := fun h => hr (wGpr_injective h).symm
    rw [Std.ExtDHashMap.get?_insert]; simp [hkey]

private theorem readGpr_foldl_writeGpr (l : List Nat) (m : SailMachine) (f : Reg → Addr)
    (r : Reg) (hr : r ≠ 0) (hin : r.toNat ∈ l) (hlt : ∀ x ∈ l, x < 32) :
    readGpr (l.foldl (fun st i => writeGpr st (BitVec.ofNat 5 i) (f (BitVec.ofNat 5 i))) m) r =
      some (f r) := by
  induction l generalizing m with
  | nil => cases hin
  | cons hd tl ih =>
    simp only [List.foldl_cons]
    by_cases hmem : r.toNat ∈ tl
    · exact ih (writeGpr m (BitVec.ofNat 5 hd) (f (BitVec.ofNat 5 hd))) hmem
        (fun x hx => hlt x (List.mem_cons_of_mem _ hx))
    · have heq : r.toNat = hd := (List.mem_cons.mp hin).resolve_right hmem
      have hrd : r = BitVec.ofNat 5 hd := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by rw [← heq]; exact r.isLt), heq]
      have hPres : ∀ l' : List Nat, r.toNat ∉ l' → (∀ x ∈ l', x < 32) → ∀ m',
          readGpr (l'.foldl (fun st i => writeGpr st (BitVec.ofNat 5 i) (f (BitVec.ofNat 5 i))) m') r =
            readGpr m' r := by
        intro l' hl' hlt' m'
        induction l' generalizing m' with
        | nil => rfl
        | cons hd' tl' ih' =>
          simp only [List.foldl_cons]
          rw [ih' (fun hm => hl' (List.mem_cons_of_mem _ hm))
            (fun x hx => hlt' x (List.mem_cons_of_mem _ hx))]
          have hneNat : r.toNat ≠ hd' := fun h => hl' (h ▸ List.mem_cons_self)
          have hltHd' : hd' < 32 := hlt' hd' List.mem_cons_self
          have hne : r ≠ BitVec.ofNat 5 hd' := fun h => by
            apply hneNat; rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hltHd']
          simp only [readGpr_writeGpr, hr, hne, ↓reduceIte]
      rw [hPres tl hmem (fun x hx => hlt x (List.mem_cons_of_mem _ hx)),
        readGpr_writeGpr]
      simp only [hr, ↓reduceIte]
      split
      · rw [← hrd]
      · contradiction

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  have hBoardS0 : ScalarBoard { scalarBoardState with mem := wInitMem } :=
    ⟨scalarBoardState_board.misa, scalarBoardState_board.privilege, scalarBoardState_board.status,
     scalarBoardState_board.security, scalarBoardState_board.pmpConfig,
     scalarBoardState_board.pmpAddresses, scalarBoardState_board.htif, scalarBoardState_board.pma⟩
  have hBoardW : ScalarBoard wSail :=
    hBoardS0.of_system
      ((systemRegs_foldl_writeGpr (List.range 32) { scalarBoardState with mem := wInitMem } wRegFn).trans
        (SystemRegistersAgree.setPC _ _))
  have hRegsW : RegistersAgree wSail wCPU := by
    constructor
    · exact Std.ExtDHashMap.get?_insert_self
    · intro r
      by_cases hz : r = 0
      · subst hz; simp [readGpr, CPU.reg]
      · have hnePC : Register.PC ≠ (gpr r).val := Ne.symm (wGpr_ne_pc r)
        have hReadPC : readGpr wSail r =
            readGpr (initGprs { scalarBoardState with mem := wInitMem } wRegFn) r := by
          change readGpr (setPC (initGprs { scalarBoardState with mem := wInitMem } wRegFn) wBase) r = _
          dsimp only [readGpr, setPC]
          simp only [hz, ↓reduceIte, Std.ExtDHashMap.get?_insert]
          split
          · rename_i h; exact absurd (eq_of_beq h) hnePC
          · rfl
        rw [hReadPC, initGprs, readGpr_foldl_writeGpr _ _ _ r hz
          (List.mem_range.mpr r.isLt) (fun _ hx => List.mem_range.mp hx)]
        have hz' : r ≠ 0#5 := hz
        simp [CPU.reg, wCPU, hz']
  have hRamW : RAMAgrees wCanRead wRefMem wSail := by
    intro p hp
    have hMemEq : wSail.mem = wInitMem := by
      simp only [wSail, setPC, initGprs, mem_foldl_writeGpr]
    rw [hMemEq]
    exact wInitMem_get p hp
  have hViewW : StateAgrees wCanRead wSail wCPU := ⟨hRegsW, hRamW⟩
  have hPlacedW : RAMWindow wBase 24 ∧ wBase.toNat % 4 = 0 ∧
      ∀ i < 24, wCPU.mem (wBase + BitVec.ofNat 64 i) = imageBytes[i]!.toBitVec := by
    refine ⟨⟨by decide, by decide⟩, by decide, fun i hi => ?_⟩
    have hSub : (wBase + BitVec.ofNat 64 i - wBase).toNat = i := by
      have hCancel : wBase + BitVec.ofNat 64 i - wBase = BitVec.ofNat 64 i := by
        apply BitVec.eq_of_toNat_eq
        simp [wBase, BitVec.toNat_add, BitVec.toNat_sub]
        omega
      rw [hCancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    dsimp only [wCPU, wRefMem]
    split
    · rw [hSub]
    · rename_i hlt'; rw [hSub] at hlt'; exact absurd hi hlt'
  have hImgReadW : ∀ p, Lantern.Reference.Within wBase.toNat 24 p → wCanRead p 1 = true := by
    intro p hp
    unfold Within at hp
    have hwb : wBase.toNat = 0x80001000 := by decide
    rw [hwb] at hp
    simp only [wCanRead, beq_self_eq_true, Bool.true_and, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq]
    exact Or.inl (Or.inl (Or.inl hp))
  refine ⟨wEnv, wRefMem, wArgs, ?_, ?_⟩
  · refine ⟨by decide, by unfold Fits; simp [wArgs], by decide, by unfold Fits; simp [wArgs],
      by decide, by unfold Fits; simp [wArgs],
      Or.inr (by simp [wArgs]), Or.inr (by simp [wArgs])⟩
  · refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, fun p hp => ?_, rfl⟩, ?_⟩
    · simp only [wEnv, wCanRead, beq_self_eq_true, Bool.true_and, Bool.or_eq_true,
        Bool.and_eq_true, decide_eq_true_eq] at hp
      rcases hp with ((h | h) | h) | h <;> exact ⟨by omega, by omega⟩
    · refine ⟨hBoardW, hViewW, hPlacedW, hImgReadW, fun _ => rfl, rfl, by decide, ?_, ?_,
        by decide, rfl, ⟨by decide, by decide⟩, by decide, ?_, ?_, ?_, ?_, ?_⟩
      · intro i hi
        simp only [argsList, List.length_cons, List.length_nil] at hi
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
          simp [wEnv, wCPU, CPU.reg, wRegFn, argsList, wArgs]
      · intro x hx
        simp only [argsList, wArgs, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> decide
      · intro p hp
        exfalso
        simp only [stack, wEnv, wCPU, CPU.reg, wRegFn, wSp] at hp
        omega
      · intro p hp hImg
        change writable wRefMem wArgs p at hp
        unfold writable Within at hp
        simp only [wArgs] at hp
        unfold image Within at hImg
        have hwb : wBase.toNat = 0x80001000 := by decide
        simp only [wEnv] at hImg
        rw [hwb] at hImg
        omega
      · intro p hp
        exfalso
        simp only [stack, wEnv, wCPU, CPU.reg, wRegFn, wSp] at hp
        omega
      · intro p hp
        simp only [wEnv, wCanRead, beq_self_eq_true, Bool.true_and, Bool.or_eq_true,
          Bool.and_eq_true, decide_eq_true_eq]
        rcases hp with hV | hE
        · unfold Within at hV; simp only [wArgs] at hV
          exact Or.inl (Or.inl (Or.inr hV))
        · unfold Within at hE; simp only [wArgs] at hE
          exact Or.inl (Or.inr hE)
      · intro p hp
        change writable wRefMem wArgs p at hp
        unfold writable Within at hp
        simp only [wArgs] at hp
        refine ⟨?_, ?_⟩
        · simp only [wEnv, wCanRead, beq_self_eq_true, Bool.true_and, Bool.or_eq_true,
            Bool.and_eq_true, decide_eq_true_eq]
          exact Or.inr hp
        · simp only [wEnv, wCanWrite, beq_self_eq_true, Bool.true_and,
            Bool.and_eq_true, decide_eq_true_eq]
          exact hp

end Witness

end Lantern.RISCV64.lantern_is_active_validator
end
