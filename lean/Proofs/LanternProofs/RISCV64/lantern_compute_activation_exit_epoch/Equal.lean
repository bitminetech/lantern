import LanternModels.RISCV64
import LanternModels.RISCV64.lantern_compute_activation_exit_epochImage
import LanternProofs.RISCV64.Contract
import LanternProofs.RISCV64.Helpers
import LanternProofs.RISCV64.SailDataHelpers
import LanternReference.ComputeActivationExitEpoch

/-!
Formal verification of `lantern_compute_activation_exit_epoch` on RISC-V
(`RV64GC`, LP64D) against `Lantern.Reference.ComputeActivationExitEpoch.spec`,
executing on the pinned Sail model (`Lantern.Models.RISCV64.stepScalar`) over `bytes0`
with `R_RISCV_BRANCH` relocation resolved.
-/
noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_compute_activation_exit_epoch

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Lantern.Models.RISCV64
open Lantern.Models.RISCV64.lantern_compute_activation_exit_epoch (bytes0 relocations0)
open Lantern.Proofs.RISCV64
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData
open Lantern.Reference
open Lantern.Reference.ComputeActivationExitEpoch
open Lantern.Contract

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 6

private theorem bytes0_size : bytes0.size = 20 := by decide

/-- Apply `R_RISCV_BRANCH` relocation `⟨0x6, ".local+0x10", "R_RISCV_BRANCH"⟩`:
    `0x00c6e063` (`bltu a3, a2, 0`) at `0x6` resolves to `0x00c6e563` (`bltu a3, a2, +10`),
    patching byte `0x7` from `0xe0` to `0xe5`. -/
private def imgByte (i : Nat) : BitVec 8 :=
  let raw : UInt8 := if h : i < bytes0.size then bytes0[i] else 0
  let patched : UInt8 :=
    if relocations0 = [⟨0x6, ".local+0x10", "R_RISCV_BRANCH"⟩] ∧ i = 0x7 then
      0xe5
    else
      raw
  BitVec.ofNat 8 patched.toNat

private def imgHalf (off : Nat) : BitVec 16 :=
  (imgByte (off + 1)).append (imgByte off)

private def imgWord (off : Nat) : BitVec 32 :=
  (((imgByte (off + 3)).append (imgByte (off + 2))).append (imgByte (off + 1))).append (imgByte off)

private theorem ih_00 : imgHalf 0  = 0x6110#16 := by decide
private theorem iw_02 : imgWord 2  = 0x00560693#32 := by decide
private theorem iw_06 : imgWord 6  = 0x00c6e563#32 := by decide
private theorem ih_0a : imgHalf 10 = 0xe194#16 := by decide
private theorem ih_0c : imgHalf 12 = 0x4501#16 := by decide
private theorem ih_0e : imgHalf 14 = 0x8082#16 := by decide
private theorem ih_10 : imgHalf 16 = 0x4511#16 := by decide
private theorem ih_12 : imgHalf 18 = 0x8082#16 := by decide

private abbrev i0  : instruction := .Make_instruction_C (.C_LD (0#5, .Cregidx 2#3, .Cregidx 4#3))
private abbrev i2  : instruction := .Make_instruction_I (.ITYPE (5#12, .Regidx 12#5, .Regidx 13#5, .ADDI))
private abbrev i6  : instruction := .Make_instruction_B (.BTYPE (10#13, .Regidx 12#5, .Regidx 13#5, .BLTU))
private abbrev ia  : instruction := .Make_instruction_C (.C_SD (0#5, .Cregidx 3#3, .Cregidx 5#3))
private abbrev ic  : instruction := .Make_instruction_C (.C_LI (0#6, .Regidx 10#5))
private abbrev ie  : instruction := .Make_instruction_C (.C_JR (.Regidx 1#5))
private abbrev i10 : instruction := .Make_instruction_C (.C_LI (4#6, .Regidx 10#5))

/-! ### Exact Instruction Decodes -/

private theorem dec_00 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x6110#16).run m = .ok i0 m := by
  unfold ext_decode_compressed encdec_compressed_backwards i0
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_02 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00560693#32).run m = .ok i2 m := by
  unfold ext_decode encdec_backwards i2
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_06 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00c6e563#32).run m = .ok i6 m := by
  unfold ext_decode encdec_backwards i6
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_0a (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0xe194#16).run m = .ok ia m := by
  unfold ext_decode_compressed encdec_compressed_backwards ia
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

private theorem dec_0c (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x4501#16).run m = .ok ic m := by
  unfold ext_decode_compressed encdec_compressed_backwards ic
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

private theorem dec_ret (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x8082#16).run m = .ok ie m := by
  unfold ext_decode_compressed encdec_compressed_backwards ie
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg, zero_extend,
    Sail.BitVec.zeroExtend, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb,
    run_zca_ok m b.bare]

private theorem dec_10 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x4511#16).run m = .ok i10 m := by
  unfold ext_decode_compressed encdec_compressed_backwards i10
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

/-! ### Symbolic CPU Execution & Walk -/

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
  | .Make_instruction_C (.C_LD (0#5, .Cregidx 2#3, .Cregidx 4#3)) =>
      [⟨false, s.reg 10#5, 8⟩]
  | .Make_instruction_C (.C_SD (0#5, .Cregidx 3#3, .Cregidx 5#3)) =>
      [⟨true, s.reg 11#5, 8⟩]
  | _ => []

def cpuStep (s : CPU) : instruction → CPU
  | .Make_instruction_C (.C_LD (0#5, .Cregidx 2#3, .Cregidx 4#3)) =>
      cpuPut (cpuAdvance s 2) 12#5 (read64Mem s.mem (s.reg 10#5))
  | .Make_instruction_I (.ITYPE (5#12, .Regidx 12#5, .Regidx 13#5, .ADDI)) =>
      cpuPut (cpuAdvance s 4) 13#5 (s.reg 12#5 + 5#64)
  | .Make_instruction_B (.BTYPE (10#13, .Regidx 12#5, .Regidx 13#5, .BLTU)) =>
      { s with pc := if (s.reg 13#5).toNat < (s.reg 12#5).toNat then s.pc + 10#64 else (cpuAdvance s 4).pc }
  | .Make_instruction_C (.C_SD (0#5, .Cregidx 3#3, .Cregidx 5#3)) =>
      { cpuAdvance s 2 with mem := store64Mem s.mem (s.reg 11#5) (s.reg 13#5) }
  | .Make_instruction_C (.C_LI (0#6, .Regidx 10#5)) =>
      cpuPut (cpuAdvance s 2) 10#5 0#64
  | .Make_instruction_C (.C_LI (4#6, .Regidx 10#5)) =>
      cpuPut (cpuAdvance s 2) 10#5 4#64
  | .Make_instruction_C (.C_JR (.Regidx 1#5)) =>
      { s with pc := s.reg 1#5 }
  | _ => s

private theorem cpuStep_i0 (s : CPU) :
    cpuStep s i0 = cpuPut (cpuAdvance s 2) 12#5 (read64Mem s.mem (s.reg 10#5)) := rfl
private theorem cpuStep_i2 (s : CPU) :
    cpuStep s i2 = cpuPut (cpuAdvance s 4) 13#5 (s.reg 12#5 + 5#64) := rfl
private theorem cpuStep_i6 (s : CPU) :
    cpuStep s i6 =
      { s with pc := if (s.reg 13#5).toNat < (s.reg 12#5).toNat then s.pc + 10#64 else (cpuAdvance s 4).pc } := rfl
private theorem cpuStep_ia (s : CPU) :
    cpuStep s ia = { cpuAdvance s 2 with mem := store64Mem s.mem (s.reg 11#5) (s.reg 13#5) } := rfl
private theorem cpuStep_ia_reg (s : CPU) (r : Reg) : (cpuStep s ia).reg r = s.reg r := rfl
private theorem cpuStep_ic (s : CPU) :
    cpuStep s ic = cpuPut (cpuAdvance s 2) 10#5 0#64 := rfl
private theorem cpuStep_i10 (s : CPU) :
    cpuStep s i10 = cpuPut (cpuAdvance s 2) 10#5 4#64 := rfl
private theorem cpuStep_ie (s : CPU) :
    cpuStep s ie = { s with pc := s.reg 1#5 } := rfl

inductive SailWalk (canRead : Addr → Nat → Bool) :
    SailMachine → CPU → SailMachine → CPU → List Event → Prop
  | last {m m' : SailMachine} {s s' : CPU} {i : instruction} :
      i = ie →
      stepScalar.run m = .ok (some i) m' →
      s' = cpuStep s i →
      StateAgrees canRead m' s' →
      SailWalk canRead m s m' s' [⟨s.pc, s.reg 2#5, dataAccessesAt s i, none⟩]
  | step {m m1 m' : SailMachine} {s s1 s' : CPU} {i : instruction} {evs : List Event} :
      i ≠ ie →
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
  e.textBytes = bytes0.size ∧
  e.entryOffset = 0 ∧
  e.board = ScalarBoard e.sail ∧
  e.view = StateAgrees e.canRead e.sail e.cpu ∧
  e.placed = (RAMWindow e.base bytes0.size ∧ e.base.toNat % 4 = 0 ∧
    ∀ i < bytes0.size, e.cpu.mem (e.base + BitVec.ofNat 64 i) = imgByte i) ∧
  e.imageRead = (∀ p, image e p → e.canRead p 1 = true) ∧
  (∀ a, e.canRead a 1 = true → RAMWindow a 1) ∧
  e.execRun = SailWalk e.canRead

def machine : Lantern.Contract.Machine Args :=
  Lantern.Proofs.RISCV64.Contract.machine spec argsList fixEnv

/-! ### Memory, Image & Store Helpers -/

private theorem addr_add_nat (a b : Nat) :
    addr a + BitVec.ofNat 64 b = addr (a + b) := by
  apply BitVec.eq_of_toNat_eq
  simp [addr, BitVec.toNat_add, Nat.mod_add_mod]

private theorem within_of_add {a n j : Nat} (hfit : Fits a n) (hj : j < n) :
    Within a n (addr a + BitVec.ofNat 64 j) := by
  rw [addr_add_nat]
  unfold Within
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit; omega)]
  omega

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
    · have : hi'.getLsbD i = false := by simp [hi', BitVec.getLsbD_shiftLeft, h8]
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

private theorem read64Mem_eq_ofNat (m : Lantern.Reference.Memory) (a : Nat) :
    read64Mem m (addr a) = BitVec.ofNat 64 (u64At m a) := by
  apply BitVec.eq_of_toNat_eq
  have hb (k : Nat) : m (addr a + BitVec.ofNat 64 k) = (byteAt m (a + k)).toBitVec := by
    rw [addr_add_nat]; rfl
  have hb0 : m (addr a) = (byteAt m a).toBitVec := rfl
  simp only [read64Mem, hb 7, hb 6, hb 5, hb 4, hb 3, hb 2, hb 1, hb0, append8_toNat]
  have hu : u64At m a = (byteAt m a).toNat + 256 * ((byteAt m (a + 1)).toNat +
      256 * ((byteAt m (a + 2)).toNat + 256 * ((byteAt m (a + 3)).toNat +
      256 * ((byteAt m (a + 4)).toNat + 256 * ((byteAt m (a + 5)).toNat +
      256 * ((byteAt m (a + 6)).toNat + 256 * (byteAt m (a + 7)).toNat)))))) := by
    simp [u64At, readLE, Nat.add_assoc]
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u64At_lt m a), hu]
  change (byteAt m a).toNat + _ = _
  rfl

private theorem store64Mem_outside (m : Lantern.Reference.Memory) (a : Nat) (v : BitVec 64)
    (p : Addr) (hfit : Fits a 8) (hnw : ¬Within a 8 p) :
    store64Mem m (addr a) v p = m p := by
  have n : ∀ j < 8, p ≠ addr a + BitVec.ofNat 64 j := by
    intro j hj heq
    apply hnw
    rw [heq]
    exact within_of_add hfit hj
  simp only [store64Mem]
  rw [ite_eq_right (n 7 (by omega)),
    ite_eq_right (n 6 (by omega)),
    ite_eq_right (n 5 (by omega)),
    ite_eq_right (n 4 (by omega)),
    ite_eq_right (n 3 (by omega)),
    ite_eq_right (n 2 (by omega)),
    ite_eq_right (n 1 (by omega)),
    ite_eq_right (by simpa using n 0 (by omega))]

private theorem store64Mem_at (m : Lantern.Reference.Memory) (a : Nat) (v : BitVec 64)
    (hfit : Fits a 8) (j : Nat) (hj : j < 8) :
    store64Mem m (addr a) v (addr a + BitVec.ofNat 64 j) = v.extractLsb' (8 * j) 8 := by
  have ne : ∀ i k : Nat, i < 8 → k < 8 → i ≠ k →
      addr a + BitVec.ofNat 64 i ≠ addr a + BitVec.ofNat 64 k := by
    intro i k hi hk hik heq
    rw [addr_add_nat, addr_add_nat] at heq
    have h1 := congrArg BitVec.toNat heq
    dsimp only [addr, Lantern.Reference.addr] at h1
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by unfold Fits at hfit; omega),
      Nat.mod_eq_of_lt (by unfold Fits at hfit; omega)] at h1
    omega
  simp only [store64Mem]
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [ite_eq_right (ne 0 7 (by omega) (by omega) (by omega)),
      ite_eq_right (ne 0 6 (by omega) (by omega) (by omega)),
      ite_eq_right (ne 0 5 (by omega) (by omega) (by omega)),
      ite_eq_right (ne 0 4 (by omega) (by omega) (by omega)),
      ite_eq_right (ne 0 3 (by omega) (by omega) (by omega)),
      ite_eq_right (ne 0 2 (by omega) (by omega) (by omega)),
      ite_eq_right (ne 0 1 (by omega) (by omega) (by omega)),
      ite_eq_left (by simp)]
  · simp [ne 1 7 (by omega) (by omega) (by omega), ne 1 6 (by omega) (by omega) (by omega),
      ne 1 5 (by omega) (by omega) (by omega), ne 1 4 (by omega) (by omega) (by omega),
      ne 1 3 (by omega) (by omega) (by omega), ne 1 2 (by omega) (by omega) (by omega)]
  · simp [ne 2 7 (by omega) (by omega) (by omega), ne 2 6 (by omega) (by omega) (by omega),
      ne 2 5 (by omega) (by omega) (by omega), ne 2 4 (by omega) (by omega) (by omega),
      ne 2 3 (by omega) (by omega) (by omega)]
  · simp [ne 3 7 (by omega) (by omega) (by omega), ne 3 6 (by omega) (by omega) (by omega),
      ne 3 5 (by omega) (by omega) (by omega), ne 3 4 (by omega) (by omega) (by omega)]
  · simp [ne 4 7 (by omega) (by omega) (by omega), ne 4 6 (by omega) (by omega) (by omega),
      ne 4 5 (by omega) (by omega) (by omega)]
  · simp [ne 5 7 (by omega) (by omega) (by omega), ne 5 6 (by omega) (by omega) (by omega)]
  · simp [ne 6 7 (by omega) (by omega) (by omega)]
  · simp

private theorem u64At_store64Mem (m : Lantern.Reference.Memory) (a : Nat) (v : BitVec 64)
    (hfit : Fits a 8) :
    u64At (store64Mem m (addr a) v) a = v.toNat := by
  have hs : read64Mem (store64Mem m (addr a) v) (addr a) = v := by
    simp only [read64Mem]
    rw [show (7#64 : BitVec 64) = BitVec.ofNat 64 7 from rfl, store64Mem_at m a v hfit 7 (by omega),
      show (6#64 : BitVec 64) = BitVec.ofNat 64 6 from rfl, store64Mem_at m a v hfit 6 (by omega),
      show (5#64 : BitVec 64) = BitVec.ofNat 64 5 from rfl, store64Mem_at m a v hfit 5 (by omega),
      show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, store64Mem_at m a v hfit 4 (by omega),
      show (3#64 : BitVec 64) = BitVec.ofNat 64 3 from rfl, store64Mem_at m a v hfit 3 (by omega),
      show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl, store64Mem_at m a v hfit 2 (by omega),
      show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, store64Mem_at m a v hfit 1 (by omega),
      show store64Mem m (addr a) v (addr a) = v.extractLsb' (8 * 0) 8 from
        by simpa using store64Mem_at m a v hfit 0 (by omega)]
    have happ : ∀ {n k : Nat} (x : BitVec n) (y : BitVec k), x.append y = x +++ y := fun _ _ => rfl
    simp only [happ]
    apply BitVec.eq_of_getElem_eq
    intro i hi
    simp only [BitVec.getElem_append, BitVec.getElem_extractLsb']
    by_cases h0 : i < 8
    · simp [h0, hi]
    · by_cases h1 : i - 8 < 8
      · simp [h0, h1, show 8 * 1 + (i - 8) = i by omega, hi]
      · by_cases h2 : i - 8 - 8 < 8
        · simp [h0, h1, h2, show 8 * 2 + (i - 8 - 8) = i by omega, hi]
        · by_cases h3 : i - 8 - 8 - 8 < 8
          · simp [h0, h1, h2, h3, show 8 * 3 + (i - 8 - 8 - 8) = i by omega, hi]
          · by_cases h4 : i - 8 - 8 - 8 - 8 < 8
            · simp [h0, h1, h2, h3, h4, show 8 * 4 + (i - 8 - 8 - 8 - 8) = i by omega, hi]
            · by_cases h5 : i - 8 - 8 - 8 - 8 - 8 < 8
              · simp [h0, h1, h2, h3, h4, h5, show 8 * 5 + (i - 8 - 8 - 8 - 8 - 8) = i by omega, hi]
              · by_cases h6 : i - 8 - 8 - 8 - 8 - 8 - 8 < 8
                · simp [h0, h1, h2, h3, h4, h5, h6, show 8 * 6 + (i - 8 - 8 - 8 - 8 - 8 - 8) = i by omega, hi]
                · simp [h0, h1, h2, h3, h4, h5, h6, show 8 * 7 + (i - 8 - 8 - 8 - 8 - 8 - 8 - 8) = i by omega, hi]
  have h1 := congrArg BitVec.toNat hs
  rw [read64Mem_eq_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u64At_lt _ a)] at h1
  exact h1

private theorem img_read2 {base : Addr} {mem : Lantern.Reference.Memory}
    (himg : ∀ i < bytes0.size, mem (base + BitVec.ofNat 64 i) = imgByte i)
    (off : Nat) (hoff : off + 2 ≤ bytes0.size) :
    readValue mem (base + BitVec.ofNat 64 off) 2 = imgHalf off := by
  simp only [readValue, imgHalf]
  rw [BitVec.add_assoc, show BitVec.ofNat 64 off + 1#64 = BitVec.ofNat 64 (off + 1) from by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]]
  rw [himg (off + 1) (by omega), himg off (by omega)]

private theorem img_read4 {base : Addr} {mem : Lantern.Reference.Memory}
    (himg : ∀ i < bytes0.size, mem (base + BitVec.ofNat 64 i) = imgByte i)
    (off : Nat) (hoff : off + 4 ≤ bytes0.size) :
    readValue mem (base + BitVec.ofNat 64 off) 4 = imgWord off := by
  rw [readValue_four]
  simp only [read32Mem, imgWord]
  have h1 : base + BitVec.ofNat 64 off + 1#64 = base + BitVec.ofNat 64 (off + 1) := by
    rw [BitVec.add_assoc, show BitVec.ofNat 64 off + 1#64 = BitVec.ofNat 64 (off + 1) from by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]]
  have h2 : base + BitVec.ofNat 64 off + 2#64 = base + BitVec.ofNat 64 (off + 2) := by
    rw [BitVec.add_assoc, show BitVec.ofNat 64 off + 2#64 = BitVec.ofNat 64 (off + 2) from by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]]
  have h3 : base + BitVec.ofNat 64 off + 3#64 = base + BitVec.ofNat 64 (off + 3) := by
    rw [BitVec.add_assoc, show BitVec.ofNat 64 off + 3#64 = BitVec.ofNat 64 (off + 3) from by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]]
  rw [h3, h2, h1, himg (off + 3) (by omega), himg (off + 2) (by omega),
    himg (off + 1) (by omega), himg off (by omega)]

private theorem fetch_map {canRead : Addr → Nat → Bool}
    (base : Addr) (himgRead : ∀ p, Within base.toNat bytes0.size p → canRead p 1 = true)
    (hwin : RAMWindow base bytes0.size) (off k : Nat) (hk : off + k ≤ bytes0.size) :
    canReadSpan canRead (base + BitVec.ofNat 64 off) k = true := by
  apply canReadSpan_of
  intro j hj
  apply himgRead
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  unfold Within
  have hno := hwin.noWrap
  have hnat : (base + BitVec.ofNat 64 (off + j)).toNat = base.toNat + (off + j) := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off + j < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : base.toNat + (off + j) < 2 ^ 64)]
  rw [hnat]
  omega

private theorem pc_mod2 (base : Addr) (hba : base.toNat % 4 = 0) (hwin : RAMWindow base bytes0.size)
    (off : Nat) (hoff : off < bytes0.size) (heven : off % 2 = 0) :
    (base + BitVec.ofNat 64 off).toNat % 2 = 0 := by
  have hno := hwin.noWrap
  rw [BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : base.toNat + off < 2 ^ 64)]
  omega

private theorem retire_store_8_expanded {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (agree : StateAgrees canRead m s) (board : ScalarBoard m)
    (bytes : Nat) (i : instruction) (src base : Reg) (imm : BitVec 12)
    (win : RAMWindow (s.reg base + imm.signExtend 64) 8)
    (aligned : (s.reg base + imm.signExtend 64).toNat % 8 = 0)
    (hexpand : (executeSupported i).run (setNextPC m (cpuAdvance s bytes).pc) =
      .ok (.ExecuteAs (.Make_instruction_S (.STORE (imm, .Regidx src, .Regidx base, 8))))
        (setNextPC m (cpuAdvance s bytes).pc)) :
    let a := s.reg base + imm.signExtend 64
    let v := s.reg src
    ∃ m', (retireScalar bytes i).run m = .ok true m' ∧
      ScalarBoard m' ∧
      StateAgrees canRead m'
        { s with
          pc := (cpuAdvance s bytes).pc
          mem := fun p =>
            if p = a + 7#64 then v.extractLsb' 56 8
            else if p = a + 6#64 then v.extractLsb' 48 8
            else if p = a + 5#64 then v.extractLsb' 40 8
            else if p = a + 4#64 then v.extractLsb' 32 8
            else if p = a + 3#64 then v.extractLsb' 24 8
            else if p = a + 2#64 then v.extractLsb' 16 8
            else if p = a + 1#64 then v.extractLsb' 8 8
            else if p = a then v.extractLsb' 0 8
            else s.mem p } := by
  intro a v
  let pc := (cpuAdvance s bytes).pc
  let next := setNextPC m pc
  have boardNext := board.of_system (SystemRegistersAgree.setNextPC m pc)
  have regsNext := agree.regs.next pc
  have ramNext := agree.ram.of_mem_eq (after := next) rfl
  obtain ⟨written, hexec, hregs, hram'⟩ :=
    execute_STORE8_RAM next s src base imm boardNext regsNext ramNext win aligned
  refine ⟨setPC written pc, ?_, ?_, ⟨?_, ?_⟩⟩
  · dsimp only [next, pc] at hexec hexpand
    simp only [retireScalar, run_bind, run_get_arch_pc m s agree.regs, run_set_next_pc, ← cpuAdvance_pc]
    simp only [hexpand, run_bind, hexec, run_pure]
    dsimp only [pc]
    rw [run_tick_pc _ (cpuAdvance s bytes).pc (by rw [hregs]; exact lookup_setNextPC m _)]
  · exact (boardNext.of_regs_eq hregs).of_system (SystemRegistersAgree.setPC written pc)
  · exact ⟨((SailData.RegistersAgree.of_regs_eq regsNext hregs).setPC pc).pc,
      ((SailData.RegistersAgree.of_regs_eq regsNext hregs).setPC pc).gprs⟩
  · exact hram'.of_mem_eq rfl

/-! ### Opaque Per-Instruction Step Lemmas (`step_00` .. `step_12`) -/

private theorem step_00 {canRead : Addr → Nat → Bool}
    (m0 : SailMachine) (s0 : CPU) (base : Addr) (a : Args)
    (hfit_e : Fits a.epoch 8) (he_al : a.epoch % 8 = 0)
    (hagree : StateAgrees canRead m0 s0) (hboard : ScalarBoard m0)
    (hwin : RAMWindow base bytes0.size) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < bytes0.size, s0.mem (base + BitVec.ofNat 64 i) = imgByte i)
    (himgRead : ∀ p, Within base.toNat bytes0.size p → canRead p 1 = true)
    (hrw : ∀ p, canRead p 1 = true → RAMWindow p 1)
    (hpc : s0.pc = base + BitVec.ofNat 64 0)
    (ha0 : s0.reg 10#5 = addr a.epoch)
    (hperm_e : ∀ j < 8, canRead (addr a.epoch + BitVec.ofNat 64 j) 1 = true) :
    ∃ m1, stepScalar.run m0 = .ok (some i0) m1 ∧
      ScalarBoard m1 ∧ StateAgrees canRead m1 (cpuStep s0 i0) := by
  have hpc_m2 : s0.pc.toNat % 2 = 0 := by
    rw [hpc]; exact pc_mod2 base hba hwin 0 (by rw [bytes0_size]; omega) (by decide)
  have hwin2 : RAMWindow s0.pc 2 := by
    rw [hpc]; exact hwin.offset (k := 0) (size := 2) (by rw [bytes0_size]; omega)
  have hwin4 : is_aligned_vaddr (.Virtaddr s0.pc) 4 = true → RAMWindow s0.pc 4 := by
    intro _; rw [hpc]; exact hwin.offset (k := 0) (size := 4) (by rw [bytes0_size]; omega)
  have hmap2 : is_aligned_vaddr (.Virtaddr s0.pc) 4 = false → canReadSpan canRead s0.pc 2 = true := by
    intro _; rw [hpc]; exact fetch_map base himgRead hwin 0 2 (by rw [bytes0_size]; omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s0.pc) 4 = true → canReadSpan canRead s0.pc 4 = true := by
    intro _; rw [hpc]; exact fetch_map base himgRead hwin 0 4 (by rw [bytes0_size]; omega)
  have hread2 : readValue s0.mem s0.pc 2 = 0x6110#16 := by
    rw [hpc, img_read2 himg 0 (by rw [bytes0_size]; omega), ih_00]
  have hrvc : isRVC 0x6110#16 = true := by decide
  have hdec := dec_00 m0 hboard
  have hwin_e : RAMWindow (s0.reg 10#5 + (0#12 : BitVec 12).signExtend 64) 8 := by
    rw [ha0]; simp only [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]
    exact ramWindow8_of (by unfold Fits at hfit_e; simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a.epoch < 2 ^ 64)]; omega)
      hrw hperm_e
  have hal_e : (s0.reg 10#5 + (0#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
    rw [ha0]; simp only [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]
    simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit_e; omega : a.epoch < 2 ^ 64), he_al]
  have hspan_e : canReadSpan canRead (s0.reg 10#5 + (0#12 : BitVec 12).signExtend 64) 8 = true := by
    rw [ha0]; simp only [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]
    exact canReadSpan_of 8 hperm_e
  let exp : instruction := .Make_instruction_L (.LOAD (0#12, .Regidx 10#5, .Regidx 12#5, false, 8))
  have hret := retire_gpr_expanded m0 s0 hagree hboard 2 i0 exp 12#5 (read64Mem s0.mem (s0.reg 10#5))
    (by
      unfold executeSupported executeScalar
      simp [exp, creg2reg_idx, zero_extend, Sail.BitVec.zeroExtend])
    (by
      have hbd := hboard.of_system (SystemRegistersAgree.setNextPC m0 (cpuAdvance s0 2).pc)
      have hrg := hagree.regs.next (cpuAdvance s0 2).pc
      have hrm := hagree.ram.of_mem_eq (after := setNextPC m0 (cpuAdvance s0 2).pc) rfl
      have hexec := execute_LOAD8_RAM (setNextPC m0 (cpuAdvance s0 2).pc) s0 10#5 12#5 0#12
        hbd hrg hrm hwin_e hal_e hspan_e
      simpa [exp, show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero] using hexec)
  obtain ⟨m1, hm1, hb1, hag1⟩ := hret
  refine ⟨m1, stepScalar_rvc m0 m1 s0 hagree hboard hpc_m2 hwin2 hwin4 hmap2 hmap4
    0x6110#16 hread2 hrvc i0 hdec hm1, hb1, ?_⟩
  simpa [cpuStep] using hag1

private theorem step_02 {canRead : Addr → Nat → Bool}
    (m1 : SailMachine) (s1 : CPU) (base : Addr)
    (hagree : StateAgrees canRead m1 s1) (hboard : ScalarBoard m1)
    (hwin : RAMWindow base bytes0.size) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < bytes0.size, s1.mem (base + BitVec.ofNat 64 i) = imgByte i)
    (himgRead : ∀ p, Within base.toNat bytes0.size p → canRead p 1 = true)
    (hpc : s1.pc = base + BitVec.ofNat 64 2) :
    ∃ m2, stepScalar.run m1 = .ok (some i2) m2 ∧
      ScalarBoard m2 ∧ StateAgrees canRead m2 (cpuStep s1 i2) := by
  have hpc_m2 : s1.pc.toNat % 2 = 0 := by
    rw [hpc]; exact pc_mod2 base hba hwin 2 (by rw [bytes0_size]; omega) (by decide)
  have hwin4 : RAMWindow s1.pc 4 := by
    rw [hpc]; exact hwin.offset (k := 2) (size := 4) (by rw [bytes0_size]; omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s1.pc) 4 = true → canReadSpan canRead s1.pc 4 = true := by
    intro _; rw [hpc]; exact fetch_map base himgRead hwin 2 4 (by rw [bytes0_size]; omega)
  have hmap2a : is_aligned_vaddr (.Virtaddr s1.pc) 4 = false → canReadSpan canRead s1.pc 2 = true := by
    intro _; rw [hpc]; exact fetch_map base himgRead hwin 2 2 (by rw [bytes0_size]; omega)
  have hmap2b : is_aligned_vaddr (.Virtaddr s1.pc) 4 = false →
      canReadSpan canRead (s1.pc + 2#64) 2 = true := by
    intro _; rw [hpc, BitVec.add_assoc, show BitVec.ofNat 64 2 + 2#64 = BitVec.ofNat 64 4 from rfl]
    exact fetch_map base himgRead hwin 4 2 (by rw [bytes0_size]; omega)
  have hread4 : readValue s1.mem s1.pc 4 = 0x00560693#32 := by
    rw [hpc, img_read4 himg 2 (by rw [bytes0_size]; omega), iw_02]
  have hnotrvc : isRVC (readValue s1.mem s1.pc 2) = false := by
    rw [hpc, img_read2 himg 2 (by rw [bytes0_size]; omega)]; decide
  have hdec := dec_02 m1 hboard
  have hret := retire_gpr m1 s1 hagree hboard 4 i2 13#5 (s1.reg 12#5 + 5#64) (by
    have hrg := hagree.regs.next (cpuAdvance s1 4).pc
    have hexec := exec_ITYPE (setNextPC m1 (cpuAdvance s1 4).pc) s1 hrg 5#12 12#5 13#5 .ADDI
    simpa [i2, show (5#12 : BitVec 12).signExtend 64 = 5#64 from by decide] using hexec)
  obtain ⟨m2, hm2, hb2, hag2⟩ := hret
  refine ⟨m2, stepScalar_base m1 m2 s1 hagree hboard hpc_m2 hwin4 hmap4 hmap2a hmap2b
    0x00560693#32 hread4 hnotrvc i2 hdec hm2, hb2, ?_⟩
  simpa [cpuStep] using hag2

private theorem step_06 {canRead : Addr → Nat → Bool}
    (m2 : SailMachine) (s2 : CPU) (base : Addr)
    (hagree : StateAgrees canRead m2 s2) (hboard : ScalarBoard m2)
    (hwin : RAMWindow base bytes0.size) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < bytes0.size, s2.mem (base + BitVec.ofNat 64 i) = imgByte i)
    (himgRead : ∀ p, Within base.toNat bytes0.size p → canRead p 1 = true)
    (hpc : s2.pc = base + BitVec.ofNat 64 6) :
    ∃ m3, stepScalar.run m2 = .ok (some i6) m3 ∧
      ScalarBoard m3 ∧ StateAgrees canRead m3 (cpuStep s2 i6) := by
  have hpc_m2 : s2.pc.toNat % 2 = 0 := by
    rw [hpc]; exact pc_mod2 base hba hwin 6 (by rw [bytes0_size]; omega) (by decide)
  have hwin4 : RAMWindow s2.pc 4 := by
    rw [hpc]; exact hwin.offset (k := 6) (size := 4) (by rw [bytes0_size]; omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s2.pc) 4 = true → canReadSpan canRead s2.pc 4 = true := by
    intro _; rw [hpc]; exact fetch_map base himgRead hwin 6 4 (by rw [bytes0_size]; omega)
  have hmap2a : is_aligned_vaddr (.Virtaddr s2.pc) 4 = false → canReadSpan canRead s2.pc 2 = true := by
    intro _; rw [hpc]; exact fetch_map base himgRead hwin 6 2 (by rw [bytes0_size]; omega)
  have hmap2b : is_aligned_vaddr (.Virtaddr s2.pc) 4 = false →
      canReadSpan canRead (s2.pc + 2#64) 2 = true := by
    intro _; rw [hpc, BitVec.add_assoc, show BitVec.ofNat 64 6 + 2#64 = BitVec.ofNat 64 8 from rfl]
    exact fetch_map base himgRead hwin 8 2 (by rw [bytes0_size]; omega)
  have hread4 : readValue s2.mem s2.pc 4 = 0x00c6e563#32 := by
    rw [hpc, img_read4 himg 6 (by rw [bytes0_size]; omega), iw_06]
  have hnotrvc : isRVC (readValue s2.mem s2.pc 2) = false := by
    rw [hpc, img_read2 himg 6 (by rw [bytes0_size]; omega)]; decide
  have hdec := dec_06 m2 hboard
  have htgt_m2 : (s2.pc + (10#13 : BitVec 13).signExtend 64).toNat % 2 = 0 := by
    rw [hpc, BitVec.add_assoc,
      show BitVec.ofNat 64 6 + (10#13 : BitVec 13).signExtend 64 = BitVec.ofNat 64 16 from by decide]
    exact pc_mod2 base hba hwin 16 (by rw [bytes0_size]; omega) (by decide)
  have haligned : Sail.BitVec.access (s2.pc + (10#13 : BitVec 13).signExtend 64) 0 = 0#1 := by
    have h0 : (s2.pc + (10#13 : BitVec 13).signExtend 64)[0] = false := by
      simp only [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero, htgt_m2]; rfl
    exact congrArg BitVec.ofBool h0
  have hret := retire_branch m2 s2 hagree hboard 4 i6
    (decide ((s2.reg 13#5).toNat < (s2.reg 12#5).toNat))
    (s2.pc + (10#13 : BitVec 13).signExtend 64) (by
      have hbd := (hboard.of_system (SystemRegistersAgree.setNextPC m2 (cpuAdvance s2 4).pc)).bare
      have hrg := hagree.regs.next (cpuAdvance s2 4).pc
      have hexec := exec_BLTU (setNextPC m2 (cpuAdvance s2 4).pc) s2 hrg hbd 10#13 12#5 13#5 haligned
      simpa [i6] using hexec)
  obtain ⟨m3, hm3, hb3, hag3⟩ := hret
  refine ⟨m3, stepScalar_base m2 m3 s2 hagree hboard hpc_m2 hwin4 hmap4 hmap2a hmap2b
    0x00c6e563#32 hread4 hnotrvc i6 hdec hm3, hb3, ?_⟩
  dsimp only [cpuStep]
  rw [show ((10#13 : BitVec 13).signExtend 64 : BitVec 64) = 10#64 from by decide] at hag3
  by_cases hlt : (s2.reg 13#5).toNat < (s2.reg 12#5).toNat
  · simpa [hlt] using hag3
  · simpa [hlt] using hag3

private theorem step_0a {canRead : Addr → Nat → Bool}
    (m3 : SailMachine) (s3 : CPU) (base : Addr) (a : Args)
    (hfit_o : Fits a.out 8) (ho_al : a.out % 8 = 0)
    (hagree : StateAgrees canRead m3 s3) (hboard : ScalarBoard m3)
    (hwin : RAMWindow base bytes0.size) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < bytes0.size, s3.mem (base + BitVec.ofNat 64 i) = imgByte i)
    (himgRead : ∀ p, Within base.toNat bytes0.size p → canRead p 1 = true)
    (hrw : ∀ p, canRead p 1 = true → RAMWindow p 1)
    (hpc : s3.pc = base + BitVec.ofNat 64 10)
    (ha1 : s3.reg 11#5 = addr a.out)
    (hperm_o : ∀ j < 8, canRead (addr a.out + BitVec.ofNat 64 j) 1 = true) :
    ∃ m4, stepScalar.run m3 = .ok (some ia) m4 ∧
      ScalarBoard m4 ∧ StateAgrees canRead m4 (cpuStep s3 ia) := by
  have hpc_m2 : s3.pc.toNat % 2 = 0 := by
    rw [hpc]; exact pc_mod2 base hba hwin 10 (by rw [bytes0_size]; omega) (by decide)
  have hwin2 : RAMWindow s3.pc 2 := by
    rw [hpc]; exact hwin.offset (k := 10) (size := 2) (by rw [bytes0_size]; omega)
  have hAlignFalse : is_aligned_vaddr (.Virtaddr s3.pc) 4 = false := by
    have hno := hwin.noWrap; rw [bytes0_size] at hno
    rw [hpc, is_aligned_offset_eq base bytes0.size 10 hba hno (by rw [bytes0_size]; omega)]
    decide
  have hwin4 : is_aligned_vaddr (.Virtaddr s3.pc) 4 = true → RAMWindow s3.pc 4 := by
    intro hAlign; rw [hAlignFalse] at hAlign; cases hAlign
  have hmap2 : is_aligned_vaddr (.Virtaddr s3.pc) 4 = false → canReadSpan canRead s3.pc 2 = true := by
    intro _; rw [hpc]; exact fetch_map base himgRead hwin 10 2 (by rw [bytes0_size]; omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s3.pc) 4 = true → canReadSpan canRead s3.pc 4 = true := by
    intro hAlign; rw [hAlignFalse] at hAlign; cases hAlign
  have hread2 : readValue s3.mem s3.pc 2 = 0xe194#16 := by
    rw [hpc, img_read2 himg 10 (by rw [bytes0_size]; omega), ih_0a]
  have hrvc : isRVC 0xe194#16 = true := by decide
  have hdec := dec_0a m3 hboard
  have hwin_o : RAMWindow (s3.reg 11#5 + (0#12 : BitVec 12).signExtend 64) 8 := by
    rw [ha1]; simp only [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]
    exact ramWindow8_of (by unfold Fits at hfit_o; simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a.out < 2 ^ 64)]; omega)
      hrw hperm_o
  have hal_o : (s3.reg 11#5 + (0#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
    rw [ha1]; simp only [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]
    simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit_o; omega : a.out < 2 ^ 64), ho_al]
  obtain ⟨m4, hm4, hb4, hag4⟩ := retire_store_8_expanded m3 s3 hagree hboard 2 ia 13#5 11#5 0#12
    hwin_o hal_o (by
      unfold executeSupported executeScalar
      simp [creg2reg_idx, zero_extend, Sail.BitVec.zeroExtend])
  refine ⟨m4, stepScalar_rvc m3 m4 s3 hagree hboard hpc_m2 hwin2 hwin4 hmap2 hmap4
    0xe194#16 hread2 hrvc ia hdec hm4, hb4, ?_⟩
  rw [cpuStep_ia]
  unfold cpuAdvance store64Mem
  dsimp only at hag4 ⊢
  simpa [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero] using hag4

private theorem step_0c {canRead : Addr → Nat → Bool}
    (m4 : SailMachine) (s4 : CPU) (base : Addr)
    (hagree : StateAgrees canRead m4 s4) (hboard : ScalarBoard m4)
    (hwin : RAMWindow base bytes0.size) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < bytes0.size, s4.mem (base + BitVec.ofNat 64 i) = imgByte i)
    (himgRead : ∀ p, Within base.toNat bytes0.size p → canRead p 1 = true)
    (hpc : s4.pc = base + BitVec.ofNat 64 12) :
    ∃ m5, stepScalar.run m4 = .ok (some ic) m5 ∧
      ScalarBoard m5 ∧ StateAgrees canRead m5 (cpuStep s4 ic) := by
  have hpc_m2 : s4.pc.toNat % 2 = 0 := by
    rw [hpc]; exact pc_mod2 base hba hwin 12 (by rw [bytes0_size]; omega) (by decide)
  have hwin2 : RAMWindow s4.pc 2 := by
    rw [hpc]; exact hwin.offset (k := 12) (size := 2) (by rw [bytes0_size]; omega)
  have hwin4 : is_aligned_vaddr (.Virtaddr s4.pc) 4 = true → RAMWindow s4.pc 4 := by
    intro _; rw [hpc]; exact hwin.offset (k := 12) (size := 4) (by rw [bytes0_size]; omega)
  have hmap2 : is_aligned_vaddr (.Virtaddr s4.pc) 4 = false → canReadSpan canRead s4.pc 2 = true := by
    intro _; rw [hpc]; exact fetch_map base himgRead hwin 12 2 (by rw [bytes0_size]; omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s4.pc) 4 = true → canReadSpan canRead s4.pc 4 = true := by
    intro _; rw [hpc]; exact fetch_map base himgRead hwin 12 4 (by rw [bytes0_size]; omega)
  have hread2 : readValue s4.mem s4.pc 2 = 0x4501#16 := by
    rw [hpc, img_read2 himg 12 (by rw [bytes0_size]; omega), ih_0c]
  have hrvc : isRVC 0x4501#16 = true := by decide
  have hdec := dec_0c m4 hboard
  let exp : instruction := .Make_instruction_I (.ITYPE ((0#6 : BitVec 6).signExtend 12, zreg, .Regidx 10#5, .ADDI))
  have hret := retire_gpr_expanded m4 s4 hagree hboard 2 ic exp 10#5 0#64
    (by simp [executeSupported, executeScalar, exp, sign_extend, Sail.BitVec.signExtend])
    (by
      have hrg := hagree.regs.next (cpuAdvance s4 2).pc
      have hexec := exec_ITYPE (setNextPC m4 (cpuAdvance s4 2).pc) s4 hrg
        ((0#6 : BitVec 6).signExtend 12) 0#5 10#5 .ADDI
      have hzero : s4.reg 0#5 = 0#64 := rfl
      have hz : zreg = .Regidx 0#5 := by simp [zreg, zero_extend, Sail.BitVec.zeroExtend]
      dsimp only [exp]; rw [hz]
      simpa [hzero, show ((0#6 : BitVec 6).signExtend 12).signExtend 64 = 0#64 from by decide] using hexec)
  obtain ⟨m5, hm5, hb5, hag5⟩ := hret
  refine ⟨m5, stepScalar_rvc m4 m5 s4 hagree hboard hpc_m2 hwin2 hwin4 hmap2 hmap4
    0x4501#16 hread2 hrvc ic hdec hm5, hb5, ?_⟩
  simpa [cpuStep] using hag5

private theorem step_ret_at {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (off : Nat)
    (hoff_bound : off + 2 ≤ bytes0.size) (hoff_even : off % 2 = 0)
    (hnot4 : off % 4 ≠ 0) (hw_eq : imgHalf off = 0x8082#16)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hwin : RAMWindow base bytes0.size) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < bytes0.size, s.mem (base + BitVec.ofNat 64 i) = imgByte i)
    (himgRead : ∀ p, Within base.toNat bytes0.size p → canRead p 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off)
    (hra : (s.reg 1#5).toNat % 2 = 0) :
    ∃ m', stepScalar.run m = .ok (some ie) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s ie) := by
  have hpc_m2 : s.pc.toNat % 2 = 0 := by
    rw [hpc]; exact pc_mod2 base hba hwin off (by omega) hoff_even
  have hwin2 : RAMWindow s.pc 2 := by
    rw [hpc]; exact hwin.offset (k := off) (size := 2) hoff_bound
  have hAlignFalse : is_aligned_vaddr (.Virtaddr s.pc) 4 = false := by
    have hno := hwin.noWrap
    rw [hpc, is_aligned_offset_eq base bytes0.size off hba hno (by omega)]
    simp [hnot4]
  have hwin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := by
    intro hAlign; rw [hAlignFalse] at hAlign; cases hAlign
  have hmap2 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := by
    intro _; rw [hpc]; exact fetch_map base himgRead hwin off 2 hoff_bound
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := by
    intro hAlign; rw [hAlignFalse] at hAlign; cases hAlign
  have hread2 : readValue s.mem s.pc 2 = 0x8082#16 := by
    rw [hpc, img_read2 himg off hoff_bound, hw_eq]
  have hrvc : isRVC 0x8082#16 = true := by decide
  have hdec := dec_ret m hboard
  let exp : instruction := .Make_instruction_J (.JALR (0#12, .Regidx 1#5, .Regidx 0#5))
  have hret := retire_jump_expanded m s hagree hboard 2 ie exp (s.reg 1#5)
    (by
      have hz : zreg = .Regidx 0#5 := by simp [zreg, zero_extend, Sail.BitVec.zeroExtend]
      simp [executeSupported, executeScalar, exp, zeros, hz])
    (by
      have hbd := hboard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 2).pc)
      have hrg := hagree.regs.next (cpuAdvance s 2).pc
      exact run_JALR_zero (setNextPC m (cpuAdvance s 2).pc) s hrg hbd 1#5 0#5
        (cpuAdvance s 2).pc (lookup_setNextPC m (cpuAdvance s 2).pc) hra)
  obtain ⟨m', hm', hb', hag'⟩ := hret
  refine ⟨m', stepScalar_rvc m m' s hagree hboard hpc_m2 hwin2 hwin4 hmap2 hmap4
    0x8082#16 hread2 hrvc ie hdec hm', hb', ?_⟩
  simpa [cpuStep] using hag'

private theorem step_10 {canRead : Addr → Nat → Bool}
    (m3 : SailMachine) (s3 : CPU) (base : Addr)
    (hagree : StateAgrees canRead m3 s3) (hboard : ScalarBoard m3)
    (hwin : RAMWindow base bytes0.size) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < bytes0.size, s3.mem (base + BitVec.ofNat 64 i) = imgByte i)
    (himgRead : ∀ p, Within base.toNat bytes0.size p → canRead p 1 = true)
    (hpc : s3.pc = base + BitVec.ofNat 64 16) :
    ∃ m4, stepScalar.run m3 = .ok (some i10) m4 ∧
      ScalarBoard m4 ∧ StateAgrees canRead m4 (cpuStep s3 i10) := by
  have hpc_m2 : s3.pc.toNat % 2 = 0 := by
    rw [hpc]; exact pc_mod2 base hba hwin 16 (by rw [bytes0_size]; omega) (by decide)
  have hwin2 : RAMWindow s3.pc 2 := by
    rw [hpc]; exact hwin.offset (k := 16) (size := 2) (by rw [bytes0_size]; omega)
  have hwin4 : is_aligned_vaddr (.Virtaddr s3.pc) 4 = true → RAMWindow s3.pc 4 := by
    intro _; rw [hpc]; exact hwin.offset (k := 16) (size := 4) (by rw [bytes0_size]; omega)
  have hmap2 : is_aligned_vaddr (.Virtaddr s3.pc) 4 = false → canReadSpan canRead s3.pc 2 = true := by
    intro _; rw [hpc]; exact fetch_map base himgRead hwin 16 2 (by rw [bytes0_size]; omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s3.pc) 4 = true → canReadSpan canRead s3.pc 4 = true := by
    intro _; rw [hpc]; exact fetch_map base himgRead hwin 16 4 (by rw [bytes0_size]; omega)
  have hread2 : readValue s3.mem s3.pc 2 = 0x4511#16 := by
    rw [hpc, img_read2 himg 16 (by rw [bytes0_size]; omega), ih_10]
  have hrvc : isRVC 0x4511#16 = true := by decide
  have hdec := dec_10 m3 hboard
  let exp : instruction := .Make_instruction_I (.ITYPE ((4#6 : BitVec 6).signExtend 12, zreg, .Regidx 10#5, .ADDI))
  have hret := retire_gpr_expanded m3 s3 hagree hboard 2 i10 exp 10#5 4#64
    (by simp [executeSupported, executeScalar, exp, sign_extend, Sail.BitVec.signExtend])
    (by
      have hrg := hagree.regs.next (cpuAdvance s3 2).pc
      have hexec := exec_ITYPE (setNextPC m3 (cpuAdvance s3 2).pc) s3 hrg
        ((4#6 : BitVec 6).signExtend 12) 0#5 10#5 .ADDI
      have hzero : s3.reg 0#5 = 0#64 := rfl
      have hz : zreg = .Regidx 0#5 := by simp [zreg, zero_extend, Sail.BitVec.zeroExtend]
      dsimp only [exp]; rw [hz]
      simpa [hzero, show ((4#6 : BitVec 6).signExtend 12).signExtend 64 = 4#64 from by decide] using hexec)
  obtain ⟨m4, hm4, hb4, hag4⟩ := hret
  refine ⟨m4, stepScalar_rvc m3 m4 s3 hagree hboard hpc_m2 hwin2 hwin4 hmap2 hmap4
    0x4511#16 hread2 hrvc i10 hdec hm4, hb4, ?_⟩
  simpa [cpuStep] using hag4

/-! ### Full Execution Theorem & Contract Proofs -/

private theorem eval_fn (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (noOv : Bool)
    (hno_spec : if noOv = true then u64At m a.epoch + 5 < 2 ^ 64 else ¬(u64At m a.epoch + 5 < 2 ^ 64))
    (hentry : spec.entry m a) (hfix : fixEnv e)
    (hadm : Contract.Admissible (argsList a) (spec.stackBound .riscv64 m a)
      (spec.readable m a) (spec.writable m a) e m) :
    ∃ f evs,
      SailWalk e.canRead e.sail e.cpu f.sail f.cpu evs ∧
      Contract.project e f.cpu evs =
        { status := if noOv = true then Status.OK else Status.INVALID_OVERFLOW
          after := f.cpu.mem
          reads := Contract.dataBytes e false evs
          writes := Contract.dataBytes e true evs
          calls := []
          effects := []
          stack := 0
          steps := if noOv = true then 6 else 5 } ∧
      (noOv = true → ∀ p, f.cpu.mem p =
        store64Mem m (addr a.out) (BitVec.ofNat 64 (u64At m a.epoch + 5)) p) ∧
      (noOv = false → ∀ p, f.cpu.mem p = m p) ∧
      (∀ p, ¬spec.writable m a p → f.cpu.mem p = m p) ∧
      (∀ p ∈ Contract.dataBytes e false evs, spec.readable m a p) ∧
      (∀ p ∈ Contract.dataBytes e true evs, spec.writable m a p) ∧
      Contract.Returned e f ∧
      Contract.dataBytes e false evs =
        ((DataAccess.addresses ⟨false, addr a.epoch, 8⟩).filter
          fun p => !decide (Contract.stack e p) && !decide (Contract.image e p)) ∧
      Contract.dataBytes e true evs =
        (if noOv = true then
          ((DataAccess.addresses ⟨true, addr a.out, 8⟩).filter
            fun p => !decide (Contract.stack e p) && !decide (Contract.image e p))
         else []) := by
  rcases hentry with ⟨he_al, ho_al, hfit_e, hfit_o, _hapart⟩
  rcases hfix with ⟨htb, heoff, hbd, hvw, hpl, himgR, hrw', _hex⟩
  have hboard0 : ScalarBoard e.sail := hbd ▸ hadm.board
  have hview0 : StateAgrees e.canRead e.sail e.cpu := hvw ▸ hadm.view
  obtain ⟨hwin, hba, himg_s0⟩ : RAMWindow e.base bytes0.size ∧ e.base.toNat % 4 = 0 ∧
      ∀ i < bytes0.size, e.cpu.mem (e.base + BitVec.ofNat 64 i) = imgByte i := hpl ▸ hadm.placed
  have himgR' : ∀ p, Within e.base.toNat bytes0.size p → e.canRead p 1 = true := by
    intro p hp; apply himgR ▸ hadm.imageRead; show Within e.base.toNat e.textBytes p; rw [htb]; exact hp
  have hpc0 : e.cpu.pc = e.base + BitVec.ofNat 64 0 := by
    simpa [heoff] using hadm.pc
  have ha0 : e.cpu.reg 10#5 = addr a.epoch := by
    simpa [argsList, addr, Lantern.Reference.addr] using hadm.argRegs 0 (by simp [argsList])
  have ha1 : e.cpu.reg 11#5 = addr a.out := by
    simpa [argsList, addr, Lantern.Reference.addr] using hadm.argRegs 1 (by simp [argsList])
  have hmem0 : ∀ p, e.cpu.mem p = m p := hadm.memory
  have hperm_e : ∀ j < 8, e.canRead (addr a.epoch + BitVec.ofNat 64 j) 1 = true := by
    intro j hj
    apply hadm.readPerm
    rw [addr_add_nat]
    dsimp only [spec, readable, Within, addr, Lantern.Reference.addr]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit_e; omega)]
    omega
  have hperm_o : ∀ j < 8, e.canRead (addr a.out + BitVec.ofNat 64 j) 1 = true := by
    intro j hj
    apply (hadm.writePerm _ _).1
    rw [addr_add_nat]
    dsimp only [spec, writable, Within, addr, Lantern.Reference.addr]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit_o; omega)]
    omega
  -- Step 0 (off 0): c.ld a2, 0(a0)
  obtain ⟨m1, hm1, hb1, hag1⟩ := step_00 e.sail e.cpu e.base a hfit_e he_al hview0 hboard0 hwin hba
    himg_s0 himgR' hrw' hpc0 ha0 hperm_e
  obtain ⟨s1, hs1_eq⟩ : ∃ s1 : CPU, s1 = cpuStep e.cpu i0 := ⟨_, rfl⟩
  rw [← hs1_eq] at hag1
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 2 := by
    rw [hs1_eq, cpuStep_i0, cpuPut, writeRegCpu]; dsimp only [cpuAdvance]
    rw [hpc0, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs1_mem : s1.mem = e.cpu.mem := by rw [hs1_eq, cpuStep_i0, cpuPut_mem, cpuAdvance_mem]
  have hs1_a2 : s1.reg 12#5 = BitVec.ofNat 64 (u64At m a.epoch) := by
    rw [hs1_eq, cpuStep_i0, cpuPut_reg]
    simp [ha0, funext_iff.mpr hmem0, read64Mem_eq_ofNat]
  have hs1_a1 : s1.reg 11#5 = addr a.out := by rw [hs1_eq, cpuStep_i0, cpuPut_reg]; simp [ha1]
  have hs1_ra : s1.reg 1#5 = e.cpu.reg 1#5 := by rw [hs1_eq, cpuStep_i0, cpuPut_reg]; simp
  have hs1_sp : s1.reg 2#5 = e.cpu.reg 2#5 := by rw [hs1_eq, cpuStep_i0, cpuPut_reg]; simp
  have hs1_pres : ∀ r ∈ lp64dPreservedRegs, s1.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; rw [hs1_eq, cpuStep_i0, cpuPut_reg]
    have hne : BitVec.ofNat 5 r ≠ 12#5 := by
      simp [lp64dPreservedRegs] at hr
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    by_cases h0 : BitVec.ofNat 5 r = 0#5
    · simp [h0, CPU.reg]
    · simp [hne, h0, cpuAdvance, CPU.reg]
  -- Step 1 (off 2): addi a3, a2, 5
  obtain ⟨m2, hm2, hb2, hag2⟩ := step_02 m1 s1 e.base hag1 hb1 hwin hba (hs1_mem ▸ himg_s0) himgR' hs1_pc
  obtain ⟨s2, hs2_eq⟩ : ∃ s2 : CPU, s2 = cpuStep s1 i2 := ⟨_, rfl⟩
  rw [← hs2_eq] at hag2
  have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 6 := by
    rw [hs2_eq, cpuStep_i2, cpuPut, writeRegCpu]; dsimp only [cpuAdvance]
    rw [hs1_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs2_mem : s2.mem = e.cpu.mem := by
    rw [hs2_eq, cpuStep_i2, cpuPut_mem, cpuAdvance_mem]; exact hs1_mem
  have hs2_a2 : s2.reg 12#5 = BitVec.ofNat 64 (u64At m a.epoch) := by
    rw [hs2_eq, cpuStep_i2, cpuPut_reg]; simp [hs1_a2]
  have hs2_a3 : s2.reg 13#5 = BitVec.ofNat 64 (u64At m a.epoch) + 5#64 := by
    rw [hs2_eq, cpuStep_i2, cpuPut_reg]; simp [hs1_a2]
  have hs2_a1 : s2.reg 11#5 = addr a.out := by
    rw [hs2_eq, cpuStep_i2, cpuPut_reg]; simp [hs1_a1]
  have hs2_ra : s2.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs2_eq, cpuStep_i2, cpuPut_reg]; simp [hs1_ra]
  have hs2_sp : s2.reg 2#5 = e.cpu.reg 2#5 := by
    rw [hs2_eq, cpuStep_i2, cpuPut_reg]; simp [hs1_sp]
  have hs2_pres : ∀ r ∈ lp64dPreservedRegs, s2.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; rw [hs2_eq, cpuStep_i2, cpuPut_reg]
    have hne : BitVec.ofNat 5 r ≠ 13#5 := by
      simp [lp64dPreservedRegs] at hr
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    by_cases h0 : BitVec.ofNat 5 r = 0#5
    · simp [h0, CPU.reg]
    · simp [hne, h0]; exact hs1_pres r hr
  -- Step 2 (off 6): bltu a3, a2, +10
  obtain ⟨m3, hm3, hb3, hag3⟩ := step_06 m2 s2 e.base hag2 hb2 hwin hba (hs2_mem ▸ himg_s0) himgR' hs2_pc
  obtain ⟨s3, hs3_eq⟩ : ∃ s3 : CPU, s3 = cpuStep s2 i6 := ⟨_, rfl⟩
  rw [← hs3_eq] at hag3
  have hs3_mem : s3.mem = e.cpu.mem := by rw [hs3_eq, cpuStep_i6]; exact hs2_mem
  have hs3_a1 : s3.reg 11#5 = addr a.out := by rw [hs3_eq, cpuStep_i6]; exact hs2_a1
  have hs3_a2 : s3.reg 12#5 = BitVec.ofNat 64 (u64At m a.epoch) := by
    rw [hs3_eq, cpuStep_i6]; exact hs2_a2
  have hs3_a3 : s3.reg 13#5 = BitVec.ofNat 64 (u64At m a.epoch) + 5#64 := by
    rw [hs3_eq, cpuStep_i6]; exact hs2_a3
  have hs3_ra : s3.reg 1#5 = e.cpu.reg 1#5 := by rw [hs3_eq, cpuStep_i6]; exact hs2_ra
  have hs3_sp : s3.reg 2#5 = e.cpu.reg 2#5 := by rw [hs3_eq, cpuStep_i6]; exact hs2_sp
  have hs3_pres : ∀ r ∈ lp64dPreservedRegs, s3.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) :=
    fun r hr => by rw [hs3_eq, cpuStep_i6]; exact hs2_pres r hr
  have hlt_ep := u64At_lt m a.epoch
  cases noOv
  · simp only [Bool.false_eq_true, ↓reduceIte] at hno_spec
    have hbr : (s2.reg 13#5).toNat < (s2.reg 12#5).toNat := by
      rw [hs2_a3, hs2_a2, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hlt_ep, Nat.mod_eq_of_lt (by decide : 5 < 2 ^ 64)]
      have hmod : (u64At m a.epoch + 5) % 2 ^ 64 = u64At m a.epoch + 5 - 2 ^ 64 := by
        have : u64At m a.epoch + 5 < 2 * 2 ^ 64 := by omega
        omega
      rw [hmod]; omega
    have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 16 := by
      rw [hs3_eq, cpuStep_i6]; dsimp only
      rw [ite_eq_left hbr, hs2_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    -- Step 3 (off 16): c.li a0, 4
    obtain ⟨m4, hm4, hb4, hag4⟩ := step_10 m3 s3 e.base hag3 hb3 hwin hba (hs3_mem ▸ himg_s0) himgR' hs3_pc
    obtain ⟨s4, hs4_eq⟩ : ∃ s4 : CPU, s4 = cpuStep s3 i10 := ⟨_, rfl⟩
    rw [← hs4_eq] at hag4
    have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 18 := by
      rw [hs4_eq, cpuStep_i10, cpuPut, writeRegCpu]; dsimp only [cpuAdvance]
      rw [hs3_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    have hs4_mem : s4.mem = e.cpu.mem := by
      rw [hs4_eq, cpuStep_i10, cpuPut_mem, cpuAdvance_mem]; exact hs3_mem
    have hs4_a0 : s4.reg 10#5 = 4#64 := by rw [hs4_eq, cpuStep_i10, cpuPut_reg]; simp
    have hs4_ra : s4.reg 1#5 = e.cpu.reg 1#5 := by rw [hs4_eq, cpuStep_i10, cpuPut_reg]; simp [hs3_ra]
    have hs4_sp : s4.reg 2#5 = e.cpu.reg 2#5 := by rw [hs4_eq, cpuStep_i10, cpuPut_reg]; simp [hs3_sp]
    have hs4_pres : ∀ r ∈ lp64dPreservedRegs, s4.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; rw [hs4_eq, cpuStep_i10, cpuPut_reg]
      have hne : BitVec.ofNat 5 r ≠ 10#5 := by
        simp [lp64dPreservedRegs] at hr
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      by_cases h0 : BitVec.ofNat 5 r = 0#5
      · simp [h0, CPU.reg]
      · simp [hne, h0]; exact hs3_pres r hr
    -- Step 4 (off 18): c.jr ra
    have hra_even : (s4.reg 1#5).toNat % 2 = 0 := by rw [hs4_ra]; exact hadm.raEven
    obtain ⟨m5, hm5, hb5, hag5⟩ := step_ret_at m4 s4 e.base 18 (by rw [bytes0_size]; omega)
      (by decide) (by decide) ih_12 hag4 hb4 hwin hba (hs4_mem ▸ himg_s0) himgR' hs4_pc hra_even
    obtain ⟨s5, hs5_eq⟩ : ∃ s5 : CPU, s5 = cpuStep s4 ie := ⟨_, rfl⟩
    rw [← hs5_eq] at hag5
    let evs : List Event :=
      [⟨e.cpu.pc, e.cpu.reg 2#5, dataAccessesAt e.cpu i0, none⟩,
       ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 i2, none⟩,
       ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 i6, none⟩,
       ⟨s3.pc, s3.reg 2#5, dataAccessesAt s3 i10, none⟩,
       ⟨s4.pc, s4.reg 2#5, dataAccessesAt s4 ie, none⟩]
    have hwalk : SailWalk e.canRead e.sail e.cpu m5 s5 evs :=
      .step (by intro h; simp [i0, ie] at h) hm1 hs1_eq hag1
        (.step (by intro h; simp [i2, ie] at h) hm2 hs2_eq hag2
          (.step (by intro h; simp [i6, ie] at h) hm3 hs3_eq hag3
            (.step (by intro h; simp [i10, ie] at h) hm4 hs4_eq hag4
              (.last rfl hm5 hs5_eq hag5))))
    have hreads_eq : Contract.dataBytes e false evs =
        ((DataAccess.addresses ⟨false, addr a.epoch, 8⟩).filter
          fun p => !decide (Contract.stack e p) && !decide (Contract.image e p)) := by
      unfold Contract.dataBytes
      simp [evs, dataAccessesAt, ha0]
    have hwrites_nil : Contract.dataBytes e true evs = [] := by
      unfold Contract.dataBytes
      simp [evs, dataAccessesAt]
    have hreads : ∀ p ∈ Contract.dataBytes e false evs, spec.readable m a p := by
      intro p hp; rw [hreads_eq, List.mem_filter] at hp
      simp [DataAccess.addresses] at hp
      rcases hp.1 with ⟨j, hj, rfl⟩
      exact within_of_add hfit_e hj
    have hstatus : (s5.reg 10#5).toNat = 4 := by
      rw [hs5_eq, cpuStep_ie]; change (s4.reg 10#5).toNat = 4; rw [hs4_a0]; rfl
    have hcalls : Contract.calls e evs = [] := by simp [Contract.calls, evs]
    have hstk : Contract.stackUse e evs = 0 := by
      simp [Contract.stackUse, evs, hs1_sp, hs2_sp, hs3_sp, hs4_sp]
      have hlt := (e.cpu.reg 2#5).isLt; omega
    have hproj : Contract.project e s5 evs =
        { status := Status.INVALID_OVERFLOW
          after := s5.mem
          reads := Contract.dataBytes e false evs
          writes := Contract.dataBytes e true evs
          calls := []
          effects := []
          stack := 0
          steps := 5 } := by
      unfold Contract.project
      rw [show (s5.reg 10).toNat = Status.INVALID_OVERFLOW from hstatus, hcalls, hstk]
      rfl
    have hmem_final : ∀ p, s5.mem p = m p := by
      intro p; rw [hs5_eq, cpuStep_ie]; exact (hs4_mem ▸ hmem0 p)
    have hret : Contract.Returned e ⟨m5, s5⟩ := by
      refine ⟨?_, ?_⟩
      · rw [hs5_eq, cpuStep_ie]; exact hs4_ra
      · intro r hr; rw [hs5_eq, cpuStep_ie]; exact hs4_pres r hr
    refine ⟨⟨m5, s5⟩, evs, hwalk, hproj, fun hneg => by simp at hneg, fun _ => hmem_final,
      fun p _ => hmem_final p, hreads, fun p hp => by rw [hwrites_nil] at hp; simp at hp,
      hret, hreads_eq, by simp [hwrites_nil]⟩
  · simp only [↓reduceIte] at hno_spec
    have hbr : ¬((s2.reg 13#5).toNat < (s2.reg 12#5).toNat) := by
      rw [hs2_a3, hs2_a2, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hlt_ep, Nat.mod_eq_of_lt (by decide : 5 < 2 ^ 64),
        Nat.mod_eq_of_lt hno_spec]
      omega
    have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 10 := by
      rw [hs3_eq, cpuStep_i6]; dsimp only
      rw [ite_eq_right hbr]; dsimp only [cpuAdvance]; rw [hs2_pc, BitVec.add_assoc]
      exact congrArg (e.base + ·) (by decide)
    have hval_eq : BitVec.ofNat 64 (u64At m a.epoch) + 5#64 = BitVec.ofNat 64 (u64At m a.epoch + 5) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hlt_ep, Nat.mod_eq_of_lt (by decide : 5 < 2 ^ 64),
        Nat.mod_eq_of_lt hno_spec, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hno_spec]
    have hs3_a3' : s3.reg 13#5 = BitVec.ofNat 64 (u64At m a.epoch + 5) := by
      rw [hs3_a3, hval_eq]
    -- Step 3 (off 10): c.sd a3, 0(a1)
    have hs3_img : ∀ i < bytes0.size, s3.mem (e.base + BitVec.ofNat 64 i) = imgByte i :=
      hs3_mem ▸ himg_s0
    obtain ⟨m4, hm4, hb4, hag4⟩ := step_0a m3 s3 e.base a hfit_o ho_al hag3 hb3 hwin hba
      hs3_img himgR' hrw' hs3_pc hs3_a1 hperm_o
    obtain ⟨s4, hs4_eq⟩ : ∃ s4 : CPU, s4 = cpuStep s3 ia := ⟨_, rfl⟩
    rw [← hs4_eq] at hag4
    have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 12 := by
      rw [hs4_eq, cpuStep_ia]; dsimp only [cpuAdvance]
      rw [hs3_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    have hs4_mem : ∀ p, s4.mem p =
        store64Mem m (addr a.out) (BitVec.ofNat 64 (u64At m a.epoch + 5)) p := by
      intro p
      rw [hs4_eq, cpuStep_ia]; dsimp only
      rw [hs3_a1, hs3_a3']
      simp only [store64Mem, hs3_mem, hmem0 p]
    have hapart_code : ∀ q, Within a.out 8 q → ¬Within e.base.toNat bytes0.size q := by
      intro q hq hc
      apply hadm.dataApart q hq
      show Within e.base.toNat e.textBytes q
      rw [htb]; exact hc
    have hs4_img : ∀ i < bytes0.size, s4.mem (e.base + BitVec.ofNat 64 i) = imgByte i := by
      intro i hi
      rw [hs4_mem]
      have hnw : ¬Within a.out 8 (e.base + BitVec.ofNat 64 i) := by
        intro hw
        apply hapart_code _ hw
        unfold Within
        have hno := hwin.noWrap
        have hi20 : i < 20 := by rw [bytes0_size] at hi; exact hi
        rw [bytes0_size] at hno
        have hnat : (e.base + BitVec.ofNat 64 i).toNat = e.base.toNat + i := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : e.base.toNat + i < 2 ^ 64)]
        rw [hnat]
        exact ⟨Nat.le_add_right _ _, by omega⟩
      rw [store64Mem_outside m a.out _ _ hfit_o hnw, ← hmem0]
      exact himg_s0 i hi
    have hs4_ra : s4.reg 1#5 = e.cpu.reg 1#5 := by rw [hs4_eq, cpuStep_ia_reg]; exact hs3_ra
    have hs4_sp : s4.reg 2#5 = e.cpu.reg 2#5 := by rw [hs4_eq, cpuStep_ia_reg]; exact hs3_sp
    have hs4_pres : ∀ r ∈ lp64dPreservedRegs, s4.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) :=
      fun r hr => by rw [hs4_eq, cpuStep_ia_reg]; exact hs3_pres r hr
    -- Step 4 (off 12): c.li a0, 0
    obtain ⟨m5, hm5, hb5, hag5⟩ := step_0c m4 s4 e.base hag4 hb4 hwin hba hs4_img himgR' hs4_pc
    obtain ⟨s5, hs5_eq⟩ : ∃ s5 : CPU, s5 = cpuStep s4 ic := ⟨_, rfl⟩
    rw [← hs5_eq] at hag5
    have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 14 := by
      rw [hs5_eq, cpuStep_ic, cpuPut, writeRegCpu]; dsimp only [cpuAdvance]
      rw [hs4_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    have hs5_mem : s5.mem = s4.mem := by rw [hs5_eq, cpuStep_ic, cpuPut_mem, cpuAdvance_mem]
    have hs5_a0 : s5.reg 10#5 = 0#64 := by rw [hs5_eq, cpuStep_ic, cpuPut_reg]; simp
    have hs5_ra : s5.reg 1#5 = e.cpu.reg 1#5 := by rw [hs5_eq, cpuStep_ic, cpuPut_reg]; simp [hs4_ra]
    have hs5_sp : s5.reg 2#5 = e.cpu.reg 2#5 := by rw [hs5_eq, cpuStep_ic, cpuPut_reg]; simp [hs4_sp]
    have hs5_pres : ∀ r ∈ lp64dPreservedRegs, s5.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; rw [hs5_eq, cpuStep_ic, cpuPut_reg]
      have hne : BitVec.ofNat 5 r ≠ 10#5 := by
        simp [lp64dPreservedRegs] at hr
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      by_cases h0 : BitVec.ofNat 5 r = 0#5
      · simp [h0, CPU.reg]
      · simp [hne, h0]; exact hs4_pres r hr
    -- Step 5 (off 14): c.jr ra
    have hra_even : (s5.reg 1#5).toNat % 2 = 0 := by rw [hs5_ra]; exact hadm.raEven
    obtain ⟨m6, hm6, hb6, hag6⟩ := step_ret_at m5 s5 e.base 14 (by rw [bytes0_size]; omega)
      (by decide) (by decide) ih_0e hag5 hb5 hwin hba (hs5_mem ▸ hs4_img) himgR' hs5_pc hra_even
    obtain ⟨s6, hs6_eq⟩ : ∃ s6 : CPU, s6 = cpuStep s5 ie := ⟨_, rfl⟩
    rw [← hs6_eq] at hag6
    let evs : List Event :=
      [⟨e.cpu.pc, e.cpu.reg 2#5, dataAccessesAt e.cpu i0, none⟩,
       ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 i2, none⟩,
       ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 i6, none⟩,
       ⟨s3.pc, s3.reg 2#5, dataAccessesAt s3 ia, none⟩,
       ⟨s4.pc, s4.reg 2#5, dataAccessesAt s4 ic, none⟩,
       ⟨s5.pc, s5.reg 2#5, dataAccessesAt s5 ie, none⟩]
    have hwalk : SailWalk e.canRead e.sail e.cpu m6 s6 evs :=
      .step (by intro h; simp [i0, ie] at h) hm1 hs1_eq hag1
        (.step (by intro h; simp [i2, ie] at h) hm2 hs2_eq hag2
          (.step (by intro h; simp [i6, ie] at h) hm3 hs3_eq hag3
            (.step (by intro h; simp [ia, ie] at h) hm4 hs4_eq hag4
              (.step (by intro h; simp [ic, ie] at h) hm5 hs5_eq hag5
                (.last rfl hm6 hs6_eq hag6)))))
    have hreads_eq : Contract.dataBytes e false evs =
        ((DataAccess.addresses ⟨false, addr a.epoch, 8⟩).filter
          fun p => !decide (Contract.stack e p) && !decide (Contract.image e p)) := by
      unfold Contract.dataBytes
      simp [evs, dataAccessesAt, ha0, hs3_a1]
    have hwrites_eq : Contract.dataBytes e true evs =
        ((DataAccess.addresses ⟨true, addr a.out, 8⟩).filter
          fun p => !decide (Contract.stack e p) && !decide (Contract.image e p)) := by
      unfold Contract.dataBytes
      simp [evs, dataAccessesAt, ha0, hs3_a1]
    have hreads : ∀ p ∈ Contract.dataBytes e false evs, spec.readable m a p := by
      intro p hp; rw [hreads_eq, List.mem_filter] at hp
      simp [DataAccess.addresses] at hp
      rcases hp.1 with ⟨j, hj, rfl⟩
      exact within_of_add hfit_e hj
    have hwrites : ∀ p ∈ Contract.dataBytes e true evs, spec.writable m a p := by
      intro p hp; rw [hwrites_eq, List.mem_filter] at hp
      simp [DataAccess.addresses] at hp
      rcases hp.1 with ⟨j, hj, rfl⟩
      exact within_of_add hfit_o hj
    have hstatus : (s6.reg 10#5).toNat = 0 := by
      rw [hs6_eq, cpuStep_ie]; change (s5.reg 10#5).toNat = 0; rw [hs5_a0]; rfl
    have hcalls : Contract.calls e evs = [] := by simp [Contract.calls, evs]
    have hstk : Contract.stackUse e evs = 0 := by
      simp [Contract.stackUse, evs, hs1_sp, hs2_sp, hs3_sp, hs4_sp, hs5_sp]
      have hlt := (e.cpu.reg 2#5).isLt; omega
    have hproj : Contract.project e s6 evs =
        { status := Status.OK
          after := s6.mem
          reads := Contract.dataBytes e false evs
          writes := Contract.dataBytes e true evs
          calls := []
          effects := []
          stack := 0
          steps := 6 } := by
      unfold Contract.project
      rw [show (s6.reg 10).toNat = Status.OK from hstatus, hcalls, hstk]
      rfl
    have hmem_final : ∀ p, s6.mem p =
        store64Mem m (addr a.out) (BitVec.ofNat 64 (u64At m a.epoch + 5)) p := by
      intro p; rw [hs6_eq, cpuStep_ie]; exact (hs5_mem ▸ hs4_mem p)
    have hunchanged : ∀ p, ¬spec.writable m a p → s6.mem p = m p := by
      intro p hnw; rw [hmem_final p, store64Mem_outside m a.out _ p hfit_o hnw]
    have hret : Contract.Returned e ⟨m6, s6⟩ := by
      refine ⟨?_, ?_⟩
      · rw [hs6_eq, cpuStep_ie]; exact hs5_ra
      · intro r hr; rw [hs6_eq, cpuStep_ie]; exact hs5_pres r hr
    refine ⟨⟨m6, s6⟩, evs, hwalk, hproj, fun _ => hmem_final, fun hneg => by simp at hneg,
      hunchanged, hreads, hwrites, hret, hreads_eq, by simpa using hwrites_eq⟩

theorem equal : spec.Equal .riscv64 stepBound machine := by
  intro (e : Contract.Env) m a hent ⟨hfix, hadm⟩
  have hfit_o : Fits a.out 8 := hent.2.2.2.1
  by_cases hno : u64At m a.epoch + 5 < 2 ^ 64
  · obtain ⟨f, evs, hwalk, hproj, hmem_ok, _, hunchanged, hreads, hwrites, hret, _, _⟩ :=
      eval_fn e m a true (by simp [hno]) hent hfix hadm
    have hwalk_exec : e.execRun e.sail e.cpu f.sail f.cpu evs := by
      rw [hfix.2.2.2.2.2.2.2]; exact hwalk
    refine ⟨⟨f, Contract.project e f.cpu evs, ⟨evs, hwalk_exec, rfl⟩⟩, ?_⟩
    rintro f' run ⟨evs', hwalk', rfl⟩
    have hwalk'' : e.execRun e.sail e.cpu f'.sail f'.cpu evs' := hwalk'
    rw [hfix.2.2.2.2.2.2.2] at hwalk''
    obtain ⟨hm_eq, hs_eq, rfl⟩ := SailWalk.unique hwalk hwalk''
    have hf_eq : f' = f := by cases f'; cases f; cases hm_eq; cases hs_eq; rfl
    subst hf_eq
    rw [hproj]
    refine ⟨?_, hret⟩
    refine
      { result := by
          dsimp only [spec]
          rw [result_no_overflow hno]
          refine ⟨rfl, hno, ?_⟩
          have hm : f'.cpu.mem = store64Mem m (addr a.out) (BitVec.ofNat 64 (u64At m a.epoch + 5)) := by
            funext p; exact hmem_ok rfl p
          rw [hm, u64At_store64Mem m a.out _ hfit_o, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hno]
        writes := fun p hp => Or.inl (hwrites p hp)
        reads := fun p hp => Or.inl (hreads p hp)
        unchanged := fun p hnw _ _ => hunchanged p hnw
        rollback := fun hst _ _ => absurd rfl hst
        noFailedEffects := fun hst => absurd rfl hst
        calls := fun c hc => by simp at hc
        stack := Nat.zero_le _
        steps := by dsimp only [stepBound]; decide
        effects := rfl }
  · obtain ⟨f, evs, hwalk, hproj, _, _, hunchanged, hreads, hwrites, hret, _, _⟩ :=
      eval_fn e m a false (by simp [hno]) hent hfix hadm
    have hwalk_exec : e.execRun e.sail e.cpu f.sail f.cpu evs := by
      rw [hfix.2.2.2.2.2.2.2]; exact hwalk
    refine ⟨⟨f, Contract.project e f.cpu evs, ⟨evs, hwalk_exec, rfl⟩⟩, ?_⟩
    rintro f' run ⟨evs', hwalk', rfl⟩
    have hwalk'' : e.execRun e.sail e.cpu f'.sail f'.cpu evs' := hwalk'
    rw [hfix.2.2.2.2.2.2.2] at hwalk''
    obtain ⟨hm_eq, hs_eq, rfl⟩ := SailWalk.unique hwalk hwalk''
    have hf_eq : f' = f := by cases f'; cases f; cases hm_eq; cases hs_eq; rfl
    subst hf_eq
    rw [hproj]
    refine ⟨?_, hret⟩
    refine
      { result := by
          dsimp only [spec]
          rw [result_overflow (by omega)]
          rfl
        writes := fun p hp => Or.inl (hwrites p hp)
        reads := fun p hp => Or.inl (hreads p hp)
        unchanged := fun p hnw _ _ => hunchanged p hnw
        rollback := fun _ _ hst => False.elim hst
        noFailedEffects := fun _ => rfl
        calls := fun c hc => by simp at hc
        stack := Nat.zero_le _
        steps := by dsimp only [stepBound]; decide
        effects := rfl }

theorem publicTrace : spec.PublicTrace machine := by
  intro (e₁ : Contract.Env) (e₂ : Contract.Env) m₁ m₂ a f₁ f₂ r₁ r₂
    hent₁ hent₂ ⟨hfix₁, hadm₁⟩ ⟨hfix₂, hadm₂⟩ hpub hagree hex₁ hex₂
  have hfit_e : Fits a.epoch 8 := hent₁.2.2.1
  unfold Fits at hfit_e
  have heq_ep : u64At m₁ a.epoch = u64At m₂ a.epoch := by
    have hm : ∀ i < 8, m₁ (addr (a.epoch + i)) = m₂ (addr (a.epoch + i)) := by
      intro i hi
      have hr : spec.readable m₁ a (addr (a.epoch + i)) := by
        simp [spec, readable, Within, addr, Nat.mod_eq_of_lt (by omega : a.epoch + i < 2 ^ 64)]
        omega
      exact hagree _ hr (fun h => h)
    have hm0 : m₁ (addr a.epoch) = m₂ (addr a.epoch) := by simpa using hm 0 (by omega)
    simp only [u64At, readLE, byteAt]
    rw [show a.epoch + 1 + 1 = a.epoch + 2 from rfl,
      show a.epoch + 2 + 1 = a.epoch + 3 from rfl,
      show a.epoch + 3 + 1 = a.epoch + 4 from rfl,
      show a.epoch + 4 + 1 = a.epoch + 5 from rfl,
      show a.epoch + 5 + 1 = a.epoch + 6 from rfl,
      show a.epoch + 6 + 1 = a.epoch + 7 from rfl,
      hm0, hm 1 (by omega), hm 2 (by omega), hm 3 (by omega),
      hm 4 (by omega), hm 5 (by omega), hm 6 (by omega), hm 7 (by omega)]
  rcases hex₁ with ⟨evs₁', hw₁', rfl⟩
  rcases hex₂ with ⟨evs₂', hw₂', rfl⟩
  rw [hfix₁.2.2.2.2.2.2.2] at hw₁'
  rw [hfix₂.2.2.2.2.2.2.2] at hw₂'
  obtain ⟨hbase, htb, _, hbound, _, _, hsp, _⟩ := hpub
  have hstk_eq : ∀ p, Contract.stack e₁ p ↔ Contract.stack e₂ p := by
    intro p; simp only [Contract.stack, hsp, hbound]
  have himg_eq : ∀ p, Contract.image e₁ p ↔ Contract.image e₂ p := by
    intro p; simp only [Contract.image, hbase, htb]
  have hfilt_eq : ∀ p,
      (!decide (Contract.stack e₁ p) && !decide (Contract.image e₁ p)) =
      (!decide (Contract.stack e₂ p) && !decide (Contract.image e₂ p)) := by
    intro p
    by_cases hs : Contract.stack e₁ p <;> by_cases hi : Contract.image e₁ p
    · have hs2 : Contract.stack e₂ p := (hstk_eq p).mp hs
      have hi2 : Contract.image e₂ p := (himg_eq p).mp hi
      simp [hs, hi, hs2, hi2]
    · have hs2 : Contract.stack e₂ p := (hstk_eq p).mp hs
      have hi2 : ¬Contract.image e₂ p := fun h => hi ((himg_eq p).mpr h)
      simp [hs, hi, hs2, hi2]
    · have hs2 : ¬Contract.stack e₂ p := fun h => hs ((hstk_eq p).mpr h)
      have hi2 : Contract.image e₂ p := (himg_eq p).mp hi
      simp [hs, hi, hs2, hi2]
    · have hs2 : ¬Contract.stack e₂ p := fun h => hs ((hstk_eq p).mpr h)
      have hi2 : ¬Contract.image e₂ p := fun h => hi ((himg_eq p).mpr h)
      simp [hs, hi, hs2, hi2]
  by_cases hno : u64At m₁ a.epoch + 5 < 2 ^ 64
  · have hno2 : u64At m₂ a.epoch + 5 < 2 ^ 64 := by rw [← heq_ep]; exact hno
    obtain ⟨f₁', evs₁, hwalk₁, hproj₁, _, _, _, _, _, _, hreads₁, hwrites₁⟩ :=
      eval_fn e₁ m₁ a true (by simp [hno]) hent₁ hfix₁ hadm₁
    obtain ⟨f₂', evs₂, hwalk₂, hproj₂, _, _, _, _, _, _, hreads₂, hwrites₂⟩ :=
      eval_fn e₂ m₂ a true (by simp [hno2]) hent₂ hfix₂ hadm₂
    obtain ⟨hm₁, hs₁, rfl⟩ := SailWalk.unique hwalk₁ hw₁'
    obtain ⟨hm₂, hs₂, rfl⟩ := SailWalk.unique hwalk₂ hw₂'
    have hf₁ : f₁ = f₁' := by cases f₁; cases f₁'; cases hm₁; cases hs₁; rfl
    have hf₂ : f₂ = f₂' := by cases f₂; cases f₂'; cases hm₂; cases hs₂; rfl
    subst hf₁; subst hf₂
    rw [hproj₁, hproj₂]
    dsimp only
    refine ⟨?_, ?_, rfl, rfl, rfl⟩
    · rw [hreads₁, hreads₂]; simp only [hfilt_eq]
    · rw [hwrites₁, hwrites₂]; simp only [hfilt_eq]
  · have hno2 : ¬(u64At m₂ a.epoch + 5 < 2 ^ 64) := by rw [← heq_ep]; exact hno
    obtain ⟨f₁', evs₁, hwalk₁, hproj₁, _, _, _, _, _, _, hreads₁, hwrites₁⟩ :=
      eval_fn e₁ m₁ a false (by simp [hno]) hent₁ hfix₁ hadm₁
    obtain ⟨f₂', evs₂, hwalk₂, hproj₂, _, _, _, _, _, _, hreads₂, hwrites₂⟩ :=
      eval_fn e₂ m₂ a false (by simp [hno2]) hent₂ hfix₂ hadm₂
    obtain ⟨hm₁, hs₁, rfl⟩ := SailWalk.unique hwalk₁ hw₁'
    obtain ⟨hm₂, hs₂, rfl⟩ := SailWalk.unique hwalk₂ hw₂'
    have hf₁ : f₁ = f₁' := by cases f₁; cases f₁'; cases hm₁; cases hs₁; rfl
    have hf₂ : f₂ = f₂' := by cases f₂; cases f₂'; cases hm₂; cases hs₂; rfl
    subst hf₁; subst hf₂
    rw [hproj₁, hproj₂]
    dsimp only
    refine ⟨?_, ?_, rfl, rfl, rfl⟩
    · rw [hreads₁, hreads₂]; simp only [hfilt_eq]
    · rw [hwrites₁, hwrites₂]; simp only [hfilt_eq]

private def nvBase : Addr := 0x80001000#64
private def nvSp : Addr := 0x80010000#64
private def nvRa : Addr := 0x80008000#64
private def nvArgs : Args := ⟨.mainnet, 0x80020000, 0x80020100⟩

private def nvCanRead : Addr → Nat → Bool := fun p n =>
  if n == 1 then
    decide ((0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001014) ∨
            (0x80020000 ≤ p.toNat ∧ p.toNat < 0x80020008) ∨
            (0x80020100 ≤ p.toNat ∧ p.toNat < 0x80020108))
  else false

private def nvCanWrite : Addr → Nat → Bool := fun p n =>
  if n == 1 then decide (0x80020100 ≤ p.toNat ∧ p.toNat < 0x80020108)
  else false

private def nvMem : Lantern.Reference.Memory := fun p =>
  if 0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001014 then imgByte (p.toNat - 0x80001000)
  else 0#8

private def nvCpu : CPU :=
  { pc := nvBase
    regs := fun r =>
      if r = 1#5 then nvRa
      else if r = 2#5 then nvSp
      else if r = 10#5 then addr nvArgs.epoch
      else if r = 11#5 then addr nvArgs.out
      else 0#64
    mem := nvMem }

private def nvAddrs : List Nat :=
  (List.range 20).map (0x80001000 + ·) ++
  (List.range 8).map (0x80020000 + ·) ++
  (List.range 8).map (0x80020100 + ·)

private def nvMemMap : Std.ExtHashMap Nat (BitVec 8) :=
  Std.ExtHashMap.ofList (nvAddrs.map fun q => (q, nvMem (BitVec.ofNat 64 q)))

private def nvSail : SailMachine :=
  scalarStateInit nvCpu.pc nvCpu.reg nvMemMap

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  have hboard : ScalarBoard nvSail := scalarStateInit_board nvCpu.pc nvCpu.reg nvMemMap
  have hregs : RegistersAgree nvSail nvCpu := scalarStateInit_regsAgree nvCpu nvMemMap
  have hnodup : nvAddrs.Pairwise (fun x y => (x == y) = false) := by decide
  have hram : RAMAgrees nvCanRead nvCpu.mem nvSail := by
    intro p hp
    have hp' : (0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001014) ∨
        (0x80020000 ≤ p.toNat ∧ p.toNat < 0x80020008) ∨
        (0x80020100 ≤ p.toNat ∧ p.toNat < 0x80020108) := by
      simpa [nvCanRead] using hp
    have hmem_in : p.toNat ∈ nvAddrs := by
      simp only [nvAddrs, List.mem_append, List.mem_map, List.mem_range]
      rcases hp' with h | h | h
      · left; left; exact ⟨p.toNat - 0x80001000, by omega, by omega⟩
      · left; right; exact ⟨p.toNat - 0x80020000, by omega, by omega⟩
      · right; exact ⟨p.toNat - 0x80020100, by omega, by omega⟩
    have hkv : (p.toNat, nvMem p) ∈ nvAddrs.map fun q => (q, nvMem (BitVec.ofNat 64 q)) :=
      List.mem_map.mpr ⟨p.toNat, hmem_in, by simp⟩
    have hpair : (nvAddrs.map fun q => (q, nvMem (BitVec.ofNat 64 q))).Pairwise
        (fun x y => (x.1 == y.1) = false) := by
      rw [List.pairwise_map]; exact hnodup
    have hmap : nvSail.mem.get? p.toNat =
        (Std.ExtHashMap.ofList (nvAddrs.map fun q => (q, nvMem (BitVec.ofNat 64 q))))[p.toNat]? := rfl
    rw [hmap]
    exact Std.ExtHashMap.getElem?_ofList_of_mem (beq_self_eq_true p.toNat) hpair hkv
  let e : Contract.Env :=
    { sail := nvSail
      cpu := nvCpu
      base := nvBase
      textBytes := bytes0.size
      entryOffset := 0
      bound := 0
      calleeName := fun _ => ""
      view := StateAgrees nvCanRead nvSail nvCpu
      board := ScalarBoard nvSail
      placed := RAMWindow nvBase bytes0.size ∧ nvBase.toNat % 4 = 0 ∧
        ∀ i < bytes0.size, nvCpu.mem (nvBase + BitVec.ofNat 64 i) = imgByte i
      imageRead := ∀ p, Within nvBase.toNat bytes0.size p → nvCanRead p 1 = true
      canRead := nvCanRead
      canWrite := nvCanWrite
      execRun := SailWalk nvCanRead }
  have hplaced : RAMWindow nvBase bytes0.size ∧ nvBase.toNat % 4 = 0 ∧
      ∀ i < bytes0.size, nvCpu.mem (nvBase + BitVec.ofNat 64 i) = imgByte i := by
    refine ⟨by decide, by decide, fun i hi => ?_⟩
    have hi20 : i < 20 := by rw [bytes0_size] at hi; exact hi
    have hnat : (nvBase + BitVec.ofNat 64 i).toNat = 0x80001000 + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, show nvBase.toNat = 0x80001000 from rfl,
        Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 0x80001000 + i < 2 ^ 64)]
    have hc : 0x80001000 ≤ 0x80001000 + i ∧ 0x80001000 + i < 0x80001014 := by omega
    simp [nvCpu, nvMem, hnat, hc]
  refine ⟨e, nvMem, nvArgs, ⟨by decide, by decide, by unfold Fits nvArgs; decide,
    by unfold Fits nvArgs; decide, by unfold Apart nvArgs; decide⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun a ha => by
      have ha' : (0x80001000 ≤ a.toNat ∧ a.toNat < 0x80001014) ∨
          (0x80020000 ≤ a.toNat ∧ a.toNat < 0x80020008) ∨
          (0x80020100 ≤ a.toNat ∧ a.toNat < 0x80020108) := by
        simpa [e, nvCanRead] using ha
      rcases ha' with h | h | h <;> exact ⟨by omega, by omega⟩, rfl⟩,
    ⟨hboard, ⟨hregs, hram⟩, hplaced, fun p hp => by
      simp only [Within, nvBase, bytes0_size] at hp
      have : 0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001014 := by
        rw [show (0x80001000#64).toNat = 0x80001000 from rfl] at hp; omega
      simp [nvCanRead, this],
      fun _ => rfl, rfl, by decide, fun i hi => by
        match i with
        | 0 => rfl
        | 1 => rfl
        | n + 2 => simp [argsList] at hi; omega,
      fun x hx => by simp [argsList, nvArgs] at hx; rcases hx with rfl | rfl <;> decide,
      by decide, rfl, by decide, by decide,
      fun p hp => by simp [Contract.stack, e, nvCpu] at hp; omega,
      fun p hp hc => by
        change 0x80020100 ≤ p.toNat ∧ p.toNat < 0x80020108 at hp
        change 0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + 20 at hc
        omega,
      fun p hp => by simp [Contract.stack, e, nvCpu] at hp; omega,
      fun p hp => by
        change 0x80020000 ≤ p.toNat ∧ p.toNat < 0x80020008 at hp
        dsimp only [e, nvCanRead]
        simp [hp.1, hp.2],
      fun p hp => by
        change 0x80020100 ≤ p.toNat ∧ p.toNat < 0x80020108 at hp
        dsimp only [e, nvCanRead, nvCanWrite]
        simp [hp.1, hp.2]⟩⟩

end Lantern.Proofs.RISCV64.lantern_compute_activation_exit_epoch

namespace Lantern.RISCV64.lantern_compute_activation_exit_epoch

abbrev machine : Lantern.Contract.Machine Lantern.Reference.ComputeActivationExitEpoch.Args :=
  Lantern.Proofs.RISCV64.lantern_compute_activation_exit_epoch.machine

abbrev stepBound : Lantern.Reference.Memory → Lantern.Reference.ComputeActivationExitEpoch.Args → Nat :=
  Lantern.Proofs.RISCV64.lantern_compute_activation_exit_epoch.stepBound

theorem equal : Lantern.Reference.ComputeActivationExitEpoch.spec.Equal .riscv64 stepBound machine :=
  Lantern.Proofs.RISCV64.lantern_compute_activation_exit_epoch.equal

theorem publicTrace : Lantern.Reference.ComputeActivationExitEpoch.spec.PublicTrace machine :=
  Lantern.Proofs.RISCV64.lantern_compute_activation_exit_epoch.publicTrace

theorem nonVacuity :
    ∃ e m a, Lantern.Reference.ComputeActivationExitEpoch.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.RISCV64.lantern_compute_activation_exit_epoch.nonVacuity

end Lantern.RISCV64.lantern_compute_activation_exit_epoch
end
