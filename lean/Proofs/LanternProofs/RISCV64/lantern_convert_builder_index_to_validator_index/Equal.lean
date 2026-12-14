import LanternModels.RISCV64
import LanternModels.RISCV64.lantern_convert_builder_index_to_validator_indexImage
import LanternProofs.RISCV64.Contract
import LanternProofs.RISCV64.Helpers
import LanternProofs.RISCV64.SailDataHelpers
import LanternReference.ConvertBuilderIndexToValidatorIndex

/-!
Formal verification of `lantern_convert_builder_index_to_validator_index` on RISC-V
(`RV64GC`, LP64D) against `Lantern.Reference.ConvertBuilderIndexToValidatorIndex.spec`,
executing on the pinned Sail model (`Lantern.Models.RISCV64.stepScalar`) over `bytes0`.
-/
noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_convert_builder_index_to_validator_index

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Lantern.Models.RISCV64
open Lantern.Models.RISCV64.lantern_convert_builder_index_to_validator_index (bytes0 relocations0)
open Lantern.Proofs.RISCV64
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData
open Lantern.Reference
open Lantern.Reference.ConvertBuilderIndexToValidatorIndex
open Lantern.Contract

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 7

private theorem bytes0_size : bytes0.size = 20 := by decide

private def imgByte (i : Nat) : BitVec 8 :=
  BitVec.ofNat 8 (if h : i < bytes0.size then bytes0[i].toNat else 0)

private def imgHalf (off : Nat) : BitVec 16 :=
  (imgByte (off + 1)).append (imgByte off)

private def imgWord (off : Nat) : BitVec 32 :=
  (((imgByte (off + 3)).append (imgByte (off + 2))).append (imgByte (off + 1))).append (imgByte off)

private theorem iw_00 : imgWord 0 = 0x00053283#32 := by decide
private theorem ih_04 : imgHalf 4 = 0x4305#16 := by decide
private theorem ih_06 : imgHalf 6 = 0x1322#16 := by decide
private theorem iw_08 : imgWord 8 = 0x0062e2b3#32 := by decide
private theorem iw_0c : imgWord 12 = 0x0055b023#32 := by decide
private theorem ih_10 : imgHalf 16 = 0x4501#16 := by decide
private theorem ih_12 : imgHalf 18 = 0x8082#16 := by decide

private abbrev i0  : instruction := .Make_instruction_L (.LOAD (0#12, .Regidx 10#5, .Regidx 5#5, false, 8))
private abbrev i4  : instruction := .Make_instruction_C (.C_LI (1#6, .Regidx 6#5))
private abbrev i6  : instruction := .Make_instruction_C (.C_SLLI (40#6, .Regidx 6#5))
private abbrev i8  : instruction := .Make_instruction_R (.RTYPE (.Regidx 6#5, .Regidx 5#5, .Regidx 5#5, .OR))
private abbrev i12 : instruction := .Make_instruction_S (.STORE (0#12, .Regidx 5#5, .Regidx 11#5, 8))
private abbrev i16 : instruction := .Make_instruction_C (.C_LI (0#6, .Regidx 10#5))
private abbrev i18 : instruction := .Make_instruction_C (.C_JR (.Regidx 1#5))

/-! ### Exact Instruction Decodes -/

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_00 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00053283#32).run m = .ok i0 m := by
  unfold ext_decode encdec_backwards i0
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_04 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x4305#16).run m = .ok i4 m := by
  unfold ext_decode_compressed encdec_compressed_backwards i4
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

private theorem dec_06 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x1322#16).run m = .ok i6 m := by
  unfold ext_decode_compressed encdec_compressed_backwards i6
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_08 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0062e2b3#32).run m = .ok i8 m := by
  unfold ext_decode encdec_backwards i8
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_0c (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0055b023#32).run m = .ok i12 m := by
  unfold ext_decode encdec_backwards i12
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_10 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x4501#16).run m = .ok i16 m := by
  unfold ext_decode_compressed encdec_compressed_backwards i16
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

private theorem dec_12 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x8082#16).run m = .ok i18 m := by
  unfold ext_decode_compressed encdec_compressed_backwards i18
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg, zero_extend,
    Sail.BitVec.zeroExtend, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb,
    run_zca_ok m b.bare]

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
  | .Make_instruction_L (.LOAD (0#12, .Regidx 10#5, .Regidx 5#5, false, 8)) =>
      [⟨false, s.reg 10#5, 8⟩]
  | .Make_instruction_S (.STORE (0#12, .Regidx 5#5, .Regidx 11#5, 8)) =>
      [⟨true, s.reg 11#5, 8⟩]
  | _ => []

def cpuStep (s : CPU) : instruction → CPU
  | .Make_instruction_L (.LOAD (0#12, .Regidx 10#5, .Regidx 5#5, false, 8)) =>
      cpuPut (cpuAdvance s 4) 5#5 (read64Mem s.mem (s.reg 10#5))
  | .Make_instruction_C (.C_LI (1#6, .Regidx 6#5)) =>
      cpuPut (cpuAdvance s 2) 6#5 1#64
  | .Make_instruction_C (.C_SLLI (40#6, .Regidx 6#5)) =>
      cpuPut (cpuAdvance s 2) 6#5 (s.reg 6#5 <<< 40)
  | .Make_instruction_R (.RTYPE (.Regidx 6#5, .Regidx 5#5, .Regidx 5#5, .OR)) =>
      cpuPut (cpuAdvance s 4) 5#5 (s.reg 5#5 ||| s.reg 6#5)
  | .Make_instruction_S (.STORE (0#12, .Regidx 5#5, .Regidx 11#5, 8)) =>
      { cpuAdvance s 4 with mem := store64Mem s.mem (s.reg 11#5) (s.reg 5#5) }
  | .Make_instruction_C (.C_LI (0#6, .Regidx 10#5)) =>
      cpuPut (cpuAdvance s 2) 10#5 0#64
  | .Make_instruction_C (.C_JR (.Regidx 1#5)) =>
      { s with pc := s.reg 1#5 }
  | _ => s

private theorem cpuStep_i0 (s : CPU) :
    cpuStep s i0 = cpuPut (cpuAdvance s 4) 5#5 (read64Mem s.mem (s.reg 10#5)) := rfl
private theorem cpuStep_i4 (s : CPU) :
    cpuStep s i4 = cpuPut (cpuAdvance s 2) 6#5 1#64 := rfl
private theorem cpuStep_i6 (s : CPU) :
    cpuStep s i6 = cpuPut (cpuAdvance s 2) 6#5 (s.reg 6#5 <<< 40) := rfl
private theorem cpuStep_i8 (s : CPU) :
    cpuStep s i8 = cpuPut (cpuAdvance s 4) 5#5 (s.reg 5#5 ||| s.reg 6#5) := rfl
private theorem cpuStep_i12 (s : CPU) :
    cpuStep s i12 = { cpuAdvance s 4 with mem := store64Mem s.mem (s.reg 11#5) (s.reg 5#5) } := rfl
private theorem cpuStep_i12_reg (s : CPU) (r : Reg) : (cpuStep s i12).reg r = s.reg r := rfl
private theorem cpuStep_i16 (s : CPU) :
    cpuStep s i16 = cpuPut (cpuAdvance s 2) 10#5 0#64 := rfl
private theorem cpuStep_i18 (s : CPU) :
    cpuStep s i18 = { s with pc := s.reg 1#5 } := rfl

inductive SailWalk (canRead : Addr → Nat → Bool) :
    SailMachine → CPU → SailMachine → CPU → List Event → Prop
  | last {m m' : SailMachine} {s s' : CPU} {i : instruction} :
      i = i18 →
      stepScalar.run m = .ok (some i) m' →
      s' = cpuStep s i →
      StateAgrees canRead m' s' →
      SailWalk canRead m s m' s' [⟨s.pc, s.reg 2#5, dataAccessesAt s i, none⟩]
  | step {m m1 m' : SailMachine} {s s1 s' : CPU} {i : instruction} {evs : List Event} :
      i ≠ i18 →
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

/-! ### Memory & Image Helpers -/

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
  have hne : ∀ j < 8, p ≠ addr a + BitVec.ofNat 64 j := by
    intro j hj heq
    apply hnw
    rw [heq]
    exact within_of_add hfit hj
  simp only [store64Mem, hne 7 (by omega), hne 6 (by omega), hne 5 (by omega),
    hne 4 (by omega), hne 3 (by omega), hne 2 (by omega), hne 1 (by omega),
    show p ≠ addr a from by simpa using hne 0 (by omega), ↓reduceIte]

private theorem store64Mem_at (m : Lantern.Reference.Memory) (a : Nat) (v : BitVec 64)
    (hfit : Fits a 8) (j : Nat) (hj : j < 8) :
    store64Mem m (addr a) v (addr (a + j)) = v.extractLsb' (8 * j) 8 := by
  have hlt : ∀ k < 8, a + k < 2 ^ 64 := fun k hk => by unfold Fits at hfit; omega
  have heq_iff : ∀ k < 8, (addr (a + j) = addr a + BitVec.ofNat 64 k) ↔ j = k := by
    intro k hk
    rw [addr_add_nat]
    constructor
    · intro h
      have h1 := congrArg BitVec.toNat h
      simp only [addr, Lantern.Reference.addr, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (hlt j hj), Nat.mod_eq_of_lt (hlt k hk)] at h1
      omega
    · intro h; subst h; rfl
  have hn0 : ∀ k < 8, j ≠ k → addr (a + j) ≠ addr a + BitVec.ofNat 64 k :=
    fun k hk hne => mt (heq_iff k hk).mp hne
  have hy : ∀ k < 8, j = k → addr (a + j) = addr a + BitVec.ofNat 64 k :=
    fun k hk heq => (heq_iff k hk).mpr heq
  unfold store64Mem
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [ite_eq_right (hn0 7 (by omega) (by omega)), ite_eq_right (hn0 6 (by omega) (by omega)),
      ite_eq_right (hn0 5 (by omega) (by omega)), ite_eq_right (hn0 4 (by omega) (by omega)),
      ite_eq_right (hn0 3 (by omega) (by omega)), ite_eq_right (hn0 2 (by omega) (by omega)),
      ite_eq_right (hn0 1 (by omega) (by omega)), ite_eq_left (show addr (a + 0) = addr a by simp)]
  · rw [ite_eq_right (hn0 7 (by omega) (by omega)), ite_eq_right (hn0 6 (by omega) (by omega)),
      ite_eq_right (hn0 5 (by omega) (by omega)), ite_eq_right (hn0 4 (by omega) (by omega)),
      ite_eq_right (hn0 3 (by omega) (by omega)), ite_eq_right (hn0 2 (by omega) (by omega)),
      ite_eq_left (hy 1 (by omega) rfl)]
  · rw [ite_eq_right (hn0 7 (by omega) (by omega)), ite_eq_right (hn0 6 (by omega) (by omega)),
      ite_eq_right (hn0 5 (by omega) (by omega)), ite_eq_right (hn0 4 (by omega) (by omega)),
      ite_eq_right (hn0 3 (by omega) (by omega)), ite_eq_left (hy 2 (by omega) rfl)]
  · rw [ite_eq_right (hn0 7 (by omega) (by omega)), ite_eq_right (hn0 6 (by omega) (by omega)),
      ite_eq_right (hn0 5 (by omega) (by omega)), ite_eq_right (hn0 4 (by omega) (by omega)),
      ite_eq_left (hy 3 (by omega) rfl)]
  · rw [ite_eq_right (hn0 7 (by omega) (by omega)), ite_eq_right (hn0 6 (by omega) (by omega)),
      ite_eq_right (hn0 5 (by omega) (by omega)), ite_eq_left (hy 4 (by omega) rfl)]
  · rw [ite_eq_right (hn0 7 (by omega) (by omega)), ite_eq_right (hn0 6 (by omega) (by omega)),
      ite_eq_left (hy 5 (by omega) rfl)]
  · rw [ite_eq_right (hn0 7 (by omega) (by omega)), ite_eq_left (hy 6 (by omega) rfl)]
  · rw [ite_eq_left (hy 7 (by omega) rfl)]

private theorem u64At_store64Mem (m : Lantern.Reference.Memory) (a : Nat) (v : BitVec 64)
    (hfit : Fits a 8) :
    u64At (store64Mem m (addr a) v) a = v.toNat := by
  have hs : read64Mem (store64Mem m (addr a) v) (addr a) = v := by
    simp only [read64Mem, addr_add_nat]
    rw [store64Mem_at m a v hfit 7 (by omega), store64Mem_at m a v hfit 6 (by omega),
      store64Mem_at m a v hfit 5 (by omega), store64Mem_at m a v hfit 4 (by omega),
      store64Mem_at m a v hfit 3 (by omega), store64Mem_at m a v hfit 2 (by omega),
      store64Mem_at m a v hfit 1 (by omega),
      show store64Mem m (addr a) v (addr a) = v.extractLsb' (8 * 0) 8 from store64Mem_at m a v hfit 0 (by omega)]
    have happ : ∀ {n m : Nat} (x : BitVec n) (y : BitVec m), x.append y = x +++ y := fun _ _ => rfl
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

/-! ### Opaque Per-Instruction Step Lemmas (`step_00` .. `step_12`) -/

private theorem step_00 {canRead : Addr → Nat → Bool}
    (m0 : SailMachine) (s0 : CPU) (base : Addr) (a : Args)
    (hfit_b : Fits a.builderIndex 8) (hb_al : a.builderIndex % 8 = 0)
    (hagree : StateAgrees canRead m0 s0) (hboard : ScalarBoard m0)
    (hwin : RAMWindow base bytes0.size) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < bytes0.size, s0.mem (base + BitVec.ofNat 64 i) = imgByte i)
    (himgRead : ∀ p, Within base.toNat bytes0.size p → canRead p 1 = true)
    (hrw : ∀ p, canRead p 1 = true → RAMWindow p 1)
    (hpc : s0.pc = base + BitVec.ofNat 64 0)
    (ha0 : s0.reg 10#5 = addr a.builderIndex)
    (hperm_b : ∀ j < 8, canRead (addr a.builderIndex + BitVec.ofNat 64 j) 1 = true) :
    ∃ m1, stepScalar.run m0 = .ok (some i0) m1 ∧
      ScalarBoard m1 ∧ StateAgrees canRead m1 (cpuStep s0 i0) := by
  have hpc_m2 : s0.pc.toNat % 2 = 0 := by
    rw [hpc]; exact pc_mod2 base hba hwin 0 (by rw [bytes0_size]; omega) (by decide)
  have hwin4 : RAMWindow s0.pc 4 := by
    rw [hpc]; exact hwin.offset (k := 0) (size := 4) (by rw [bytes0_size]; omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s0.pc) 4 = true → canReadSpan canRead s0.pc 4 = true := by
    intro _; rw [hpc]; exact fetch_map base himgRead hwin 0 4 (by rw [bytes0_size]; omega)
  have hmap2a : is_aligned_vaddr (.Virtaddr s0.pc) 4 = false → canReadSpan canRead s0.pc 2 = true := by
    intro _; rw [hpc]; exact fetch_map base himgRead hwin 0 2 (by rw [bytes0_size]; omega)
  have hmap2b : is_aligned_vaddr (.Virtaddr s0.pc) 4 = false →
      canReadSpan canRead (s0.pc + 2#64) 2 = true := by
    intro _; rw [hpc, BitVec.add_assoc, show BitVec.ofNat 64 0 + 2#64 = BitVec.ofNat 64 2 from rfl]
    exact fetch_map base himgRead hwin 2 2 (by rw [bytes0_size]; omega)
  have hread4 : readValue s0.mem s0.pc 4 = 0x00053283#32 := by
    rw [hpc, img_read4 himg 0 (by rw [bytes0_size]; omega), iw_00]
  have hnotrvc : isRVC (readValue s0.mem s0.pc 2) = false := by
    rw [hpc, img_read2 himg 0 (by rw [bytes0_size]; omega)]; decide
  have hdec := dec_00 m0 hboard
  have hwin_b : RAMWindow (s0.reg 10#5 + (0#12 : BitVec 12).signExtend 64) 8 := by
    rw [ha0]; simp only [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]
    exact ramWindow8_of (by unfold Fits at hfit_b; simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a.builderIndex < 2 ^ 64)]; omega)
      hrw hperm_b
  have hal_b : (s0.reg 10#5 + (0#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
    rw [ha0]; simp only [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]
    simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit_b; omega : a.builderIndex < 2 ^ 64), hb_al]
  have hspan_b : canReadSpan canRead (s0.reg 10#5 + (0#12 : BitVec 12).signExtend 64) 8 = true := by
    rw [ha0]; simp only [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]
    exact canReadSpan_of 8 hperm_b
  have hret := retire_gpr m0 s0 hagree hboard 4 i0 5#5 (read64Mem s0.mem (s0.reg 10#5)) (by
    have hbd := hboard.of_system (SystemRegistersAgree.setNextPC m0 (cpuAdvance s0 4).pc)
    have hrg := hagree.regs.next (cpuAdvance s0 4).pc
    have hrm := hagree.ram.of_mem_eq (after := setNextPC m0 (cpuAdvance s0 4).pc) rfl
    have hexec := execute_LOAD8_RAM (setNextPC m0 (cpuAdvance s0 4).pc) s0 10#5 5#5 0#12
      hbd hrg hrm hwin_b hal_b hspan_b
    simpa [i0, show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero] using hexec)
  obtain ⟨m1, hm1, hb1, hag1⟩ := hret
  refine ⟨m1, stepScalar_base m0 m1 s0 hagree hboard hpc_m2 hwin4 hmap4 hmap2a hmap2b
    0x00053283#32 hread4 hnotrvc i0 hdec hm1, hb1, ?_⟩
  simpa [cpuStep] using hag1

private theorem step_04 {canRead : Addr → Nat → Bool}
    (m1 : SailMachine) (s1 : CPU) (base : Addr)
    (hagree : StateAgrees canRead m1 s1) (hboard : ScalarBoard m1)
    (hwin : RAMWindow base bytes0.size) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < bytes0.size, s1.mem (base + BitVec.ofNat 64 i) = imgByte i)
    (himgRead : ∀ p, Within base.toNat bytes0.size p → canRead p 1 = true)
    (hpc : s1.pc = base + BitVec.ofNat 64 4) :
    ∃ m2, stepScalar.run m1 = .ok (some i4) m2 ∧
      ScalarBoard m2 ∧ StateAgrees canRead m2 (cpuStep s1 i4) := by
  have hpc_m2 : s1.pc.toNat % 2 = 0 := by
    rw [hpc]; exact pc_mod2 base hba hwin 4 (by rw [bytes0_size]; omega) (by decide)
  have hwin2 : RAMWindow s1.pc 2 := by
    rw [hpc]; exact hwin.offset (k := 4) (size := 2) (by rw [bytes0_size]; omega)
  have hwin4 : is_aligned_vaddr (.Virtaddr s1.pc) 4 = true → RAMWindow s1.pc 4 := by
    intro _; rw [hpc]; exact hwin.offset (k := 4) (size := 4) (by rw [bytes0_size]; omega)
  have hmap2 : is_aligned_vaddr (.Virtaddr s1.pc) 4 = false → canReadSpan canRead s1.pc 2 = true := by
    intro _; rw [hpc]; exact fetch_map base himgRead hwin 4 2 (by rw [bytes0_size]; omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s1.pc) 4 = true → canReadSpan canRead s1.pc 4 = true := by
    intro _; rw [hpc]; exact fetch_map base himgRead hwin 4 4 (by rw [bytes0_size]; omega)
  have hread2 : readValue s1.mem s1.pc 2 = 0x4305#16 := by
    rw [hpc, img_read2 himg 4 (by rw [bytes0_size]; omega), ih_04]
  have hrvc : isRVC 0x4305#16 = true := by decide
  have hdec := dec_04 m1 hboard
  let exp : instruction := .Make_instruction_I (.ITYPE ((1#6 : BitVec 6).signExtend 12, zreg, .Regidx 6#5, .ADDI))
  have hret := retire_gpr_expanded m1 s1 hagree hboard 2 i4 exp 6#5 1#64
    (by
      simp [executeSupported, executeScalar, exp, sign_extend, Sail.BitVec.signExtend])
    (by
      have hrg := hagree.regs.next (cpuAdvance s1 2).pc
      have hexec := exec_ITYPE (setNextPC m1 (cpuAdvance s1 2).pc) s1 hrg
        ((1#6 : BitVec 6).signExtend 12) 0#5 6#5 .ADDI
      have hzero : s1.reg 0#5 = 0#64 := rfl
      have hz : zreg = .Regidx 0#5 := by simp [zreg, zero_extend, Sail.BitVec.zeroExtend]
      dsimp only [exp]
      rw [hz]
      simpa [hzero, show ((1#6 : BitVec 6).signExtend 12).signExtend 64 = 1#64 from by decide] using hexec)
  obtain ⟨m2, hm2, hb2, hag2⟩ := hret
  refine ⟨m2, stepScalar_rvc m1 m2 s1 hagree hboard hpc_m2 hwin2 hwin4 hmap2 hmap4
    0x4305#16 hread2 hrvc i4 hdec hm2, hb2, ?_⟩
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
  have hwin2 : RAMWindow s2.pc 2 := by
    rw [hpc]; exact hwin.offset (k := 6) (size := 2) (by rw [bytes0_size]; omega)
  have hwin4 : is_aligned_vaddr (.Virtaddr s2.pc) 4 = true → RAMWindow s2.pc 4 := by
    intro _; rw [hpc]; exact hwin.offset (k := 6) (size := 4) (by rw [bytes0_size]; omega)
  have hmap2 : is_aligned_vaddr (.Virtaddr s2.pc) 4 = false → canReadSpan canRead s2.pc 2 = true := by
    intro _; rw [hpc]; exact fetch_map base himgRead hwin 6 2 (by rw [bytes0_size]; omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s2.pc) 4 = true → canReadSpan canRead s2.pc 4 = true := by
    intro _; rw [hpc]; exact fetch_map base himgRead hwin 6 4 (by rw [bytes0_size]; omega)
  have hread2 : readValue s2.mem s2.pc 2 = 0x1322#16 := by
    rw [hpc, img_read2 himg 6 (by rw [bytes0_size]; omega), ih_06]
  have hrvc : isRVC 0x1322#16 = true := by decide
  have hdec := dec_06 m2 hboard
  let exp : instruction := .Make_instruction_S (.SHIFTIOP (40#6, .Regidx 6#5, .Regidx 6#5, .SLLI))
  have hret := retire_gpr_expanded m2 s2 hagree hboard 2 i6 exp 6#5 (s2.reg 6#5 <<< 40)
    (by
      simp [executeSupported, executeScalar, exp])
    (by
      have hrg := hagree.regs.next (cpuAdvance s2 2).pc
      have hexec := exec_SHIFTIOP (setNextPC m2 (cpuAdvance s2 2).pc) s2 hrg 40#6 6#5 6#5 .SLLI
      simpa [exp, show (40#6 : BitVec 6).toNat = 40 from rfl] using hexec)
  obtain ⟨m3, hm3, hb3, hag3⟩ := hret
  refine ⟨m3, stepScalar_rvc m2 m3 s2 hagree hboard hpc_m2 hwin2 hwin4 hmap2 hmap4
    0x1322#16 hread2 hrvc i6 hdec hm3, hb3, ?_⟩
  simpa [cpuStep] using hag3

private theorem step_08 {canRead : Addr → Nat → Bool}
    (m3 : SailMachine) (s3 : CPU) (base : Addr)
    (hagree : StateAgrees canRead m3 s3) (hboard : ScalarBoard m3)
    (hwin : RAMWindow base bytes0.size) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < bytes0.size, s3.mem (base + BitVec.ofNat 64 i) = imgByte i)
    (himgRead : ∀ p, Within base.toNat bytes0.size p → canRead p 1 = true)
    (hpc : s3.pc = base + BitVec.ofNat 64 8) :
    ∃ m4, stepScalar.run m3 = .ok (some i8) m4 ∧
      ScalarBoard m4 ∧ StateAgrees canRead m4 (cpuStep s3 i8) := by
  have hpc_m2 : s3.pc.toNat % 2 = 0 := by
    rw [hpc]; exact pc_mod2 base hba hwin 8 (by rw [bytes0_size]; omega) (by decide)
  have hwin4 : RAMWindow s3.pc 4 := by
    rw [hpc]; exact hwin.offset (k := 8) (size := 4) (by rw [bytes0_size]; omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s3.pc) 4 = true → canReadSpan canRead s3.pc 4 = true := by
    intro _; rw [hpc]; exact fetch_map base himgRead hwin 8 4 (by rw [bytes0_size]; omega)
  have hmap2a : is_aligned_vaddr (.Virtaddr s3.pc) 4 = false → canReadSpan canRead s3.pc 2 = true := by
    intro _; rw [hpc]; exact fetch_map base himgRead hwin 8 2 (by rw [bytes0_size]; omega)
  have hmap2b : is_aligned_vaddr (.Virtaddr s3.pc) 4 = false →
      canReadSpan canRead (s3.pc + 2#64) 2 = true := by
    intro _; rw [hpc, BitVec.add_assoc, show BitVec.ofNat 64 8 + 2#64 = BitVec.ofNat 64 10 from rfl]
    exact fetch_map base himgRead hwin 10 2 (by rw [bytes0_size]; omega)
  have hread4 : readValue s3.mem s3.pc 4 = 0x0062e2b3#32 := by
    rw [hpc, img_read4 himg 8 (by rw [bytes0_size]; omega), iw_08]
  have hnotrvc : isRVC (readValue s3.mem s3.pc 2) = false := by
    rw [hpc, img_read2 himg 8 (by rw [bytes0_size]; omega)]; decide
  have hdec := dec_08 m3 hboard
  have hret := retire_gpr m3 s3 hagree hboard 4 i8 5#5 (s3.reg 5#5 ||| s3.reg 6#5) (by
    let pcNext := (cpuAdvance s3 4).pc
    have hrg := hagree.regs.next pcNext
    exact exec_RTYPE (setNextPC m3 pcNext) s3 hrg 6#5 5#5 5#5 .OR)
  obtain ⟨m4, hm4, hb4, hag4⟩ := hret
  refine ⟨m4, stepScalar_base m3 m4 s3 hagree hboard hpc_m2 hwin4 hmap4 hmap2a hmap2b
    0x0062e2b3#32 hread4 hnotrvc i8 hdec hm4, hb4, ?_⟩
  simpa [cpuStep] using hag4

private theorem step_0c {canRead : Addr → Nat → Bool}
    (m4 : SailMachine) (s4 : CPU) (base : Addr) (a : Args)
    (hfit_o : Fits a.out 8) (ho_al : a.out % 8 = 0)
    (hagree : StateAgrees canRead m4 s4) (hboard : ScalarBoard m4)
    (hwin : RAMWindow base bytes0.size) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < bytes0.size, s4.mem (base + BitVec.ofNat 64 i) = imgByte i)
    (himgRead : ∀ p, Within base.toNat bytes0.size p → canRead p 1 = true)
    (hrw : ∀ p, canRead p 1 = true → RAMWindow p 1)
    (hpc : s4.pc = base + BitVec.ofNat 64 12)
    (ha1 : s4.reg 11#5 = addr a.out)
    (hperm_o : ∀ j < 8, canRead (addr a.out + BitVec.ofNat 64 j) 1 = true) :
    ∃ m5, stepScalar.run m4 = .ok (some i12) m5 ∧
      ScalarBoard m5 ∧ StateAgrees canRead m5 (cpuStep s4 i12) := by
  have hpc_m2 : s4.pc.toNat % 2 = 0 := by
    rw [hpc]; exact pc_mod2 base hba hwin 12 (by rw [bytes0_size]; omega) (by decide)
  have hwin4 : RAMWindow s4.pc 4 := by
    rw [hpc]; exact hwin.offset (k := 12) (size := 4) (by rw [bytes0_size]; omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s4.pc) 4 = true → canReadSpan canRead s4.pc 4 = true := by
    intro _; rw [hpc]; exact fetch_map base himgRead hwin 12 4 (by rw [bytes0_size]; omega)
  have hmap2a : is_aligned_vaddr (.Virtaddr s4.pc) 4 = false → canReadSpan canRead s4.pc 2 = true := by
    intro _; rw [hpc]; exact fetch_map base himgRead hwin 12 2 (by rw [bytes0_size]; omega)
  have hmap2b : is_aligned_vaddr (.Virtaddr s4.pc) 4 = false →
      canReadSpan canRead (s4.pc + 2#64) 2 = true := by
    intro _; rw [hpc, BitVec.add_assoc, show BitVec.ofNat 64 12 + 2#64 = BitVec.ofNat 64 14 from rfl]
    exact fetch_map base himgRead hwin 14 2 (by rw [bytes0_size]; omega)
  have hread4 : readValue s4.mem s4.pc 4 = 0x0055b023#32 := by
    rw [hpc, img_read4 himg 12 (by rw [bytes0_size]; omega), iw_0c]
  have hnotrvc : isRVC (readValue s4.mem s4.pc 2) = false := by
    rw [hpc, img_read2 himg 12 (by rw [bytes0_size]; omega)]; decide
  have hdec := dec_0c m4 hboard
  have hwin_o : RAMWindow (s4.reg 11#5 + (0#12 : BitVec 12).signExtend 64) 8 := by
    rw [ha1]; simp only [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]
    exact ramWindow8_of (by unfold Fits at hfit_o; simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a.out < 2 ^ 64)]; omega)
      hrw hperm_o
  have hal_o : (s4.reg 11#5 + (0#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
    rw [ha1]; simp only [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]
    simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit_o; omega : a.out < 2 ^ 64), ho_al]
  obtain ⟨m5, hm5, hb5, hag5⟩ := retire_store_8 m4 s4 hagree hboard 5#5 11#5 0#12 hwin_o hal_o
  refine ⟨m5, stepScalar_base m4 m5 s4 hagree hboard hpc_m2 hwin4 hmap4 hmap2a hmap2b
    0x0055b023#32 hread4 hnotrvc i12 hdec hm5, hb5, ?_⟩
  rw [cpuStep_i12]
  unfold cpuAdvance store64Mem
  dsimp only at hag5 ⊢
  simpa [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero] using hag5

private theorem step_10 {canRead : Addr → Nat → Bool}
    (m5 : SailMachine) (s5 : CPU) (base : Addr)
    (hagree : StateAgrees canRead m5 s5) (hboard : ScalarBoard m5)
    (hwin : RAMWindow base bytes0.size) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < bytes0.size, s5.mem (base + BitVec.ofNat 64 i) = imgByte i)
    (himgRead : ∀ p, Within base.toNat bytes0.size p → canRead p 1 = true)
    (hpc : s5.pc = base + BitVec.ofNat 64 16) :
    ∃ m6, stepScalar.run m5 = .ok (some i16) m6 ∧
      ScalarBoard m6 ∧ StateAgrees canRead m6 (cpuStep s5 i16) := by
  have hpc_m2 : s5.pc.toNat % 2 = 0 := by
    rw [hpc]; exact pc_mod2 base hba hwin 16 (by rw [bytes0_size]; omega) (by decide)
  have hwin2 : RAMWindow s5.pc 2 := by
    rw [hpc]; exact hwin.offset (k := 16) (size := 2) (by rw [bytes0_size]; omega)
  have hwin4 : is_aligned_vaddr (.Virtaddr s5.pc) 4 = true → RAMWindow s5.pc 4 := by
    intro _; rw [hpc]; exact hwin.offset (k := 16) (size := 4) (by rw [bytes0_size]; omega)
  have hmap2 : is_aligned_vaddr (.Virtaddr s5.pc) 4 = false → canReadSpan canRead s5.pc 2 = true := by
    intro _; rw [hpc]; exact fetch_map base himgRead hwin 16 2 (by rw [bytes0_size]; omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s5.pc) 4 = true → canReadSpan canRead s5.pc 4 = true := by
    intro _; rw [hpc]; exact fetch_map base himgRead hwin 16 4 (by rw [bytes0_size]; omega)
  have hread2 : readValue s5.mem s5.pc 2 = 0x4501#16 := by
    rw [hpc, img_read2 himg 16 (by rw [bytes0_size]; omega), ih_10]
  have hrvc : isRVC 0x4501#16 = true := by decide
  have hdec := dec_10 m5 hboard
  let exp : instruction := .Make_instruction_I (.ITYPE ((0#6 : BitVec 6).signExtend 12, zreg, .Regidx 10#5, .ADDI))
  have hret := retire_gpr_expanded m5 s5 hagree hboard 2 i16 exp 10#5 0#64
    (by
      simp [executeSupported, executeScalar, exp, sign_extend, Sail.BitVec.signExtend])
    (by
      have hrg := hagree.regs.next (cpuAdvance s5 2).pc
      have hexec := exec_ITYPE (setNextPC m5 (cpuAdvance s5 2).pc) s5 hrg
        ((0#6 : BitVec 6).signExtend 12) 0#5 10#5 .ADDI
      have hzero : s5.reg 0#5 = 0#64 := rfl
      have hz : zreg = .Regidx 0#5 := by simp [zreg, zero_extend, Sail.BitVec.zeroExtend]
      dsimp only [exp]
      rw [hz]
      simpa [hzero, show ((0#6 : BitVec 6).signExtend 12).signExtend 64 = 0#64 from by decide] using hexec)
  obtain ⟨m6, hm6, hb6, hag6⟩ := hret
  refine ⟨m6, stepScalar_rvc m5 m6 s5 hagree hboard hpc_m2 hwin2 hwin4 hmap2 hmap4
    0x4501#16 hread2 hrvc i16 hdec hm6, hb6, ?_⟩
  simpa [cpuStep] using hag6

private theorem step_12 {canRead : Addr → Nat → Bool}
    (m6 : SailMachine) (s6 : CPU) (base : Addr)
    (hagree : StateAgrees canRead m6 s6) (hboard : ScalarBoard m6)
    (hwin : RAMWindow base bytes0.size) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < bytes0.size, s6.mem (base + BitVec.ofNat 64 i) = imgByte i)
    (himgRead : ∀ p, Within base.toNat bytes0.size p → canRead p 1 = true)
    (hpc : s6.pc = base + BitVec.ofNat 64 18)
    (hra : (s6.reg 1#5).toNat % 2 = 0) :
    ∃ m7, stepScalar.run m6 = .ok (some i18) m7 ∧
      ScalarBoard m7 ∧ StateAgrees canRead m7 (cpuStep s6 i18) := by
  have hpc_m2 : s6.pc.toNat % 2 = 0 := by
    rw [hpc]; exact pc_mod2 base hba hwin 18 (by rw [bytes0_size]; omega) (by decide)
  have hwin2 : RAMWindow s6.pc 2 := by
    rw [hpc]; exact hwin.offset (k := 18) (size := 2) (by rw [bytes0_size]; omega)
  have hAlignFalse : is_aligned_vaddr (.Virtaddr s6.pc) 4 = false := by
    have hno := hwin.noWrap
    rw [bytes0_size] at hno
    rw [hpc, is_aligned_offset_eq base bytes0.size 18 hba hno (by rw [bytes0_size]; omega)]
    decide
  have hwin4 : is_aligned_vaddr (.Virtaddr s6.pc) 4 = true → RAMWindow s6.pc 4 := by
    intro hAlign; rw [hAlignFalse] at hAlign; cases hAlign
  have hmap2 : is_aligned_vaddr (.Virtaddr s6.pc) 4 = false → canReadSpan canRead s6.pc 2 = true := by
    intro _; rw [hpc]; exact fetch_map base himgRead hwin 18 2 (by rw [bytes0_size]; omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s6.pc) 4 = true → canReadSpan canRead s6.pc 4 = true := by
    intro hAlign; rw [hAlignFalse] at hAlign; cases hAlign
  have hread2 : readValue s6.mem s6.pc 2 = 0x8082#16 := by
    rw [hpc, img_read2 himg 18 (by rw [bytes0_size]; omega), ih_12]
  have hrvc : isRVC 0x8082#16 = true := by decide
  have hdec := dec_12 m6 hboard
  let exp : instruction := .Make_instruction_J (.JALR (0#12, .Regidx 1#5, .Regidx 0#5))
  have hret := retire_jump_expanded m6 s6 hagree hboard 2 i18 exp (s6.reg 1#5)
    (by
      have hz : zreg = .Regidx 0#5 := by simp [zreg, zero_extend, Sail.BitVec.zeroExtend]
      simp [executeSupported, executeScalar, exp, zeros, hz])
    (by
      have hbd := hboard.of_system (SystemRegistersAgree.setNextPC m6 (cpuAdvance s6 2).pc)
      have hrg := hagree.regs.next (cpuAdvance s6 2).pc
      exact run_JALR_zero (setNextPC m6 (cpuAdvance s6 2).pc) s6 hrg hbd 1#5 0#5
        (cpuAdvance s6 2).pc (lookup_setNextPC m6 (cpuAdvance s6 2).pc) hra)
  obtain ⟨m7, hm7, hb7, hag7⟩ := hret
  refine ⟨m7, stepScalar_rvc m6 m7 s6 hagree hboard hpc_m2 hwin2 hwin4 hmap2 hmap4
    0x8082#16 hread2 hrvc i18 hdec hm7, hb7, ?_⟩
  simpa [cpuStep] using hag7

/-! ### Full Execution Theorem & Contract Proofs -/

private theorem eval_fn (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hfix : fixEnv e)
    (hadm : Contract.Admissible (argsList a) (spec.stackBound .riscv64 m a)
      (spec.readable m a) (spec.writable m a) e m) :
    ∃ f evs,
      SailWalk e.canRead e.sail e.cpu f.sail f.cpu evs ∧
      Contract.project e f.cpu evs =
        { status := 0
          after := f.cpu.mem
          reads := Contract.dataBytes e false evs
          writes := Contract.dataBytes e true evs
          calls := []
          effects := []
          stack := 0
          steps := 7 } ∧
      (∀ p, f.cpu.mem p = store64Mem m (addr a.out) (BitVec.ofNat 64 (ref m a)) p) ∧
      (∀ p, ¬spec.writable m a p → f.cpu.mem p = m p) ∧
      (∀ p ∈ Contract.dataBytes e false evs, spec.readable m a p) ∧
      (∀ p ∈ Contract.dataBytes e true evs, spec.writable m a p) ∧
      Contract.Returned e f ∧
      Contract.dataBytes e false evs =
        ((DataAccess.addresses ⟨false, addr a.builderIndex, 8⟩).filter
          fun p => !decide (Contract.stack e p) && !decide (Contract.image e p)) ∧
      Contract.dataBytes e true evs =
        ((DataAccess.addresses ⟨true, addr a.out, 8⟩).filter
          fun p => !decide (Contract.stack e p) && !decide (Contract.image e p)) := by
  rcases hent with ⟨hb_al, ho_al, hfit_b, hfit_o, _⟩
  rcases hfix with ⟨htb, heoff, hboard0, hview0, hplaced0, himgRead, hrw, _⟩
  have hboard : ScalarBoard e.sail := by rw [← hboard0]; exact hadm.board
  have hagree : StateAgrees e.canRead e.sail e.cpu := by rw [← hview0]; exact hadm.view
  have hpl := hadm.placed
  rw [hplaced0] at hpl
  obtain ⟨hwin, hba, himg0⟩ := hpl
  have himgR : ∀ p, Within e.base.toNat bytes0.size p → e.canRead p 1 = true := by
    intro p hp
    have himg' := hadm.imageRead
    rw [himgRead] at himg'
    apply himg' p
    show Within e.base.toNat e.textBytes p
    rw [htb]; exact hp
  have hrw' : ∀ p, e.canRead p 1 = true → RAMWindow p 1 := hrw
  have hmem0 : ∀ p, e.cpu.mem p = m p := hadm.memory
  have hpc0 : e.cpu.pc = e.base + BitVec.ofNat 64 0 := by simpa [heoff] using hadm.pc
  have ha0 : e.cpu.reg 10#5 = addr a.builderIndex := hadm.argRegs 0 (by simp [argsList])
  have ha1 : e.cpu.reg 11#5 = addr a.out := hadm.argRegs 1 (by simp [argsList])
  have hperm_b : ∀ j < 8, e.canRead (addr a.builderIndex + BitVec.ofNat 64 j) 1 = true := by
    intro j hj; apply hadm.readPerm; exact within_of_add hfit_b hj
  have hperm_o : ∀ j < 8, e.canRead (addr a.out + BitVec.ofNat 64 j) 1 = true := by
    intro j hj; exact (hadm.writePerm _ (within_of_add hfit_o hj)).1
  have himg_s0 : ∀ i < bytes0.size, e.cpu.mem (e.base + BitVec.ofNat 64 i) = imgByte i := himg0
  -- Step 0: ld t0, 0(a0)
  obtain ⟨m1, hm1, hb1, hag1⟩ := step_00 e.sail e.cpu e.base a hfit_b hb_al hagree hboard
    hwin hba himg_s0 himgR hrw' hpc0 ha0 hperm_b
  obtain ⟨s1, hs1_eq⟩ : ∃ s1 : CPU, s1 = cpuStep e.cpu i0 := ⟨_, rfl⟩
  rw [← hs1_eq] at hag1
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 4 := by
    rw [hs1_eq, cpuStep_i0, cpuPut, writeRegCpu]; simp [cpuAdvance, hpc0]
  have hs1_mem : s1.mem = e.cpu.mem := by rw [hs1_eq, cpuStep_i0, cpuPut_mem, cpuAdvance_mem]
  have hmem_eq : e.cpu.mem = m := funext hmem0
  have hs1_t0 : s1.reg 5#5 = BitVec.ofNat 64 (u64At m a.builderIndex) := by
    rw [hs1_eq, cpuStep_i0, cpuPut_reg]; simp [ha0, hmem_eq, read64Mem_eq_ofNat]
  have hs1_a1 : s1.reg 11#5 = addr a.out := by
    rw [hs1_eq, cpuStep_i0, cpuPut_reg]; simp [ha1]
  have hs1_ra : s1.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs1_eq, cpuStep_i0, cpuPut_reg]; simp
  have hs1_sp : s1.reg 2#5 = e.cpu.reg 2#5 := by
    rw [hs1_eq, cpuStep_i0, cpuPut_reg]; simp
  have hs1_pres : ∀ r ∈ lp64dPreservedRegs, s1.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; rw [hs1_eq, cpuStep_i0, cpuPut_reg]
    have hne : BitVec.ofNat 5 r ≠ 5#5 := by
      simp [lp64dPreservedRegs] at hr
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    by_cases h0 : BitVec.ofNat 5 r = 0#5 <;> simp [hne, h0, cpuAdvance, CPU.reg]
  -- Step 1: c.li t1, 1
  obtain ⟨m2, hm2, hb2, hag2⟩ := step_04 m1 s1 e.base hag1 hb1 hwin hba (hs1_mem ▸ himg_s0) himgR hs1_pc
  obtain ⟨s2, hs2_eq⟩ : ∃ s2 : CPU, s2 = cpuStep s1 i4 := ⟨_, rfl⟩
  rw [← hs2_eq] at hag2
  have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 6 := by
    rw [hs2_eq, cpuStep_i4, cpuPut, writeRegCpu]; dsimp only [cpuAdvance]; rw [hs1_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs2_mem : s2.mem = e.cpu.mem := by rw [hs2_eq, cpuStep_i4, cpuPut_mem, cpuAdvance_mem]; exact hs1_mem
  have hs2_t0 : s2.reg 5#5 = BitVec.ofNat 64 (u64At m a.builderIndex) := by
    rw [hs2_eq, cpuStep_i4, cpuPut_reg]; simp [hs1_t0]
  have hs2_t1 : s2.reg 6#5 = 1#64 := by
    rw [hs2_eq, cpuStep_i4, cpuPut_reg]; simp
  have hs2_a1 : s2.reg 11#5 = addr a.out := by
    rw [hs2_eq, cpuStep_i4, cpuPut_reg]; simp [hs1_a1]
  have hs2_ra : s2.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs2_eq, cpuStep_i4, cpuPut_reg]; simp [hs1_ra]
  have hs2_sp : s2.reg 2#5 = e.cpu.reg 2#5 := by
    rw [hs2_eq, cpuStep_i4, cpuPut_reg]; simp [hs1_sp]
  have hs2_pres : ∀ r ∈ lp64dPreservedRegs, s2.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; rw [hs2_eq, cpuStep_i4, cpuPut_reg]
    have hne : BitVec.ofNat 5 r ≠ 6#5 := by
      simp [lp64dPreservedRegs] at hr
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    by_cases h0 : BitVec.ofNat 5 r = 0#5
    · simp [h0, CPU.reg]
    · simp [hne, h0]; exact hs1_pres r hr
  -- Step 2: c.slli t1, 40
  obtain ⟨m3, hm3, hb3, hag3⟩ := step_06 m2 s2 e.base hag2 hb2 hwin hba (hs2_mem ▸ himg_s0) himgR hs2_pc
  obtain ⟨s3, hs3_eq⟩ : ∃ s3 : CPU, s3 = cpuStep s2 i6 := ⟨_, rfl⟩
  rw [← hs3_eq] at hag3
  have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 8 := by
    rw [hs3_eq, cpuStep_i6, cpuPut, writeRegCpu]; dsimp only [cpuAdvance]; rw [hs2_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs3_mem : s3.mem = e.cpu.mem := by rw [hs3_eq, cpuStep_i6, cpuPut_mem, cpuAdvance_mem]; exact hs2_mem
  have hs3_t0 : s3.reg 5#5 = BitVec.ofNat 64 (u64At m a.builderIndex) := by
    rw [hs3_eq, cpuStep_i6, cpuPut_reg]; simp [hs2_t0]
  have hs3_t1 : s3.reg 6#5 = 0x0000010000000000#64 := by
    rw [hs3_eq, cpuStep_i6, cpuPut_reg]; simp [hs2_t1]
  have hs3_a1 : s3.reg 11#5 = addr a.out := by
    rw [hs3_eq, cpuStep_i6, cpuPut_reg]; simp [hs2_a1]
  have hs3_ra : s3.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs3_eq, cpuStep_i6, cpuPut_reg]; simp [hs2_ra]
  have hs3_sp : s3.reg 2#5 = e.cpu.reg 2#5 := by
    rw [hs3_eq, cpuStep_i6, cpuPut_reg]; simp [hs2_sp]
  have hs3_pres : ∀ r ∈ lp64dPreservedRegs, s3.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; rw [hs3_eq, cpuStep_i6, cpuPut_reg]
    have hne : BitVec.ofNat 5 r ≠ 6#5 := by
      simp [lp64dPreservedRegs] at hr
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    by_cases h0 : BitVec.ofNat 5 r = 0#5
    · simp [h0, CPU.reg]
    · simp [hne, h0]; exact hs2_pres r hr
  -- Step 3: or t0, t0, t1
  obtain ⟨m4, hm4, hb4, hag4⟩ := step_08 m3 s3 e.base hag3 hb3 hwin hba (hs3_mem ▸ himg_s0) himgR hs3_pc
  obtain ⟨s4, hs4_eq⟩ : ∃ s4 : CPU, s4 = cpuStep s3 i8 := ⟨_, rfl⟩
  rw [← hs4_eq] at hag4
  have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 12 := by
    rw [hs4_eq, cpuStep_i8, cpuPut, writeRegCpu]; dsimp only [cpuAdvance]; rw [hs3_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs4_mem : s4.mem = e.cpu.mem := by rw [hs4_eq, cpuStep_i8, cpuPut_mem, cpuAdvance_mem]; exact hs3_mem
  have hs4_t0 : s4.reg 5#5 = BitVec.ofNat 64 (ref m a) := by
    rw [hs4_eq, cpuStep_i8, cpuPut_reg]; simp [hs3_t0, hs3_t1, ← bitVec_ref m a]
  have hs4_a1 : s4.reg 11#5 = addr a.out := by
    rw [hs4_eq, cpuStep_i8, cpuPut_reg]; simp [hs3_a1]
  have hs4_ra : s4.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs4_eq, cpuStep_i8, cpuPut_reg]; simp [hs3_ra]
  have hs4_sp : s4.reg 2#5 = e.cpu.reg 2#5 := by
    rw [hs4_eq, cpuStep_i8, cpuPut_reg]; simp [hs3_sp]
  have hs4_pres : ∀ r ∈ lp64dPreservedRegs, s4.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; rw [hs4_eq, cpuStep_i8, cpuPut_reg]
    have hne : BitVec.ofNat 5 r ≠ 5#5 := by
      simp [lp64dPreservedRegs] at hr
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    by_cases h0 : BitVec.ofNat 5 r = 0#5
    · simp [h0, CPU.reg]
    · simp [hne, h0]; exact hs3_pres r hr
  -- Step 4: sd t0, 0(a1)
  have hs4_img : ∀ i < bytes0.size, s4.mem (e.base + BitVec.ofNat 64 i) = imgByte i :=
    hs4_mem ▸ himg_s0
  obtain ⟨m5, hm5, hb5, hag5⟩ := step_0c m4 s4 e.base a hfit_o ho_al hag4 hb4 hwin hba
    hs4_img himgR hrw' hs4_pc hs4_a1 hperm_o
  obtain ⟨s5, hs5_eq⟩ : ∃ s5 : CPU, s5 = cpuStep s4 i12 := ⟨_, rfl⟩
  rw [← hs5_eq] at hag5
  have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 16 := by
    rw [hs5_eq, cpuStep_i12]; dsimp only [cpuAdvance]; rw [hs4_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs5_mem : ∀ p, s5.mem p = store64Mem m (addr a.out) (BitVec.ofNat 64 (ref m a)) p := by
    intro p
    rw [hs5_eq, cpuStep_i12]
    dsimp only
    rw [hs4_a1, hs4_t0]
    simp only [store64Mem, hs4_mem, hmem0 p]
  have hapart_code : ∀ q, Within a.out 8 q → ¬Within e.base.toNat bytes0.size q := by
    intro q hq hc
    apply hadm.dataApart q hq
    show Within e.base.toNat e.textBytes q
    rw [htb]; exact hc
  have hs5_img : ∀ i < bytes0.size, s5.mem (e.base + BitVec.ofNat 64 i) = imgByte i := by
    intro i hi
    rw [hs5_mem]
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
  have hs5_ra : s5.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs5_eq, cpuStep_i12_reg]; exact hs4_ra
  have hs5_sp : s5.reg 2#5 = e.cpu.reg 2#5 := by
    rw [hs5_eq, cpuStep_i12_reg]; exact hs4_sp
  have hs5_pres : ∀ r ∈ lp64dPreservedRegs, s5.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) :=
    fun r hr => by rw [hs5_eq, cpuStep_i12_reg]; exact hs4_pres r hr
  -- Step 5: c.li a0, 0
  obtain ⟨m6, hm6, hb6, hag6⟩ := step_10 m5 s5 e.base hag5 hb5 hwin hba hs5_img himgR hs5_pc
  obtain ⟨s6, hs6_eq⟩ : ∃ s6 : CPU, s6 = cpuStep s5 i16 := ⟨_, rfl⟩
  rw [← hs6_eq] at hag6
  have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 18 := by
    rw [hs6_eq, cpuStep_i16, cpuPut, writeRegCpu]; dsimp only [cpuAdvance]; rw [hs5_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs6_mem : s6.mem = s5.mem := by rw [hs6_eq, cpuStep_i16, cpuPut_mem, cpuAdvance_mem]
  have hs6_a0 : s6.reg 10#5 = 0#64 := by
    rw [hs6_eq, cpuStep_i16, cpuPut_reg]; simp
  have hs6_ra : s6.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs6_eq, cpuStep_i16, cpuPut_reg]; simp [hs5_ra]
  have hs6_sp : s6.reg 2#5 = e.cpu.reg 2#5 := by
    rw [hs6_eq, cpuStep_i16, cpuPut_reg]; simp [hs5_sp]
  have hs6_pres : ∀ r ∈ lp64dPreservedRegs, s6.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; rw [hs6_eq, cpuStep_i16, cpuPut_reg]
    have hne : BitVec.ofNat 5 r ≠ 10#5 := by
      simp [lp64dPreservedRegs] at hr
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    by_cases h0 : BitVec.ofNat 5 r = 0#5
    · simp [h0, CPU.reg]
    · simp [hne, h0]; exact hs5_pres r hr
  -- Step 6: c.jr ra
  have hra_even : (s6.reg 1#5).toNat % 2 = 0 := by rw [hs6_ra]; exact hadm.raEven
  obtain ⟨m7, hm7, hb7, hag7⟩ := step_12 m6 s6 e.base hag6 hb6 hwin hba (hs6_mem ▸ hs5_img) himgR
    hs6_pc hra_even
  obtain ⟨s7, hs7_eq⟩ : ∃ s7 : CPU, s7 = cpuStep s6 i18 := ⟨_, rfl⟩
  rw [← hs7_eq] at hag7
  let evs : List Event :=
    [⟨e.cpu.pc, e.cpu.reg 2#5, dataAccessesAt e.cpu i0, none⟩,
     ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 i4, none⟩,
     ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 i6, none⟩,
     ⟨s3.pc, s3.reg 2#5, dataAccessesAt s3 i8, none⟩,
     ⟨s4.pc, s4.reg 2#5, dataAccessesAt s4 i12, none⟩,
     ⟨s5.pc, s5.reg 2#5, dataAccessesAt s5 i16, none⟩,
     ⟨s6.pc, s6.reg 2#5, dataAccessesAt s6 i18, none⟩]
  have hwalk : SailWalk e.canRead e.sail e.cpu m7 s7 evs :=
    .step (by intro h; simp [i0, i18] at h) hm1 hs1_eq hag1
      (.step (by intro h; simp [i4, i18] at h) hm2 hs2_eq hag2
        (.step (by intro h; simp [i6, i18] at h) hm3 hs3_eq hag3
          (.step (by intro h; simp [i8, i18] at h) hm4 hs4_eq hag4
            (.step (by intro h; simp [i12, i18] at h) hm5 hs5_eq hag5
              (.step (by intro h; simp [i16, i18] at h) hm6 hs6_eq hag6
                (.last rfl hm7 hs7_eq hag7))))))
  have hreads_eq : Contract.dataBytes e false evs =
      ((DataAccess.addresses ⟨false, addr a.builderIndex, 8⟩).filter
        fun p => !decide (Contract.stack e p) && !decide (Contract.image e p)) := by
    unfold Contract.dataBytes
    simp [evs, dataAccessesAt, ha0, hs4_a1]
  have hwrites_eq : Contract.dataBytes e true evs =
      ((DataAccess.addresses ⟨true, addr a.out, 8⟩).filter
        fun p => !decide (Contract.stack e p) && !decide (Contract.image e p)) := by
    unfold Contract.dataBytes
    simp [evs, dataAccessesAt, ha0, hs4_a1]
  have hreads : ∀ p ∈ Contract.dataBytes e false evs, spec.readable m a p := by
    intro p hp; rw [hreads_eq, List.mem_filter] at hp
    simp [DataAccess.addresses] at hp
    rcases hp.1 with ⟨j, hj, rfl⟩
    exact within_of_add hfit_b hj
  have hwrites : ∀ p ∈ Contract.dataBytes e true evs, spec.writable m a p := by
    intro p hp; rw [hwrites_eq, List.mem_filter] at hp
    simp [DataAccess.addresses] at hp
    rcases hp.1 with ⟨j, hj, rfl⟩
    exact within_of_add hfit_o hj
  have hstatus : (s7.reg 10#5).toNat = 0 := by
    rw [hs7_eq, cpuStep_i18]; change (s6.reg 10#5).toNat = 0; rw [hs6_a0]; rfl
  have hcalls : Contract.calls e evs = [] := by simp [Contract.calls, evs]
  have hstk : Contract.stackUse e evs = 0 := by
    simp [Contract.stackUse, evs, hs1_sp, hs2_sp, hs3_sp, hs4_sp, hs5_sp, hs6_sp]
    have hlt := (e.cpu.reg 2#5).isLt
    omega
  have hproj : Contract.project e s7 evs =
      { status := 0
        after := s7.mem
        reads := Contract.dataBytes e false evs
        writes := Contract.dataBytes e true evs
        calls := []
        effects := []
        stack := 0
        steps := 7 } := by
    unfold Contract.project
    rw [show (s7.reg 10).toNat = 0 from hstatus, hcalls, hstk]
    rfl
  have hmem_final : ∀ p, s7.mem p = store64Mem m (addr a.out) (BitVec.ofNat 64 (ref m a)) p := by
    intro p; rw [hs7_eq, cpuStep_i18]; exact (hs6_mem ▸ hs5_mem p)
  have hunchanged : ∀ p, ¬spec.writable m a p → s7.mem p = m p := by
    intro p hnw; rw [hmem_final p, store64Mem_outside m a.out _ p hfit_o hnw]
  have hret : Contract.Returned e ⟨m7, s7⟩ := by
    refine ⟨?_, ?_⟩
    · rw [hs7_eq, cpuStep_i18]; exact hs6_ra
    · intro r hr; rw [hs7_eq, cpuStep_i18]; exact hs6_pres r hr
  exact ⟨⟨m7, s7⟩, evs, hwalk, hproj, hmem_final, hunchanged, hreads, hwrites, hret,
    hreads_eq, hwrites_eq⟩

theorem equal : spec.Equal .riscv64 stepBound machine := by
  intro (e : Contract.Env) m a hent ⟨hfix, hadm⟩
  obtain ⟨f, evs, hwalk, hproj, hmem_final, hunchanged, hreads, hwrites, hret, _, _⟩ :=
    eval_fn e m a hent hfix hadm
  have hfit_o : Fits a.out 8 := hent.2.2.2.1
  have hres : spec.result m a 0 f.cpu.mem := by
    refine ⟨rfl, ref_lt m a, ?_⟩
    have hm : f.cpu.mem = store64Mem m (addr a.out) (BitVec.ofNat 64 (ref m a)) := by
      funext p; exact hmem_final p
    rw [hm, u64At_store64Mem m a.out _ hfit_o, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (ref_lt m a)]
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
    { result := hres
      writes := fun p hp => Or.inl (hwrites p hp)
      reads := fun p hp => Or.inl (hreads p hp)
      unchanged := fun p hnw _ _ => hunchanged p hnw
      rollback := fun hst _ _ => absurd rfl hst
      noFailedEffects := fun hst => absurd rfl hst
      calls := fun c hc => by simp at hc
      stack := Nat.zero_le _
      steps := by dsimp only [stepBound]; exact Nat.le_refl 7
      effects := rfl }

theorem publicTrace : spec.PublicTrace machine := by
  intro (e₁ : Contract.Env) (e₂ : Contract.Env) m₁ m₂ a f₁ f₂ r₁ r₂ hent₁ hent₂ ⟨hfix₁, hadm₁⟩ ⟨hfix₂, hadm₂⟩ hpub _ hex₁ hex₂
  obtain ⟨f₁', evs₁, hwalk₁, hproj₁, _, _, _, _, _, hreads₁, hwrites₁⟩ :=
    eval_fn e₁ m₁ a hent₁ hfix₁ hadm₁
  obtain ⟨f₂', evs₂, hwalk₂, hproj₂, _, _, _, _, _, hreads₂, hwrites₂⟩ :=
    eval_fn e₂ m₂ a hent₂ hfix₂ hadm₂
  rcases hex₁ with ⟨evs₁', hw₁', rfl⟩
  rcases hex₂ with ⟨evs₂', hw₂', rfl⟩
  rw [hfix₁.2.2.2.2.2.2.2] at hw₁'
  rw [hfix₂.2.2.2.2.2.2.2] at hw₂'
  obtain ⟨hm₁, hs₁, rfl⟩ := SailWalk.unique hwalk₁ hw₁'
  obtain ⟨hm₂, hs₂, rfl⟩ := SailWalk.unique hwalk₂ hw₂'
  have hf₁ : f₁ = f₁' := by cases f₁; cases f₁'; cases hm₁; cases hs₁; rfl
  have hf₂ : f₂ = f₂' := by cases f₂; cases f₂'; cases hm₂; cases hs₂; rfl
  subst hf₁; subst hf₂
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
  rw [hproj₁, hproj₂]
  dsimp only
  refine ⟨?_, ?_, rfl, rfl, rfl⟩
  · rw [hreads₁, hreads₂]; simp only [hfilt_eq]
  · rw [hwrites₁, hwrites₂]; simp only [hfilt_eq]

private def nvBase : Addr := 0x80001000#64
private def nvSp : Addr := 0x80010000#64
private def nvRa : Addr := 0x80008000#64
private def nvArgs : Args := ⟨0x80020000, 0x80020100⟩

private def nvCanRead : Addr → Nat → Bool := fun p _ =>
  decide ((0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001014) ∨
          (0x80020000 ≤ p.toNat ∧ p.toNat < 0x80020008) ∨
          (0x80020100 ≤ p.toNat ∧ p.toNat < 0x80020108))

private def nvMem : Lantern.Reference.Memory := fun p =>
  if 0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001014 then imgByte (p.toNat - 0x80001000)
  else 0#8

private def nvCpu : CPU :=
  { pc := nvBase
    regs := fun r =>
      if r = 1#5 then nvRa
      else if r = 2#5 then nvSp
      else if r = 10#5 then addr nvArgs.builderIndex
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
      canWrite := nvCanRead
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
        dsimp only [e, nvCanRead] at ha; simpa using ha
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
      fun p hp => by simp [Contract.stack, e, nvCpu, nvSp] at hp; omega,
      fun p hp hc => by
        change 0x80020100 ≤ p.toNat ∧ p.toNat < 0x80020108 at hp
        change 0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + 20 at hc
        omega,
      fun p hp => by simp [Contract.stack, e, nvCpu, nvSp] at hp; omega,
      fun p hp => by
        change 0x80020000 ≤ p.toNat ∧ p.toNat < 0x80020008 at hp
        dsimp only [e, nvCanRead]
        simp [hp.1, hp.2],
      fun p hp => by
        change 0x80020100 ≤ p.toNat ∧ p.toNat < 0x80020108 at hp
        dsimp only [e, nvCanRead]
        simp [hp.1, hp.2]⟩⟩

end Lantern.Proofs.RISCV64.lantern_convert_builder_index_to_validator_index

namespace Lantern.RISCV64.lantern_convert_builder_index_to_validator_index

abbrev machine : Lantern.Contract.Machine Lantern.Reference.ConvertBuilderIndexToValidatorIndex.Args :=
  Lantern.Proofs.RISCV64.lantern_convert_builder_index_to_validator_index.machine

abbrev stepBound : Lantern.Reference.Memory → Lantern.Reference.ConvertBuilderIndexToValidatorIndex.Args → Nat :=
  Lantern.Proofs.RISCV64.lantern_convert_builder_index_to_validator_index.stepBound

theorem equal : Lantern.Reference.ConvertBuilderIndexToValidatorIndex.spec.Equal .riscv64 stepBound machine :=
  Lantern.Proofs.RISCV64.lantern_convert_builder_index_to_validator_index.equal

theorem publicTrace : Lantern.Reference.ConvertBuilderIndexToValidatorIndex.spec.PublicTrace machine :=
  Lantern.Proofs.RISCV64.lantern_convert_builder_index_to_validator_index.publicTrace

theorem nonVacuity :
    ∃ e m a, Lantern.Reference.ConvertBuilderIndexToValidatorIndex.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.RISCV64.lantern_convert_builder_index_to_validator_index.nonVacuity

end Lantern.RISCV64.lantern_convert_builder_index_to_validator_index
end
