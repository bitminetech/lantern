import LanternModels.RISCV64
import LanternModels.RISCV64.lantern_is_slashable_validatorImage
import LanternProofs.RISCV64.Contract
import LanternProofs.RISCV64.Helpers
import LanternReference.IsSlashableValidator

/-!
Equivalence, capacity, public-trace, and non-vacuity proofs for `lantern_is_slashable_validator`
on RISC-V (`RV64GC`, LP64D) against `Lantern.Reference.IsSlashableValidator.spec`, executing on
the pinned Sail model (`Lantern.Models.RISCV64.stepScalar`) over the linked built-code image.
-/
noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_is_slashable_validator

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models.RISCV64
open Lantern.Models.RISCV64.lantern_is_slashable_validator (bytes0 relocations0)
open Lantern.Proofs.RISCV64
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Reference
open Lantern.Reference.IsSlashableValidator
open Lantern.Contract

set_option maxHeartbeats 4000000
set_option maxRecDepth 262144

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 11

/-! ### Linked Code Image (`bytes0` + `relocations0`) -/

/-- Resolve `⟨0xe, ".local+0x18", "R_RISCV_RVC_JUMP"⟩` and `⟨0x10, ".local+0x18", "R_RISCV_BRANCH"⟩`:
    - off `0xe`: `c.bnez a4, 0` (`0xe301`) -> `c.bnez a4, +10` (`0xe709`, bytes `0x09, 0xe7`)
    - off `0x10`: `bltu a3, a5, 0` (`0x00f6e063`) -> `bltu a3, a5, +8` (`0x00f6e463`, byte `0x11` = `0xe4`). -/
def linkedByte (i : Nat) : BitVec 8 :=
  let raw : UInt8 := if h : i < bytes0.size then bytes0[i] else 0
  let patched : UInt8 :=
    if relocations0 == [⟨0xe, ".local+0x18", "R_RISCV_RVC_JUMP"⟩, ⟨0x10, ".local+0x18", "R_RISCV_BRANCH"⟩] then
      if i == 0xe then 0x09
      else if i == 0xf then 0xe7
      else if i == 0x11 then 0xe4
      else raw
    else raw
  BitVec.ofNat 8 patched.toNat

abbrev linkedHalf (off : Nat) : BitVec 16 := halfAt linkedByte off

abbrev linkedWord (off : Nat) : BitVec 32 := wordAt linkedByte off

private theorem bytes0_size : bytes0.size = 32 := by decide

private theorem lh_00 : linkedHalf 0 = 0x6194#16 := by decide
private theorem lw_02 : linkedWord 2 = 0x05854703#32 := by decide
private theorem lh_06 : linkedHalf 6 = 0x753c#16 := by decide
private theorem lw_08 : linkedWord 8 = 0x07853803#32 := by decide
private theorem lh_0c : linkedHalf 12 = 0x4281#16 := by decide
private theorem lh_0e : linkedHalf 14 = 0xe709#16 := by decide
private theorem lw_10 : linkedWord 16 = 0x00f6e463#32 := by decide
private theorem lw_14 : linkedWord 20 = 0x0106b2b3#32 := by decide
private theorem lw_18 : linkedWord 24 = 0x00563023#32 := by decide
private theorem lh_1c : linkedHalf 28 = 0x4501#16 := by decide
private theorem lh_1e : linkedHalf 30 = 0x8082#16 := by decide

private abbrev i0 : instruction := .Make_instruction_C (.C_LD (0#5, .Cregidx 3#3, .Cregidx 5#3))
private abbrev i2 : instruction := .Make_instruction_L (.LOAD (88#12, .Regidx 10#5, .Regidx 14#5, true, 1))
private abbrev i6 : instruction := .Make_instruction_C (.C_LD (13#5, .Cregidx 2#3, .Cregidx 7#3))
private abbrev i8 : instruction := .Make_instruction_L (.LOAD (120#12, .Regidx 10#5, .Regidx 16#5, false, 8))
private abbrev iC : instruction := .Make_instruction_C (.C_LI (0#6, .Regidx 5#5))
private abbrev iE : instruction := .Make_instruction_C (.C_BNEZ (5#8, .Cregidx 6#3))
private abbrev i10 : instruction := .Make_instruction_B (.BTYPE (8#13, .Regidx 15#5, .Regidx 13#5, .BLTU))
private abbrev i14 : instruction := .Make_instruction_R (.RTYPE (.Regidx 16#5, .Regidx 13#5, .Regidx 5#5, .SLTU))
private abbrev i18 : instruction := .Make_instruction_S (.STORE (0#12, .Regidx 5#5, .Regidx 12#5, 8))
private abbrev i1C : instruction := .Make_instruction_C (.C_LI (0#6, .Regidx 10#5))
private abbrev i1E : instruction := .Make_instruction_C (.C_JR (.Regidx 1#5))

/-! ### Exact Instruction Decodes -/

private theorem dec_00 (m : SailMachine) (hb : BareMachine m) :
    (encdec_compressed_backwards 0x6194#16).run m = .ok i0 m := by
  simp (config := {decide := true}) [encdec_compressed_backwards, encdec_creg_backwards, run_andM,
    Functions.xlen, run_zca_ok m hb, Sail.BitVec.extractLsb, BitVec.extractLsb]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_02 (m : SailMachine) (hb : BareMachine m) :
    (encdec_backwards 0x05854703#32).run m = .ok i2 m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_06 (m : SailMachine) (hb : BareMachine m) :
    (encdec_compressed_backwards 0x753c#16).run m = .ok i6 m := by
  simp (config := {decide := true}) [encdec_compressed_backwards, encdec_creg_backwards, run_andM,
    Functions.xlen, run_zca_ok m hb, Sail.BitVec.extractLsb, BitVec.extractLsb]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_08 (m : SailMachine) (hb : BareMachine m) :
    (encdec_backwards 0x07853803#32).run m = .ok i8 m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_0c (m : SailMachine) (hb : BareMachine m) :
    (encdec_compressed_backwards 0x4281#16).run m = .ok iC m := by
  simp (config := {decide := true}) [encdec_compressed_backwards, run_andM, run_encdec_reg_ok,
    Functions.xlen, run_zca_ok m hb, Sail.BitVec.extractLsb, BitVec.extractLsb]

private theorem dec_0e (m : SailMachine) (hb : BareMachine m) :
    (encdec_compressed_backwards 0xe709#16).run m = .ok iE m := by
  simp (config := {decide := true}) [encdec_compressed_backwards, encdec_creg_backwards,
    run_andM, run_zca_ok m hb,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_10 (m : SailMachine) (hb : BareMachine m) :
    (encdec_backwards 0x00f6e463#32).run m = .ok i10 m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_14 (m : SailMachine) (hb : BareMachine m) :
    (encdec_backwards 0x0106b2b3#32).run m = .ok i14 m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_18 (m : SailMachine) (hb : BareMachine m) :
    (encdec_backwards 0x00563023#32).run m = .ok i18 m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_1c (m : SailMachine) (hb : BareMachine m) :
    (encdec_compressed_backwards 0x4501#16).run m = .ok i1C m := by
  simp (config := {decide := true}) [encdec_compressed_backwards, run_andM, run_encdec_reg_ok,
    Functions.xlen, run_zca_ok m hb, Sail.BitVec.extractLsb, BitVec.extractLsb]

/-! ### Platform Data Board & Sail RAM Correspondence -/

structure PhysicalDataRead (m : SailMachine) (a : Addr) (n : Nat) : Prop where
  inRange : a.toNat + n ≤ 2 ^ 64
  attributes : (pmaCheck (.Physaddr a) n (.Load .Data) .PBMT_PMA false).run m =
    .ok (.Ok { splittable := .CannotSplit, granule_size_exp := 0 }) m
  protection : (pmpCheck (.Physaddr a) n (.Load .Data) .Machine).run m = .ok none m
  nonMMIO : (within_mmio_readable (.Physaddr a) n).run m = .ok false m

structure PhysicalDataWrite (m : SailMachine) (a : Addr) (n : Nat) : Prop where
  inRange : a.toNat + n ≤ 2 ^ 64
  attributes : (pmaCheck (.Physaddr a) n (.Store .Data) .PBMT_PMA false).run m =
    .ok (.Ok { splittable := .CannotSplit, granule_size_exp := 0 }) m
  protection : (pmpCheck (.Physaddr a) n (.Store .Data) .Machine).run m = .ok none m
  nonMMIO : (within_mmio_writable (.Physaddr a) n).run m = .ok false m

structure DataBoard (m : SailMachine) (canRead canWrite : Addr → Nat → Bool) : Prop where
  readPerm : ∀ m' a n, SystemRegistersAgree m m' → (n = 1 ∨ n = 8) → a.toNat % n = 0 →
    (∀ i, i < n → canRead (a + BitVec.ofNat 64 i) 1 = true) → PhysicalDataRead m' a n
  writePerm : ∀ m' a, SystemRegistersAgree m m' → a.toNat % 8 = 0 →
    (∀ i, i < 8 → canWrite (a + BitVec.ofNat 64 i) 1 = true) → PhysicalDataWrite m' a 8

theorem DataBoard.of_sys {m m' : SailMachine} {canRead canWrite : Addr → Nat → Bool}
    (hb : DataBoard m canRead canWrite) (hs : SystemRegistersAgree m m') :
    DataBoard m' canRead canWrite where
  readPerm := fun m'' a n hs' hn hal hperm => hb.readPerm m'' a n (hs.trans hs') hn hal hperm
  writePerm := fun m'' a hs' hal hperm => hb.writePerm m'' a (hs.trans hs') hal hperm

def RAMAgrees (m : SailMachine) (mem : Lantern.Reference.Memory) (canRead : Addr → Nat → Bool) : Prop :=
  ∀ p, canRead p 1 = true → m.mem.get? p.toNat = some (mem p)

def readValue (mem : Lantern.Reference.Memory) (a : Addr) : (n : Nat) → BitVec (8 * n)
  | 0 => 0#0
  | n + 1 =>
    let rest : BitVec (8 * n) := readValue mem (a + 1#64) n
    let byte : BitVec 8 := mem a
    rest +++ byte

def write64 (mem : Lantern.Reference.Memory) (a : Addr) (v : BitVec 64) : Lantern.Reference.Memory :=
  fun x =>
    if x = a + 0#64 then v.extractLsb' 0 8
    else if x = a + 1#64 then v.extractLsb' 8 8
    else if x = a + 2#64 then v.extractLsb' 16 8
    else if x = a + 3#64 then v.extractLsb' 24 8
    else if x = a + 4#64 then v.extractLsb' 32 8
    else if x = a + 5#64 then v.extractLsb' 40 8
    else if x = a + 6#64 then v.extractLsb' 48 8
    else if x = a + 7#64 then v.extractLsb' 56 8
    else mem x

private theorem readValue_1 (mem : Lantern.Reference.Memory) (a : Addr) :
    readValue mem a 1 = mem a := by
  unfold readValue
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  change ((0#0 : BitVec 0) +++ (mem a)).getLsbD k = (mem a).getLsbD k
  rw [BitVec.getLsbD_append]
  have hk8 : k < 8 := by omega
  simp [hk8]

private theorem toNat_append {n m : Nat} (hi : BitVec n) (lo : BitVec m) :
    (hi +++ lo).toNat = hi.toNat * 2 ^ m + lo.toNat := by
  have hor : (hi +++ lo) = ((hi.setWidth (n + m)) <<< m) ||| (lo.setWidth (n + m)) := by
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    change (hi +++ lo).getLsbD k = _
    rw [BitVec.getLsbD_append, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth]
    simp only [hk, decide_true, Bool.true_and]
    by_cases hkm : k < m
    · simp [hkm]
    · have hlo : lo.getLsbD k = false := BitVec.getLsbD_of_ge lo k (by omega)
      have hkm_lt : k - m < n + m := by omega
      simp [hkm, hlo, hkm_lt]
  let hi' : BitVec (n + m) := hi.setWidth (n + m)
  let lo' : BitVec (n + m) := lo.setWidth (n + m)
  have hdisj : (hi' <<< m) &&& lo' = 0#(n + m) := by
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    rw [BitVec.getLsbD_and, BitVec.getLsbD_zero]
    by_cases hkm : k < m
    · simp [hkm]
    · have hlo : lo'.getLsbD k = false := by
        simp only [lo', BitVec.getLsbD_setWidth, hk]
        change lo.toNat.testBit k = false
        exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le lo.isLt (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [hlo]
  have hadd := BitVec.add_eq_or_of_and_eq_zero (x := hi' <<< m) (y := lo') hdisj
  have hhi_val : hi'.toNat = hi.toNat := by
    dsimp [hi']; rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hi.isLt (Nat.pow_le_pow_right (by decide) (by omega)))]
  have hlo_val : lo'.toNat = lo.toNat := by
    dsimp [lo']; rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le lo.isLt (Nat.pow_le_pow_right (by decide) (by omega)))]
  rw [hor, ← hadd, BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hhi_val, hlo_val]
  have hmul_lt : hi.toNat * 2 ^ m < 2 ^ (n + m) := by
    rw [Nat.pow_add]; exact Nat.mul_lt_mul_of_pos_right hi.isLt (Nat.two_pow_pos m)
  have hsum_lt : hi.toNat * 2 ^ m + lo.toNat < 2 ^ (n + m) := by
    have hhi_le : hi.toNat + 1 ≤ 2 ^ n := hi.isLt
    have h1 : (hi.toNat + 1) * 2 ^ m ≤ 2 ^ n * 2 ^ m := Nat.mul_le_mul_right (2 ^ m) hhi_le
    rw [Nat.add_mul, Nat.one_mul, ← Nat.pow_add] at h1
    have hlo_lt := lo.isLt
    omega
  rw [Nat.mod_eq_of_lt hmul_lt, Nat.mod_eq_of_lt hsum_lt]

private theorem readValue_8_u64At (mem : Lantern.Reference.Memory) (k : Nat) (hfit : k + 8 ≤ 2 ^ 64) :
    (readValue mem (addr k) 8).toNat = u64At mem k := by
  let a := addr k
  have ha : ∀ j : Nat, j < 8 → a + BitVec.ofNat 64 j = addr (k + j) := fun j hj => by
    apply BitVec.eq_of_toNat_eq
    simp [a, addr, Lantern.Reference.addr, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : k + j < 2 ^ 64)]
  have hb : ∀ j : Nat, j < 8 → (mem (a + BitVec.ofNat 64 j)).toNat = (byteAt mem (k + j)).toNat := fun j hj => by
    rw [ha j hj]; rfl
  have h1 : a + 1#64 + 1#64 = a + 2#64 := by rw [BitVec.add_assoc]; rfl
  have h2 : a + 2#64 + 1#64 = a + 3#64 := by rw [BitVec.add_assoc]; rfl
  have h3 : a + 3#64 + 1#64 = a + 4#64 := by rw [BitVec.add_assoc]; rfl
  have h4 : a + 4#64 + 1#64 = a + 5#64 := by rw [BitVec.add_assoc]; rfl
  have h5 : a + 5#64 + 1#64 = a + 6#64 := by rw [BitVec.add_assoc]; rfl
  have h6 : a + 6#64 + 1#64 = a + 7#64 := by rw [BitVec.add_assoc]; rfl
  have hb0 : (mem a).toNat = (byteAt mem k).toNat := by simpa using hb 0 (by omega)
  have hb1 := hb 1 (by omega)
  have hb2 := hb 2 (by omega)
  have hb3 := hb 3 (by omega)
  have hb4 := hb 4 (by omega)
  have hb5 := hb 5 (by omega)
  have hb6 := hb 6 (by omega)
  have hb7 := hb 7 (by omega)
  change (readValue mem a 8).toNat = _
  simp only [readValue, h1, h2, h3, h4, h5, h6, toNat_append, Nat.reduceMul]
  simp only [u64At, readLE]
  rw [show k + 1 + 1 = k + 2 from rfl, show k + 2 + 1 = k + 3 from rfl,
    show k + 3 + 1 = k + 4 from rfl, show k + 4 + 1 = k + 5 from rfl,
    show k + 5 + 1 = k + 6 from rfl, show k + 6 + 1 = k + 7 from rfl,
    hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7]
  rw [show (2 ^ 8 : Nat) = 256 from rfl]
  omega

private theorem u64At_write64 (mem : Lantern.Reference.Memory) (a : Nat) (v : BitVec 64) (hfit : Fits a 8) :
    u64At (write64 mem (addr a) v) a = v.toNat := by
  unfold Fits at hfit
  have hne : ∀ i j : Nat, i < 8 → j < 8 → i ≠ j →
      addr a + BitVec.ofNat 64 i ≠ addr a + BitVec.ofNat 64 j := by
    intro i j hi hj hij heq
    have ht := congrArg BitVec.toNat heq
    simp only [addr, Lantern.Reference.addr, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : a < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : j < 2 ^ 64)] at ht
    omega
  have hb : ∀ i : Nat, i < 8 →
      (byteAt (write64 mem (addr a) v) (a + i)).toNat = (v.toNat / 256 ^ i) % 256 := by
    intro i hi
    unfold byteAt
    have heq : addr (a + i) = addr a + BitVec.ofNat 64 i := by
      apply BitVec.eq_of_toNat_eq
      simp [addr, Lantern.Reference.addr, BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : a < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : a + i < 2 ^ 64)]
    rw [heq]
    unfold write64
    have hne_i : ∀ j : Nat, j < 8 → j ≠ i → addr a + BitVec.ofNat 64 i ≠ addr a + BitVec.ofNat 64 j :=
      fun j hj hji => hne i j hi hj hji.symm
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [↓reduceIte]; change (v.extractLsb' _ 8).toNat = _; simp [BitVec.extractLsb']
    · simp only [hne_i 0 (by omega) (by omega), ↓reduceIte]; change (v.extractLsb' _ 8).toNat = _; simp [BitVec.extractLsb', Nat.shiftRight_eq_div_pow]
    · simp only [hne_i 0 (by omega) (by omega), hne_i 1 (by omega) (by omega), ↓reduceIte]; change (v.extractLsb' _ 8).toNat = _; simp [BitVec.extractLsb', Nat.shiftRight_eq_div_pow]
    · simp only [hne_i 0 (by omega) (by omega), hne_i 1 (by omega) (by omega), hne_i 2 (by omega) (by omega), ↓reduceIte]; change (v.extractLsb' _ 8).toNat = _; simp [BitVec.extractLsb', Nat.shiftRight_eq_div_pow]
    · simp only [hne_i 0 (by omega) (by omega), hne_i 1 (by omega) (by omega), hne_i 2 (by omega) (by omega), hne_i 3 (by omega) (by omega), ↓reduceIte]; change (v.extractLsb' _ 8).toNat = _; simp [BitVec.extractLsb', Nat.shiftRight_eq_div_pow]
    · simp only [hne_i 0 (by omega) (by omega), hne_i 1 (by omega) (by omega), hne_i 2 (by omega) (by omega), hne_i 3 (by omega) (by omega), hne_i 4 (by omega) (by omega), ↓reduceIte]; change (v.extractLsb' _ 8).toNat = _; simp [BitVec.extractLsb', Nat.shiftRight_eq_div_pow]
    · simp only [hne_i 0 (by omega) (by omega), hne_i 1 (by omega) (by omega), hne_i 2 (by omega) (by omega), hne_i 3 (by omega) (by omega), hne_i 4 (by omega) (by omega), hne_i 5 (by omega) (by omega), ↓reduceIte]; change (v.extractLsb' _ 8).toNat = _; simp [BitVec.extractLsb', Nat.shiftRight_eq_div_pow]
    · simp only [hne_i 0 (by omega) (by omega), hne_i 1 (by omega) (by omega), hne_i 2 (by omega) (by omega), hne_i 3 (by omega) (by omega), hne_i 4 (by omega) (by omega), hne_i 5 (by omega) (by omega), hne_i 6 (by omega) (by omega), ↓reduceIte]; change (v.extractLsb' _ 8).toNat = _; simp [BitVec.extractLsb', Nat.shiftRight_eq_div_pow]
  have h0 : (byteAt (write64 mem (addr a) v) a).toNat = (v.toNat / 256 ^ 0) % 256 := by
    simpa using hb 0 (by omega)
  have h1 := hb 1 (by omega)
  have h2 := hb 2 (by omega)
  have h3 := hb 3 (by omega)
  have h4 := hb 4 (by omega)
  have h5 := hb 5 (by omega)
  have h6 := hb 6 (by omega)
  have h7 := hb 7 (by omega)
  have hv := v.isLt
  unfold u64At
  simp only [readLE, h0, h1, h2, h3, h4, h5, h6, h7]
  let q := fun k => v.toNat / 256 ^ k
  have hstep : ∀ k, q k % 256 + 256 * q (k + 1) = q k := fun k => by
    dsimp [q]
    rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul]
    exact Nat.mod_add_div _ 256
  have h8 : q 8 = 0 := Nat.div_eq_of_lt hv
  have hd7 : q 7 % 256 + 256 * 0 = q 7 := by simpa [h8] using hstep 7
  have hq0 : q 0 = v.toNat := by dsimp [q]; simp
  change q 0 % 256 + 256 * (q 1 % 256 + 256 * (q 2 % 256 + 256 * (q 3 % 256 +
    256 * (q 4 % 256 + 256 * (q 5 % 256 + 256 * (q 6 % 256 + 256 * (q 7 % 256 + 256 * 0))))))) = v.toNat
  rw [hd7, hstep 6, hstep 5, hstep 4, hstep 3, hstep 2, hstep 1, hstep 0, hq0]

private theorem write64_outside (mem : Lantern.Reference.Memory) (a : Nat) (v : BitVec 64)
    (hfit : Fits a 8) (p : Address) (hnw : ¬Within a 8 p) :
    write64 mem (addr a) v p = mem p := by
  unfold write64
  have hne : ∀ j : Nat, j < 8 → p ≠ addr a + BitVec.ofNat 64 j := by
    intro j hj heq
    apply hnw
    rw [heq]
    unfold Fits at hfit
    have hadd : addr a + BitVec.ofNat 64 j = addr (a + j) := by
      apply BitVec.eq_of_toNat_eq
      simp [addr, Lantern.Reference.addr, BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : a < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : a + j < 2 ^ 64)]
    rw [hadd]
    dsimp only [Within, addr, Lantern.Reference.addr]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  simp only [hne 0 (by omega), hne 1 (by omega), hne 2 (by omega), hne 3 (by omega),
    hne 4 (by omega), hne 5 (by omega), hne 6 (by omega), hne 7 (by omega), ↓reduceIte]

/-! ### Sail Data Load & Store Execution Helpers -/

private theorem readBytes_ram (mem : Lantern.Reference.Memory) (s : SailMachine)
    (canRead : Addr → Nat → Bool) (agree : RAMAgrees s mem canRead)
    (a : Addr) (n : Nat) (hfit : a.toNat + n ≤ 2 ^ 64)
    (hperm : ∀ i : Nat, i < n → canRead (a + BitVec.ofNat 64 i) 1 = true) :
    (PreSail.readBytes (ue := exception) n a.toNat).run s = .ok (readValue mem a n, none) s := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    have h0 : canRead a 1 = true := by simpa using hperm 0 (by omega)
    have hlookup := agree a h0
    change s.mem[a.toNat]? = some (mem a) at hlookup
    have hbyte : (PreSail.readByte (ue := exception) a.toNat).run s = .ok (mem a) s := by
      simp [PreSail.readByte, EStateM.run, bind, EStateM.bind, get, MonadState.get,
        getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure, hlookup]
    change PreSail.readByte _ s = _ at hbyte
    cases n with
    | zero =>
      rw [PreSail.readBytes]
      simp [EStateM.run, bind, EStateM.bind, hbyte, pure, EStateM.pure, ← readValue_1 mem a]
    | succ n =>
      have hsucc : (a + 1#64).toNat = a.toNat + 1 := by
        simp [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega : a.toNat + 1 < 2 ^ 64)]
      have hperm' : ∀ i : Nat, i < n + 1 → canRead (a + 1#64 + BitVec.ofNat 64 i) 1 = true := by
        intro i hi
        have hadd : a + 1#64 + BitVec.ofNat 64 i = a + BitVec.ofNat 64 (i + 1) := by
          rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
          simp [BitVec.toNat_add, Nat.add_mod]; omega
        rw [hadd]
        exact hperm (i + 1) (by omega)
      have rest := ih (a + 1#64) (by omega) hperm'
      rw [hsucc] at rest
      change PreSail.readBytes _ _ s = _ at rest
      rw [PreSail.readBytes]
      · simp only [EStateM.run, bind, EStateM.bind, hbyte, rest]; rfl
      · omega

private theorem read_ram_plain (mem : Lantern.Reference.Memory) (s : SailMachine)
    (canRead : Addr → Nat → Bool) (agree : RAMAgrees s mem canRead)
    (a : Addr) (n : Nat) (hfit : a.toNat + n ≤ 2 ^ 64)
    (hperm : ∀ i : Nat, i < n → canRead (a + BitVec.ofNat 64 i) 1 = true) :
    (Functions.read_ram .Read_plain (.Physaddr a) n false).run s =
      .ok (readValue mem a n, default_meta) s := by
  have hr := readBytes_ram mem s canRead agree a n hfit hperm
  simp only [EStateM.run] at hr
  simp [Functions.read_ram, PreSail.sail_mem_read, EStateM.run, bind, EStateM.bind,
    pure, EStateM.pure, hr, default_meta]

private theorem pageMask_toNat (a : Addr) :
    (a &&& 0xfffffffffffff000#64).toNat = a.toNat / 4096 * 4096 := by
  rw [BitVec.toNat_and]
  change a.toNat &&& 0xfffffffffffff000 = _
  have hi := Nat.and_div_two_pow (a := a.toNat) (b := 0xfffffffffffff000) (n := 12)
  have lo := Nat.and_mod_two_pow (a := a.toNat) (b := 0xfffffffffffff000) (n := 12)
  have bound : a.toNat / 4096 < 2 ^ 52 := by have h := a.isLt; omega
  change (a.toNat &&& 0xfffffffffffff000) / 4096 = a.toNat / 4096 &&& (2 ^ 52 - 1) at hi
  rw [Nat.and_two_pow_sub_one_of_lt_two_pow bound] at hi
  change (a.toNat &&& 0xfffffffffffff000) % 4096 = a.toNat % 4096 &&& 0 at lo
  rw [Nat.and_zero] at lo
  omega

private theorem split_page_1 (s : SailMachine) (a : Addr) :
    (split_on_page_boundary a 1).run s = .ok (1, 0) s := by
  have page : a &&& 0xfffffffffffff000#64 = (a + BitVec.ofNat 64 1 - 1) &&& 0xfffffffffffff000#64 := by
    rw [show (1 : Addr) = BitVec.ofNat 64 1 from rfl, BitVec.add_sub_cancel]
  have sameWidth : Sail.BitVec.addInt a (↑(1 : Nat)) = a + BitVec.ofNat 64 1 := by simp [Sail.BitVec.addInt]
  have minusOne (x : Addr) : Sail.BitVec.subInt x 1 = x - 1 := rfl
  unfold split_on_page_boundary Functions.pagesize_bits
  rw [sameWidth, minusOne]
  let pageMask := Sail.BitVec.updateSubrange (ones (n := 64)) 11 0 (zeros (n := 12))
  have expectedMask : pageMask = 0xfffffffffffff000#64 := rfl
  have inPage : ((a &&& 0xfffffffffffff000#64) == ((a + BitVec.ofNat 64 1 - 1) &&& 0xfffffffffffff000#64)) = true :=
    beq_iff_eq.mpr page
  change (if (a &&& pageMask) == ((a + BitVec.ofNat 64 1 - 1) &&& pageMask)
    then pure (1, 0) else _ : SailM (Int × Int)).run s = _
  rw [expectedMask, inPage]
  rfl

private theorem split_page_8 (s : SailMachine) (a : Addr) (aligned : a.toNat % 8 = 0) :
    (split_on_page_boundary a 8).run s = .ok (8, 0) s := by
  have unshift : a + BitVec.ofNat 64 8 - 1 = a + BitVec.ofNat 64 7 := by
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
  have bound := a.isLt
  have page : a &&& 0xfffffffffffff000#64 = (a + BitVec.ofNat 64 8 - 1) &&& 0xfffffffffffff000#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [unshift, pageMask_toNat, pageMask_toNat, BitVec.toNat_add, BitVec.toNat_ofNat]
    have lower : (a.toNat % 4096) % 8 = 0 := by
      rw [Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 4096)]
      exact aligned
    omega
  have sameWidth : Sail.BitVec.addInt a (↑(8 : Nat)) = a + BitVec.ofNat 64 8 := by simp [Sail.BitVec.addInt]
  have minusOne (x : Addr) : Sail.BitVec.subInt x 1 = x - 1 := rfl
  unfold split_on_page_boundary Functions.pagesize_bits
  rw [sameWidth, minusOne]
  let pageMask := Sail.BitVec.updateSubrange (ones (n := 64)) 11 0 (zeros (n := 12))
  have expectedMask : pageMask = 0xfffffffffffff000#64 := rfl
  have inPage : ((a &&& 0xfffffffffffff000#64) == ((a + BitVec.ofNat 64 8 - 1) &&& 0xfffffffffffff000#64)) = true :=
    beq_iff_eq.mpr page
  change (if (a &&& pageMask) == ((a + BitVec.ofNat 64 8 - 1) &&& pageMask)
    then pure (8, 0) else _ : SailM (Int × Int)).run s = _
  rw [expectedMask, inPage]
  rfl

private theorem transformDataAddr_bare (s : SailMachine) (a : Addr) (hb : BareMachine s)
    (access : MemoryAccessType mem_payload) (scalar : access = .Load .Data ∨ access = .Store .Data) :
    (transform_effective_address (.Virtaddr a) access).run s = .ok (.Virtaddr a) s := by
  obtain ⟨st, hStatus, hMprv⟩ := hb.status
  have hPriv := hb.privilege
  have hSec := hb.security
  have lg0 : ((MemoryAccessType.Load .Data : MemoryAccessType mem_payload) != .InstructionFetch ()) = true := rfl
  have lg1 : ((MemoryAccessType.Load .Data : MemoryAccessType mem_payload) != .Load .PageTableEntry) = true := rfl
  have lg2 : ((MemoryAccessType.Load .Data : MemoryAccessType mem_payload) != .Store .PageTableEntry) = true := rfl
  have sg0 : ((MemoryAccessType.Store .Data : MemoryAccessType mem_payload) != .InstructionFetch ()) = true := rfl
  have sg1 : ((MemoryAccessType.Store .Data : MemoryAccessType mem_payload) != .Load .PageTableEntry) = true := rfl
  have sg2 : ((MemoryAccessType.Store .Data : MemoryAccessType mem_payload) != .Store .PageTableEntry) = true := rfl
  rcases scalar with rfl | rfl <;>
    simp [transform_effective_address, andM, orM, toBool,
      EStateM.run, bind, EStateM.bind, pure, EStateM.pure, PreSail.readReg, get, MonadState.get, getThe,
      MonadStateOf.get, EStateM.get, effectivePrivilege, translationMode,
      show (Privilege.Machine == .Machine) = true from rfl,
      show (SATPMode.Bare == .Bare) = true from rfl,
      hStatus, hMprv, hPriv, get_pmlen, is_pmm_applicable, get_pmm, hSec, _get_Seccfg_PMM,
      pmm_mode_backwards, pm_transform_PA, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb,
      zero_extend, Sail.BitVec.zeroExtend, lg0, lg1, lg2, sg0, sg1, sg2]

private theorem translate_data_bare (s : SailMachine) (a : Addr) (hb : BareMachine s)
    (access : MemoryAccessType mem_payload) (scalar : access = .Load .Data ∨ access = .Store .Data) :
    (translateAddr (.Virtaddr a) access).run s = .ok (.Ok (.Physaddr a, .PBMT_PMA, ())) s := by
  obtain ⟨st, hStatus, hMprv⟩ := hb.status
  have hPriv := hb.privilege
  rcases scalar with rfl | rfl <;>
    simp [translateAddr, SailME.run, PreSail.PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind,
      ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
      MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind,
      LeanRV64D.readReg, PreSail.readReg, get, MonadState.get, getThe, MonadStateOf.get,
      EStateM.get, pure, EStateM.pure, hStatus, hPriv, effectivePrivilege, hMprv, translationMode,
      is_shadow_stack_access, bits_of_virtaddr, init_ext_ptw,
      show (Privilege.Machine == .Machine) = true from rfl,
      show (SATPMode.Bare == .Bare) = true from rfl, zero_extend, Sail.BitVec.zeroExtend]

private theorem mem_read_data_ram (mem : Lantern.Reference.Memory) (s : SailMachine)
    (canRead : Addr → Nat → Bool) (hb : BareMachine s) (agree : RAMAgrees s mem canRead)
    (a : Addr) (n : Nat) (hn : n = 1 ∨ n = 8) (hram : PhysicalDataRead s a n)
    (hperm : ∀ i : Nat, i < n → canRead (a + BitVec.ofNat 64 i) 1 = true) :
    (mem_read (.Load .Data) .PBMT_PMA (.Physaddr a) n false false false).run s =
      .ok (.Ok (readValue mem a n)) s := by
  have hpma := hram.attributes
  have hpmp := hram.protection
  have hord := hram.nonMMIO
  have hrd := read_ram_plain mem s canRead agree a n hram.inRange hperm
  obtain ⟨st, hStatus, hMprv⟩ := hb.status
  have hPriv := hb.privilege
  simp only [EStateM.run] at hpma hpmp hord hrd
  have hchk : (checked_mem_read (.Load .Data) .PBMT_PMA .Machine (.Physaddr a) n false false false false).run s =
      .ok (.Ok (readValue mem a n, ())) s := by
    simp [checked_mem_read, check_pma_with_pmp_priority, SailME.run, PreSail.PreSailME.run, ExceptT.run,
      ExceptT.mk, ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM,
      MonadLiftT.monadLift, MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind,
      EStateM.bind, pure, EStateM.pure, hpma, hpmp, hord, hrd, Functions.split_misaligned,
      Functions.bits_of_physaddr, Functions.misaligned_order, sys_misaligned_order_decreasing,
      read_kind_of_flags, untilFuelM, untilFuelM.go, PreSail.sail_assert,
      LeanRV64D.sail_assert, addInt_zero,
      show (Splittability.CannotSplit == .CannotSplit) = true from rfl, default_meta]
    rcases hn with rfl | rfl <;>
      simp [Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange']
  simp only [EStateM.run] at hchk
  simp [mem_read, mem_read_priv, mem_read_priv_meta, MemoryOpResult_drop_meta,
    effectivePrivilege, PreSail.readReg, get, MonadState.get, getThe, MonadStateOf.get,
    EStateM.get, EStateM.run, bind, EStateM.bind, pure, EStateM.pure,
    hStatus, hPriv, hMprv, hchk]

private theorem exec_LOAD_1u (mem : Lantern.Reference.Memory) (m : SailMachine) (s : CPU)
    (canRead : Addr → Nat → Bool) (hb : BareMachine m) (regs : RegistersAgree m s)
    (agree : RAMAgrees m mem canRead) (imm : BitVec 12) (base dst : Reg)
    (hram : PhysicalDataRead m (s.reg base + imm.signExtend 64) 1)
    (hperm : canRead (s.reg base + imm.signExtend 64) 1 = true) :
    let ea := s.reg base + imm.signExtend 64
    (executeSupported (.Make_instruction_L (.LOAD (imm, .Regidx base, .Regidx dst, true, 1)))).run m =
      .ok (.Retire_Success ()) (writeGpr m dst ((mem ea).setWidth 64)) := by
  let ea := s.reg base + imm.signExtend 64
  obtain ⟨st, hStatus, hMprv⟩ := hb.status
  have hPriv := hb.privilege
  have hadr0 := run_readGpr m s regs base
  have htr := transformDataAddr_bare m ea hb (.Load .Data) (Or.inl rfl)
  have hta := translate_data_bare m ea hb (.Load .Data) (Or.inl rfl)
  have hrd := mem_read_data_ram mem m canRead hb agree ea 1 (Or.inl rfl) hram
    (fun i hi => by
      have hi0 : i = 0 := by omega
      subst hi0
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
      exact hperm)
  have hpage := split_page_1 m ea
  have hal : is_aligned_vaddr (.Virtaddr ea) 1 = true := by
    simp [is_aligned_vaddr, Sail.BitVec.toNatInt]
  have hvma : (vmem_read (.Regidx base) (imm.signExtend 64) 1 (.Load .Data) false false false).run m =
      .ok (.Ok (readValue mem ea 1)) m := by
    simp only [EStateM.run] at hadr0 htr hta hrd hpage
    simp [vmem_read, get_transformed_data_addr, ext_data_get_addr, vmem_read_addr,
      translate_and_read_value, SailME.run, PreSail.PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind,
      ExceptT.bindCont, Sail.BitVec.extractLsb, Functor.map,
      ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
      MonadLift.monadLift, EStateM.map, EStateM.run, bind, EStateM.bind,
      pure, EStateM.pure, PreSail.readReg, get, MonadState.get, getThe, MonadStateOf.get, EStateM.get,
      effectivePrivilege, translationMode, Functions.not, show (Privilege.Machine == .Machine) = true from rfl,
      hadr0, htr, hta, hrd, hpage, hal, hStatus, hMprv, hPriv,
      sys_misaligned_order_decreasing, bits_of_virtaddr, ea]
    simp [Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange']
  have hext : extend_value (k_n := 8) true (readValue mem ea 1) = (mem ea).setWidth 64 := by
    rw [readValue_1]; rfl
  have hwr := run_writeGpr m dst ((mem ea).setWidth 64)
  simp only [EStateM.run] at hvma hwr
  change (execute_LOAD imm (.Regidx base) (.Regidx dst) true 1).run m = _
  unfold execute_LOAD
  simp [EStateM.run, bind, EStateM.bind, pure, EStateM.pure,
    PreSail.sail_assert, LeanRV64D.sail_assert,
    show (1 : Int) ≤ Functions.xlen_bytes from by decide,
    sign_extend, Sail.BitVec.signExtend, hvma, hext, hwr, RETIRE_SUCCESS, ea]

private theorem exec_LOAD_8 (mem : Lantern.Reference.Memory) (m : SailMachine) (s : CPU)
    (canRead : Addr → Nat → Bool) (hb : BareMachine m) (regs : RegistersAgree m s)
    (agree : RAMAgrees m mem canRead) (imm : BitVec 12) (base dst : Reg)
    (hram : PhysicalDataRead m (s.reg base + imm.signExtend 64) 8)
    (aligned : (s.reg base + imm.signExtend 64).toNat % 8 = 0)
    (hperm : ∀ i : Nat, i < 8 → canRead ((s.reg base + imm.signExtend 64) + BitVec.ofNat 64 i) 1 = true) :
    let ea := s.reg base + imm.signExtend 64
    (executeSupported (.Make_instruction_L (.LOAD (imm, .Regidx base, .Regidx dst, false, 8)))).run m =
      .ok (.Retire_Success ()) (writeGpr m dst (readValue mem ea 8)) := by
  let ea := s.reg base + imm.signExtend 64
  obtain ⟨st, hStatus, hMprv⟩ := hb.status
  have hPriv := hb.privilege
  have hadr0 := run_readGpr m s regs base
  have htr := transformDataAddr_bare m ea hb (.Load .Data) (Or.inl rfl)
  have hta := translate_data_bare m ea hb (.Load .Data) (Or.inl rfl)
  have hrd := mem_read_data_ram mem m canRead hb agree ea 8 (Or.inr rfl) hram hperm
  have hpage := split_page_8 m ea aligned
  have hal : is_aligned_vaddr (.Virtaddr ea) 8 = true := by
    simp only [is_aligned_vaddr, Sail.BitVec.toNatInt, beq_iff_eq]
    rw [Int.ofNat_eq_natCast, Int.tmod_eq_emod_of_nonneg (Int.natCast_nonneg _), ← Int.natCast_emod, aligned]
    rfl
  have hvma : (vmem_read (.Regidx base) (imm.signExtend 64) 8 (.Load .Data) false false false).run m =
      .ok (.Ok (readValue mem ea 8)) m := by
    simp only [EStateM.run] at hadr0 htr hta hrd hpage
    simp [vmem_read, get_transformed_data_addr, ext_data_get_addr, vmem_read_addr,
      translate_and_read_value, SailME.run, PreSail.PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind,
      ExceptT.bindCont, Sail.BitVec.extractLsb, Functor.map,
      ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
      MonadLift.monadLift, EStateM.map, EStateM.run, bind, EStateM.bind,
      pure, EStateM.pure, PreSail.readReg, get, MonadState.get, getThe, MonadStateOf.get, EStateM.get,
      effectivePrivilege, translationMode, Functions.not, show (Privilege.Machine == .Machine) = true from rfl,
      hadr0, htr, hta, hrd, hpage, hal, hStatus, hMprv, hPriv,
      sys_misaligned_order_decreasing, bits_of_virtaddr, ea]
    simp [Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange']
  have hwr := run_writeGpr m dst (readValue mem ea 8)
  simp only [EStateM.run] at hvma hwr
  change (execute_LOAD imm (.Regidx base) (.Regidx dst) false 8).run m = _
  unfold execute_LOAD
  simp [EStateM.run, bind, EStateM.bind, pure, EStateM.pure,
    PreSail.sail_assert, LeanRV64D.sail_assert,
    show (8 : Int) ≤ Functions.xlen_bytes from by decide,
    sign_extend, Sail.BitVec.signExtend, extend_value, hvma, hwr, RETIRE_SUCCESS, ea]

private def putByte (s : SailMachine) (a : Nat) (v : BitVec 8) : SailMachine :=
  { s with mem := s.mem.insert a v }

private def putByteList (s : SailMachine) (bytes : List (Nat × BitVec 8)) : SailMachine :=
  bytes.foldl (fun s (a, v) => putByte s a v) s

private theorem putByteList_regs (s : SailMachine) (bytes : List (Nat × BitVec 8)) :
    (putByteList s bytes).regs = s.regs := by
  induction bytes generalizing s with
  | nil => rfl
  | cons p bytes ih => exact ih (putByte s p.1 p.2)

private def storeBytes (a : Addr) (v : BitVec 64) : List (Nat × BitVec 8) :=
  [ (a.toNat + 0, v.extractLsb' 0 8),
    (a.toNat + 1, v.extractLsb' 8 8),
    (a.toNat + 2, v.extractLsb' 16 8),
    (a.toNat + 3, v.extractLsb' 24 8),
    (a.toNat + 4, v.extractLsb' 32 8),
    (a.toNat + 5, v.extractLsb' 40 8),
    (a.toNat + 6, v.extractLsb' 48 8),
    (a.toNat + 7, v.extractLsb' 56 8) ]

private theorem write_ram_plain (s : SailMachine) (a : Addr) (v : BitVec 64) :
    (Functions.write_ram .Write_plain (.Physaddr a) 8 v ()).run s =
      .ok true (putByteList s (storeBytes a v)) := by
  have hw : (PreSail.writeBytes (ue := exception) (n := 8) a.toNat (v : BitVec 64)).run s =
      .ok true (putByteList s (storeBytes a v)) := rfl
  simp only [EStateM.run] at hw
  simp [Functions.write_ram, PreSail.sail_mem_write, EStateM.run, bind, EStateM.bind, pure, EStateM.pure, hw]

private theorem putByteList_mem_agrees (mem : Lantern.Reference.Memory) (s : SailMachine)
    (canRead : Addr → Nat → Bool) (agree : RAMAgrees s mem canRead)
    (a : Addr) (v : BitVec 64) (hfit : a.toNat + 8 ≤ 2 ^ 64) :
    RAMAgrees (putByteList s (storeBytes a v)) (write64 mem a v) canRead := by
  have hstep : ∀ (bytes : List (Nat × BitVec 8)) (m0 : SailMachine) (mem0 : Lantern.Reference.Memory),
      RAMAgrees m0 mem0 canRead →
      (∀ p ∈ bytes, p.1 < 2 ^ 64) →
      RAMAgrees (putByteList m0 bytes)
        (bytes.foldl (fun mm (q, b) => fun x => if x = BitVec.ofNat 64 q then b else mm x) mem0)
        canRead := by
    intro bytes m0 mem0 hag hlt
    induction bytes generalizing m0 mem0 with
    | nil => exact hag
    | cons p rest ih =>
      rcases p with ⟨q, b⟩
      have hq : q < 2 ^ 64 := hlt (q, b) List.mem_cons_self
      have hag1 : RAMAgrees (putByte m0 q b) (fun x => if x = BitVec.ofNat 64 q then b else mem0 x) canRead := by
        intro r hr
        by_cases heq : r = BitVec.ofNat 64 q
        · subst heq
          simp [putByte, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hq]
        · have hne : r.toNat ≠ q := by
            intro hnat; apply heq; apply BitVec.eq_of_toNat_eq; rw [hnat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hq]
          simpa [putByte, Std.ExtHashMap.getElem?_insert, hne.symm, heq] using hag r hr
      exact ih _ _ hag1 (fun z hz => hlt z (List.mem_cons_of_mem _ hz))
  have hlt : ∀ p ∈ storeBytes a v, p.1 < 2 ^ 64 := by
    intro p hp
    simp only [storeBytes, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp; omega)
  have hfold := hstep (storeBytes a v) s mem agree hlt
  have hmem_eq :
      ((storeBytes a v).foldl (fun mm (q, b) => fun x => if x = BitVec.ofNat 64 q then b else mm x) mem) =
        write64 mem a v := by
    funext x
    have ha : ∀ i : Nat, i < 8 → BitVec.ofNat 64 (a.toNat + i) = a + BitVec.ofNat 64 i := fun i hi => by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : a.toNat + i < 2 ^ 64)]
    dsimp only [storeBytes, List.foldl]
    simp only [ha 0 (by omega), ha 1 (by omega), ha 2 (by omega), ha 3 (by omega),
      ha 4 (by omega), ha 5 (by omega), ha 6 (by omega), ha 7 (by omega)]
    unfold write64
    by_cases h7 : x = a + 7#64 <;>
    by_cases h6 : x = a + 6#64 <;>
    by_cases h5 : x = a + 5#64 <;>
    by_cases h4 : x = a + 4#64 <;>
    by_cases h3 : x = a + 3#64 <;>
    by_cases h2 : x = a + 2#64 <;>
    by_cases h1 : x = a + 1#64 <;>
    by_cases h0 : x = a + 0#64 <;>
    simp [h7, h6, h5, h4, h3, h2, h1, h0]
  rwa [hmem_eq] at hfold

private theorem exec_STORE_8 (mem : Lantern.Reference.Memory) (m : SailMachine) (s : CPU)
    (canRead : Addr → Nat → Bool) (hb : BareMachine m) (regs : RegistersAgree m s)
    (agree : RAMAgrees m mem canRead) (base src : Reg)
    (hram : PhysicalDataWrite m (s.reg base) 8) (aligned : (s.reg base).toNat % 8 = 0) :
    let m' := putByteList m (storeBytes (s.reg base) (s.reg src))
    (executeSupported (.Make_instruction_S (.STORE (0#12, .Regidx src, .Regidx base, 8)))).run m =
      .ok (.Retire_Success ()) m' ∧
      m'.regs = m.regs ∧
      RAMAgrees m' (write64 mem (s.reg base) (s.reg src)) canRead := by
  let a := s.reg base
  let v := s.reg src
  obtain ⟨st, hStatus, hMprv⟩ := hb.status
  have hPriv := hb.privilege
  have hadr0 := run_readGpr m s regs base
  have hsrc := run_readGpr m s regs src
  have htr := transformDataAddr_bare m a hb (.Store .Data) (Or.inr rfl)
  have hta := translate_data_bare m a hb (.Store .Data) (Or.inr rfl)
  have hpma := hram.attributes
  have hpmp := hram.protection
  have hord := hram.nonMMIO
  have hpage := split_page_8 m a aligned
  have hal : is_aligned_vaddr (.Virtaddr a) 8 = true := by
    simp only [is_aligned_vaddr, Sail.BitVec.toNatInt, beq_iff_eq]
    rw [Int.ofNat_eq_natCast, Int.tmod_eq_emod_of_nonneg (Int.natCast_nonneg _), ← Int.natCast_emod, aligned]
    rfl
  have hwram := write_ram_plain m a v
  have hm1 : a + (0#12 : BitVec 12).signExtend 64 = a := by simp
  have hwea : (mem_write_ea (.Physaddr a) 8 (.Store .Data) .PBMT_PMA false false false).run m = .ok (.Ok ()) m := by
    simp only [EStateM.run] at hpma hpmp
    simp [mem_write_ea, check_pma_with_pmp_priority, SailME.run, PreSail.PreSailME.run, ExceptT.run, ExceptT.mk,
      ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
      MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind, pure, EStateM.pure,
      hpma, hpmp, Functions.split_misaligned, Functions.bits_of_physaddr,
      Functions.misaligned_order, sys_misaligned_order_decreasing, write_kind_of_flags,
      untilFuelM, untilFuelM.go, PreSail.sail_assert, LeanRV64D.sail_assert, write_ram_ea,
      addInt_zero, show (Splittability.CannotSplit == .CannotSplit) = true from rfl,
      effectivePrivilege, PreSail.readReg, get, MonadState.get, getThe, MonadStateOf.get, EStateM.get,
      hStatus, hMprv, hPriv, a]
  have hwval : (mem_write_value (.Physaddr a) 8 v (.Store .Data) .PBMT_PMA false false false).run m =
      .ok (.Ok true) (putByteList m (storeBytes a v)) := by
    simp only [EStateM.run] at hpma hpmp hord hwram
    simp [mem_write_value, mem_write_value_meta, mem_write_value_priv_meta, checked_mem_write,
      check_pma_with_pmp_priority,
      default_meta, effectivePrivilege, SailME.run, PreSail.PreSailME.run, ExceptT.run, ExceptT.mk,
      ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
      MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind, pure, EStateM.pure,
      PreSail.readReg, get, MonadState.get, getThe, MonadStateOf.get, EStateM.get,
      hStatus, hMprv, hPriv, hpma, hpmp, hord, hwram, Functions.split_misaligned,
      Functions.bits_of_physaddr, Functions.misaligned_order, sys_misaligned_order_decreasing,
      write_kind_of_flags, untilFuelM, untilFuelM.go, PreSail.sail_assert, LeanRV64D.sail_assert,
      addInt_zero, show (Splittability.CannotSplit == .CannotSplit) = true from rfl,
      Sail.BitVec.extractLsb, BitVec.extractLsb, a, v]
  refine ⟨?_, putByteList_regs m (storeBytes a v), putByteList_mem_agrees mem m canRead agree a v hram.inRange⟩
  simp only [EStateM.run] at hadr0 hsrc htr hta hpage hwea hwval
  change (execute_STORE 0#12 (.Regidx src) (.Regidx base) 8).run m = _
  unfold execute_STORE
  dsimp only [a, v] at hadr0 hsrc htr hta hpage hal hm1 hwea hwval
  simp [SailME.run, PreSail.PreSailME.run, ExceptT.run,
    ExceptT.mk, ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM,
    MonadLiftT.monadLift, MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind,
    EStateM.bind, pure, EStateM.pure, PreSail.sail_assert, LeanRV64D.sail_assert,
    show (8 : Int) ≤ Functions.xlen_bytes from by decide,
    is_store_conditional,
    sign_extend, Sail.BitVec.signExtend, get_transformed_data_addr, ext_data_get_addr,
    vmem_write, vmem_write_addr, hadr0, hsrc, hpage, hal, hwea, hwval,
    RETIRE_SUCCESS, effectivePrivilege, translationMode, Functions.not,
    PreSail.readReg, get, MonadState.get, getThe, MonadStateOf.get, EStateM.get,
    hStatus, hMprv, hPriv, show (Privilege.Machine == .Machine) = true from rfl, htr, hta,
    bits_of_virtaddr, Sail.BitVec.extractLsb, BitVec.extractLsb]

private theorem exec_C_LD_off (mem : Lantern.Reference.Memory) (m : SailMachine) (s : CPU)
    (canRead : Addr → Nat → Bool) (hb : BareMachine m) (regs : RegistersAgree m s)
    (agree : RAMAgrees m mem canRead) (uimm : BitVec 5) (crs1 crd : BitVec 3) (rs1 rd : Reg)
    (h1 : creg2reg_idx (.Cregidx crs1) = .Regidx rs1)
    (h2 : creg2reg_idx (.Cregidx crd) = .Regidx rd)
    (imm12 : BitVec 12) (himm : zero_extend (m := 12) (uimm +++ 0b000#3) = imm12)
    (hram : PhysicalDataRead (setNextPC m (s.pc + 2#64)) (s.reg rs1 + imm12.signExtend 64) 8)
    (aligned : (s.reg rs1 + imm12.signExtend 64).toNat % 8 = 0)
    (hperm : ∀ i : Nat, i < 8 → canRead ((s.reg rs1 + imm12.signExtend 64) + BitVec.ofNat 64 i) 1 = true) :
    let ea := s.reg rs1 + imm12.signExtend 64
    (retireScalar 2 (.Make_instruction_C (.C_LD (uimm, .Cregidx crs1, .Cregidx crd)))).run m =
      .ok true (setPC (writeGpr (setNextPC m (s.pc + 2#64)) rd (readValue mem ea 8)) (s.pc + 2#64)) := by
  let next := setNextPC m (s.pc + 2#64)
  have hregs : RegistersAgree next s := regs.next _
  have hb1 : BareMachine next := bare_of_sys hb (SystemRegistersAgree.setNextPC m _)
  have hagree : RAMAgrees next mem canRead := fun p hp => agree p hp
  have hload := exec_LOAD_8 mem next s canRead hb1 hregs hagree imm12 rs1 rd hram aligned hperm
  have hexp : (executeSupported (.Make_instruction_C (.C_LD (uimm, .Cregidx crs1, .Cregidx crd)))).run next =
      .ok (.ExecuteAs (.Make_instruction_L (.LOAD (imm12, .Regidx rs1, .Regidx rd, false, 8)))) next := by
    dsimp only [executeSupported, executeScalar]
    simp [h1, h2, himm]
  have htarget : (writeGpr next rd (readValue mem (s.reg rs1 + imm12.signExtend 64) 8)).regs.get? .nextPC =
      some (s.pc + 2#64) := by
    rw [lookup_writeGpr_nextPC, lookup_setNextPC]
  dsimp only [next] at hexp hload htarget
  simp only [retireScalar, run_bind, run_get_arch_pc m s regs, run_set_next_pc,
    hexp, hload, run_pure, run_tick_pc _ _ htarget]

private theorem exec_C_LI_zero (m : SailMachine) (s : CPU) (h : RegistersAgree m s) (d : Reg) :
    (retireScalar 2 (.Make_instruction_C (.C_LI (0#6, .Regidx d)))).run m =
      .ok true (setPC (writeGpr (setNextPC m (s.pc + 2#64)) d 0#64) (s.pc + 2#64)) := by
  let next := setNextPC m (s.pc + 2#64)
  have hregs : RegistersAgree next s := h.next _
  have hexp : (executeSupported (.Make_instruction_C (.C_LI (0#6, .Regidx d)))).run next =
      .ok (.ExecuteAs (.Make_instruction_I (.ITYPE (0#12, zreg, .Regidx d, .ADDI)))) next := by
    dsimp only [executeSupported, executeScalar]; rfl
  have hz : zreg = .Regidx 0#5 := rfl
  have hbase := exec_ITYPE next s hregs 0#12 0#5 d .ADDI
  dsimp only at hbase
  have hv0 : s.reg 0#5 + (0#12 : BitVec 12).signExtend 64 = 0#64 := by simp [CPU.reg]
  rw [hv0] at hbase
  have htarget : (writeGpr next d 0#64).regs.get? .nextPC = some (s.pc + 2#64) := by
    rw [lookup_writeGpr_nextPC, lookup_setNextPC]
  dsimp only [next] at hexp hbase htarget
  simp only [retireScalar, run_bind, run_get_arch_pc m s h, run_set_next_pc,
    hexp, hz, hbase, run_pure, run_tick_pc _ _ htarget]

private theorem exec_C_BNEZ (m : SailMachine) (s : CPU) (h : RegistersAgree m s) (hb : BareMachine m)
    (imm : BitVec 8) (crs : BitVec 3) (rs : Reg)
    (hc : creg2reg_idx (.Cregidx crs) = .Regidx rs)
    (imm13 : BitVec 13) (himm : sign_extend (m := 13) (imm +++ 0#1) = imm13)
    (haligned : Sail.BitVec.access (s.pc + imm13.signExtend 64) 0 = 0#1) :
    let next := setNextPC m (s.pc + 2#64)
    (retireScalar 2 (.Make_instruction_C (.C_BNEZ (imm, .Cregidx crs)))).run m =
      .ok true (if s.reg rs ≠ 0#64 then
        setPC (setNextPC next (s.pc + imm13.signExtend 64)) (s.pc + imm13.signExtend 64)
      else
        setPC next (s.pc + 2#64)) := by
  let next := setNextPC m (s.pc + 2#64)
  have hregs : RegistersAgree next s := h.next _
  have hb1 : BareMachine next := bare_of_sys hb (SystemRegistersAgree.setNextPC m _)
  have hexp : (executeSupported (.Make_instruction_C (.C_BNEZ (imm, .Cregidx crs)))).run next =
      .ok (.ExecuteAs (.Make_instruction_B (.BTYPE (imm13, zreg, .Regidx rs, .BNE)))) next := by
    dsimp only [executeSupported, executeScalar]
    simp [hc, himm]
  have hz : zreg = .Regidx 0#5 := rfl
  have hr1 := run_readGpr next s hregs rs
  have hr2 := run_readGpr next s hregs 0#5
  have h0 : s.reg 0#5 = 0#64 := rfl
  by_cases hne : s.reg rs ≠ 0#64
  · have hbase : (executeSupported (.Make_instruction_B (.BTYPE (imm13, .Regidx 0#5, .Regidx rs, .BNE)))).run next =
        .ok (.Retire_Success ()) (setNextPC next (s.pc + imm13.signExtend 64)) := by
      simp [executeSupported, executeScalar, execute_BTYPE, hr1, hr2, h0, hne,
        run_readRegister next hregs.pc, sign_extend, Sail.BitVec.signExtend,
        run_jump_to next _ hb1 haligned]
    have hnpc : (setNextPC next (s.pc + imm13.signExtend 64)).regs.get? .nextPC =
        some (s.pc + imm13.signExtend 64) := lookup_setNextPC next _
    dsimp only [next] at hexp hbase hnpc ⊢
    simp only [eq_true hne, ↓reduceIte]
    simp only [retireScalar, run_bind, run_get_arch_pc m s h, run_set_next_pc,
      hexp, hz, hbase, run_pure, run_tick_pc _ _ hnpc]
  · have heq0 : s.reg rs = 0#64 := Classical.not_not.mp hne
    have hbase : (executeSupported (.Make_instruction_B (.BTYPE (imm13, .Regidx 0#5, .Regidx rs, .BNE)))).run next =
        .ok (.Retire_Success ()) next := by
      simp [executeSupported, executeScalar, execute_BTYPE, hr1, hr2, h0, heq0, RETIRE_SUCCESS]
    have hnpc : next.regs.get? .nextPC = some (s.pc + 2#64) := lookup_setNextPC m _
    dsimp only [next] at hexp hbase hnpc ⊢
    simp only [eq_false hne, ↓reduceIte]
    simp only [retireScalar, run_bind, run_get_arch_pc m s h, run_set_next_pc,
      hexp, hz, hbase, run_pure, run_tick_pc _ _ hnpc]

/-! ### Contract Env & Machine Instantiation -/

abbrev Board (base : Addr) (canRead canWrite : Addr → Nat → Bool) (m : SailMachine) : Prop :=
  SailBoard base bytes0.size m ∧ DataBoard m canRead canWrite ∧
  (∀ (m' : SailMachine), SystemRegistersAgree m m' →
    ∀ (off n : Nat), n = 2 ∨ n = 4 → off % n = 0 → off + n ≤ bytes0.size →
      PhysicalFetchRAM m' (base + BitVec.ofNat 64 off) n)

private theorem cpu_with_pc_reg (s : CPU) (p : Addr) (r : Reg) :
    ({ s with pc := p } : CPU).reg r = s.reg r := rfl

abbrev Loaded (base : Addr) (m : SailMachine) : Prop :=
  CodeLoaded base bytes0.size linkedByte m

def instrAccess (s : CPU) : instruction → List DataAccess
  | .Make_instruction_C (.C_LD (uimm, crs1, _)) =>
      let rs1 : Reg := match creg2reg_idx crs1 with | .Regidx r => r
      [⟨false, s.reg rs1 + ((zero_extend (m := 12) (uimm +++ 0b000#3)).signExtend 64), 8⟩]
  | .Make_instruction_L (.LOAD (imm, .Regidx rs1, _, _, w)) =>
      [⟨false, s.reg rs1 + imm.signExtend 64, w.toNat⟩]
  | .Make_instruction_S (.STORE (imm, _, .Regidx rs1, w)) =>
      [⟨true, s.reg rs1 + imm.signExtend 64, w.toNat⟩]
  | _ => []

inductive SailStateRun (canRead : Addr → Nat → Bool) :
    SailMachine → CPU → SailMachine → CPU → List Event → Prop where
  | ret {m m' : SailMachine} {s s' : CPU} {ins : instruction}
      (hret : isRetIns ins = true)
      (hstep : stepScalar.run m = .ok (some ins) m')
      (hagree : RegistersAgree m' s')
      (hram : RAMAgrees m' s'.mem canRead)
      (hmem : m'.mem = m.mem → s'.mem = s.mem) :
      SailStateRun canRead m s m' s'
        [{ pc := s.pc, sp := s.reg 2, accesses := instrAccess s ins, target := none }]
  | step {m m1 m' : SailMachine} {s s1 s' : CPU} {ins : instruction} {evs : List Event}
      (hnret : isRetIns ins = false)
      (hstep : stepScalar.run m = .ok (some ins) m1)
      (hagree : RegistersAgree m1 s1)
      (hram : RAMAgrees m1 s1.mem canRead)
      (hmem : (m1.mem = m.mem → s1.mem = s.mem) ∧
        (∀ d ∈ instrAccess s ins, d.write = true → ∀ p, ¬Within d.address.toNat d.bytes p → s1.mem p = s.mem p))
      (htail : SailStateRun canRead m1 s1 m' s' evs) :
      SailStateRun canRead m s m' s'
        ({ pc := s.pc, sp := s.reg 2, accesses := instrAccess s ins, target := none } :: evs)

private theorem ssr_step_inv {canRead : Addr → Nat → Bool}
    {m m1 m' : SailMachine} {s s' : CPU} {ins : instruction} {evs : List Event}
    (hnret : isRetIns ins = false)
    (hstep : stepScalar.run m = .ok (some ins) m1)
    (hrun : SailStateRun canRead m s m' s' evs) :
    ∃ (s1' : CPU) (evs' : List Event),
      evs = { pc := s.pc, sp := s.reg 2, accesses := instrAccess s ins, target := none } :: evs' ∧
      RegistersAgree m1 s1' ∧
      RAMAgrees m1 s1'.mem canRead ∧
      (m1.mem = m.mem → s1'.mem = s.mem) ∧
      (∀ d ∈ instrAccess s ins, d.write = true → ∀ p, ¬Within d.address.toNat d.bytes p → s1'.mem p = s.mem p) ∧
      SailStateRun canRead m1 s1' m' s' evs' := by
  cases hrun with
  | ret hret' hstep' =>
    rw [hstep] at hstep'
    injection hstep' with hopt
    injection hopt with hins
    subst hins
    simp [hnret] at hret'
  | step _ hstep' hagree' hram' hmem' htail =>
    rw [hstep] at hstep'
    injection hstep' with hopt hm1
    cases hopt
    cases hm1
    exact ⟨_, _, rfl, hagree', hram', hmem'.1, hmem'.2, htail⟩

private theorem ssr_ret_inv {canRead : Addr → Nat → Bool}
    {m m1 m' : SailMachine} {s s' : CPU} {ins : instruction} {evs : List Event}
    (hret : isRetIns ins = true)
    (hstep : stepScalar.run m = .ok (some ins) m1)
    (hrun : SailStateRun canRead m s m' s' evs) :
    m' = m1 ∧
    evs = [{ pc := s.pc, sp := s.reg 2, accesses := instrAccess s ins, target := none }] ∧
    RegistersAgree m1 s' ∧
    RAMAgrees m1 s'.mem canRead ∧
    (m1.mem = m.mem → s'.mem = s.mem) := by
  cases hrun with
  | ret _ hstep' hagree' hram' hmem' =>
    rw [hstep] at hstep'
    injection hstep' with hopt hm1
    cases hopt
    cases hm1
    exact ⟨rfl, rfl, hagree', hram', hmem'⟩
  | step hnret' hstep' =>
    rw [hstep] at hstep'
    injection hstep' with hopt
    injection hopt with hins
    subst hins
    simp [hret] at hnret'

def fixEnv (e : Env) : Prop :=
  e.textBytes = bytes0.size ∧
  e.entryOffset = 0 ∧
  e.view = (RegistersAgree e.sail e.cpu ∧ RAMAgrees e.sail e.cpu.mem e.canRead) ∧
  e.board = Board e.base e.canRead e.canWrite e.sail ∧
  e.placed = Loaded e.base e.sail ∧
  e.imageRead = True ∧
  e.execRun = SailStateRun e.canRead

def machine : Lantern.Contract.Machine Args :=
  Lantern.Proofs.RISCV64.Contract.machine spec argsList fixEnv

private theorem add_off_eq (base : Addr) (k₁ k₂ : Nat) :
    base + BitVec.ofNat 64 k₁ + BitVec.ofNat 64 k₂ = base + BitVec.ofNat 64 (k₁ + k₂) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-! ### Opaque Single-Step Lemmas (`step_0` .. `step_1C`) -/

private theorem step_0 (mem : Memory) (m0 : SailMachine) (s0 : CPU)
    (base : Addr) (canRead canWrite : Addr → Nat → Bool) (a : Args)
    (hfit_e : Fits a.epoch 8) (he_al : a.epoch % 8 = 0)
    (hag : RegistersAgree m0 s0) (hb : Board base canRead canWrite m0) (hl : Loaded base m0)
    (hram : RAMAgrees m0 mem canRead) (hpc : s0.pc = base + BitVec.ofNat 64 0)
    (ha1 : s0.reg 11#5 = addr a.epoch)
    (hperm_e : ∀ j < 8, canRead (addr a.epoch + BitVec.ofNat 64 j) 1 = true) :
    ∃ m1 : SailMachine,
      stepScalar.run m0 = .ok (some i0) m1 ∧
      Board base canRead canWrite m1 ∧
      Loaded base m1 ∧
      m1.mem = m0.mem ∧
      RegistersAgree m1 { writeRegCpu s0 13#5 (readValue mem (addr a.epoch) 8) with pc := base + 2#64 } := by
  let v_ep := readValue mem (addr a.epoch) 8
  let m1 := setPC (writeGpr (setNextPC m0 (base + 2#64)) 13#5 v_ep) (base + 2#64)
  have hsys : SystemRegistersAgree m0 (setNextPC m0 (s0.pc + 2#64)) := SystemRegistersAgree.setNextPC _ _
  have ha_e : s0.reg 11#5 + (0#12 : BitVec 12).signExtend 64 = addr a.epoch := by rw [ha1]; simp
  have he_lt : a.epoch < 2 ^ 64 := by unfold Fits at hfit_e; omega
  have hal_e : (addr a.epoch).toNat = a.epoch := by
    simp [addr, Lantern.Reference.addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt he_lt]
  have hram_e : PhysicalDataRead (setNextPC m0 (s0.pc + 2#64)) (addr a.epoch) 8 :=
    hb.2.1.readPerm _ _ 8 hsys (Or.inr rfl) (by rw [hal_e]; exact he_al) hperm_e
  have hret := exec_C_LD_off mem m0 s0 canRead hb.1.bare hag hram 0#5 3#3 5#3 11#5 13#5
    rfl rfl 0#12 rfl (by rw [ha_e]; exact hram_e) (by rw [ha_e, hal_e]; exact he_al) (by rw [ha_e]; exact hperm_e)
  have heq_pc : s0.pc + 2#64 = base + 2#64 := by rw [hpc, add_off_eq]
  rw [ha_e, heq_pc] at hret
  have hst := stepScalar_of_rvc m0 m1 s0 base bytes0.size linkedByte 0 0x6194#16 i0
    hag hb.1 hl hpc (by rw [bytes0_size]; decide) (by decide)
    (fun _ => by rw [bytes0_size]; decide) lh_00 (by decide) (dec_00 m0 hb.1.bare) hret
  have hsys1 : SystemRegistersAgree m0 m1 :=
    (SystemRegistersAgree.setNextPC _ _).trans
      ((SystemRegistersAgree.writeGpr _ _ _).trans (SystemRegistersAgree.setPC _ _))
  exact ⟨m1, hst, ⟨board_of_sys hb.1 hsys1 rfl, hb.2.1.of_sys hsys1, fun m' hm' => hb.2.2 m' (hsys1.trans hm')⟩, hl, rfl,
    ((hag.next (base + 2#64)).writeGpr 13#5 v_ep).setPC (base + 2#64)⟩

private theorem step_2 (mem : Memory) (m1 : SailMachine) (s1 : CPU)
    (base : Addr) (canRead canWrite : Addr → Nat → Bool) (a : Args)
    (hag : RegistersAgree m1 s1) (hb : Board base canRead canWrite m1) (hl : Loaded base m1)
    (hram : RAMAgrees m1 mem canRead) (hpc : s1.pc = base + BitVec.ofNat 64 2)
    (ha0 : s1.reg 10#5 = addr a.validator)
    (hperm_sl : canRead (addr a.validator + 88#64) 1 = true) :
    ∃ m2 : SailMachine,
      stepScalar.run m1 = .ok (some i2) m2 ∧
      Board base canRead canWrite m2 ∧
      Loaded base m2 ∧
      m2.mem = m1.mem ∧
      RegistersAgree m2 { writeRegCpu s1 14#5 ((mem (addr a.validator + 88#64)).setWidth 64) with pc := base + 6#64 } := by
  let v_sl := (mem (addr a.validator + 88#64)).setWidth 64
  let m2 := setPC (writeGpr (setNextPC m1 (base + 6#64)) 14#5 v_sl) (base + 6#64)
  have hsys : SystemRegistersAgree m1 (setNextPC m1 (s1.pc + 4#64)) := SystemRegistersAgree.setNextPC _ _
  have ha_sl : s1.reg 10#5 + (88#12 : BitVec 12).signExtend 64 = addr a.validator + 88#64 := by rw [ha0]; rfl
  have hram_sl : PhysicalDataRead (setNextPC m1 (s1.pc + 4#64)) (addr a.validator + 88#64) 1 :=
    hb.2.1.readPerm _ _ 1 hsys (Or.inl rfl) (Nat.mod_one _)
      (fun i hi => by
        have hi0 : i = 0 := by omega
        have hbz : BitVec.ofNat 64 i = 0#64 := by rw [hi0]
        rw [hbz, BitVec.add_zero]; exact hperm_sl)
  have hex := exec_LOAD_1u mem (setNextPC m1 (s1.pc + 4#64)) s1 canRead
    (bare_of_sys hb.1.bare hsys) (hag.next _) (fun p hp => hram p hp)
    88#12 10#5 14#5 (by rw [ha_sl]; exact hram_sl) (by rw [ha_sl]; exact hperm_sl)
  have hnpc : (writeGpr (setNextPC m1 (s1.pc + 4#64)) 14#5 v_sl).regs.get? .nextPC = some (s1.pc + 4#64) := by
    rw [lookup_writeGpr_nextPC, lookup_setNextPC]
  rw [ha_sl] at hex
  have hret : (retireScalar 4 i2).run m1 = .ok true m2 := by
    have heq_pc : s1.pc + 4#64 = base + 6#64 := by rw [hpc, add_off_eq]
    dsimp only [m2, v_sl]
    rw [← heq_pc]
    have htick := run_tick_pc _ _ (by dsimp only [v_sl] at hnpc; exact hnpc)
    simp only [retireScalar, run_bind, run_get_arch_pc m1 s1 hag, run_set_next_pc, hex, run_pure]
    rw [htick]
  have hst := stepScalar_of_base m1 m2 s1 base bytes0.size linkedByte 2 0x05854703#32 i2
    hag hb.1 hl hpc (by rw [bytes0_size]; decide) (by decide) lw_02 (by decide) (dec_02 m1 hb.1.bare) hret
  have hsys2 : SystemRegistersAgree m1 m2 :=
    (SystemRegistersAgree.setNextPC _ _).trans
      ((SystemRegistersAgree.writeGpr _ _ _).trans (SystemRegistersAgree.setPC _ _))
  exact ⟨m2, hst, ⟨board_of_sys hb.1 hsys2 rfl, hb.2.1.of_sys hsys2, fun m' hm' => hb.2.2 m' (hsys2.trans hm')⟩, hl, rfl,
    ((hag.next (base + 6#64)).writeGpr 14#5 v_sl).setPC (base + 6#64)⟩

private theorem step_6 (mem : Memory) (m2 : SailMachine) (s2 : CPU)
    (base : Addr) (canRead canWrite : Addr → Nat → Bool) (a : Args)
    (hfit_v : Fits a.validator 128) (hv_al : a.validator % 8 = 0)
    (hag : RegistersAgree m2 s2) (hb : Board base canRead canWrite m2) (hl : Loaded base m2)
    (hram : RAMAgrees m2 mem canRead) (hpc : s2.pc = base + BitVec.ofNat 64 6)
    (ha0 : s2.reg 10#5 = addr a.validator)
    (hperm_act : ∀ j < 8, canRead (addr a.validator + 104#64 + BitVec.ofNat 64 j) 1 = true) :
    ∃ m3 : SailMachine,
      stepScalar.run m2 = .ok (some i6) m3 ∧
      Board base canRead canWrite m3 ∧
      Loaded base m3 ∧
      m3.mem = m2.mem ∧
      RegistersAgree m3 { writeRegCpu s2 15#5 (readValue mem (addr a.validator + 104#64) 8) with pc := base + 8#64 } := by
  let v_act := readValue mem (addr a.validator + 104#64) 8
  let m3 := setPC (writeGpr (setNextPC m2 (base + 8#64)) 15#5 v_act) (base + 8#64)
  have hsys : SystemRegistersAgree m2 (setNextPC m2 (s2.pc + 2#64)) := SystemRegistersAgree.setNextPC _ _
  have ha_act : s2.reg 10#5 + (104#12 : BitVec 12).signExtend 64 = addr a.validator + 104#64 := by rw [ha0]; rfl
  have hv_lt : a.validator + 128 ≤ 2 ^ 64 := by unfold Fits at hfit_v; omega
  have hal_act : (addr a.validator + 104#64).toNat % 8 = 0 := by
    simp only [addr, Lantern.Reference.addr, BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : a.validator < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 104 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : a.validator + 104 < 2 ^ 64)]
    omega
  have hram_act : PhysicalDataRead (setNextPC m2 (s2.pc + 2#64)) (addr a.validator + 104#64) 8 :=
    hb.2.1.readPerm _ _ 8 hsys (Or.inr rfl) hal_act hperm_act
  have hret := exec_C_LD_off mem m2 s2 canRead hb.1.bare hag hram 13#5 2#3 7#3 10#5 15#5
    rfl rfl 104#12 rfl (by rw [ha_act]; exact hram_act) (by rw [ha_act]; exact hal_act) (by rw [ha_act]; exact hperm_act)
  have heq_pc : s2.pc + 2#64 = base + 8#64 := by rw [hpc, add_off_eq]
  rw [ha_act, heq_pc] at hret
  have hst := stepScalar_of_rvc m2 m3 s2 base bytes0.size linkedByte 6 0x753c#16 i6
    hag hb.1 hl hpc (by rw [bytes0_size]; decide) (by decide)
    (fun _ => by rw [bytes0_size]; decide) lh_06 (by decide) (dec_06 m2 hb.1.bare) hret
  have hsys3 : SystemRegistersAgree m2 m3 :=
    (SystemRegistersAgree.setNextPC _ _).trans
      ((SystemRegistersAgree.writeGpr _ _ _).trans (SystemRegistersAgree.setPC _ _))
  exact ⟨m3, hst, ⟨board_of_sys hb.1 hsys3 rfl, hb.2.1.of_sys hsys3, fun m' hm' => hb.2.2 m' (hsys3.trans hm')⟩, hl, rfl,
    ((hag.next (base + 8#64)).writeGpr 15#5 v_act).setPC (base + 8#64)⟩

private theorem step_8 (mem : Memory) (m3 : SailMachine) (s3 : CPU)
    (base : Addr) (canRead canWrite : Addr → Nat → Bool) (a : Args)
    (hfit_v : Fits a.validator 128) (hv_al : a.validator % 8 = 0)
    (hag : RegistersAgree m3 s3) (hb : Board base canRead canWrite m3) (hl : Loaded base m3)
    (hram : RAMAgrees m3 mem canRead) (hpc : s3.pc = base + BitVec.ofNat 64 8)
    (ha0 : s3.reg 10#5 = addr a.validator)
    (hperm_wit : ∀ j < 8, canRead (addr a.validator + 120#64 + BitVec.ofNat 64 j) 1 = true) :
    ∃ m4 : SailMachine,
      stepScalar.run m3 = .ok (some i8) m4 ∧
      Board base canRead canWrite m4 ∧
      Loaded base m4 ∧
      m4.mem = m3.mem ∧
      RegistersAgree m4 { writeRegCpu s3 16#5 (readValue mem (addr a.validator + 120#64) 8) with pc := base + 12#64 } := by
  let v_wit := readValue mem (addr a.validator + 120#64) 8
  let m4 := setPC (writeGpr (setNextPC m3 (base + 12#64)) 16#5 v_wit) (base + 12#64)
  have hsys : SystemRegistersAgree m3 (setNextPC m3 (s3.pc + 4#64)) := SystemRegistersAgree.setNextPC _ _
  have ha_wit : s3.reg 10#5 + (120#12 : BitVec 12).signExtend 64 = addr a.validator + 120#64 := by rw [ha0]; rfl
  have hv_lt : a.validator + 128 ≤ 2 ^ 64 := by unfold Fits at hfit_v; omega
  have hal_wit : (addr a.validator + 120#64).toNat % 8 = 0 := by
    simp only [addr, Lantern.Reference.addr, BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : a.validator < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 120 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : a.validator + 120 < 2 ^ 64)]
    omega
  have hram_wit : PhysicalDataRead (setNextPC m3 (s3.pc + 4#64)) (addr a.validator + 120#64) 8 :=
    hb.2.1.readPerm _ _ 8 hsys (Or.inr rfl) hal_wit hperm_wit
  have hex := exec_LOAD_8 mem (setNextPC m3 (s3.pc + 4#64)) s3 canRead
    (bare_of_sys hb.1.bare hsys) (hag.next _) (fun p hp => hram p hp)
    120#12 10#5 16#5 (by rw [ha_wit]; exact hram_wit) (by rw [ha_wit]; exact hal_wit) (by rw [ha_wit]; exact hperm_wit)
  have hnpc : (writeGpr (setNextPC m3 (s3.pc + 4#64)) 16#5 v_wit).regs.get? .nextPC = some (s3.pc + 4#64) := by
    rw [lookup_writeGpr_nextPC, lookup_setNextPC]
  rw [ha_wit] at hex
  have hret : (retireScalar 4 i8).run m3 = .ok true m4 := by
    have heq_pc : s3.pc + 4#64 = base + 12#64 := by rw [hpc, add_off_eq]
    dsimp only [m4, v_wit]
    rw [← heq_pc]
    have htick := run_tick_pc _ _ (by dsimp only [v_wit] at hnpc; exact hnpc)
    simp only [retireScalar, run_bind, run_get_arch_pc m3 s3 hag, run_set_next_pc, hex, run_pure]
    rw [htick]
  have hst := stepScalar_of_base m3 m4 s3 base bytes0.size linkedByte 8 0x07853803#32 i8
    hag hb.1 hl hpc (by rw [bytes0_size]; decide) (by decide) lw_08 (by decide) (dec_08 m3 hb.1.bare) hret
  have hsys4 : SystemRegistersAgree m3 m4 :=
    (SystemRegistersAgree.setNextPC _ _).trans
      ((SystemRegistersAgree.writeGpr _ _ _).trans (SystemRegistersAgree.setPC _ _))
  exact ⟨m4, hst, ⟨board_of_sys hb.1 hsys4 rfl, hb.2.1.of_sys hsys4, fun m' hm' => hb.2.2 m' (hsys4.trans hm')⟩, hl, rfl,
    ((hag.next (base + 12#64)).writeGpr 16#5 v_wit).setPC (base + 12#64)⟩

private theorem step_C (m4 : SailMachine) (s4 : CPU)
    (base : Addr) (canRead canWrite : Addr → Nat → Bool)
    (hag : RegistersAgree m4 s4) (hb : Board base canRead canWrite m4) (hl : Loaded base m4)
    (hpc : s4.pc = base + BitVec.ofNat 64 12) :
    ∃ m5 : SailMachine,
      stepScalar.run m4 = .ok (some iC) m5 ∧
      Board base canRead canWrite m5 ∧
      Loaded base m5 ∧
      m5.mem = m4.mem ∧
      RegistersAgree m5 { writeRegCpu s4 5#5 0#64 with pc := base + 14#64 } := by
  let m5 := setPC (writeGpr (setNextPC m4 (base + 14#64)) 5#5 0#64) (base + 14#64)
  have hret := exec_C_LI_zero m4 s4 hag 5#5
  have heq_pc : s4.pc + 2#64 = base + 14#64 := by rw [hpc, add_off_eq]
  rw [heq_pc] at hret
  have hst := stepScalar_of_rvc m4 m5 s4 base bytes0.size linkedByte 12 0x4281#16 iC
    hag hb.1 hl hpc (by rw [bytes0_size]; decide) (by decide)
    (fun _ => by rw [bytes0_size]; decide) lh_0c (by decide) (dec_0c m4 hb.1.bare) hret
  have hsys5 : SystemRegistersAgree m4 m5 :=
    (SystemRegistersAgree.setNextPC _ _).trans
      ((SystemRegistersAgree.writeGpr _ _ _).trans (SystemRegistersAgree.setPC _ _))
  exact ⟨m5, hst, ⟨board_of_sys hb.1 hsys5 rfl, hb.2.1.of_sys hsys5, fun m' hm' => hb.2.2 m' (hsys5.trans hm')⟩, hl, rfl,
    ((hag.next (base + 14#64)).writeGpr 5#5 0#64).setPC (base + 14#64)⟩

private theorem step_E_ne (m5 : SailMachine) (s5 : CPU)
    (base : Addr) (canRead canWrite : Addr → Nat → Bool)
    (hag : RegistersAgree m5 s5) (hb : Board base canRead canWrite m5) (hl : Loaded base m5)
    (hpc : s5.pc = base + BitVec.ofNat 64 14) (hne : s5.reg 14#5 ≠ 0#64) :
    ∃ m6 : SailMachine,
      stepScalar.run m5 = .ok (some iE) m6 ∧
      Board base canRead canWrite m6 ∧
      Loaded base m6 ∧
      m6.mem = m5.mem ∧
      RegistersAgree m6 { s5 with pc := base + 24#64 } := by
  have halign24 : Sail.BitVec.access (s5.pc + (10#13 : BitVec 13).signExtend 64) 0 = 0#1 := by
    have h24 : s5.pc + (10#13 : BitVec 13).signExtend 64 = base + BitVec.ofNat 64 24 := by
      rw [hpc, show (10#13 : BitVec 13).signExtend 64 = 10#64 from by decide, add_off_eq]
    rw [h24]
    exact pc_access_even base bytes0.size 24 hb.1.baseAligned hb.1.inRange (by rw [bytes0_size]; decide) (by decide)
  let m6 := setPC (setNextPC (setNextPC m5 (base + 16#64)) (base + 24#64)) (base + 24#64)
  have hret := exec_C_BNEZ m5 s5 hag hb.1.bare 5#8 6#3 14#5 rfl 10#13 (by decide) halign24
  have hpc_next : s5.pc + 2#64 = base + 16#64 := by rw [hpc, add_off_eq]
  have hpc_tgt : s5.pc + (10#13 : BitVec 13).signExtend 64 = base + 24#64 := by
    rw [hpc, show (10#13 : BitVec 13).signExtend 64 = 10#64 from by decide, add_off_eq]
  dsimp only at hret
  simp only [eq_true hne, ↓reduceIte] at hret
  rw [hpc_next, hpc_tgt] at hret
  have hst := stepScalar_of_rvc m5 m6 s5 base bytes0.size linkedByte 14 0xe709#16 iE
    hag hb.1 hl hpc (by rw [bytes0_size]; decide) (by decide)
    (fun _ => by rw [bytes0_size]; decide) lh_0e (by decide) (dec_0e m5 hb.1.bare) hret
  have hsys6 : SystemRegistersAgree m5 m6 :=
    (SystemRegistersAgree.setNextPC _ _).trans
      ((SystemRegistersAgree.setNextPC _ _).trans (SystemRegistersAgree.setPC _ _))
  exact ⟨m6, hst, ⟨board_of_sys hb.1 hsys6 rfl, hb.2.1.of_sys hsys6, fun m' hm' => hb.2.2 m' (hsys6.trans hm')⟩, hl, rfl,
    ((hag.next (base + 16#64)).next (base + 24#64)).setPC (base + 24#64)⟩

private theorem step_E_eq (m5 : SailMachine) (s5 : CPU)
    (base : Addr) (canRead canWrite : Addr → Nat → Bool)
    (hag : RegistersAgree m5 s5) (hb : Board base canRead canWrite m5) (hl : Loaded base m5)
    (hpc : s5.pc = base + BitVec.ofNat 64 14) (heq : s5.reg 14#5 = 0#64) :
    ∃ m6 : SailMachine,
      stepScalar.run m5 = .ok (some iE) m6 ∧
      Board base canRead canWrite m6 ∧
      Loaded base m6 ∧
      m6.mem = m5.mem ∧
      RegistersAgree m6 { s5 with pc := base + 16#64 } := by
  have halign24 : Sail.BitVec.access (s5.pc + (10#13 : BitVec 13).signExtend 64) 0 = 0#1 := by
    have h24 : s5.pc + (10#13 : BitVec 13).signExtend 64 = base + BitVec.ofNat 64 24 := by
      rw [hpc, show (10#13 : BitVec 13).signExtend 64 = 10#64 from by decide, add_off_eq]
    rw [h24]
    exact pc_access_even base bytes0.size 24 hb.1.baseAligned hb.1.inRange (by rw [bytes0_size]; decide) (by decide)
  have hne_f : ¬(s5.reg 14#5 ≠ 0#64) := Classical.not_not.mpr heq
  let m6 := setPC (setNextPC m5 (base + 16#64)) (base + 16#64)
  have hret := exec_C_BNEZ m5 s5 hag hb.1.bare 5#8 6#3 14#5 rfl 10#13 (by decide) halign24
  have hpc_next : s5.pc + 2#64 = base + 16#64 := by rw [hpc, add_off_eq]
  dsimp only at hret
  simp only [eq_false hne_f, ↓reduceIte] at hret
  rw [hpc_next] at hret
  have hst := stepScalar_of_rvc m5 m6 s5 base bytes0.size linkedByte 14 0xe709#16 iE
    hag hb.1 hl hpc (by rw [bytes0_size]; decide) (by decide)
    (fun _ => by rw [bytes0_size]; decide) lh_0e (by decide) (dec_0e m5 hb.1.bare) hret
  have hsys6 : SystemRegistersAgree m5 m6 :=
    (SystemRegistersAgree.setNextPC _ _).trans (SystemRegistersAgree.setPC _ _)
  exact ⟨m6, hst, ⟨board_of_sys hb.1 hsys6 rfl, hb.2.1.of_sys hsys6, fun m' hm' => hb.2.2 m' (hsys6.trans hm')⟩, hl, rfl,
    (hag.next (base + 16#64)).setPC (base + 16#64)⟩

private theorem step_10_lt (m6 : SailMachine) (s6 : CPU)
    (base : Addr) (canRead canWrite : Addr → Nat → Bool)
    (hag : RegistersAgree m6 s6) (hb : Board base canRead canWrite m6) (hl : Loaded base m6)
    (hpc : s6.pc = base + BitVec.ofNat 64 16) (hlt : (s6.reg 13#5).toNat < (s6.reg 15#5).toNat) :
    ∃ m7 : SailMachine,
      stepScalar.run m6 = .ok (some i10) m7 ∧
      Board base canRead canWrite m7 ∧
      Loaded base m7 ∧
      m7.mem = m6.mem ∧
      RegistersAgree m7 { s6 with pc := base + 24#64 } := by
  have halign_bltu : Sail.BitVec.access (s6.pc + (8#13 : BitVec 13).signExtend 64) 0 = 0#1 := by
    have h24 : s6.pc + (8#13 : BitVec 13).signExtend 64 = base + BitVec.ofNat 64 24 := by
      rw [hpc, show (8#13 : BitVec 13).signExtend 64 = 8#64 from by decide, add_off_eq]
    rw [h24]
    exact pc_access_even base bytes0.size 24 hb.1.baseAligned hb.1.inRange (by rw [bytes0_size]; decide) (by decide)
  let m7 := setPC (setNextPC (setNextPC m6 (base + 20#64)) (base + 24#64)) (base + 24#64)
  let hnext := setNextPC m6 (s6.pc + 4#64)
  have hex := exec_BLTU hnext s6 (hag.next _) (bare_of_sys hb.1.bare (SystemRegistersAgree.setNextPC _ _)) 8#13 15#5 13#5 halign_bltu
  simp only [eq_true hlt, ↓reduceIte] at hex
  have hnpc : (setNextPC hnext (s6.pc + (8#13 : BitVec 13).signExtend 64)).regs.get? .nextPC =
      some (s6.pc + (8#13 : BitVec 13).signExtend 64) := lookup_setNextPC hnext _
  have hret : (retireScalar 4 i10).run m6 = .ok true m7 := by
    have hpc_n : s6.pc + 4#64 = base + 20#64 := by rw [hpc, add_off_eq]
    have hpc_t : s6.pc + (8#13 : BitVec 13).signExtend 64 = base + 24#64 := by
      rw [hpc, show (8#13 : BitVec 13).signExtend 64 = 8#64 from by decide, add_off_eq]
    dsimp only [m7]
    rw [← hpc_t]
    change (retireScalar 4 i10).run m6 = _
    simp only [retireScalar, run_bind, run_get_arch_pc m6 s6 hag, run_set_next_pc, hpc_n]
    dsimp only [hnext] at hex hnpc
    rw [hpc_n] at hex hnpc
    rw [hex]; simp only [run_bind, run_pure]; rw [run_tick_pc _ _ hnpc]
  have hst := stepScalar_of_base m6 m7 s6 base bytes0.size linkedByte 16 0x00f6e463#32 i10
    hag hb.1 hl hpc (by rw [bytes0_size]; decide) (by decide) lw_10 (by decide) (dec_10 m6 hb.1.bare) hret
  have hsys7 : SystemRegistersAgree m6 m7 :=
    (SystemRegistersAgree.setNextPC _ _).trans
      ((SystemRegistersAgree.setNextPC _ _).trans (SystemRegistersAgree.setPC _ _))
  exact ⟨m7, hst, ⟨board_of_sys hb.1 hsys7 rfl, hb.2.1.of_sys hsys7, fun m' hm' => hb.2.2 m' (hsys7.trans hm')⟩, hl, rfl,
    ((hag.next (base + 20#64)).next (base + 24#64)).setPC (base + 24#64)⟩

private theorem step_10_ge (m6 : SailMachine) (s6 : CPU)
    (base : Addr) (canRead canWrite : Addr → Nat → Bool)
    (hag : RegistersAgree m6 s6) (hb : Board base canRead canWrite m6) (hl : Loaded base m6)
    (hpc : s6.pc = base + BitVec.ofNat 64 16) (hge : ¬((s6.reg 13#5).toNat < (s6.reg 15#5).toNat)) :
    ∃ m7 : SailMachine,
      stepScalar.run m6 = .ok (some i10) m7 ∧
      Board base canRead canWrite m7 ∧
      Loaded base m7 ∧
      m7.mem = m6.mem ∧
      RegistersAgree m7 { s6 with pc := base + 20#64 } := by
  have halign_bltu : Sail.BitVec.access (s6.pc + (8#13 : BitVec 13).signExtend 64) 0 = 0#1 := by
    have h24 : s6.pc + (8#13 : BitVec 13).signExtend 64 = base + BitVec.ofNat 64 24 := by
      rw [hpc, show (8#13 : BitVec 13).signExtend 64 = 8#64 from by decide, add_off_eq]
    rw [h24]
    exact pc_access_even base bytes0.size 24 hb.1.baseAligned hb.1.inRange (by rw [bytes0_size]; decide) (by decide)
  let m7 := setPC (setNextPC m6 (base + 20#64)) (base + 20#64)
  let hnext := setNextPC m6 (s6.pc + 4#64)
  have hex := exec_BLTU hnext s6 (hag.next _) (bare_of_sys hb.1.bare (SystemRegistersAgree.setNextPC _ _)) 8#13 15#5 13#5 halign_bltu
  simp only [eq_false hge, ↓reduceIte] at hex
  have hnpc : hnext.regs.get? .nextPC = some (s6.pc + 4#64) := lookup_setNextPC m6 _
  have hret : (retireScalar 4 i10).run m6 = .ok true m7 := by
    have hpc_n : s6.pc + 4#64 = base + 20#64 := by rw [hpc, add_off_eq]
    dsimp only [m7]
    rw [← hpc_n]
    change (retireScalar 4 i10).run m6 = _
    simp only [retireScalar, run_bind, run_get_arch_pc m6 s6 hag, run_set_next_pc, hpc_n]
    dsimp only [hnext] at hex hnpc
    rw [hpc_n] at hex hnpc
    rw [hex]; simp only [run_bind, run_pure]; rw [run_tick_pc _ _ hnpc]
  have hst := stepScalar_of_base m6 m7 s6 base bytes0.size linkedByte 16 0x00f6e463#32 i10
    hag hb.1 hl hpc (by rw [bytes0_size]; decide) (by decide) lw_10 (by decide) (dec_10 m6 hb.1.bare) hret
  have hsys7 : SystemRegistersAgree m6 m7 :=
    (SystemRegistersAgree.setNextPC _ _).trans (SystemRegistersAgree.setPC _ _)
  exact ⟨m7, hst, ⟨board_of_sys hb.1 hsys7 rfl, hb.2.1.of_sys hsys7, fun m' hm' => hb.2.2 m' (hsys7.trans hm')⟩, hl, rfl,
    (hag.next (base + 20#64)).setPC (base + 20#64)⟩

private theorem step_14 (m7 : SailMachine) (s7 : CPU)
    (base : Addr) (canRead canWrite : Addr → Nat → Bool)
    (hag : RegistersAgree m7 s7) (hb : Board base canRead canWrite m7) (hl : Loaded base m7)
    (hpc : s7.pc = base + BitVec.ofNat 64 20) :
    let v_sltu : Addr := if (s7.reg 13#5).toNat < (s7.reg 16#5).toNat then 1 else 0
    ∃ m8 : SailMachine,
      stepScalar.run m7 = .ok (some i14) m8 ∧
      Board base canRead canWrite m8 ∧
      Loaded base m8 ∧
      m8.mem = m7.mem ∧
      RegistersAgree m8 { writeRegCpu s7 5#5 v_sltu with pc := base + 24#64 } := by
  let v_sltu : Addr := if (s7.reg 13#5).toNat < (s7.reg 16#5).toNat then 1 else 0
  let m8 := setPC (writeGpr (setNextPC m7 (base + 24#64)) 5#5 v_sltu) (base + 24#64)
  have hret := retire_alu_reg m7 s7 hag 4 i14 5#5 v_sltu
    (exec_RTYPE (setNextPC m7 (s7.pc + 4#64)) s7 (hag.next _) 16#5 13#5 5#5 .SLTU)
  have hpc_n : s7.pc + 4#64 = base + 24#64 := by rw [hpc, add_off_eq]
  rw [hpc_n] at hret
  have hst := stepScalar_of_base m7 m8 s7 base bytes0.size linkedByte 20 0x0106b2b3#32 i14
    hag hb.1 hl hpc (by rw [bytes0_size]; decide) (by decide) lw_14 (by decide) (dec_14 m7 hb.1.bare) hret
  have hsys8 : SystemRegistersAgree m7 m8 :=
    (SystemRegistersAgree.setNextPC _ _).trans
      ((SystemRegistersAgree.writeGpr _ _ _).trans (SystemRegistersAgree.setPC _ _))
  exact ⟨m8, hst, ⟨board_of_sys hb.1 hsys8 rfl, hb.2.1.of_sys hsys8, fun m' hm' => hb.2.2 m' (hsys8.trans hm')⟩, hl, rfl,
    ((hag.next (base + 24#64)).writeGpr 5#5 v_sltu).setPC (base + 24#64)⟩

private theorem step_18 (mem : Memory) (mt : SailMachine) (st : CPU)
    (base : Addr) (canRead canWrite : Addr → Nat → Bool) (a : Args) (v_out : BitVec 64)
    (hfit_o : Fits a.out 8) (ho_al : a.out % 8 = 0)
    (hagt : RegistersAgree mt st) (hbt : Board base canRead canWrite mt) (hlt : Loaded base mt)
    (hramt : RAMAgrees mt mem canRead) (hpct : st.pc = base + BitVec.ofNat 64 24)
    (ha2t : st.reg 12#5 = addr a.out) (ht0t : st.reg 5#5 = v_out)
    (hperm_out : ∀ j < 8, canWrite (addr a.out + BitVec.ofNat 64 j) 1 = true)
    (hdisj : ∀ i < bytes0.size, (base + BitVec.ofNat 64 i) ∉ DataAccess.addresses ⟨true, addr a.out, 8⟩) :
    ∃ mt1 : SailMachine,
      stepScalar.run mt = .ok (some i18) mt1 ∧
      Board base canRead canWrite mt1 ∧
      Loaded base mt1 ∧
      RegistersAgree mt1 { st with pc := base + 28#64 } ∧
      RAMAgrees mt1 (write64 mem (addr a.out) v_out) canRead := by
  let mt1 := setPC (putByteList (setNextPC mt (base + 28#64)) (storeBytes (addr a.out) v_out)) (base + 28#64)
  have hsys : SystemRegistersAgree mt (setNextPC mt (st.pc + 4#64)) := SystemRegistersAgree.setNextPC _ _
  have ho_lt : a.out + 8 ≤ 2 ^ 64 := by unfold Fits at hfit_o; omega
  have hal_o : (addr a.out).toNat = a.out := by
    simp [addr, Lantern.Reference.addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a.out < 2 ^ 64)]
  have hram_out : PhysicalDataWrite (setNextPC mt (st.pc + 4#64)) (addr a.out) 8 :=
    hbt.2.1.writePerm _ _ hsys (by rw [hal_o]; exact ho_al) hperm_out
  have hst_res := exec_STORE_8 mem (setNextPC mt (st.pc + 4#64)) st canRead
    (bare_of_sys hbt.1.bare hsys) (hagt.next _) (fun p hp => hramt p hp)
    12#5 5#5 (by rw [ha2t]; exact hram_out) (by rw [ha2t, hal_o]; exact ho_al)
  have heq_pc : st.pc + 4#64 = base + 28#64 := by rw [hpct, add_off_eq]
  have hnpc : (putByteList (setNextPC mt (st.pc + 4#64)) (storeBytes (st.reg 12#5) (st.reg 5#5))).regs.get? .nextPC =
      some (st.pc + 4#64) := by
    rw [hst_res.2.1]; exact lookup_setNextPC mt _
  have hret : (retireScalar 4 i18).run mt = .ok true mt1 := by
    dsimp only [mt1]
    rw [← heq_pc, ← ha2t, ← ht0t]
    simp only [retireScalar, run_bind, run_get_arch_pc mt st hagt, run_set_next_pc,
      hst_res.1, run_pure, run_tick_pc _ _ hnpc]
  have hst18 := stepScalar_of_base mt mt1 st base bytes0.size linkedByte 24 0x00563023#32 i18
    hagt hbt.1 hlt hpct (by rw [bytes0_size]; decide) (by decide) lw_18 (by decide) (dec_18 mt hbt.1.bare) hret
  have hsys_t1 : SystemRegistersAgree mt mt1 := by
    intro r hr
    dsimp only [mt1, setPC]
    rw [get_insert_other _ _ _ _ (Ne.symm hr.1), putByteList_regs]
    exact get_insert_other _ _ _ _ (Ne.symm hr.2.1)
  have hbt1 : Board base canRead canWrite mt1 :=
    ⟨⟨hbt.1.baseAligned, hbt.1.inRange, bare_of_sys hbt.1.bare hsys_t1,
       fun m' hm' _ => hbt.2.2 m' (hsys_t1.trans hm')⟩,
     hbt.2.1.of_sys hsys_t1, fun m' hm' => hbt.2.2 m' (hsys_t1.trans hm')⟩
  have hlt1 : Loaded base mt1 := by
    intro i hi
    have hne_out := hdisj i hi
    have hnot_in : ∀ q ∈ storeBytes (addr a.out) v_out, q.1 ≠ (base + BitVec.ofNat 64 i).toNat := by
      intro q hq heq
      apply hne_out
      simp only [DataAccess.addresses, List.mem_map, List.mem_range]
      have hj : ∃ j < 8, q.1 = (addr a.out).toNat + j := by
        simp only [storeBytes, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨0, by omega, rfl⟩
        · exact ⟨1, by omega, rfl⟩
        · exact ⟨2, by omega, rfl⟩
        · exact ⟨3, by omega, rfl⟩
        · exact ⟨4, by omega, rfl⟩
        · exact ⟨5, by omega, rfl⟩
        · exact ⟨6, by omega, rfl⟩
        · exact ⟨7, by omega, rfl⟩
      rcases hj with ⟨j, hj, hqj⟩
      refine ⟨j, hj, ?_⟩
      apply BitVec.eq_of_toNat_eq
      rw [← heq, hqj, BitVec.toNat_add, hal_o, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : j < 2 ^ 64), Nat.mod_eq_of_lt (by omega : a.out + j < 2 ^ 64)]
    have hget : ∀ (bytes : List (Nat × BitVec 8)) (mm : SailMachine) (k : Nat),
        (∀ p ∈ bytes, p.1 ≠ k) → (putByteList mm bytes).mem.get? k = mm.mem.get? k := by
      intro bytes mm k hk
      induction bytes generalizing mm with
      | nil => rfl
      | cons p rest ih =>
        change (putByteList (putByte mm p.1 p.2) rest).mem.get? k = mm.mem.get? k
        rw [ih (putByte mm p.1 p.2) (fun z hz => hk z (List.mem_cons_of_mem _ hz))]
        have hne_p : (p.1 == k) = false := decide_eq_false (hk p List.mem_cons_self)
        change (mm.mem.insert p.1 p.2)[k]? = mm.mem[k]?
        simp [Std.ExtHashMap.getElem?_insert, hne_p]
    change mt1.mem.get? _ = _
    dsimp only [mt1, setPC]
    rw [hget _ _ _ hnot_in]
    exact hlt i hi
  have hagt_exp : RegistersAgree mt1 { st with pc := base + 28#64 } := by
    have hreg_eq : (putByteList (setNextPC mt (base + 28#64)) (storeBytes (addr a.out) v_out)).regs =
        (setNextPC mt (base + 28#64)).regs := putByteList_regs _ _
    constructor
    · exact Std.ExtDHashMap.get?_insert_self
    · intro r
      by_cases hr0 : r = 0
      · subst hr0; simp [readGpr, CPU.reg]
      · have hg := (hagt.next (base + 28#64)).gprs r
        dsimp only [readGpr] at hg ⊢
        rw [ite_eq_right hr0] at hg ⊢
        dsimp only [mt1, setPC]
        rw [get_insert_other _ _ _ _ (Ne.symm (gpr_ne_pc r)), hreg_eq]
        exact hg
  have hmt1_ram : RAMAgrees mt1 (write64 mem (addr a.out) v_out) canRead := by
    intro p hp
    have h := hst_res.2.2 p hp
    rw [heq_pc, ha2t, ht0t] at h
    exact h
  exact ⟨mt1, hst18, hbt1, hlt1, hagt_exp, hmt1_ram⟩

private theorem step_1C (mt1 : SailMachine) (st1 : CPU)
    (base : Addr) (canRead canWrite : Addr → Nat → Bool)
    (hagt1 : RegistersAgree mt1 st1) (hbt1 : Board base canRead canWrite mt1) (hlt1 : Loaded base mt1)
    (hpc_t1 : st1.pc = base + BitVec.ofNat 64 28) :
    ∃ mt2 : SailMachine,
      stepScalar.run mt1 = .ok (some i1C) mt2 ∧
      Board base canRead canWrite mt2 ∧
      Loaded base mt2 ∧
      mt2.mem = mt1.mem ∧
      RegistersAgree mt2 { writeRegCpu st1 10#5 0#64 with pc := base + 30#64 } := by
  let mt2 := setPC (writeGpr (setNextPC mt1 (base + 30#64)) 10#5 0#64) (base + 30#64)
  have hret := exec_C_LI_zero mt1 st1 hagt1 10#5
  have heq_pc : st1.pc + 2#64 = base + 30#64 := by rw [hpc_t1, add_off_eq]
  rw [heq_pc] at hret
  have hst1c := stepScalar_of_rvc mt1 mt2 st1 base bytes0.size linkedByte 28 0x4501#16 i1C
    hagt1 hbt1.1 hlt1 hpc_t1 (by rw [bytes0_size]; decide) (by decide)
    (fun _ => by rw [bytes0_size]; decide) lh_1c (by decide) (dec_1c mt1 hbt1.1.bare) hret
  have hsys_t2 : SystemRegistersAgree mt1 mt2 :=
    (SystemRegistersAgree.setNextPC _ _).trans
      ((SystemRegistersAgree.writeGpr _ _ _).trans (SystemRegistersAgree.setPC _ _))
  exact ⟨mt2, hst1c, ⟨board_of_sys hbt1.1 hsys_t2 rfl, hbt1.2.1.of_sys hsys_t2, fun m' hm' => hbt1.2.2 m' (hsys_t2.trans hm')⟩, hlt1, rfl,
    ((hagt1.next (base + 30#64)).writeGpr 10#5 0#64).setPC (base + 30#64)⟩

private theorem eval_fn (e : Env) (m : Memory) (a : Args)
    (hent : spec.entry m a) (hfix : fixEnv e)
    (hadm : Admissible (argsList a) (spec.stackBound .riscv64 m a)
      (spec.readable m a) (spec.writable m a) e m)
    {f : Final} {evs : List Event} (hrun : e.execRun e.sail e.cpu f.sail f.cpu evs) :
    let readsAcc : List DataAccess :=
      [⟨false, addr a.epoch, 8⟩, ⟨false, addr a.validator + 88#64, 1⟩,
       ⟨false, addr a.validator + 104#64, 8⟩, ⟨false, addr a.validator + 120#64, 8⟩]
    Contract.project e f.cpu evs =
      { status := Status.OK
        after := write64 m (addr a.out) (if ref m a then 1#64 else 0#64)
        reads := ((readsAcc.flatMap DataAccess.addresses).filter
          fun p => !decide (Contract.stack e p) && !decide (Contract.image e p))
        writes := ((DataAccess.addresses ⟨true, addr a.out, 8⟩).filter
          fun p => !decide (Contract.stack e p) && !decide (Contract.image e p))
        calls := []
        effects := []
        stack := 0
        steps := evs.length } ∧
    evs.length =
      (if u8At m (a.validator + 88) ≠ 0 then 9
       else if u64At m a.epoch < u64At m (a.validator + 104) then 10
       else 11) ∧
    (∀ p, f.cpu.mem p = write64 m (addr a.out) (if ref m a then 1#64 else 0#64) p) ∧
    Contract.Returned e f ∧
    (∀ p ∈ readsAcc.flatMap DataAccess.addresses, spec.readable m a p) ∧
    (∀ p ∈ DataAccess.addresses ⟨true, addr a.out, 8⟩, spec.writable m a p) := by
  rcases hent with ⟨hv_al, he_al, ho_al, hfit_v, hfit_e, hfit_o, _, _⟩
  rcases hfix with ⟨htext, hentry, hview_eq, hboard_eq, hload_eq, _, hexec⟩
  rw [hexec] at hrun
  have hview0 : RegistersAgree e.sail e.cpu ∧ RAMAgrees e.sail e.cpu.mem e.canRead := by
    rw [← hview_eq]; exact hadm.view
  have hboard0 : Board e.base e.canRead e.canWrite e.sail := by
    rw [← hboard_eq]; exact hadm.board
  have hload0 : Loaded e.base e.sail := by rw [← hload_eq]; exact hadm.placed
  have hmem0 := hadm.memory
  have hpc0 : e.cpu.pc = e.base + BitVec.ofNat 64 0 := by simpa [hentry] using hadm.pc
  have ha0 : e.cpu.reg 10#5 = addr a.validator := by simpa [argsList] using hadm.argRegs 0 (by simp [argsList])
  have ha1 : e.cpu.reg 11#5 = addr a.epoch := by simpa [argsList] using hadm.argRegs 1 (by simp [argsList])
  have ha2 : e.cpu.reg 12#5 = addr a.out := by simpa [argsList] using hadm.argRegs 2 (by simp [argsList])
  have hram_m0 : RAMAgrees e.sail m e.canRead := fun p hp => by have h := hview0.2 p hp; rwa [hmem0 p] at h
  have addr_add_nat : ∀ k j : Nat, k + j < 2 ^ 64 → addr k + BitVec.ofNat 64 j = addr (k + j) := by
    intro k j hkj
    apply BitVec.eq_of_toNat_eq
    simp [addr, Lantern.Reference.addr, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
      Nat.mod_eq_of_lt hkj]
  have addr_toNat : ∀ k : Nat, k < 2 ^ 64 → (addr k).toNat = k := by
    intro k hk; simp [addr, Lantern.Reference.addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]
  have hperm_e : ∀ j < 8, e.canRead (addr a.epoch + BitVec.ofNat 64 j) 1 = true := by
    intro j hj
    apply hadm.readPerm; right
    rw [addr_add_nat a.epoch j (by unfold Fits at hfit_e; omega)]
    dsimp only [Within, addr, Lantern.Reference.addr]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit_e; omega)]; omega
  have hperm_sl : e.canRead (addr a.validator + 88#64) 1 = true := by
    apply hadm.readPerm; left
    rw [show (88#64 : Addr) = BitVec.ofNat 64 88 from rfl,
      addr_add_nat a.validator 88 (by unfold Fits at hfit_v; omega)]
    dsimp only [Within, addr, Lantern.Reference.addr]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit_v; omega)]; omega
  have hperm_act : ∀ j < 8, e.canRead (addr a.validator + 104#64 + BitVec.ofNat 64 j) 1 = true := by
    intro j hj
    apply hadm.readPerm; left
    rw [BitVec.add_assoc, show (104#64 : Addr) + BitVec.ofNat 64 j = BitVec.ofNat 64 (104 + j) from by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add],
      addr_add_nat a.validator (104 + j) (by unfold Fits at hfit_v; omega)]
    dsimp only [Within, addr, Lantern.Reference.addr]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit_v; omega)]; omega
  have hperm_wit : ∀ j < 8, e.canRead (addr a.validator + 120#64 + BitVec.ofNat 64 j) 1 = true := by
    intro j hj
    apply hadm.readPerm; left
    rw [BitVec.add_assoc, show (120#64 : Addr) = BitVec.ofNat 64 120 from rfl,
      show BitVec.ofNat 64 120 + BitVec.ofNat 64 j = BitVec.ofNat 64 (120 + j) from by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add],
      addr_add_nat a.validator (120 + j) (by unfold Fits at hfit_v; omega)]
    dsimp only [Within, addr, Lantern.Reference.addr]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit_v; omega)]; omega
  have hperm_out : ∀ j < 8, e.canRead (addr a.out + BitVec.ofNat 64 j) 1 = true ∧
      e.canWrite (addr a.out + BitVec.ofNat 64 j) 1 = true := by
    intro j hj
    apply hadm.writePerm
    rw [addr_add_nat a.out j (by unfold Fits at hfit_o; omega)]
    dsimp only [spec, writable, Within, addr, Lantern.Reference.addr]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit_o; omega)]; omega
  have hdisj_code : ∀ i < bytes0.size, (e.base + BitVec.ofNat 64 i) ∉ DataAccess.addresses ⟨true, addr a.out, 8⟩ := by
    intro i hi hin
    apply hadm.dataApart (e.base + BitVec.ofNat 64 i) (by
      simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hin
      rcases hin with ⟨j, hj, hj_eq⟩
      rw [← hj_eq, addr_add_nat a.out j (by unfold Fits at hfit_o; omega)]
      dsimp only [spec, writable, Within, addr, Lantern.Reference.addr]
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit_o; omega)]; omega)
    unfold Contract.image; rw [htext]
    dsimp only [Within]
    have hlt_b : e.base.toNat + i < 2 ^ 64 := by have := hboard0.1.inRange; omega
    have hi64 : i < 2 ^ 64 := by rw [bytes0_size] at hi; omega
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi64, Nat.mod_eq_of_lt hlt_b]
    omega
  let v_ep : BitVec 64 := readValue m (addr a.epoch) 8
  let v_sl : BitVec 64 := (m (addr a.validator + 88#64)).setWidth 64
  let v_act : BitVec 64 := readValue m (addr a.validator + 104#64) 8
  let v_wit : BitVec 64 := readValue m (addr a.validator + 120#64) 8
  have hv_ep : v_ep.toNat = u64At m a.epoch :=
    readValue_8_u64At m a.epoch (by unfold Fits at hfit_e; omega)
  have hv_sl_eq0 : (v_sl == 0#64) = decide (u8At m (a.validator + 88) = 0) := by
    dsimp only [v_sl]
    rw [show (88#64 : Addr) = BitVec.ofNat 64 88 from rfl,
      addr_add_nat a.validator 88 (by unfold Fits at hfit_v; omega)]
    have hlt : (m (addr (a.validator + 88))).toNat < 256 := (m _).isLt
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, u8At, byteAt, addr, Lantern.Reference.addr]
    constructor
    · intro h
      have h1 := congrArg BitVec.toNat h
      rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h1
      simpa using h1
    · intro h
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      simpa using h
  have hv_act : v_act.toNat = u64At m (a.validator + 104) := by
    dsimp only [v_act]
    rw [show (104#64 : Addr) = BitVec.ofNat 64 104 from rfl,
      addr_add_nat a.validator 104 (by unfold Fits at hfit_v; omega)]
    exact readValue_8_u64At m (a.validator + 104) (by unfold Fits at hfit_v; omega)
  have hv_wit : v_wit.toNat = u64At m (a.validator + 120) := by
    dsimp only [v_wit]
    rw [show (120#64 : Addr) = BitVec.ofNat 64 120 from rfl,
      addr_add_nat a.validator 120 (by unfold Fits at hfit_v; omega)]
    exact readValue_8_u64At m (a.validator + 120) (by unfold Fits at hfit_v; omega)
  -- Step 0
  obtain ⟨m1, hst0, hboard1, hload1, hm1_eq, hag1_exp⟩ :=
    step_0 m e.sail e.cpu e.base e.canRead e.canWrite a hfit_e he_al hview0.1 hboard0 hload0 hram_m0 hpc0 ha1 hperm_e
  obtain ⟨s1, evs1, hevs1, hag1, hram1, hcm1, _, htail1⟩ := ssr_step_inv (by decide) hst0 hrun
  have hs1_eq := registersAgree_unique hag1 hag1_exp
  have hpc1 : s1.pc = e.base + BitVec.ofNat 64 2 := hs1_eq.1
  have hs1_a0 : s1.reg 10#5 = addr a.validator := by rw [hs1_eq.2, cpu_with_pc_reg, reg_writeRegCpu_other _ (by decide), ha0]
  have hs1_a2 : s1.reg 12#5 = addr a.out := by rw [hs1_eq.2, cpu_with_pc_reg, reg_writeRegCpu_other _ (by decide), ha2]
  have hs1_a3 : s1.reg 13#5 = v_ep := by rw [hs1_eq.2, cpu_with_pc_reg, reg_writeRegCpu_self _ (by decide)]
  have hs1_sp : s1.reg 2#5 = e.cpu.reg 2#5 := by rw [hs1_eq.2, cpu_with_pc_reg, reg_writeRegCpu_other _ (by decide)]
  have hs1_ra : s1.reg 1#5 = e.cpu.reg 1#5 := by rw [hs1_eq.2, cpu_with_pc_reg, reg_writeRegCpu_other _ (by decide)]
  have hs1_mem : s1.mem = e.cpu.mem := hcm1 hm1_eq
  have hram_m1 : RAMAgrees m1 m e.canRead := fun p hp => by have h := hram1 p hp; rwa [hs1_mem, hmem0 p] at h
  -- Step 1
  obtain ⟨m2, hst2, hboard2, hload2, hm2_eq, hag2_exp⟩ :=
    step_2 m m1 s1 e.base e.canRead e.canWrite a hag1 hboard1 hload1 hram_m1 hpc1 hs1_a0 hperm_sl
  obtain ⟨s2, evs2, hevs2, hag2, hram2, hcm2, _, htail2⟩ := ssr_step_inv (by decide) hst2 htail1
  have hs2_eq := registersAgree_unique hag2 hag2_exp
  have hpc2 : s2.pc = e.base + BitVec.ofNat 64 6 := hs2_eq.1
  have hs2_a0 : s2.reg 10#5 = addr a.validator := by rw [hs2_eq.2, cpu_with_pc_reg, reg_writeRegCpu_other _ (by decide), hs1_a0]
  have hs2_a2 : s2.reg 12#5 = addr a.out := by rw [hs2_eq.2, cpu_with_pc_reg, reg_writeRegCpu_other _ (by decide), hs1_a2]
  have hs2_a3 : s2.reg 13#5 = v_ep := by rw [hs2_eq.2, cpu_with_pc_reg, reg_writeRegCpu_other _ (by decide), hs1_a3]
  have hs2_a4 : s2.reg 14#5 = v_sl := by rw [hs2_eq.2, cpu_with_pc_reg, reg_writeRegCpu_self _ (by decide)]
  have hs2_sp : s2.reg 2#5 = e.cpu.reg 2#5 := by rw [hs2_eq.2, cpu_with_pc_reg, reg_writeRegCpu_other _ (by decide), hs1_sp]
  have hs2_ra : s2.reg 1#5 = e.cpu.reg 1#5 := by rw [hs2_eq.2, cpu_with_pc_reg, reg_writeRegCpu_other _ (by decide), hs1_ra]
  have hs2_mem : s2.mem = e.cpu.mem := (hcm2 hm2_eq).trans hs1_mem
  have hram_m2 : RAMAgrees m2 m e.canRead := fun p hp => by have h := hram2 p hp; rwa [hs2_mem, hmem0 p] at h
  -- Step 2
  obtain ⟨m3, hst6, hboard3, hload3, hm3_eq, hag3_exp⟩ :=
    step_6 m m2 s2 e.base e.canRead e.canWrite a hfit_v hv_al hag2 hboard2 hload2 hram_m2 hpc2 hs2_a0 hperm_act
  obtain ⟨s3, evs3, hevs3, hag3, hram3, hcm3, _, htail3⟩ := ssr_step_inv (by decide) hst6 htail2
  have hs3_eq := registersAgree_unique hag3 hag3_exp
  have hpc3 : s3.pc = e.base + BitVec.ofNat 64 8 := hs3_eq.1
  have hs3_a0 : s3.reg 10#5 = addr a.validator := by rw [hs3_eq.2, cpu_with_pc_reg, reg_writeRegCpu_other _ (by decide), hs2_a0]
  have hs3_a2 : s3.reg 12#5 = addr a.out := by rw [hs3_eq.2, cpu_with_pc_reg, reg_writeRegCpu_other _ (by decide), hs2_a2]
  have hs3_a3 : s3.reg 13#5 = v_ep := by rw [hs3_eq.2, cpu_with_pc_reg, reg_writeRegCpu_other _ (by decide), hs2_a3]
  have hs3_a4 : s3.reg 14#5 = v_sl := by rw [hs3_eq.2, cpu_with_pc_reg, reg_writeRegCpu_other _ (by decide), hs2_a4]
  have hs3_a5 : s3.reg 15#5 = v_act := by rw [hs3_eq.2, cpu_with_pc_reg, reg_writeRegCpu_self _ (by decide)]
  have hs3_sp : s3.reg 2#5 = e.cpu.reg 2#5 := by rw [hs3_eq.2, cpu_with_pc_reg, reg_writeRegCpu_other _ (by decide), hs2_sp]
  have hs3_ra : s3.reg 1#5 = e.cpu.reg 1#5 := by rw [hs3_eq.2, cpu_with_pc_reg, reg_writeRegCpu_other _ (by decide), hs2_ra]
  have hs3_mem : s3.mem = e.cpu.mem := (hcm3 hm3_eq).trans hs2_mem
  have hram_m3 : RAMAgrees m3 m e.canRead := fun p hp => by have h := hram3 p hp; rwa [hs3_mem, hmem0 p] at h
  -- Step 3
  obtain ⟨m4, hst8, hboard4, hload4, hm4_eq, hag4_exp⟩ :=
    step_8 m m3 s3 e.base e.canRead e.canWrite a hfit_v hv_al hag3 hboard3 hload3 hram_m3 hpc3 hs3_a0 hperm_wit
  obtain ⟨s4, evs4, hevs4, hag4, hram4, hcm4, _, htail4⟩ := ssr_step_inv (by decide) hst8 htail3
  have hs4_eq := registersAgree_unique hag4 hag4_exp
  have hpc4 : s4.pc = e.base + BitVec.ofNat 64 12 := hs4_eq.1
  have hs4_a2 : s4.reg 12#5 = addr a.out := by rw [hs4_eq.2, cpu_with_pc_reg, reg_writeRegCpu_other _ (by decide), hs3_a2]
  have hs4_a3 : s4.reg 13#5 = v_ep := by rw [hs4_eq.2, cpu_with_pc_reg, reg_writeRegCpu_other _ (by decide), hs3_a3]
  have hs4_a4 : s4.reg 14#5 = v_sl := by rw [hs4_eq.2, cpu_with_pc_reg, reg_writeRegCpu_other _ (by decide), hs3_a4]
  have hs4_a5 : s4.reg 15#5 = v_act := by rw [hs4_eq.2, cpu_with_pc_reg, reg_writeRegCpu_other _ (by decide), hs3_a5]
  have hs4_a6 : s4.reg 16#5 = v_wit := by rw [hs4_eq.2, cpu_with_pc_reg, reg_writeRegCpu_self _ (by decide)]
  have hs4_sp : s4.reg 2#5 = e.cpu.reg 2#5 := by rw [hs4_eq.2, cpu_with_pc_reg, reg_writeRegCpu_other _ (by decide), hs3_sp]
  have hs4_ra : s4.reg 1#5 = e.cpu.reg 1#5 := by rw [hs4_eq.2, cpu_with_pc_reg, reg_writeRegCpu_other _ (by decide), hs3_ra]
  have hs4_mem : s4.mem = e.cpu.mem := (hcm4 hm4_eq).trans hs3_mem
  -- Step 4
  obtain ⟨m5, hstC, hboard5, hload5, hm5_eq, hag5_exp⟩ :=
    step_C m4 s4 e.base e.canRead e.canWrite hag4 hboard4 hload4 hpc4
  obtain ⟨s5, evs5, hevs5, hag5, hram5, hcm5, _, htail5⟩ := ssr_step_inv (by decide) hstC htail4
  have hs5_eq := registersAgree_unique hag5 hag5_exp
  have hpc5 : s5.pc = e.base + BitVec.ofNat 64 14 := hs5_eq.1
  have hs5_a2 : s5.reg 12#5 = addr a.out := by rw [hs5_eq.2, cpu_with_pc_reg, reg_writeRegCpu_other _ (by decide), hs4_a2]
  have hs5_a3 : s5.reg 13#5 = v_ep := by rw [hs5_eq.2, cpu_with_pc_reg, reg_writeRegCpu_other _ (by decide), hs4_a3]
  have hs5_a4 : s5.reg 14#5 = v_sl := by rw [hs5_eq.2, cpu_with_pc_reg, reg_writeRegCpu_other _ (by decide), hs4_a4]
  have hs5_a5 : s5.reg 15#5 = v_act := by rw [hs5_eq.2, cpu_with_pc_reg, reg_writeRegCpu_other _ (by decide), hs4_a5]
  have hs5_a6 : s5.reg 16#5 = v_wit := by rw [hs5_eq.2, cpu_with_pc_reg, reg_writeRegCpu_other _ (by decide), hs4_a6]
  have hs5_t0 : s5.reg 5#5 = 0#64 := by rw [hs5_eq.2, cpu_with_pc_reg, reg_writeRegCpu_self _ (by decide)]
  have hs5_sp : s5.reg 2#5 = e.cpu.reg 2#5 := by rw [hs5_eq.2, cpu_with_pc_reg, reg_writeRegCpu_other _ (by decide), hs4_sp]
  have hs5_ra : s5.reg 1#5 = e.cpu.reg 1#5 := by rw [hs5_eq.2, cpu_with_pc_reg, reg_writeRegCpu_other _ (by decide), hs4_ra]
  have hs5_mem : s5.mem = e.cpu.mem := (hcm5 hm5_eq).trans hs4_mem
  have hpres_eq : ∀ (s_pre s_cur : CPU) (p_pc : Addr) (wr : Reg) (val : BitVec 64),
      (∀ r, s_cur.reg r = ({ writeRegCpu s_pre wr val with pc := p_pc } : CPU).reg r) →
      (∀ r ∈ lp64dPreservedRegs, wr ≠ BitVec.ofNat 5 r) →
      (∀ r ∈ lp64dPreservedRegs, s_pre.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) →
      ∀ r ∈ lp64dPreservedRegs, s_cur.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro s_pre s_cur p_pc wr val hsr hne_wr hpre r hr
    rw [hsr (BitVec.ofNat 5 r), cpu_with_pc_reg, reg_writeRegCpu_other _ (hne_wr r hr).symm, hpre r hr]
  have hpres0 : ∀ r ∈ lp64dPreservedRegs, e.cpu.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := fun _ _ => rfl
  have hpres1 := hpres_eq e.cpu s1 _ 13#5 v_ep hs1_eq.2 (by decide) hpres0
  have hpres2 := hpres_eq s1 s2 _ 14#5 v_sl hs2_eq.2 (by decide) hpres1
  have hpres3 := hpres_eq s2 s3 _ 15#5 v_act hs3_eq.2 (by decide) hpres2
  have hpres4 := hpres_eq s3 s4 _ 16#5 v_wit hs4_eq.2 (by decide) hpres3
  have hpres5 := hpres_eq s4 s5 _ 5#5 0#64 hs5_eq.2 (by decide) hpres4
  have tail24 : ∀ (mt : SailMachine) (st : CPU) (evst : List Event),
      RegistersAgree mt st → Board e.base e.canRead e.canWrite mt → Loaded e.base mt →
      RAMAgrees mt m e.canRead → st.pc = e.base + BitVec.ofNat 64 24 →
      st.mem = e.cpu.mem → st.reg 12#5 = addr a.out →
      st.reg 5#5 = (if ref m a then 1#64 else 0#64) →
      st.reg 1#5 = e.cpu.reg 1#5 → st.reg 2#5 = e.cpu.reg 2#5 →
      (∀ r ∈ lp64dPreservedRegs, st.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) →
      SailStateRun e.canRead mt st f.sail f.cpu evst →
      ∃ (fcpu : CPU),
        evst = [{ pc := e.base + BitVec.ofNat 64 24, sp := e.cpu.reg 2#5, accesses := [⟨true, addr a.out, 8⟩], target := none },
                { pc := e.base + BitVec.ofNat 64 28, sp := e.cpu.reg 2#5, accesses := [], target := none },
                { pc := e.base + BitVec.ofNat 64 30, sp := e.cpu.reg 2#5, accesses := [], target := none }] ∧
        fcpu = f.cpu ∧
        Contract.project e fcpu evst =
          { status := Status.OK
            after := write64 m (addr a.out) (if ref m a then 1#64 else 0#64)
            reads := []
            writes := ((DataAccess.addresses ⟨true, addr a.out, 8⟩).filter
              fun p => !decide (Contract.stack e p) && !decide (Contract.image e p))
            calls := [], effects := [], stack := stackUse e evst, steps := evst.length } ∧
        (∀ p, fcpu.mem p = write64 m (addr a.out) (if ref m a then 1#64 else 0#64) p) ∧
        Contract.Returned e f := by
    intro mt st evst hagt hbt hlt hramt hpct hmemt ha2t ht0t hrat hspt hprest hrunt
    let v_out : BitVec 64 := if ref m a then 1#64 else 0#64
    obtain ⟨mt1, hst18, hbt1, hlt1, hagt_exp, hmt1_ram⟩ :=
      step_18 m mt st e.base e.canRead e.canWrite a v_out hfit_o ho_al hagt hbt hlt hramt hpct ha2t ht0t
        (fun j hj => (hperm_out j hj).2) hdisj_code
    obtain ⟨st1, evst1, hevst1, hagt1, hramt1, _, hout1, htailt1⟩ := ssr_step_inv (by decide) hst18 hrunt
    have hst1_eq := registersAgree_unique hagt1 hagt_exp
    have hpc_t1 : st1.pc = e.base + BitVec.ofNat 64 28 := hst1_eq.1
    have hst1_ra : st1.reg 1#5 = e.cpu.reg 1#5 := by rw [hst1_eq.2 1#5, cpu_with_pc_reg, hrat]
    have hst1_sp : st1.reg 2#5 = e.cpu.reg 2#5 := by rw [hst1_eq.2 2#5, cpu_with_pc_reg, hspt]
    have hst1_pres : ∀ r ∈ lp64dPreservedRegs, st1.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; rw [hst1_eq.2 (BitVec.ofNat 5 r), cpu_with_pc_reg, hprest r hr]
    have hst1_mem : ∀ p, st1.mem p = write64 m (addr a.out) v_out p := by
      intro p
      by_cases hw : Within a.out 8 p
      · have hperm_p : e.canRead p 1 = true := (hadm.writePerm p hw).1
        have hm := hmt1_ram p hperm_p
        have hs := hramt1 p hperm_p
        rw [hm] at hs; injection hs with hbyte; exact hbyte.symm
      · have hmem_p := hout1 ⟨true, addr a.out, 8⟩ (by dsimp only [instrAccess]; rw [ha2t, show (0#12 : BitVec 12).signExtend 64 = 0#64 from by decide, BitVec.add_zero]; exact List.Mem.head _) rfl p (by
          rw [addr_toNat a.out (by unfold Fits at hfit_o; omega)]
          exact hw)
        rw [hmem_p, hmemt, hmem0 p, write64_outside m a.out v_out hfit_o p hw]
    obtain ⟨mt2, hst1c, hbt2, hlt2, hm_t2_eq, hagt2_exp⟩ :=
      step_1C mt1 st1 e.base e.canRead e.canWrite hagt1 hbt1 hlt1 hpc_t1
    obtain ⟨st2, evst2, hevst2, hagt2, _, hcmt2, _, htailt2⟩ := ssr_step_inv (by decide) hst1c htailt1
    have hst2_eq := registersAgree_unique hagt2 hagt2_exp
    have hpc_t2 : st2.pc = e.base + BitVec.ofNat 64 30 := hst2_eq.1
    have hst2_a0 : st2.reg 10#5 = 0#64 := by rw [hst2_eq.2 10#5, cpu_with_pc_reg, reg_writeRegCpu_self _ (by decide)]
    have hst2_ra : st2.reg 1#5 = e.cpu.reg 1#5 := by rw [hst2_eq.2 1#5, cpu_with_pc_reg, reg_writeRegCpu_other _ (by decide), hst1_ra]
    have hst2_sp : st2.reg 2#5 = e.cpu.reg 2#5 := by rw [hst2_eq.2 2#5, cpu_with_pc_reg, reg_writeRegCpu_other _ (by decide), hst1_sp]
    have hst2_pres := hpres_eq st1 st2 _ 10#5 0#64 hst2_eq.2 (by decide) hst1_pres
    have hst2_mem : ∀ p, st2.mem p = write64 m (addr a.out) v_out p := by
      intro p; rw [hcmt2 hm_t2_eq, hst1_mem p]
    have hra2 : (st2.reg 1#5).toNat % 2 = 0 := by rw [hst2_ra]; exact hadm.raEven
    have h4_30 : is_aligned_vaddr (.Virtaddr st2.pc) 4 = true → 30 + 4 ≤ bytes0.size := by
      intro halign; exfalso
      have hlt : e.base.toNat + 30 < 2 ^ 64 := by have := hbt2.1.inRange; rw [bytes0_size] at this; omega
      have hmod4 : st2.pc.toNat % 4 = 2 := by
        have := hbt2.1.baseAligned
        rw [hpc_t2, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 30 < 2 ^ 64), Nat.mod_eq_of_lt hlt]
        omega
      have h0 : st2.pc.toNat % 4 = 0 := by
        have h : (↑(st2.pc.toNat) : Int).tmod ↑(4 : Nat) = ↑(0 : Nat) := by
          simpa [is_aligned_vaddr, Sail.BitVec.toNatInt, beq_iff_eq] using halign
        rw [← Int.ofNat_tmod] at h
        exact Int.ofNat.inj h
      omega
    obtain ⟨mt3, st3, hst1e, hag3, hm3, _, hpc_t3, hkeep3⟩ :=
      step_ret_ra mt2 st2 e.base bytes0.size linkedByte 30 hagt2 hbt2.1 hlt2 hpc_t2
        (by rw [bytes0_size]; decide) (by decide) h4_30 lh_1e hra2
    obtain ⟨rfl, hevst3, hag3', _, hcmt3⟩ := ssr_ret_inv (by decide) hst1e htailt2
    have hst3_eq := registersAgree_unique hag3' hag3
    have hst3_a0 : f.cpu.reg 10#5 = 0#64 := by rw [hst3_eq.2 10#5, hkeep3 10#5, hst2_a0]
    have hst3_mem : ∀ p, f.cpu.mem p = write64 m (addr a.out) v_out p := by intro p; rw [hcmt3 hm3, hst2_mem p]
    have hret_f : Contract.Returned e f := by
      refine ⟨?_, ?_⟩
      · change f.cpu.pc = e.cpu.reg 1#5; rw [hst3_eq.1, hpc_t3]; exact hst2_ra
      · intro r hr; change f.cpu.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)
        rw [hst3_eq.2 (BitVec.ofNat 5 r), hkeep3, hst2_pres r hr]
    have hevst_eq : evst =
        [{ pc := e.base + BitVec.ofNat 64 24, sp := e.cpu.reg 2#5, accesses := [⟨true, addr a.out, 8⟩], target := none },
         { pc := e.base + BitVec.ofNat 64 28, sp := e.cpu.reg 2#5, accesses := [], target := none },
         { pc := e.base + BitVec.ofNat 64 30, sp := e.cpu.reg 2#5, accesses := [], target := none }] := by
      rw [hevst1, hevst2, hevst3]
      simp [instrAccess, hpct, hspt, ha2t, hpc_t1, hst1_sp, hpc_t2, hst2_sp]
    refine ⟨f.cpu, hevst_eq, rfl, ?_, hst3_mem, hret_f⟩
    rw [hevst_eq]
    unfold Contract.project Contract.dataBytes Contract.calls
    rw [show f.cpu.reg 10 = f.cpu.reg 10#5 from rfl, hst3_a0]
    congr 1
    · funext p; exact hst3_mem p
  have hread_mem : ∀ p ∈
      ([⟨false, addr a.epoch, 8⟩, ⟨false, addr a.validator + 88#64, 1⟩,
        ⟨false, addr a.validator + 104#64, 8⟩, ⟨false, addr a.validator + 120#64, 8⟩].flatMap DataAccess.addresses),
      spec.readable m a p := by
    intro p hp
    simp only [DataAccess.addresses, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.mem_append, List.mem_map, List.mem_range] at hp
    rcases hp with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
    · right; rw [addr_add_nat a.epoch j (by unfold Fits at hfit_e; omega)]
      dsimp only [Within, addr, Lantern.Reference.addr]
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit_e; omega)]; omega
    · left
      rw [show (88#64 : Addr) = BitVec.ofNat 64 88 from rfl,
        addr_add_nat a.validator 88 (by unfold Fits at hfit_v; omega),
        addr_add_nat (a.validator + 88) j (by unfold Fits at hfit_v; omega)]
      dsimp only [Within, addr, Lantern.Reference.addr]
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit_v; omega)]; omega
    · left
      rw [show (104#64 : Addr) = BitVec.ofNat 64 104 from rfl,
        addr_add_nat a.validator 104 (by unfold Fits at hfit_v; omega),
        addr_add_nat (a.validator + 104) j (by unfold Fits at hfit_v; omega)]
      dsimp only [Within, addr, Lantern.Reference.addr]
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit_v; omega)]; omega
    · left
      rw [show (120#64 : Addr) = BitVec.ofNat 64 120 from rfl,
        addr_add_nat a.validator 120 (by unfold Fits at hfit_v; omega),
        addr_add_nat (a.validator + 120) j (by unfold Fits at hfit_v; omega)]
      dsimp only [Within, addr, Lantern.Reference.addr]
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit_v; omega)]; omega
  have hwrite_mem : ∀ p ∈ DataAccess.addresses ⟨true, addr a.out, 8⟩, spec.writable m a p := by
    intro p hp
    simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
    rcases hp with ⟨j, hj, rfl⟩
    rw [addr_add_nat a.out j (by unfold Fits at hfit_o; omega)]
    dsimp only [spec, writable, Within, addr, Lantern.Reference.addr]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit_o; omega)]; omega
  by_cases hsl : u8At m (a.validator + 88) ≠ 0
  · have hne0 : s5.reg 14#5 ≠ 0#64 := by
      intro h; have h1 : (v_sl == 0#64) = true := by rw [← hs5_a4]; simp [h]
      rw [hv_sl_eq0] at h1; exact hsl (decide_eq_true_eq.mp h1)
    obtain ⟨m6, hstE, hboard6, hload6, hm6_eq, hag6_exp⟩ :=
      step_E_ne m5 s5 e.base e.canRead e.canWrite hag5 hboard5 hload5 hpc5 hne0
    obtain ⟨s6, evs6, hevs6, hag6, hram6, hcm6, _, htail6⟩ := ssr_step_inv (by decide) hstE htail5
    have hs6_eq := registersAgree_unique hag6 hag6_exp
    have hpc6 : s6.pc = e.base + BitVec.ofNat 64 24 := hs6_eq.1
    have hs6_mem : s6.mem = e.cpu.mem := (hcm6 hm6_eq).trans hs5_mem
    have hram_m6 : RAMAgrees m6 m e.canRead := fun p hp => by have h := hram6 p hp; rwa [hs6_mem, hmem0 p] at h
    have href : ref m a = false := by rw [ref_eq]; simp [hsl]
    have hs6_t0 : s6.reg 5#5 = (if ref m a then 1#64 else 0#64) := by rw [hs6_eq.2 5#5, cpu_with_pc_reg, hs5_t0, href]; rfl
    obtain ⟨fcpu, hevs_tail, hfcpu, hok, hfmem, hret_f⟩ := tail24 m6 s6 evs6 hag6 hboard6 hload6 hram_m6
      hpc6 hs6_mem (by rw [hs6_eq.2 12#5, cpu_with_pc_reg, hs5_a2]) hs6_t0 (by rw [hs6_eq.2 1#5, cpu_with_pc_reg, hs5_ra])
      (by rw [hs6_eq.2 2#5, cpu_with_pc_reg, hs5_sp]) (fun r hr => by rw [hs6_eq.2 (BitVec.ofNat 5 r), cpu_with_pc_reg, hpres5 r hr]) htail6
    have hevs_eq : evs =
        [{ pc := e.base + BitVec.ofNat 64 0, sp := e.cpu.reg 2#5, accesses := [⟨false, addr a.epoch, 8⟩], target := none },
         { pc := e.base + BitVec.ofNat 64 2, sp := e.cpu.reg 2#5, accesses := [⟨false, addr a.validator + 88#64, 1⟩], target := none },
         { pc := e.base + BitVec.ofNat 64 6, sp := e.cpu.reg 2#5, accesses := [⟨false, addr a.validator + 104#64, 8⟩], target := none },
         { pc := e.base + BitVec.ofNat 64 8, sp := e.cpu.reg 2#5, accesses := [⟨false, addr a.validator + 120#64, 8⟩], target := none },
         { pc := e.base + BitVec.ofNat 64 12, sp := e.cpu.reg 2#5, accesses := [], target := none },
         { pc := e.base + BitVec.ofNat 64 14, sp := e.cpu.reg 2#5, accesses := [], target := none },
         { pc := e.base + BitVec.ofNat 64 24, sp := e.cpu.reg 2#5, accesses := [⟨true, addr a.out, 8⟩], target := none },
         { pc := e.base + BitVec.ofNat 64 28, sp := e.cpu.reg 2#5, accesses := [], target := none },
         { pc := e.base + BitVec.ofNat 64 30, sp := e.cpu.reg 2#5, accesses := [], target := none }] := by
      rw [hevs1, hevs2, hevs3, hevs4, hevs5, hevs6, hevs_tail]
      simp [instrAccess, creg2reg_idx, zero_extend, Sail.BitVec.zeroExtend,
        hpc0, hpc1, hs1_sp, hpc2, hs2_sp, hpc3, hs3_sp, hpc4, hs4_sp, hpc5, hs5_sp,
        ha1, hs1_a0, hs2_a0, hs3_a0]
    have hlen : evs.length = 9 := by rw [hevs_eq]; rfl
    refine ⟨?_, ?_, ?_, hret_f, hread_mem, hwrite_mem⟩
    · rw [hlen, hevs_eq]
      unfold Contract.project Contract.dataBytes Contract.calls
      rw [stackUse_eq_zero_of_sp, ← hfcpu]
      · congr 1
        · exact congrArg (·.status) hok
        · funext p; exact hfmem p
      · intro ev hev; simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
        rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · rw [hlen]; simp only [eq_true hsl, ↓reduceIte]
    · rw [← hfcpu]; exact hfmem
  · have hsl0 : u8At m (a.validator + 88) = 0 := Classical.not_not.mp hsl
    have heq0 : s5.reg 14#5 = 0#64 := by
      have h1 : (v_sl == 0#64) = true := by rw [hv_sl_eq0]; exact decide_eq_true hsl0
      rw [hs5_a4]; exact beq_iff_eq.mp h1
    obtain ⟨m6, hstE, hboard6, hload6, hm6_eq, hag6_exp⟩ :=
      step_E_eq m5 s5 e.base e.canRead e.canWrite hag5 hboard5 hload5 hpc5 heq0
    obtain ⟨s6, evs6, hevs6, hag6, hram6, hcm6, _, htail6⟩ := ssr_step_inv (by decide) hstE htail5
    have hs6_eq := registersAgree_unique hag6 hag6_exp
    have hpc6 : s6.pc = e.base + BitVec.ofNat 64 16 := hs6_eq.1
    have hs6_a2 : s6.reg 12#5 = addr a.out := by rw [hs6_eq.2 12#5, cpu_with_pc_reg, hs5_a2]
    have hs6_a3 : s6.reg 13#5 = v_ep := by rw [hs6_eq.2 13#5, cpu_with_pc_reg, hs5_a3]
    have hs6_a5 : s6.reg 15#5 = v_act := by rw [hs6_eq.2 15#5, cpu_with_pc_reg, hs5_a5]
    have hs6_a6 : s6.reg 16#5 = v_wit := by rw [hs6_eq.2 16#5, cpu_with_pc_reg, hs5_a6]
    have hs6_t0 : s6.reg 5#5 = 0#64 := by rw [hs6_eq.2 5#5, cpu_with_pc_reg, hs5_t0]
    have hs6_sp : s6.reg 2#5 = e.cpu.reg 2#5 := by rw [hs6_eq.2 2#5, cpu_with_pc_reg, hs5_sp]
    have hs6_ra : s6.reg 1#5 = e.cpu.reg 1#5 := by rw [hs6_eq.2 1#5, cpu_with_pc_reg, hs5_ra]
    have hs6_mem : s6.mem = e.cpu.mem := (hcm6 hm6_eq).trans hs5_mem
    have hram_m6 : RAMAgrees m6 m e.canRead := fun p hp => by have h := hram6 p hp; rwa [hs6_mem, hmem0 p] at h
    have hpres6 : ∀ r ∈ lp64dPreservedRegs, s6.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; rw [hs6_eq.2 (BitVec.ofNat 5 r), cpu_with_pc_reg, hpres5 r hr]
    have hlt_cond : ((s6.reg 13#5).toNat < (s6.reg 15#5).toNat) ↔ u64At m a.epoch < u64At m (a.validator + 104) := by
      rw [hs6_a3, hs6_a5, hv_ep, hv_act]
    by_cases hact : u64At m a.epoch < u64At m (a.validator + 104)
    · have hlt_13_15 : (s6.reg 13#5).toNat < (s6.reg 15#5).toNat := hlt_cond.mpr hact
      obtain ⟨m7, hst10, hboard7, hload7, hm7_eq, hag7_exp⟩ :=
        step_10_lt m6 s6 e.base e.canRead e.canWrite hag6 hboard6 hload6 hpc6 hlt_13_15
      obtain ⟨s7, evs7, hevs7, hag7, hram7, hcm7, _, htail7⟩ := ssr_step_inv (by decide) hst10 htail6
      have hs7_eq := registersAgree_unique hag7 hag7_exp
      have hpc7 : s7.pc = e.base + BitVec.ofNat 64 24 := hs7_eq.1
      have hs7_mem : s7.mem = e.cpu.mem := (hcm7 hm7_eq).trans hs6_mem
      have hram_m7 : RAMAgrees m7 m e.canRead := fun p hp => by have h := hram7 p hp; rwa [hs7_mem, hmem0 p] at h
      have href : ref m a = false := by rw [ref_eq]; simp [hsl0]; omega
      have hs7_t0 : s7.reg 5#5 = (if ref m a then 1#64 else 0#64) := by rw [hs7_eq.2 5#5, cpu_with_pc_reg, hs6_t0, href]; rfl
      obtain ⟨fcpu, hevs_tail, hfcpu, hok, hfmem, hret_f⟩ := tail24 m7 s7 evs7 hag7 hboard7 hload7 hram_m7
        hpc7 hs7_mem (by rw [hs7_eq.2 12#5, cpu_with_pc_reg, hs6_a2]) hs7_t0 (by rw [hs7_eq.2 1#5, cpu_with_pc_reg, hs6_ra])
        (by rw [hs7_eq.2 2#5, cpu_with_pc_reg, hs6_sp]) (fun r hr => by rw [hs7_eq.2 (BitVec.ofNat 5 r), cpu_with_pc_reg, hpres6 r hr]) htail7
      have hevs_eq : evs =
          [{ pc := e.base + BitVec.ofNat 64 0, sp := e.cpu.reg 2#5, accesses := [⟨false, addr a.epoch, 8⟩], target := none },
           { pc := e.base + BitVec.ofNat 64 2, sp := e.cpu.reg 2#5, accesses := [⟨false, addr a.validator + 88#64, 1⟩], target := none },
           { pc := e.base + BitVec.ofNat 64 6, sp := e.cpu.reg 2#5, accesses := [⟨false, addr a.validator + 104#64, 8⟩], target := none },
           { pc := e.base + BitVec.ofNat 64 8, sp := e.cpu.reg 2#5, accesses := [⟨false, addr a.validator + 120#64, 8⟩], target := none },
           { pc := e.base + BitVec.ofNat 64 12, sp := e.cpu.reg 2#5, accesses := [], target := none },
           { pc := e.base + BitVec.ofNat 64 14, sp := e.cpu.reg 2#5, accesses := [], target := none },
           { pc := e.base + BitVec.ofNat 64 16, sp := e.cpu.reg 2#5, accesses := [], target := none },
           { pc := e.base + BitVec.ofNat 64 24, sp := e.cpu.reg 2#5, accesses := [⟨true, addr a.out, 8⟩], target := none },
           { pc := e.base + BitVec.ofNat 64 28, sp := e.cpu.reg 2#5, accesses := [], target := none },
           { pc := e.base + BitVec.ofNat 64 30, sp := e.cpu.reg 2#5, accesses := [], target := none }] := by
        rw [hevs1, hevs2, hevs3, hevs4, hevs5, hevs6, hevs7, hevs_tail]
        simp [instrAccess, creg2reg_idx, zero_extend, Sail.BitVec.zeroExtend,
          hpc0, hpc1, hs1_sp, hpc2, hs2_sp, hpc3, hs3_sp, hpc4, hs4_sp, hpc5, hs5_sp,
          hpc6, hs6_sp, ha1, hs1_a0, hs2_a0, hs3_a0]
      have hlen : evs.length = 10 := by rw [hevs_eq]; rfl
      refine ⟨?_, ?_, ?_, hret_f, hread_mem, hwrite_mem⟩
      · rw [hlen, hevs_eq]
        unfold Contract.project Contract.dataBytes Contract.calls
        rw [stackUse_eq_zero_of_sp, ← hfcpu]
        · congr 1
          · exact congrArg (·.status) hok
          · funext p; exact hfmem p
        · intro ev hev; simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
          rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      · have hne_sl : ¬(u8At m (a.validator + 88) ≠ 0) := Classical.not_not.mpr hsl0
        rw [hlen]; simp only [eq_false hne_sl, ↓reduceIte, eq_true hact]
      · rw [← hfcpu]; exact hfmem
    · have hge_13_15 : ¬((s6.reg 13#5).toNat < (s6.reg 15#5).toNat) := fun h => hact (hlt_cond.mp h)
      obtain ⟨m7, hst10, hboard7, hload7, hm7_eq, hag7_exp⟩ :=
        step_10_ge m6 s6 e.base e.canRead e.canWrite hag6 hboard6 hload6 hpc6 hge_13_15
      obtain ⟨s7, evs7, hevs7, hag7, hram7, hcm7, _, htail7⟩ := ssr_step_inv (by decide) hst10 htail6
      have hs7_eq := registersAgree_unique hag7 hag7_exp
      have hpc7 : s7.pc = e.base + BitVec.ofNat 64 20 := hs7_eq.1
      have hs7_a2 : s7.reg 12#5 = addr a.out := by rw [hs7_eq.2 12#5, cpu_with_pc_reg, hs6_a2]
      have hs7_a3 : s7.reg 13#5 = v_ep := by rw [hs7_eq.2 13#5, cpu_with_pc_reg, hs6_a3]
      have hs7_a6 : s7.reg 16#5 = v_wit := by rw [hs7_eq.2 16#5, cpu_with_pc_reg, hs6_a6]
      have hs7_sp : s7.reg 2#5 = e.cpu.reg 2#5 := by rw [hs7_eq.2 2#5, cpu_with_pc_reg, hs6_sp]
      have hs7_ra : s7.reg 1#5 = e.cpu.reg 1#5 := by rw [hs7_eq.2 1#5, cpu_with_pc_reg, hs6_ra]
      have hs7_mem : s7.mem = e.cpu.mem := (hcm7 hm7_eq).trans hs6_mem
      have hpres7 : ∀ r ∈ lp64dPreservedRegs, s7.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
        intro r hr; rw [hs7_eq.2 (BitVec.ofNat 5 r), cpu_with_pc_reg, hpres6 r hr]
      obtain ⟨m8, hst14, hboard8, hload8, hm8_eq, hag8_exp⟩ :=
        step_14 m7 s7 e.base e.canRead e.canWrite hag7 hboard7 hload7 hpc7
      obtain ⟨s8, evs8, hevs8, hag8, hram8, hcm8, _, htail8⟩ := ssr_step_inv (by decide) hst14 htail7
      have hs8_eq := registersAgree_unique hag8 hag8_exp
      have hpc8 : s8.pc = e.base + BitVec.ofNat 64 24 := hs8_eq.1
      have hs8_a2 : s8.reg 12#5 = addr a.out := by rw [hs8_eq.2 12#5, cpu_with_pc_reg, reg_writeRegCpu_other _ (by decide), hs7_a2]
      have hs8_sp : s8.reg 2#5 = e.cpu.reg 2#5 := by rw [hs8_eq.2 2#5, cpu_with_pc_reg, reg_writeRegCpu_other _ (by decide), hs7_sp]
      have hs8_ra : s8.reg 1#5 = e.cpu.reg 1#5 := by rw [hs8_eq.2 1#5, cpu_with_pc_reg, reg_writeRegCpu_other _ (by decide), hs7_ra]
      have hs8_mem : s8.mem = e.cpu.mem := (hcm8 hm8_eq).trans hs7_mem
      have hram_m8 : RAMAgrees m8 m e.canRead := fun p hp => by have h := hram8 p hp; rwa [hs8_mem, hmem0 p] at h
      have hs8_t0 : s8.reg 5#5 = (if ref m a then 1#64 else 0#64) := by
        rw [hs8_eq.2 5#5, cpu_with_pc_reg, reg_writeRegCpu_self _ (by decide), hs7_a3, hs7_a6, hv_ep, hv_wit, ref_eq]
        simp only [hsl0, Nat.not_lt.mp hact]
        by_cases hw : u64At m a.epoch < u64At m (a.validator + 120) <;> simp [hw]
      obtain ⟨fcpu, hevs_tail, hfcpu, hok, hfmem, hret_f⟩ := tail24 m8 s8 evs8 hag8 hboard8 hload8 hram_m8
        hpc8 hs8_mem hs8_a2 hs8_t0 hs8_ra hs8_sp
        (hpres_eq s7 s8 _ 5#5 _ hs8_eq.2 (by decide) hpres7) htail8
      have hevs_eq : evs =
          [{ pc := e.base + BitVec.ofNat 64 0, sp := e.cpu.reg 2#5, accesses := [⟨false, addr a.epoch, 8⟩], target := none },
           { pc := e.base + BitVec.ofNat 64 2, sp := e.cpu.reg 2#5, accesses := [⟨false, addr a.validator + 88#64, 1⟩], target := none },
           { pc := e.base + BitVec.ofNat 64 6, sp := e.cpu.reg 2#5, accesses := [⟨false, addr a.validator + 104#64, 8⟩], target := none },
           { pc := e.base + BitVec.ofNat 64 8, sp := e.cpu.reg 2#5, accesses := [⟨false, addr a.validator + 120#64, 8⟩], target := none },
           { pc := e.base + BitVec.ofNat 64 12, sp := e.cpu.reg 2#5, accesses := [], target := none },
           { pc := e.base + BitVec.ofNat 64 14, sp := e.cpu.reg 2#5, accesses := [], target := none },
           { pc := e.base + BitVec.ofNat 64 16, sp := e.cpu.reg 2#5, accesses := [], target := none },
           { pc := e.base + BitVec.ofNat 64 20, sp := e.cpu.reg 2#5, accesses := [], target := none },
           { pc := e.base + BitVec.ofNat 64 24, sp := e.cpu.reg 2#5, accesses := [⟨true, addr a.out, 8⟩], target := none },
           { pc := e.base + BitVec.ofNat 64 28, sp := e.cpu.reg 2#5, accesses := [], target := none },
           { pc := e.base + BitVec.ofNat 64 30, sp := e.cpu.reg 2#5, accesses := [], target := none }] := by
        rw [hevs1, hevs2, hevs3, hevs4, hevs5, hevs6, hevs7, hevs8, hevs_tail]
        simp [instrAccess, creg2reg_idx, zero_extend, Sail.BitVec.zeroExtend,
          hpc0, hpc1, hs1_sp, hpc2, hs2_sp, hpc3, hs3_sp, hpc4, hs4_sp, hpc5, hs5_sp,
          hpc6, hs6_sp, hpc7, hs7_sp, ha1, hs1_a0, hs2_a0, hs3_a0]
      have hlen : evs.length = 11 := by rw [hevs_eq]; rfl
      refine ⟨?_, ?_, ?_, hret_f, hread_mem, hwrite_mem⟩
      · rw [hlen, hevs_eq]
        unfold Contract.project Contract.dataBytes Contract.calls
        rw [stackUse_eq_zero_of_sp, ← hfcpu]
        · congr 1
          · exact congrArg (·.status) hok
          · funext p; exact hfmem p
        · intro ev hev; simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
          rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      · have hne_sl : ¬(u8At m (a.validator + 88) ≠ 0) := Classical.not_not.mpr hsl0
        rw [hlen]; simp only [eq_false hne_sl, ↓reduceIte, eq_false hact]
      · rw [← hfcpu]; exact hfmem

private theorem eval_exists (e : Env) (m : Memory) (a : Args)
    (hent : spec.entry m a) (hfix : fixEnv e)
    (hadm : Admissible (argsList a) (spec.stackBound .riscv64 m a)
      (spec.readable m a) (spec.writable m a) e m) :
    ∃ (f : Final) (evs : List Event), e.execRun e.sail e.cpu f.sail f.cpu evs := by
  rcases hent with ⟨hv_al, he_al, ho_al, hfit_v, hfit_e, hfit_o, _, _⟩
  rcases hfix with ⟨htext, hentry, hview_eq, hboard_eq, hload_eq, _, hexec⟩
  rw [hexec]
  have hview0 : RegistersAgree e.sail e.cpu ∧ RAMAgrees e.sail e.cpu.mem e.canRead := by
    rw [← hview_eq]; exact hadm.view
  have hboard0 : Board e.base e.canRead e.canWrite e.sail := by
    rw [← hboard_eq]; exact hadm.board
  have hload0 : Loaded e.base e.sail := by rw [← hload_eq]; exact hadm.placed
  have hmem0 := hadm.memory
  have hpc0 : e.cpu.pc = e.base + BitVec.ofNat 64 0 := by simpa [hentry] using hadm.pc
  have ha0 : e.cpu.reg 10#5 = addr a.validator := by simpa [argsList] using hadm.argRegs 0 (by simp [argsList])
  have ha1 : e.cpu.reg 11#5 = addr a.epoch := by simpa [argsList] using hadm.argRegs 1 (by simp [argsList])
  have ha2 : e.cpu.reg 12#5 = addr a.out := by simpa [argsList] using hadm.argRegs 2 (by simp [argsList])
  have hram_m0 : RAMAgrees e.sail m e.canRead := fun p hp => by have h := hview0.2 p hp; rwa [hmem0 p] at h
  have addr_add_nat : ∀ k j : Nat, k + j < 2 ^ 64 → addr k + BitVec.ofNat 64 j = addr (k + j) := by
    intro k j hkj; apply BitVec.eq_of_toNat_eq
    simp [addr, Lantern.Reference.addr, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt (by omega : j < 2 ^ 64), Nat.mod_eq_of_lt hkj]
  have addr_toNat : ∀ k : Nat, k < 2 ^ 64 → (addr k).toNat = k := by
    intro k hk; simp [addr, Lantern.Reference.addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]
  have hperm_e : ∀ j < 8, e.canRead (addr a.epoch + BitVec.ofNat 64 j) 1 = true := by
    intro j hj; apply hadm.readPerm; right
    rw [addr_add_nat a.epoch j (by unfold Fits at hfit_e; omega)]
    dsimp only [Within, addr, Lantern.Reference.addr]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit_e; omega)]; omega
  have hperm_sl : e.canRead (addr a.validator + 88#64) 1 = true := by
    apply hadm.readPerm; left
    rw [show (88#64 : Addr) = BitVec.ofNat 64 88 from rfl, addr_add_nat a.validator 88 (by unfold Fits at hfit_v; omega)]
    dsimp only [Within, addr, Lantern.Reference.addr]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit_v; omega)]; omega
  have hperm_act : ∀ j < 8, e.canRead (addr a.validator + 104#64 + BitVec.ofNat 64 j) 1 = true := by
    intro j hj; apply hadm.readPerm; left
    rw [BitVec.add_assoc, show (104#64 : Addr) + BitVec.ofNat 64 j = BitVec.ofNat 64 (104 + j) from by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add],
      addr_add_nat a.validator (104 + j) (by unfold Fits at hfit_v; omega)]
    dsimp only [Within, addr, Lantern.Reference.addr]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit_v; omega)]; omega
  have hperm_wit : ∀ j < 8, e.canRead (addr a.validator + 120#64 + BitVec.ofNat 64 j) 1 = true := by
    intro j hj; apply hadm.readPerm; left
    rw [BitVec.add_assoc, show (120#64 : Addr) = BitVec.ofNat 64 120 from rfl,
      show BitVec.ofNat 64 120 + BitVec.ofNat 64 j = BitVec.ofNat 64 (120 + j) from by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add],
      addr_add_nat a.validator (120 + j) (by unfold Fits at hfit_v; omega)]
    dsimp only [Within, addr, Lantern.Reference.addr]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit_v; omega)]; omega
  have hperm_out : ∀ j < 8, e.canRead (addr a.out + BitVec.ofNat 64 j) 1 = true ∧
      e.canWrite (addr a.out + BitVec.ofNat 64 j) 1 = true := by
    intro j hj; apply hadm.writePerm
    rw [addr_add_nat a.out j (by unfold Fits at hfit_o; omega)]
    dsimp only [spec, writable, Within, addr, Lantern.Reference.addr]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit_o; omega)]; omega
  have hdisj_code : ∀ i < bytes0.size, (e.base + BitVec.ofNat 64 i) ∉ DataAccess.addresses ⟨true, addr a.out, 8⟩ := by
    intro i hi hin
    apply hadm.dataApart (e.base + BitVec.ofNat 64 i) (by
      simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hin
      rcases hin with ⟨j, hj, hj_eq⟩
      rw [← hj_eq, addr_add_nat a.out j (by unfold Fits at hfit_o; omega)]
      dsimp only [spec, writable, Within, addr, Lantern.Reference.addr]
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit_o; omega)]; omega)
    unfold Contract.image; rw [htext]
    dsimp only [Within]
    have hlt_b : e.base.toNat + i < 2 ^ 64 := by have := hboard0.1.inRange; omega
    have hi64 : i < 2 ^ 64 := by rw [bytes0_size] at hi; omega
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi64, Nat.mod_eq_of_lt hlt_b]
    omega
  let v_ep : BitVec 64 := readValue m (addr a.epoch) 8
  let v_sl : BitVec 64 := (m (addr a.validator + 88#64)).setWidth 64
  let v_act : BitVec 64 := readValue m (addr a.validator + 104#64) 8
  let v_wit : BitVec 64 := readValue m (addr a.validator + 120#64) 8
  obtain ⟨m1, hst0, hboard1, hload1, hm1_eq, hag1⟩ :=
    step_0 m e.sail e.cpu e.base e.canRead e.canWrite a hfit_e he_al hview0.1 hboard0 hload0 hram_m0 hpc0 ha1 hperm_e
  let s1 : CPU := { writeRegCpu e.cpu 13#5 v_ep with pc := e.base + 2#64 }
  have hram1 : RAMAgrees m1 s1.mem e.canRead := fun p hp => by rw [hm1_eq]; exact hview0.2 p hp
  have hram_m1 : RAMAgrees m1 m e.canRead := fun p hp => by rw [hm1_eq]; exact hram_m0 p hp
  have hs1_a0 : s1.reg 10#5 = addr a.validator := by rw [cpu_with_pc_reg, reg_writeRegCpu_other _ (by decide)]; exact ha0
  have hs1_a2 : s1.reg 12#5 = addr a.out := by rw [cpu_with_pc_reg, reg_writeRegCpu_other _ (by decide)]; exact ha2
  have hs1_a3 : s1.reg 13#5 = v_ep := by rw [cpu_with_pc_reg, reg_writeRegCpu_self _ (by decide)]
  have hs1_ra : s1.reg 1#5 = e.cpu.reg 1#5 := by rw [cpu_with_pc_reg, reg_writeRegCpu_other _ (by decide)]
  obtain ⟨m2, hst2, hboard2, hload2, hm2_eq, hag2⟩ :=
    step_2 m m1 s1 e.base e.canRead e.canWrite a hag1 hboard1 hload1 hram_m1 rfl hs1_a0 hperm_sl
  let s2 : CPU := { writeRegCpu s1 14#5 v_sl with pc := e.base + 6#64 }
  have hram2 : RAMAgrees m2 s2.mem e.canRead := fun p hp => by rw [hm2_eq]; exact hram1 p hp
  have hram_m2 : RAMAgrees m2 m e.canRead := fun p hp => by rw [hm2_eq]; exact hram_m1 p hp
  have hs2_a0 : s2.reg 10#5 = addr a.validator := by rw [cpu_with_pc_reg, reg_writeRegCpu_other _ (by decide)]; exact hs1_a0
  have hs2_a2 : s2.reg 12#5 = addr a.out := by rw [cpu_with_pc_reg, reg_writeRegCpu_other _ (by decide)]; exact hs1_a2
  have hs2_a3 : s2.reg 13#5 = v_ep := by rw [cpu_with_pc_reg, reg_writeRegCpu_other _ (by decide)]; exact hs1_a3
  have hs2_a4 : s2.reg 14#5 = v_sl := by rw [cpu_with_pc_reg, reg_writeRegCpu_self _ (by decide)]
  have hs2_ra : s2.reg 1#5 = e.cpu.reg 1#5 := by rw [cpu_with_pc_reg, reg_writeRegCpu_other _ (by decide)]; exact hs1_ra
  obtain ⟨m3, hst6, hboard3, hload3, hm3_eq, hag3⟩ :=
    step_6 m m2 s2 e.base e.canRead e.canWrite a hfit_v hv_al hag2 hboard2 hload2 hram_m2 rfl hs2_a0 hperm_act
  let s3 : CPU := { writeRegCpu s2 15#5 v_act with pc := e.base + 8#64 }
  have hram3 : RAMAgrees m3 s3.mem e.canRead := fun p hp => by rw [hm3_eq]; exact hram2 p hp
  have hram_m3 : RAMAgrees m3 m e.canRead := fun p hp => by rw [hm3_eq]; exact hram_m2 p hp
  have hs3_a0 : s3.reg 10#5 = addr a.validator := by rw [cpu_with_pc_reg, reg_writeRegCpu_other _ (by decide)]; exact hs2_a0
  have hs3_a2 : s3.reg 12#5 = addr a.out := by rw [cpu_with_pc_reg, reg_writeRegCpu_other _ (by decide)]; exact hs2_a2
  have hs3_a3 : s3.reg 13#5 = v_ep := by rw [cpu_with_pc_reg, reg_writeRegCpu_other _ (by decide)]; exact hs2_a3
  have hs3_a4 : s3.reg 14#5 = v_sl := by rw [cpu_with_pc_reg, reg_writeRegCpu_other _ (by decide)]; exact hs2_a4
  have hs3_a5 : s3.reg 15#5 = v_act := by rw [cpu_with_pc_reg, reg_writeRegCpu_self _ (by decide)]
  have hs3_ra : s3.reg 1#5 = e.cpu.reg 1#5 := by rw [cpu_with_pc_reg, reg_writeRegCpu_other _ (by decide)]; exact hs2_ra
  obtain ⟨m4, hst8, hboard4, hload4, hm4_eq, hag4⟩ :=
    step_8 m m3 s3 e.base e.canRead e.canWrite a hfit_v hv_al hag3 hboard3 hload3 hram_m3 rfl hs3_a0 hperm_wit
  let s4 : CPU := { writeRegCpu s3 16#5 v_wit with pc := e.base + 12#64 }
  have hram4 : RAMAgrees m4 s4.mem e.canRead := fun p hp => by rw [hm4_eq]; exact hram3 p hp
  have hram_m4 : RAMAgrees m4 m e.canRead := fun p hp => by rw [hm4_eq]; exact hram_m3 p hp
  have hs4_a2 : s4.reg 12#5 = addr a.out := by rw [cpu_with_pc_reg, reg_writeRegCpu_other _ (by decide)]; exact hs3_a2
  have hs4_a3 : s4.reg 13#5 = v_ep := by rw [cpu_with_pc_reg, reg_writeRegCpu_other _ (by decide)]; exact hs3_a3
  have hs4_a4 : s4.reg 14#5 = v_sl := by rw [cpu_with_pc_reg, reg_writeRegCpu_other _ (by decide)]; exact hs3_a4
  have hs4_a5 : s4.reg 15#5 = v_act := by rw [cpu_with_pc_reg, reg_writeRegCpu_other _ (by decide)]; exact hs3_a5
  have hs4_a6 : s4.reg 16#5 = v_wit := by rw [cpu_with_pc_reg, reg_writeRegCpu_self _ (by decide)]
  have hs4_ra : s4.reg 1#5 = e.cpu.reg 1#5 := by rw [cpu_with_pc_reg, reg_writeRegCpu_other _ (by decide)]; exact hs3_ra
  obtain ⟨m5, hstC, hboard5, hload5, hm5_eq, hag5⟩ :=
    step_C m4 s4 e.base e.canRead e.canWrite hag4 hboard4 hload4 rfl
  let s5 : CPU := { writeRegCpu s4 5#5 0#64 with pc := e.base + 14#64 }
  have hram5 : RAMAgrees m5 s5.mem e.canRead := fun p hp => by rw [hm5_eq]; exact hram4 p hp
  have hs5_a2 : s5.reg 12#5 = addr a.out := by rw [cpu_with_pc_reg, reg_writeRegCpu_other _ (by decide)]; exact hs4_a2
  have hs5_a3 : s5.reg 13#5 = v_ep := by rw [cpu_with_pc_reg, reg_writeRegCpu_other _ (by decide)]; exact hs4_a3
  have hs5_a4 : s5.reg 14#5 = v_sl := by rw [cpu_with_pc_reg, reg_writeRegCpu_other _ (by decide)]; exact hs4_a4
  have hs5_a5 : s5.reg 15#5 = v_act := by rw [cpu_with_pc_reg, reg_writeRegCpu_other _ (by decide)]; exact hs4_a5
  have hs5_a6 : s5.reg 16#5 = v_wit := by rw [cpu_with_pc_reg, reg_writeRegCpu_other _ (by decide)]; exact hs4_a6
  have hs5_ra : s5.reg 1#5 = e.cpu.reg 1#5 := by rw [cpu_with_pc_reg, reg_writeRegCpu_other _ (by decide)]; exact hs4_ra
  have tail24_exists : ∀ (mt : SailMachine) (st : CPU),
      RegistersAgree mt st → Board e.base e.canRead e.canWrite mt → Loaded e.base mt →
      RAMAgrees mt m e.canRead → RAMAgrees mt st.mem e.canRead → st.pc = e.base + BitVec.ofNat 64 24 →
      (∀ p, st.mem p = m p) → st.reg 12#5 = addr a.out → st.reg 1#5 = e.cpu.reg 1#5 →
      ∃ (fs : SailMachine) (fc : CPU) (evs : List Event), SailStateRun e.canRead mt st fs fc evs := by
    intro mt st hagt hbt hlt hram_m hramt hpct hmem_st ha2t hrat
    let v_out := st.reg 5#5
    obtain ⟨mt1, hst18, hbt1, hlt1, hagt1, hmt1_ram⟩ :=
      step_18 m mt st e.base e.canRead e.canWrite a v_out hfit_o ho_al hagt hbt hlt hram_m hpct ha2t rfl
        (fun j hj => (hperm_out j hj).2) hdisj_code
    let st1 : CPU := { st with pc := e.base + 28#64, mem := write64 m (addr a.out) v_out }
    have hagt1_st1 : RegistersAgree mt1 st1 := ⟨hagt1.pc, hagt1.gprs⟩
    have hramt1 : RAMAgrees mt1 st1.mem e.canRead := hmt1_ram
    have hmem_t1 : (mt1.mem = mt.mem → st1.mem = st.mem) ∧
        (∀ d ∈ instrAccess st i18, d.write = true → ∀ p, ¬Within d.address.toNat d.bytes p → st1.mem p = st.mem p) := by
      refine ⟨fun hmeq => ?_, fun d hd _ p hp => ?_⟩
      · funext p
        by_cases hw : Within a.out 8 p
        · rcases hw with ⟨hlo, hhi⟩
          have hp_w : e.canRead p 1 = true := (hadm.writePerm p ⟨hlo, hhi⟩).1
          have h1 := hmt1_ram p hp_w
          have h2 := hram_m p hp_w
          rw [hmeq, h2] at h1
          injection h1 with hbyte
          change write64 m (addr a.out) v_out p = st.mem p
          rw [← hbyte, hmem_st p]
        · exact (write64_outside m a.out v_out hfit_o p hw).trans (hmem_st p).symm
      · simp only [instrAccess, List.mem_cons, List.not_mem_nil, or_false] at hd
        subst hd
        dsimp only at hp
        rw [ha2t, show (0#12 : BitVec 12).signExtend 64 = 0#64 from by decide, BitVec.add_zero,
          addr_toNat a.out (by unfold Fits at hfit_o; omega)] at hp
        exact (write64_outside m a.out v_out hfit_o p hp).trans (hmem_st p).symm
    obtain ⟨mt2, hst1c, hbt2, hlt2, hm_t2_eq, hagt2⟩ :=
      step_1C mt1 st1 e.base e.canRead e.canWrite hagt1_st1 hbt1 hlt1 rfl
    let st2 : CPU := { writeRegCpu st1 10#5 0#64 with pc := e.base + 30#64 }
    have hramt2 : RAMAgrees mt2 st2.mem e.canRead := fun p hp => by rw [hm_t2_eq]; exact hramt1 p hp
    have hst2_ra : st2.reg 1#5 = e.cpu.reg 1#5 := by rw [cpu_with_pc_reg, reg_writeRegCpu_other _ (by decide)]; exact hrat
    have hra2 : (st2.reg 1#5).toNat % 2 = 0 := by rw [hst2_ra]; exact hadm.raEven
    have h4_30 : is_aligned_vaddr (.Virtaddr st2.pc) 4 = true → 30 + 4 ≤ bytes0.size := by
      intro halign; exfalso
      have hlt_b : e.base.toNat + 30 < 2 ^ 64 := by have := hbt2.1.inRange; rw [bytes0_size] at this; omega
      have hmod4 : st2.pc.toNat % 4 = 2 := by
        have := hbt2.1.baseAligned
        change (e.base + 30#64).toNat % 4 = 2
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 30 < 2 ^ 64), Nat.mod_eq_of_lt hlt_b]
        omega
      have h0 : st2.pc.toNat % 4 = 0 := by
        have h : (↑(st2.pc.toNat) : Int).tmod ↑(4 : Nat) = ↑(0 : Nat) := by
          simpa [is_aligned_vaddr, Sail.BitVec.toNatInt, beq_iff_eq] using halign
        rw [← Int.ofNat_tmod] at h
        exact Int.ofNat.inj h
      omega
    obtain ⟨mt3, st3, hst1e, hag3, hm3, hm_st3, _, _⟩ :=
      step_ret_ra mt2 st2 e.base bytes0.size linkedByte 30 hagt2 hbt2.1 hlt2 rfl
        (by rw [bytes0_size]; decide) (by decide) h4_30 lh_1e hra2
    have hram3 : RAMAgrees mt3 st3.mem e.canRead := fun p hp => by rw [hm3, hm_st3]; exact hramt2 p hp
    exact ⟨mt3, st3, _,
      SailStateRun.step (by decide) hst18 hagt1_st1 hramt1 hmem_t1
        (SailStateRun.step (by decide) hst1c hagt2 hramt2 ⟨fun _ => rfl, fun d hd _ => by simp [instrAccess] at hd⟩
          (SailStateRun.ret (by decide) hst1e hag3 hram3 (fun _ => hm_st3)))⟩
  by_cases hne0 : s5.reg 14#5 ≠ 0#64
  · obtain ⟨m6, hstE, hboard6, hload6, hm6_eq, hag6⟩ :=
      step_E_ne m5 s5 e.base e.canRead e.canWrite hag5 hboard5 hload5 rfl hne0
    let s6 : CPU := { s5 with pc := e.base + 24#64 }
    have hram6 : RAMAgrees m6 s6.mem e.canRead := fun p hp => by rw [hm6_eq]; exact hram5 p hp
    have hram_m6 : RAMAgrees m6 m e.canRead := fun p hp => by rw [hm6_eq, hm5_eq, hm4_eq, hm3_eq, hm2_eq, hm1_eq]; exact hram_m0 p hp
    obtain ⟨fs, fc, evs_t, htail⟩ := tail24_exists m6 s6 hag6 hboard6 hload6 hram_m6 hram6 rfl hmem0 hs5_a2 hs5_ra
    exact ⟨⟨fs, fc⟩, _,
      SailStateRun.step (by decide) hst0 hag1 hram1 ⟨fun _ => rfl, fun d hd hw => by simp [instrAccess] at hd; subst hd; cases hw⟩
      (SailStateRun.step (by decide) hst2 hag2 hram2 ⟨fun _ => rfl, fun d hd hw => by simp [instrAccess] at hd; subst hd; cases hw⟩
      (SailStateRun.step (by decide) hst6 hag3 hram3 ⟨fun _ => rfl, fun d hd hw => by simp [instrAccess] at hd; subst hd; cases hw⟩
      (SailStateRun.step (by decide) hst8 hag4 hram4 ⟨fun _ => rfl, fun d hd hw => by simp [instrAccess] at hd; subst hd; cases hw⟩
      (SailStateRun.step (by decide) hstC hag5 hram5 ⟨fun _ => rfl, fun d hd _ => by simp [instrAccess] at hd⟩
      (SailStateRun.step (by decide) hstE hag6 hram6 ⟨fun _ => rfl, fun d hd _ => by simp [instrAccess] at hd⟩ htail)))))⟩
  · have heq0 : s5.reg 14#5 = 0#64 := Classical.not_not.mp hne0
    obtain ⟨m6, hstE, hboard6, hload6, hm6_eq, hag6⟩ :=
      step_E_eq m5 s5 e.base e.canRead e.canWrite hag5 hboard5 hload5 rfl heq0
    let s6 : CPU := { s5 with pc := e.base + 16#64 }
    have hram6 : RAMAgrees m6 s6.mem e.canRead := fun p hp => by rw [hm6_eq]; exact hram5 p hp
    by_cases hlt13 : (s6.reg 13#5).toNat < (s6.reg 15#5).toNat
    · obtain ⟨m7, hst10, hboard7, hload7, hm7_eq, hag7⟩ :=
        step_10_lt m6 s6 e.base e.canRead e.canWrite hag6 hboard6 hload6 rfl hlt13
      let s7 : CPU := { s6 with pc := e.base + 24#64 }
      have hram7 : RAMAgrees m7 s7.mem e.canRead := fun p hp => by rw [hm7_eq]; exact hram6 p hp
      have hram_m7 : RAMAgrees m7 m e.canRead := fun p hp => by rw [hm7_eq, hm6_eq, hm5_eq, hm4_eq, hm3_eq, hm2_eq, hm1_eq]; exact hram_m0 p hp
      obtain ⟨fs, fc, evs_t, htail⟩ := tail24_exists m7 s7 hag7 hboard7 hload7 hram_m7 hram7 rfl hmem0 hs5_a2 hs5_ra
      exact ⟨⟨fs, fc⟩, _,
        SailStateRun.step (by decide) hst0 hag1 hram1 ⟨fun _ => rfl, fun d hd hw => by simp [instrAccess] at hd; subst hd; cases hw⟩
        (SailStateRun.step (by decide) hst2 hag2 hram2 ⟨fun _ => rfl, fun d hd hw => by simp [instrAccess] at hd; subst hd; cases hw⟩
        (SailStateRun.step (by decide) hst6 hag3 hram3 ⟨fun _ => rfl, fun d hd hw => by simp [instrAccess] at hd; subst hd; cases hw⟩
        (SailStateRun.step (by decide) hst8 hag4 hram4 ⟨fun _ => rfl, fun d hd hw => by simp [instrAccess] at hd; subst hd; cases hw⟩
        (SailStateRun.step (by decide) hstC hag5 hram5 ⟨fun _ => rfl, fun d hd _ => by simp [instrAccess] at hd⟩
        (SailStateRun.step (by decide) hstE hag6 hram6 ⟨fun _ => rfl, fun d hd _ => by simp [instrAccess] at hd⟩
        (SailStateRun.step (by decide) hst10 hag7 hram7 ⟨fun _ => rfl, fun d hd _ => by simp [instrAccess] at hd⟩ htail))))))⟩
    · obtain ⟨m7, hst10, hboard7, hload7, hm7_eq, hag7⟩ :=
        step_10_ge m6 s6 e.base e.canRead e.canWrite hag6 hboard6 hload6 rfl hlt13
      let s7 : CPU := { s6 with pc := e.base + 20#64 }
      have hram7 : RAMAgrees m7 s7.mem e.canRead := fun p hp => by rw [hm7_eq]; exact hram6 p hp
      obtain ⟨m8, hst14, hboard8, hload8, hm8_eq, hag8⟩ :=
        step_14 m7 s7 e.base e.canRead e.canWrite hag7 hboard7 hload7 rfl
      let s8 : CPU := { writeRegCpu s7 5#5 (if (s7.reg 13#5).toNat < (s7.reg 16#5).toNat then 1 else 0) with pc := e.base + 24#64 }
      have hram8 : RAMAgrees m8 s8.mem e.canRead := fun p hp => by rw [hm8_eq]; exact hram7 p hp
      have hram_m8 : RAMAgrees m8 m e.canRead := fun p hp => by rw [hm8_eq, hm7_eq, hm6_eq, hm5_eq, hm4_eq, hm3_eq, hm2_eq, hm1_eq]; exact hram_m0 p hp
      have hs8_a2 : s8.reg 12#5 = addr a.out := by rw [cpu_with_pc_reg, reg_writeRegCpu_other _ (by decide)]; exact hs5_a2
      have hs8_ra : s8.reg 1#5 = e.cpu.reg 1#5 := by rw [cpu_with_pc_reg, reg_writeRegCpu_other _ (by decide)]; exact hs5_ra
      obtain ⟨fs, fc, evs_t, htail⟩ := tail24_exists m8 s8 hag8 hboard8 hload8 hram_m8 hram8 rfl hmem0 hs8_a2 hs8_ra
      exact ⟨⟨fs, fc⟩, _,
        SailStateRun.step (by decide) hst0 hag1 hram1 ⟨fun _ => rfl, fun d hd hw => by simp [instrAccess] at hd; subst hd; cases hw⟩
        (SailStateRun.step (by decide) hst2 hag2 hram2 ⟨fun _ => rfl, fun d hd hw => by simp [instrAccess] at hd; subst hd; cases hw⟩
        (SailStateRun.step (by decide) hst6 hag3 hram3 ⟨fun _ => rfl, fun d hd hw => by simp [instrAccess] at hd; subst hd; cases hw⟩
        (SailStateRun.step (by decide) hst8 hag4 hram4 ⟨fun _ => rfl, fun d hd hw => by simp [instrAccess] at hd; subst hd; cases hw⟩
        (SailStateRun.step (by decide) hstC hag5 hram5 ⟨fun _ => rfl, fun d hd _ => by simp [instrAccess] at hd⟩
        (SailStateRun.step (by decide) hstE hag6 hram6 ⟨fun _ => rfl, fun d hd _ => by simp [instrAccess] at hd⟩
        (SailStateRun.step (by decide) hst10 hag7 hram7 ⟨fun _ => rfl, fun d hd _ => by simp [instrAccess] at hd⟩
        (SailStateRun.step (by decide) hst14 hag8 hram8 ⟨fun _ => rfl, fun d hd _ => by simp [instrAccess] at hd⟩ htail)))))))⟩

theorem equal : spec.Equal .riscv64 stepBound machine := by
  intro e m a hent ⟨hfix, hadm⟩
  obtain ⟨f₀, evs₀, hrun₀⟩ := eval_exists e m a hent hfix hadm
  refine ⟨⟨f₀, Contract.project e f₀.cpu evs₀, ⟨evs₀, hrun₀, rfl⟩⟩, ?_⟩
  rintro f run ⟨evs, hrun, rfl⟩
  obtain ⟨hproj, hlen, hfmem, hret, hreads, hwrites⟩ := eval_fn e m a hent hfix hadm hrun
  rcases hent with ⟨_, _, _, _, _, hfit_o, _, _⟩
  have hsteps : evs.length ≤ stepBound m a := by
    rw [hlen]; unfold stepBound
    by_cases h1 : u8At m (a.validator + 88) ≠ 0 <;> simp [h1]
    · by_cases h2 : u64At m a.epoch < u64At m (a.validator + 104) <;> simp [h2]
  rw [hproj]
  refine ⟨?_, hret⟩
  refine
    { result := ?_
      writes := fun p hp => Or.inl (hwrites p (List.mem_filter.mp hp).1)
      reads := fun p hp => Or.inl (hreads p (List.mem_filter.mp hp).1)
      unchanged := fun p hnw _ _ => ?_
      rollback := fun hst _ _ => by simp [Status.OK] at hst
      noFailedEffects := fun hst => by simp [Status.OK] at hst
      calls := fun c hc => by simp at hc
      stack := Nat.zero_le _
      steps := hsteps
      effects := rfl }
  · refine ⟨rfl, ?_⟩
    unfold HoldsU64
    refine ⟨by cases ref m a <;> decide, ?_⟩
    rw [u64At_write64 m a.out _ hfit_o]
    cases ref m a <;> rfl
  · exact write64_outside m a.out _ hfit_o p hnw

open Classical in
private theorem filter_pred_eq (e₁ e₂ : Env)
    (hbase : e₁.base = e₂.base) (htext : e₁.textBytes = e₂.textBytes)
    (hsp : e₁.cpu.reg 2 = e₂.cpu.reg 2) (hbound : e₁.bound = e₂.bound) :
    (fun p => !decide (Contract.stack e₁ p) && !decide (Contract.image e₁ p)) =
    (fun p => !decide (Contract.stack e₂ p) && !decide (Contract.image e₂ p)) := by
  funext p
  have hstk : decide (Contract.stack e₁ p) = decide (Contract.stack e₂ p) := by
    simp only [decide_eq_decide]; unfold Contract.stack; rw [hsp, hbound]
  have himg : decide (Contract.image e₁ p) = decide (Contract.image e₂ p) := by
    simp only [decide_eq_decide]; unfold Contract.image; rw [hbase, htext]
  rw [hstk, himg]

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hent₁ hent₂ ⟨hfix₁, hadm₁⟩ ⟨hfix₂, hadm₂⟩ hpub hagree hex₁ hex₂
  rcases hex₁ with ⟨evs₁, hr₁, rfl⟩
  rcases hex₂ with ⟨evs₂, hr₂, rfl⟩
  obtain ⟨hproj₁, hlen₁, _⟩ := eval_fn e₁ m₁ a hent₁ hfix₁ hadm₁ hr₁
  obtain ⟨hproj₂, hlen₂, _⟩ := eval_fn e₂ m₂ a hent₂ hfix₂ hadm₂ hr₂
  rcases hent₁ with ⟨_, _, _, hfit_v₁, hfit_e₁, _, _, _⟩
  have hu8_sl : u8At m₁ (a.validator + 88) = u8At m₂ (a.validator + 88) := by
    unfold u8At byteAt
    have hw : spec.readable m₁ a (addr (a.validator + 88)) := by
      left; dsimp only [Within, addr, Lantern.Reference.addr]
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit_v₁; omega)]; omega
    rw [hagree _ hw (by intro h; exact h)]
  have hu64_eq : ∀ k, (∀ j, j < 8 → spec.readable m₁ a (addr (k + j))) → u64At m₁ k = u64At m₂ k := by
    intro k hsp
    have hm0 : m₁ (addr k) = m₂ (addr k) := by simpa using hagree _ (hsp 0 (by omega)) (by intro h; exact h)
    have hm1 : m₁ (addr (k + 1)) = m₂ (addr (k + 1)) := hagree _ (hsp 1 (by omega)) (by intro h; exact h)
    have hm2 : m₁ (addr (k + 2)) = m₂ (addr (k + 2)) := hagree _ (hsp 2 (by omega)) (by intro h; exact h)
    have hm3 : m₁ (addr (k + 3)) = m₂ (addr (k + 3)) := hagree _ (hsp 3 (by omega)) (by intro h; exact h)
    have hm4 : m₁ (addr (k + 4)) = m₂ (addr (k + 4)) := hagree _ (hsp 4 (by omega)) (by intro h; exact h)
    have hm5 : m₁ (addr (k + 5)) = m₂ (addr (k + 5)) := hagree _ (hsp 5 (by omega)) (by intro h; exact h)
    have hm6 : m₁ (addr (k + 6)) = m₂ (addr (k + 6)) := hagree _ (hsp 6 (by omega)) (by intro h; exact h)
    have hm7 : m₁ (addr (k + 7)) = m₂ (addr (k + 7)) := hagree _ (hsp 7 (by omega)) (by intro h; exact h)
    simp only [u64At, readLE, byteAt]
    rw [show k + 1 + 1 = k + 2 from rfl, show k + 2 + 1 = k + 3 from rfl,
      show k + 3 + 1 = k + 4 from rfl, show k + 4 + 1 = k + 5 from rfl,
      show k + 5 + 1 = k + 6 from rfl, show k + 6 + 1 = k + 7 from rfl,
      hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7]
  have hu64_ep : u64At m₁ a.epoch = u64At m₂ a.epoch := by
    apply hu64_eq a.epoch; intro j hj; right; dsimp only [Within, addr, Lantern.Reference.addr]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit_e₁; omega)]; omega
  have hu64_act : u64At m₁ (a.validator + 104) = u64At m₂ (a.validator + 104) := by
    apply hu64_eq (a.validator + 104); intro j hj; left; dsimp only [Within, addr, Lantern.Reference.addr]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit_v₁; omega)]; omega
  rcases hpub with ⟨hbase, htext, _, hbound, _, _, hsp, _⟩
  have hpred := filter_pred_eq e₁ e₂ hbase htext hsp hbound
  rw [hproj₁, hproj₂]
  refine ⟨?_, ?_, rfl, rfl, ?_⟩
  · rw [hpred]
  · rw [hpred]
  · change evs₁.length = evs₂.length; rw [hlen₁, hlen₂, hu8_sl, hu64_ep, hu64_act]

/-! ### Non-Vacuity Concrete Witness (`0x80000000..0x90000000`) -/

private def nvEpoch : Nat := 0x80200000
private def nvVal : Nat := 0x80200080
private def nvOut : Nat := 0x80200100
private def nvArgs : Args := ⟨nvVal, nvEpoch, nvOut⟩

private def nvCPU : CPU where
  pc := 0x80100000#64
  regs := fun r =>
    if r = 1#5 then 0x80100000#64
    else if r = 2#5 then 0x80020000#64
    else if r = 10#5 then BitVec.ofNat 64 nvVal
    else if r = 11#5 then BitVec.ofNat 64 nvEpoch
    else if r = 12#5 then BitVec.ofNat 64 nvOut
    else 0#64
  mem := fun _ => 0#8

private def nvDataAddrs : List Nat :=
  (List.range 128).map (nvVal + ·) ++
  (List.range 8).map (nvEpoch + ·) ++
  (List.range 8).map (nvOut + ·)

private def nvMem : Std.ExtHashMap Nat (BitVec 8) :=
  nvDataAddrs.foldl (fun acc k => acc.insert k 0#8) (mkCodeMem bytes0.size linkedByte)

private def nvInitMem : Lantern.Reference.Memory := fun _ => 0#8

private def nvSail : SailMachine := mkTestSail nvMem nvCPU

private def nvCanRead (p : Addr) (n : Nat) : Bool :=
  (List.range n).all fun i =>
    let q := (p + BitVec.ofNat 64 i).toNat
    (nvVal ≤ q && q < nvVal + 128) ||
    (nvEpoch ≤ q && q < nvEpoch + 8) ||
    (nvOut ≤ q && q < nvOut + 8)

private def nvCanWrite (p : Addr) (n : Nat) : Bool :=
  (List.range n).all fun i =>
    let q := (p + BitVec.ofNat 64 i).toNat
    nvOut ≤ q && q < nvOut + 8

private theorem nv_foldl_not_code (k : Nat) :
    ∀ (l : List Nat) (acc : Std.ExtHashMap Nat (BitVec 8)), k ∉ l →
      (l.foldl (fun m i => m.insert i 0#8) acc).get? k = acc.get? k := by
  intro l acc hkl
  induction l generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons, ih _ (fun h => hkl (List.mem_cons_of_mem _ h))]
    have hne : (x == k) = false := decide_eq_false (fun h => hkl (List.mem_cons.mpr (Or.inl h.symm)))
    change (acc.insert x 0#8)[k]? = acc[k]?
    simp [Std.ExtHashMap.getElem?_insert, hne]

private theorem nv_foldl_in (k : Nat) :
    ∀ (l : List Nat) (acc : Std.ExtHashMap Nat (BitVec 8)), k ∈ l →
      (l.foldl (fun m i => m.insert i 0#8) acc).get? k = some 0#8 := by
  intro l acc hkl
  induction l generalizing acc with
  | nil => simp at hkl
  | cons x xs ih =>
    rw [List.foldl_cons]
    by_cases hkx : k ∈ xs
    · exact ih _ hkx
    · have hxk : x = k := by rcases List.mem_cons.mp hkl with rfl | h; rfl; exact absurd h hkx
      subst hxk
      rw [nv_foldl_not_code x xs _ hkx]
      change (acc.insert x 0#8)[x]? = some 0#8
      simp

private theorem nv_data_pmp (m' : SailMachine) (hsys : SystemRegistersAgree nvSail m')
    (a : BitVec 64) (n : Nat) (access : MemoryAccessType mem_payload) :
    (pmpCheck (.Physaddr a) n access .Machine).run m' = .ok none m' := by
  have cfg : m'.regs.get? .pmpcfg_n = some (Vector.replicate 64 (0#8 : BitVec 8)) := by
    rw [hsys .pmpcfg_n ⟨by decide, by decide, rfl⟩]; simp [nvSail, mkTestSail, Std.ExtDHashMap.get?_insert]
  have adrs : m'.regs.get? .pmpaddr_n = some (Vector.replicate 64 (0#64 : BitVec 64)) := by
    rw [hsys .pmpaddr_n ⟨by decide, by decide, rfl⟩]; simp [nvSail, mkTestSail, Std.ExtDHashMap.get?_insert]
  have cfgRead : (LeanRV64D.readReg .pmpcfg_n).run m' = .ok (Vector.replicate 64 0#8) m' :=
    run_readRegister m' cfg
  have adrRead : (LeanRV64D.readReg .pmpaddr_n).run m' = .ok (Vector.replicate 64 0#64) m' :=
    run_readRegister m' adrs
  have addrZero : ∀ i : Nat, i < 64 → pmpReadAddrReg i m' = .ok 0 m' := fun i hi => by
    simp only [EStateM.run] at cfgRead adrRead
    simp [pmpReadAddrReg, bind, EStateM.bind, pure, EStateM.pure, cfgRead, adrRead,
      sys_pmp_grain, GetElem?.getElem!, decidableGetElem?, hi]
    rfl
  have pmpOff : ∀ (n0 a0 prev : BitVec 64),
      pmpMatchAddr (.Physaddr a) n0 0#8 a0 prev = pure .PMP_NoMatch := fun _ _ _ => rfl
  have getRep : ∀ i : Fin 64, (Vector.replicate 64 (0#8)).get i = 0#8 := fun i =>
    Vector.getElem_replicate i.isLt
  simp only [EStateM.run] at cfgRead
  simp [pmpCheck, sys_pmp_count, SailME.run, PreSail.PreSailME.run, ExceptT.run, ExceptT.mk,
    ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM,
    MonadLiftT.monadLift, MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind,
    pure, EStateM.pure, ForIn.forIn, ForIn'.forIn', IntRange.forIn', IntRange.forIn'.loop,
    Membership.mem, cfgRead, addrZero, pmpOff, getRep, GetElem?.getElem!,
    GetElem?.getElem?, decidableGetElem?, GetElem.getElem, show (Privilege.Machine == .Machine) = true from rfl]

private theorem nv_data_pma (m' : SailMachine) (hsys : SystemRegistersAgree nvSail m')
    (a : Addr) (n : Nat) (hn : n = 1 ∨ n = 8) (hal : a.toNat % n = 0)
    (hlo : 0x80000000 ≤ a.toNat) (hhi : a.toNat + n ≤ 0x90000000)
    (access : MemoryAccessType mem_payload) (hacc : access = .Load .Data ∨ access = .Store .Data) :
    (pmaCheck (.Physaddr a) n access .PBMT_PMA false).run m' =
      .ok (.Ok { splittable := .CannotSplit, granule_size_exp := 0 }) m' := by
  have hpma : m'.regs.get? .pma_regions = some testPMA := by
    rw [hsys .pma_regions ⟨by decide, by decide, rfl⟩]; simp [nvSail, mkTestSail, Std.ExtDHashMap.get?_insert]
  have size : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have endNat : (a + BitVec.ofNat 64 n).toNat = a.toNat + n := by
    rw [BitVec.toNat_add, size, Nat.mod_eq_of_lt (by omega)]
  have lowLe : (0x80000000#64 : BitVec 64) ≤ a := by simpa [BitVec.le_def] using hlo
  have endLe : (0x80000000#64 : BitVec 64) ≤ a + BitVec.ofNat 64 n := by
    rw [BitVec.le_def, endNat]; change 0x80000000 ≤ a.toNat + n; omega
  have region : range_subset a (BitVec.ofNat 64 n) 0x80000000#64 0x10000000#64 = true := by
    have hLow := BitVec.toNat_sub_of_le lowLe
    have hEnd := BitVec.toNat_sub_of_le endLe
    simp [range_subset, zopz0zIzJ_u, Sail.BitVec.toNatInt, hLow, hEnd, endNat]; omega
  have widthBits : Sail.get_slice_int 64 (n : Int) 0 = BitVec.ofNat 64 n := by
    apply BitVec.eq_of_toNat_eq
    simp only [Sail.get_slice_int, BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_zero]
    exact Nat.mod_mod_of_dvd n (by decide : 2 ^ 64 ∣ 2 ^ 65)
  let r0 : PMA_Region :=
    { base := 0x80000000#64, size := 0x10000000#64, include_in_device_tree := true,
      attributes :=
        { mem_type := .MainMemory, cacheable := true, coherent := true, executable := true,
          readable := true, writable := true, read_idempotent := true, write_idempotent := true,
          misaligned_exceptions := { load_store := none, vector := none, amo := .AccessFault },
          atomic_support := .AMONone, reservability := .RsrvNone, supports_cbo_zero := true,
          supports_pte_read := true, supports_pte_write := true,
          misaligned_atomicity_granule_size_exp := 0, vector_misaligned_atomicity_granule_size_exp := 0 } }
  have hr0 : testPMA = [r0] := rfl
  have matched : matching_pma_region testPMA (.Physaddr a) n = some r0 := by
    rw [hr0]; simp [matching_pma_region, matching_pma_region_bits_range, bits_of_physaddr,
      zero_extend, Sail.BitVec.zeroExtend, to_bits, r0, widthBits, region]
  have hal' : is_aligned_paddr (.Physaddr a) n = true := by
    simp [is_aligned_paddr, Sail.BitVec.toNatInt, ← Int.ofNat_tmod, hal]
  have hxlen : ((n : Int) ≤b Functions.xlen_bytes) = true := by
    change decide ((n : Int) ≤ 8) = true; exact decide_eq_true (by rcases hn with rfl | rfl <;> omega)
  have hread := run_readRegister m' hpma
  simp only [EStateM.run] at hread
  rcases hacc with rfl | rfl <;>
    simp [pmaCheck, SailME.run, PreSail.PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind,
      ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
      MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind,
      pure, EStateM.pure, hread, matched, override_PMA, r0, Functions.not,
      PreSail.sail_assert, LeanRV64D.sail_assert, mag_pma_check, is_mag_applicable_access, hal']

private theorem nv_data_mmio (m' : SailMachine) (hsys : SystemRegistersAgree nvSail m')
    (a : Addr) (n : Nat) (hlo : 0x80000000 ≤ a.toNat) :
    (within_mmio_readable (.Physaddr a) n).run m' = .ok false m' ∧
    (within_mmio_writable (.Physaddr a) n).run m' = .ok false m' := by
  have hhtif : m'.regs.get? .htif_tohost_base = some none := by
    rw [hsys .htif_tohost_base ⟨by decide, by decide, rfl⟩]; simp [nvSail, mkTestSail, Std.ExtDHashMap.get?_insert]
  have b1 : BitVec.toNat plat_clint_base = 33554432 := rfl
  have s1 : BitVec.toNat plat_clint_size = 786432 := rfl
  have b2 : BitVec.toNat plat_sig_base = 201326592 := rfl
  have s2 : BitVec.toNat plat_sig_size = 32 := rfl
  have hcl : (((33554432 : Int) ≤b (BitVec.toNat a : Int)) &&
      ((BitVec.toNat a : Int) + (n : Int) ≤b (34340864 : Int))) = false := by
    have ha : ((BitVec.toNat a : Int) + (n : Int) ≤b (34340864 : Int)) = false := by
      change decide ((BitVec.toNat a : Int) + (n : Int) ≤ (34340864 : Int)) = false
      rw [decide_eq_false_iff_not]; omega
    simp [ha]
  have hsig : (((201326592 : Int) ≤b (BitVec.toNat a : Int)) &&
      ((BitVec.toNat a : Int) + (n : Int) ≤b (201326624 : Int))) = false := by
    have ha : ((BitVec.toNat a : Int) + (n : Int) ≤b (201326624 : Int)) = false := by
      change decide ((BitVec.toNat a : Int) + (n : Int) ≤ (201326624 : Int)) = false
      rw [decide_eq_false_iff_not]; omega
    simp [ha]
  constructor <;>
  · simp [within_mmio_readable, within_mmio_writable, within_clint, within_sig,
      within_htif_readable, within_htif_writable, get_config_rvfi, plat_have_clint,
      plat_have_sig, Functions.not, run_orM,
      run_readRegister m' hhtif, Sail.BitVec.toNatInt, b1, s1, b2, s2, hcl, hsig]

private theorem nv_data_board : DataBoard nvSail nvCanRead nvCanWrite := by
  constructor
  · intro m' a n hsys hn hal hperm
    have h0 : nvCanRead a 1 = true := by simpa using hperm 0 (by rcases hn with rfl | rfl <;> omega)
    simp only [nvCanRead, List.range_one, List.all_cons, List.all_nil, Bool.and_true, BitVec.add_zero,
      Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h0
    have hlo : 0x80000000 ≤ a.toNat := by
      rcases h0 with (⟨h1, _⟩ | ⟨h1, _⟩) | ⟨h1, _⟩ <;> dsimp only [nvVal, nvEpoch, nvOut] at h1 <;> omega
    have hhi : a.toNat + n ≤ 0x90000000 := by
      rcases h0 with (⟨_, h2⟩ | ⟨_, h2⟩) | ⟨_, h2⟩ <;> dsimp only [nvVal, nvEpoch, nvOut] at h2 <;>
        rcases hn with rfl | rfl <;> omega
    exact ⟨by omega, nv_data_pma m' hsys a n hn hal hlo hhi (.Load .Data) (Or.inl rfl),
      nv_data_pmp m' hsys a n (.Load .Data), (nv_data_mmio m' hsys a n hlo).1⟩
  · intro m' a hsys hal hperm
    have h0 : nvCanWrite a 1 = true := by simpa using hperm 0 (by omega)
    simp only [nvCanWrite, List.range_one, List.all_cons, List.all_nil, Bool.and_true, BitVec.add_zero,
      Bool.and_eq_true, decide_eq_true_eq] at h0
    have hlo : 0x80000000 ≤ a.toNat := by dsimp only [nvOut] at h0; omega
    have hhi : a.toNat + 8 ≤ 0x90000000 := by dsimp only [nvOut] at h0; omega
    exact ⟨by omega, nv_data_pma m' hsys a 8 (Or.inr rfl) hal hlo hhi (.Store .Data) (Or.inr rfl),
      nv_data_pmp m' hsys a 8 (.Store .Data), (nv_data_mmio m' hsys a 8 hlo).2⟩

private theorem nv_code_loaded : CodeLoaded 0x80100000#64 bytes0.size linkedByte nvSail := by
  intro i hi
  have hk_not : (0x80100000#64 + BitVec.ofNat 64 i).toNat ∉ nvDataAddrs := by
    have hlt : 0x80100000 + i < 2 ^ 64 := by rw [bytes0_size] at hi; omega
    have had : (0x80100000#64 + BitVec.ofNat 64 i).toNat = 0x80100000 + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 0x80100000 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt hlt]
    rw [had]
    intro hin
    simp only [nvDataAddrs, List.mem_append, List.mem_map, List.mem_range] at hin
    rw [bytes0_size] at hi
    rcases hin with (⟨j, hj, h⟩ | ⟨j, hj, h⟩) | ⟨j, hj, h⟩ <;>
      dsimp only [nvVal, nvEpoch, nvOut] at h <;> omega
  dsimp only [nvSail, mkTestSail, nvMem]
  rw [nv_foldl_not_code _ nvDataAddrs _ hk_not]
  exact mkTestSail_codeLoaded bytes0.size linkedByte nvCPU (by rw [bytes0_size]; decide) i hi

private theorem nv_ram_agrees : RAMAgrees nvSail nvInitMem nvCanRead := by
  intro p hp
  simp only [nvCanRead, List.range_one, List.all_cons, List.all_nil, Bool.and_true, BitVec.add_zero,
    Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hp
  have hin : p.toNat ∈ nvDataAddrs := by
    simp only [nvDataAddrs, List.mem_append, List.mem_map, List.mem_range]
    rcases hp with (⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩
    · left; left; exact ⟨p.toNat - nvVal, by omega, by omega⟩
    · left; right; exact ⟨p.toNat - nvEpoch, by omega, by omega⟩
    · right; exact ⟨p.toNat - nvOut, by omega, by omega⟩
  exact nv_foldl_in p.toNat nvDataAddrs (mkCodeMem bytes0.size linkedByte) hin

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  let e : Env :=
    { sail := nvSail
      cpu := nvCPU
      base := 0x80100000#64
      textBytes := bytes0.size
      entryOffset := 0
      bound := 0
      calleeName := fun _ => ""
      view := RegistersAgree nvSail nvCPU ∧ RAMAgrees nvSail nvCPU.mem nvCanRead
      board := Board 0x80100000#64 nvCanRead nvCanWrite nvSail
      placed := Loaded 0x80100000#64 nvSail
      imageRead := True
      canRead := nvCanRead
      canWrite := nvCanWrite
      execRun := SailStateRun nvCanRead }
  refine ⟨e, nvInitMem, nvArgs, ?_, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
  · dsimp only [spec, entry, nvArgs, nvVal, nvEpoch, nvOut, Fits, Apart]
    decide
  · refine
      { board := ⟨mkTestSail_board nvMem nvCPU bytes0.size (by rw [bytes0_size]; decide), nv_data_board,
          fun m' hsys' off n hn hal hoff =>
            have hsys'' : SystemRegistersAgree (mkTestSail m'.mem nvCPU) m' := fun r hr => by
              have h := hsys' r hr
              simpa [nvSail, mkTestSail, Std.ExtDHashMap.get?_insert] using h
            (mkTestSail_board m'.mem nvCPU bytes0.size (by rw [bytes0_size]; decide)).fetchPerm m' hsys'' rfl off n hn hal hoff⟩
        view := ⟨mkTestSail_agree nvMem nvCPU, nv_ram_agrees⟩
        placed := nv_code_loaded
        imageRead := trivial
        memory := fun _ => rfl
        pc := rfl
        argCount := by decide
        argRegs := fun i hi => by
          simp only [argsList, List.length_cons, List.length_nil] at hi
          rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> rfl
        argFit := fun x hx => by
          simp only [argsList, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl <;> dsimp [nvVal, nvEpoch, nvOut] <;> decide
        spAligned := by decide
        stackBound := rfl
        stackRAM := ⟨by decide, by decide⟩
        raEven := by decide
        stackApart := fun p hp => by
          simp [Contract.stack, e, nvCPU, CPU.reg] at hp
          omega
        dataApart := fun p hp hi => by
          dsimp only [spec, writable, Within, nvArgs, nvOut] at hp
          unfold Contract.image Within at hi
          dsimp only [e] at hi
          rw [bytes0_size] at hi
          simp only [BitVec.toNat_ofNat] at hi
          omega
        stackPerm := fun p hp => by
          simp [Contract.stack, e, nvCPU, CPU.reg] at hp
          omega
        readPerm := fun p hp => by
          dsimp only [spec, readable, Within, nvArgs] at hp
          dsimp only [e]
          rcases hp with h | h <;> simp [nvCanRead, Nat.mod_eq_of_lt p.isLt, h]
        writePerm := fun p hp => by
          dsimp only [spec, writable, Within, nvArgs] at hp
          dsimp only [e]
          simp [nvCanRead, nvCanWrite, Nat.mod_eq_of_lt p.isLt, hp] }

end Lantern.Proofs.RISCV64.lantern_is_slashable_validator

namespace Lantern.RISCV64.lantern_is_slashable_validator

abbrev machine : Lantern.Contract.Machine Lantern.Reference.IsSlashableValidator.Args :=
  Lantern.Proofs.RISCV64.lantern_is_slashable_validator.machine

abbrev stepBound : Lantern.Reference.Memory → Lantern.Reference.IsSlashableValidator.Args → Nat :=
  Lantern.Proofs.RISCV64.lantern_is_slashable_validator.stepBound

theorem equal : Lantern.Reference.IsSlashableValidator.spec.Equal .riscv64 stepBound machine :=
  Lantern.Proofs.RISCV64.lantern_is_slashable_validator.equal

theorem publicTrace : Lantern.Reference.IsSlashableValidator.spec.PublicTrace machine :=
  Lantern.Proofs.RISCV64.lantern_is_slashable_validator.publicTrace

theorem nonVacuity :
    ∃ e m a, Lantern.Reference.IsSlashableValidator.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.RISCV64.lantern_is_slashable_validator.nonVacuity

end Lantern.RISCV64.lantern_is_slashable_validator
end

