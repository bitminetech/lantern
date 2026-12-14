import LanternModels.RISCV64
import LanternModels.RISCV64.lantern_is_builder_indexImage
import LanternProofs.RISCV64.Contract
import LanternProofs.RISCV64.Helpers
import LanternProofs.RISCV64.SailDataHelpers
import LanternReference.IsBuilderIndex

/-!
Equivalence, capacity, public-trace, and non-vacuity proofs for `lantern_is_builder_index`
on RISC-V (`RV64GC`, LP64D) against `Lantern.Reference.IsBuilderIndex.spec`, executing on
the pinned Sail model (`Lantern.Models.RISCV64.stepScalar`) over the built-code image.
-/
noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_is_builder_index

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models.RISCV64
open Lantern.Models.RISCV64.lantern_is_builder_index (bytes0 relocations0)
open Lantern.Proofs.RISCV64
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData
open Lantern.Reference
open Lantern.Reference.IsBuilderIndex
open Lantern.Contract

set_option maxHeartbeats 4000000
set_option maxRecDepth 262144

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 6

/-! ### Linked Code Image (`bytes0`, `relocations0 = []`) -/

def linkedByte (i : Nat) : BitVec 8 :=
  let raw : UInt8 := if h : i < bytes0.size then bytes0[i] else 0
  BitVec.ofNat 8 raw.toNat

abbrev linkedHalf (off : Nat) : BitVec 16 := halfAt linkedByte off

abbrev linkedWord (off : Nat) : BitVec 32 := wordAt linkedByte off

private theorem bytes0_size : bytes0.size = 20 := by decide

private theorem lw_00 : linkedWord 0 = 0x00053283#32 := by decide
private theorem lw_04 : linkedWord 4 = 0x0282d293#32 := by decide
private theorem lw_08 : linkedWord 8 = 0x0012f293#32 := by decide
private theorem lw_0c : linkedWord 12 = 0x0055b023#32 := by decide
private theorem lh_10 : linkedHalf 16 = 0x4501#16 := by decide
private theorem lh_12 : linkedHalf 18 = 0x8082#16 := by decide

private theorem nrvc_00 : isRVC (linkedHalf 0) = false := by decide
private theorem nrvc_04 : isRVC (linkedHalf 4) = false := by decide
private theorem nrvc_08 : isRVC (linkedHalf 8) = false := by decide
private theorem nrvc_0c : isRVC (linkedHalf 12) = false := by decide
private theorem rvc_10 : isRVC (linkedHalf 16) = true := by decide
private theorem rvc_12 : isRVC (linkedHalf 18) = true := by decide

private abbrev i0 : instruction := .Make_instruction_L (.LOAD (0#12, .Regidx 10#5, .Regidx 5#5, false, 8))
private abbrev i1 : instruction := .Make_instruction_S (.SHIFTIOP (40#6, .Regidx 5#5, .Regidx 5#5, .SRLI))
private abbrev i2 : instruction := .Make_instruction_I (.ITYPE (1#12, .Regidx 5#5, .Regidx 5#5, .ANDI))
private abbrev i3 : instruction := .Make_instruction_S (.STORE (0#12, .Regidx 5#5, .Regidx 11#5, 8))
private abbrev i4 : instruction := .Make_instruction_C (.C_LI (0#6, .Regidx 10#5))
private abbrev i5 : instruction := .Make_instruction_C (.C_JR (.Regidx 1#5))

/-! ### Exact Instruction Decodes -/

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_00 (m : SailMachine) (hb : BareMachine m) :
    (encdec_backwards 0x00053283#32).run m = .ok i0 m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_04 (m : SailMachine) (hb : BareMachine m) :
    (encdec_backwards 0x0282d293#32).run m = .ok i1 m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_08 (m : SailMachine) (hb : BareMachine m) :
    (encdec_backwards 0x0012f293#32).run m = .ok i2 m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_0c (m : SailMachine) (hb : BareMachine m) :
    (encdec_backwards 0x0055b023#32).run m = .ok i3 m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_10 (m : SailMachine) (hb : BareMachine m) :
    (encdec_compressed_backwards 0x4501#16).run m = .ok i4 m := by
  simp (config := {decide := true}) [encdec_compressed_backwards, run_andM, run_encdec_reg_ok,
    Functions.xlen, run_zca_ok m hb, Sail.BitVec.extractLsb, BitVec.extractLsb]

private theorem dec_12 (m : SailMachine) (hb : BareMachine m) :
    (encdec_compressed_backwards 0x8082#16).run m = .ok i5 m := by
  simp (config := {decide := true}) [encdec_compressed_backwards, bne_regidx,
    run_andM, run_encdec_reg_ok, zreg, zero_extend, Sail.BitVec.zeroExtend,
    Functions.xlen, run_zca_ok m hb, Sail.BitVec.extractLsb, BitVec.extractLsb]

/-! ### Memory & Bit-Representation Helpers -/

private theorem addr_add_nat (a k : Nat) (h : a + k < 2 ^ 64) :
    addr a + BitVec.ofNat 64 k = addr (a + k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [addr, Lantern.Reference.addr, BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : a < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
    Nat.mod_eq_of_lt h]

private theorem read64Mem_eq_u64At (m : Lantern.Reference.Memory) (a : Nat) (hfit : Fits a 8) :
    (read64Mem m (addr a)).toNat = u64At m a := by
  have h1 : ∀ k < 8, addr a + BitVec.ofNat 64 k = addr (a + k) := fun k _ =>
    addr_add_nat a k (by unfold Fits at hfit; omega)
  have hb : ∀ k, (m (addr (a + k))).toNat < 256 := fun k => (m _).isLt
  have hor : ∀ x y : Nat, y < 256 → (x <<< 8) ||| y = 256 * x + y := by
    intro x y hy
    rw [Nat.shiftLeft_eq, show x * 2 ^ 8 = 256 * x by omega]
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_or]
    by_cases hk : k < 8
    · have h256 : (256 : Nat) = 2 ^ (8 - k) * 2 ^ k := by
        rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
      have h256x : 256 * x = (2 ^ (8 - k) * x) * 2 ^ k := by
        rw [h256]; exact Nat.mul_right_comm _ _ _
      have heq8k : 8 - k = (8 - k - 1) + 1 := by omega
      have hpow : 2 ^ (8 - k) = 2 * 2 ^ (8 - k - 1) := by
        calc 2 ^ (8 - k) = 2 ^ ((8 - k - 1) + 1) := congrArg (2 ^ ·) heq8k
          _ = 2 ^ (8 - k - 1) * 2 := Nat.pow_succ _ _
          _ = 2 * 2 ^ (8 - k - 1) := Nat.mul_comm _ _
      have h0 : (256 * x).testBit k = false := by
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow, h256x,
          Nat.mul_div_cancel _ (Nat.pow_pos (by decide)), hpow, Nat.mul_assoc]
        simp [Nat.mul_mod_right]
      have h1' : (256 * x + y).testBit k = y.testBit k := by
        rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
        have hadd : 256 * x + y = y + (2 * (2 ^ (8 - k - 1) * x)) * 2 ^ k := by
          calc 256 * x + y = y + 256 * x := Nat.add_comm _ _
            _ = y + (2 ^ (8 - k) * x) * 2 ^ k := by rw [h256x]
            _ = y + ((2 * 2 ^ (8 - k - 1)) * x) * 2 ^ k := by rw [hpow]
            _ = y + (2 * (2 ^ (8 - k - 1) * x)) * 2 ^ k := by rw [Nat.mul_assoc 2 _ x]
        rw [hadd, Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide))]
        simp [Nat.add_mul_mod_self_left]
      rw [h0, h1', Bool.false_or]
    · have hy8 : y < 2 ^ 8 := hy
      have hpow_le : 2 ^ 8 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
      have hlt : y < 2 ^ k := Nat.lt_of_lt_of_le hy8 hpow_le
      have hyk : y.testBit k = false := by
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt]; rfl
      have h8k : 2 ^ k = 2 ^ 8 * 2 ^ (k - 8) := by
        rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
      have hdiv0 : 256 * x / 2 ^ k = x / 2 ^ (k - 8) := by
        rw [h8k, show (256 : Nat) = 2 ^ 8 by decide, Nat.mul_div_mul_left _ _ (by decide)]
      have hd : (256 * x + y) / 2 ^ k = (256 * x) / 2 ^ k := by
        have hx0 : 256 * x = 2 ^ k * (x / 2 ^ (k - 8)) + 2 ^ 8 * (x % 2 ^ (k - 8)) := by
          have hdm := (Nat.div_add_mod x (2 ^ (k - 8))).symm
          calc 256 * x = 2 ^ 8 * x := rfl
            _ = 2 ^ 8 * (2 ^ (k - 8) * (x / 2 ^ (k - 8)) + x % 2 ^ (k - 8)) := by rw [← hdm]
            _ = (2 ^ 8 * 2 ^ (k - 8)) * (x / 2 ^ (k - 8)) + 2 ^ 8 * (x % 2 ^ (k - 8)) := by
                rw [Nat.mul_add, Nat.mul_assoc]
            _ = 2 ^ k * (x / 2 ^ (k - 8)) + 2 ^ 8 * (x % 2 ^ (k - 8)) := by rw [← h8k]
        have hsum : 2 ^ 8 * (x % 2 ^ (k - 8)) + y < 2 ^ k := by
          have hm : x % 2 ^ (k - 8) < 2 ^ (k - 8) := Nat.mod_lt _ (Nat.pow_pos (by decide))
          calc 2 ^ 8 * (x % 2 ^ (k - 8)) + y < 2 ^ 8 * (x % 2 ^ (k - 8)) + 2 ^ 8 := by omega
            _ = 2 ^ 8 * (x % 2 ^ (k - 8) + 1) := by rw [Nat.mul_add, Nat.mul_one]
            _ ≤ 2 ^ 8 * 2 ^ (k - 8) := Nat.mul_le_mul_left _ hm
            _ = 2 ^ k := h8k.symm
        have hxy : 256 * x + y = (2 ^ 8 * (x % 2 ^ (k - 8)) + y) + (x / 2 ^ (k - 8)) * 2 ^ k := by
          rw [hx0, Nat.mul_comm (2 ^ k)]; omega
        rw [hxy, Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide)), Nat.div_eq_of_lt hsum, Nat.zero_add, hdiv0]
      have h1' : (256 * x + y).testBit k = (256 * x).testBit k := by
        rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, hd]
      rw [hyk, Bool.or_false, h1']
  have hb0 := hb 0; have hb1 := hb 1; have hb2 := hb 2; have hb3 := hb 3
  have hb4 := hb 4; have hb5 := hb 5; have hb6 := hb 6; have hb7 := hb 7
  dsimp only [addr, Lantern.Reference.addr] at hb0 hb1 hb2 hb3 hb4 hb5 hb6 hb7
  simp only [read64Mem,
    h1 1 (by omega), h1 2 (by omega), h1 3 (by omega), h1 4 (by omega),
    h1 5 (by omega), h1 6 (by omega), h1 7 (by omega),
    u64At, readLE, byteAt, addr, Lantern.Reference.addr,
    BitVec.append_eq, BitVec.toNat_append, UInt8.toNat]
  rw [show a + 1 + 1 = a + 2 from rfl,
    show a + 2 + 1 = a + 3 from rfl,
    show a + 3 + 1 = a + 4 from rfl,
    show a + 4 + 1 = a + 5 from rfl,
    show a + 5 + 1 = a + 6 from rfl,
    show a + 6 + 1 = a + 7 from rfl,
    show BitVec.ofNat 64 a = BitVec.ofNat 64 (a + 0) from rfl,
    hor _ _ hb6, hor _ _ hb5, hor _ _ hb4, hor _ _ hb3,
    hor _ _ hb2, hor _ _ hb1, hor _ _ hb0]
  omega

private theorem read64Mem_eq_ofNat_u64At (m : Lantern.Reference.Memory) (a : Nat) (hfit : Fits a 8) :
    read64Mem m (addr a) = BitVec.ofNat 64 (u64At m a) := by
  apply BitVec.eq_of_toNat_eq
  rw [read64Mem_eq_u64At m a hfit, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u64At_lt m a)]

abbrev write64Mem (mem : Lantern.Reference.Memory) (a : Addr) (v : BitVec 64) : Lantern.Reference.Memory :=
  fun p =>
    if p = a + 7#64 then v.extractLsb' 56 8
    else if p = a + 6#64 then v.extractLsb' 48 8
    else if p = a + 5#64 then v.extractLsb' 40 8
    else if p = a + 4#64 then v.extractLsb' 32 8
    else if p = a + 3#64 then v.extractLsb' 24 8
    else if p = a + 2#64 then v.extractLsb' 16 8
    else if p = a + 1#64 then v.extractLsb' 8 8
    else if p = a then v.extractLsb' 0 8
    else mem p

private theorem write64Mem_at (mem : Lantern.Reference.Memory) (a : Nat) (v : BitVec 64)
    (hfit : Fits a 8) (k : Nat) (hk : k < 8) :
    write64Mem mem (addr a) v (addr (a + k)) = v.extractLsb' (8 * k) 8 := by
  have hne : ∀ i j : Nat, i < 8 → j < 8 → i ≠ j →
      addr (a + i) ≠ addr a + BitVec.ofNat 64 j := by
    intro i j hi hj hij heq
    rw [addr_add_nat a j (by unfold Fits at hfit; omega)] at heq
    have := congrArg BitVec.toNat heq
    simp only [addr, Lantern.Reference.addr, BitVec.toNat_ofNat] at this
    rw [Nat.mod_eq_of_lt (by unfold Fits at hfit; omega),
      Nat.mod_eq_of_lt (by unfold Fits at hfit; omega)] at this
    omega
  have ha0 : addr (a + 0) = addr a := rfl
  unfold write64Mem
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (hne 0 7 (by omega) (by omega) (by omega))),
      ite_eq_right_of_eq_false _ _ (eq_false (hne 0 6 (by omega) (by omega) (by omega))),
      ite_eq_right_of_eq_false _ _ (eq_false (hne 0 5 (by omega) (by omega) (by omega))),
      ite_eq_right_of_eq_false _ _ (eq_false (hne 0 4 (by omega) (by omega) (by omega))),
      ite_eq_right_of_eq_false _ _ (eq_false (hne 0 3 (by omega) (by omega) (by omega))),
      ite_eq_right_of_eq_false _ _ (eq_false (hne 0 2 (by omega) (by omega) (by omega))),
      ite_eq_right_of_eq_false _ _ (eq_false (hne 0 1 (by omega) (by omega) (by omega))),
      ite_eq_left_of_eq_true _ _ (eq_true ha0)]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (hne 1 7 (by omega) (by omega) (by omega))),
      ite_eq_right_of_eq_false _ _ (eq_false (hne 1 6 (by omega) (by omega) (by omega))),
      ite_eq_right_of_eq_false _ _ (eq_false (hne 1 5 (by omega) (by omega) (by omega))),
      ite_eq_right_of_eq_false _ _ (eq_false (hne 1 4 (by omega) (by omega) (by omega))),
      ite_eq_right_of_eq_false _ _ (eq_false (hne 1 3 (by omega) (by omega) (by omega))),
      ite_eq_right_of_eq_false _ _ (eq_false (hne 1 2 (by omega) (by omega) (by omega))),
      ite_eq_left_of_eq_true _ _ (eq_true (addr_add_nat a 1 (by unfold Fits at hfit; omega)).symm)]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (hne 2 7 (by omega) (by omega) (by omega))),
      ite_eq_right_of_eq_false _ _ (eq_false (hne 2 6 (by omega) (by omega) (by omega))),
      ite_eq_right_of_eq_false _ _ (eq_false (hne 2 5 (by omega) (by omega) (by omega))),
      ite_eq_right_of_eq_false _ _ (eq_false (hne 2 4 (by omega) (by omega) (by omega))),
      ite_eq_right_of_eq_false _ _ (eq_false (hne 2 3 (by omega) (by omega) (by omega))),
      ite_eq_left_of_eq_true _ _ (eq_true (addr_add_nat a 2 (by unfold Fits at hfit; omega)).symm)]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (hne 3 7 (by omega) (by omega) (by omega))),
      ite_eq_right_of_eq_false _ _ (eq_false (hne 3 6 (by omega) (by omega) (by omega))),
      ite_eq_right_of_eq_false _ _ (eq_false (hne 3 5 (by omega) (by omega) (by omega))),
      ite_eq_right_of_eq_false _ _ (eq_false (hne 3 4 (by omega) (by omega) (by omega))),
      ite_eq_left_of_eq_true _ _ (eq_true (addr_add_nat a 3 (by unfold Fits at hfit; omega)).symm)]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (hne 4 7 (by omega) (by omega) (by omega))),
      ite_eq_right_of_eq_false _ _ (eq_false (hne 4 6 (by omega) (by omega) (by omega))),
      ite_eq_right_of_eq_false _ _ (eq_false (hne 4 5 (by omega) (by omega) (by omega))),
      ite_eq_left_of_eq_true _ _ (eq_true (addr_add_nat a 4 (by unfold Fits at hfit; omega)).symm)]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (hne 5 7 (by omega) (by omega) (by omega))),
      ite_eq_right_of_eq_false _ _ (eq_false (hne 5 6 (by omega) (by omega) (by omega))),
      ite_eq_left_of_eq_true _ _ (eq_true (addr_add_nat a 5 (by unfold Fits at hfit; omega)).symm)]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (hne 6 7 (by omega) (by omega) (by omega))),
      ite_eq_left_of_eq_true _ _ (eq_true (addr_add_nat a 6 (by unfold Fits at hfit; omega)).symm)]
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (addr_add_nat a 7 (by unfold Fits at hfit; omega)).symm)]

private theorem write64Mem_holdsU64 (mem : Lantern.Reference.Memory) (a : Nat) (v : BitVec 64)
    (hfit : Fits a 8) :
    HoldsU64 (write64Mem mem (addr a) v) a v.toNat := by
  refine ⟨v.isLt, ?_⟩
  have hb : ∀ k : Nat, k < 8 →
      (byteAt (write64Mem mem (addr a) v) (a + k)).toNat = (v.toNat / 256 ^ k) % 256 := by
    intro k hk
    unfold byteAt
    rw [write64Mem_at mem a v hfit k hk]
    simp [BitVec.extractLsb', UInt8.toNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
      show (2 ^ (8 * k) : Nat) = 256 ^ k by
        rw [show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_mul]]
  have h0 : (byteAt (write64Mem mem (addr a) v) a).toNat = v.toNat % 256 := by
    simpa using hb 0 (by omega)
  have h1 := hb 1 (by omega); have h2 := hb 2 (by omega); have h3 := hb 3 (by omega)
  have h4 := hb 4 (by omega); have h5 := hb 5 (by omega); have h6 := hb 6 (by omega); have h7 := hb 7 (by omega)
  unfold u64At
  simp only [readLE]
  rw [show a + 1 + 1 = a + 2 from rfl, show a + 2 + 1 = a + 3 from rfl,
    show a + 3 + 1 = a + 4 from rfl, show a + 4 + 1 = a + 5 from rfl,
    show a + 5 + 1 = a + 6 from rfl, show a + 6 + 1 = a + 7 from rfl,
    h0, h1, h2, h3, h4, h5, h6, h7]
  have hlt : v.toNat < 2 ^ 64 := v.isLt
  have : 256 ^ 0 = 1 := rfl
  have : 256 ^ 1 = 256 := rfl
  have : 256 ^ 2 = 65536 := rfl
  have : 256 ^ 3 = 16777216 := rfl
  have : 256 ^ 4 = 4294967296 := rfl
  have : 256 ^ 5 = 1099511627776 := rfl
  have : 256 ^ 6 = 281474976710656 := rfl
  have : 256 ^ 7 = 72057594037927936 := rfl
  omega

private theorem write64Mem_outside (mem : Lantern.Reference.Memory) (a : Nat) (v : BitVec 64)
    (p : Address) (hfit : Fits a 8) (hout : ¬Within a 8 p) :
    write64Mem mem (addr a) v p = mem p := by
  have hk_ne : ∀ k < 8, p ≠ addr a + BitVec.ofNat 64 k := by
    intro k hk heq
    rw [addr_add_nat a k (by unfold Fits at hfit; omega)] at heq
    apply hout
    rw [heq]
    unfold Within
    simp only [addr, Lantern.Reference.addr, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by unfold Fits at hfit; omega)]
    omega
  have ha0 : p ≠ addr a := by simpa using hk_ne 0 (by omega)
  simp [write64Mem, hk_ne 7 (by omega), hk_ne 6 (by omega), hk_ne 5 (by omega), hk_ne 4 (by omega),
    hk_ne 3 (by omega), hk_ne 2 (by omega), hk_ne 1 (by omega), ha0]

private theorem add_off_eq (base : Addr) (k₁ k₂ : Nat) :
    base + BitVec.ofNat 64 k₁ + BitVec.ofNat 64 k₂ = base + BitVec.ofNat 64 (k₁ + k₂) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-! ### Contract Env & Machine Instantiation -/

abbrev Placed (base : Addr) (canRead : Addr → Nat → Bool) (mem : Lantern.Reference.Memory) : Prop :=
  RAMWindow base bytes0.size ∧ base.toNat % 4 = 0 ∧
  (∀ i < bytes0.size, mem (base + BitVec.ofNat 64 i) = linkedByte i ∧
    canRead (base + BitVec.ofNat 64 i) 1 = true)

def instrAccess (s : CPU) : instruction → List DataAccess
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
      (hram : SailData.RAMAgrees canRead s'.mem m')
      (hmem : s'.mem = s.mem) :
      SailStateRun canRead m s m' s'
        [{ pc := s.pc, sp := s.reg 2, accesses := instrAccess s ins, target := none }]
  | step {m m1 m' : SailMachine} {s s1 s' : CPU} {ins : instruction} {evs : List Event}
      (hnret : isRetIns ins = false)
      (hstep : stepScalar.run m = .ok (some ins) m1)
      (hagree : RegistersAgree m1 s1)
      (hram : SailData.RAMAgrees canRead s1.mem m1)
      (hmem : ∀ p, (∀ d ∈ instrAccess s ins, d.write = true → ¬Within d.address.toNat d.bytes p) →
        s1.mem p = s.mem p)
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
      SailData.RAMAgrees canRead s1'.mem m1 ∧
      (∀ p, (∀ d ∈ instrAccess s ins, d.write = true → ¬Within d.address.toNat d.bytes p) →
        s1'.mem p = s.mem p) ∧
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
    exact ⟨_, _, rfl, hagree', hram', hmem', htail⟩

private theorem ssr_ret_inv {canRead : Addr → Nat → Bool}
    {m m1 m' : SailMachine} {s s' : CPU} {ins : instruction} {evs : List Event}
    (hret : isRetIns ins = true)
    (hstep : stepScalar.run m = .ok (some ins) m1)
    (hrun : SailStateRun canRead m s m' s' evs) :
    m' = m1 ∧
    evs = [{ pc := s.pc, sp := s.reg 2, accesses := instrAccess s ins, target := none }] ∧
    RegistersAgree m1 s' ∧
    SailData.RAMAgrees canRead s'.mem m1 ∧
    s'.mem = s.mem := by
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
  e.view = SailData.StateAgrees e.canRead e.sail e.cpu ∧
  e.board = ScalarBoard e.sail ∧
  e.placed = Placed e.base e.canRead e.cpu.mem ∧
  e.imageRead = (∀ p, e.canRead p 1 = true → RAMWindow p 1) ∧
  e.execRun = SailStateRun e.canRead

def machine : Lantern.Contract.Machine Args :=
  Lantern.Proofs.RISCV64.Contract.machine spec argsList fixEnv

/-! ### Common Image / Alignment Helpers -/

private theorem readValue2_code (mem : Lantern.Reference.Memory) (base : Addr) (off : Nat)
    (hplaced : Placed base canRead mem) (hoff : off + 2 ≤ bytes0.size) :
    readValue mem (base + BitVec.ofNat 64 off) 2 = linkedHalf off := by
  have hcode := hplaced.2.2
  rw [readValue_two, read16Mem]
  have h1 : base + BitVec.ofNat 64 off + 1#64 = base + BitVec.ofNat 64 (off + 1) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [h1]
  have b0 := (hcode off (by rw [bytes0_size] at hoff ⊢; omega)).1
  have b1 := (hcode (off + 1) (by rw [bytes0_size] at hoff ⊢; omega)).1
  rw [b0, b1]
  rfl

private theorem readValue4_code (mem : Lantern.Reference.Memory) (base : Addr) (off : Nat)
    (hplaced : Placed base canRead mem) (hoff : off + 4 ≤ bytes0.size) :
    readValue mem (base + BitVec.ofNat 64 off) 4 = linkedWord off := by
  have hcode := hplaced.2.2
  rw [readValue_four, read32Mem]
  have h1 : base + BitVec.ofNat 64 off + 1#64 = base + BitVec.ofNat 64 (off + 1) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have h2 : base + BitVec.ofNat 64 off + 2#64 = base + BitVec.ofNat 64 (off + 2) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have h3 : base + BitVec.ofNat 64 off + 3#64 = base + BitVec.ofNat 64 (off + 3) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [h1, h2, h3]
  have b0 := (hcode off (by rw [bytes0_size] at hoff ⊢; omega)).1
  have b1 := (hcode (off + 1) (by rw [bytes0_size] at hoff ⊢; omega)).1
  have b2 := (hcode (off + 2) (by rw [bytes0_size] at hoff ⊢; omega)).1
  have b3 := (hcode (off + 3) (by rw [bytes0_size] at hoff ⊢; omega)).1
  rw [b0, b1, b2, b3]
  rfl

private theorem canReadSpan_code (base : Addr) (canRead : Addr → Nat → Bool)
    (hplaced : Placed base canRead mem) (off len : Nat) (hoff : off + len ≤ bytes0.size) :
    canReadSpan canRead (base + BitVec.ofNat 64 off) len = true := by
  induction len generalizing off with
  | zero => rfl
  | succ n ih =>
    have h0 : canRead (base + BitVec.ofNat 64 off) 1 = true :=
      (hplaced.2.2 off (by omega)).2
    have h1 : canReadSpan canRead (base + BitVec.ofNat 64 off + 1#64) n = true := by
      rw [show base + BitVec.ofNat 64 off + 1#64 = base + BitVec.ofNat 64 (off + 1) by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]]
      exact ih (off + 1) (by omega)
    simp only [canReadSpan, Bool.and_eq_true, h0, h1, and_self]

private theorem pc_mod2_at (base : Addr) (off : Nat) (hba : base.toNat % 4 = 0)
    (hwin : RAMWindow base bytes0.size) (hoff : off < bytes0.size) (heven : off % 2 = 0) :
    (base + BitVec.ofNat 64 off).toNat % 2 = 0 := by
  have hno := hwin.2
  rw [bytes0_size] at hno hoff
  rw [BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : base.toNat + off < 2 ^ 64)]
  omega

private theorem pc_mod4_at (base : Addr) (off : Nat)
    (hwin : RAMWindow base bytes0.size) (hoff : off < bytes0.size) :
    (base + BitVec.ofNat 64 off).toNat = base.toNat + off := by
  have hno := hwin.2
  rw [bytes0_size] at hno hoff
  rw [BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : base.toNat + off < 2 ^ 64)]

private theorem aligned_vaddr4_false_of_mod2 (pc : Addr) (hmod : pc.toNat % 4 = 2) :
    is_aligned_vaddr (.Virtaddr pc) 4 = false := by
  simp only [is_aligned_vaddr, Sail.BitVec.toNatInt]
  have ht : (Int.ofNat pc.toNat).tmod (↑(4 : Nat) : Int) = Int.ofNat (pc.toNat % 4) :=
    Int.ofNat_tmod pc.toNat 4
  rw [ht, hmod]
  decide

private theorem ramWindow_of_canRead_span8 (canRead : Addr → Nat → Bool) (a : Nat)
    (hfit : Fits a 8)
    (himg : ∀ p, canRead p 1 = true → RAMWindow p 1)
    (hperm : ∀ k < 8, canRead (addr a + BitVec.ofNat 64 k) 1 = true) :
    RAMWindow (addr a) 8 ∧ canReadSpan canRead (addr a) 8 = true := by
  have hlt : a + 8 ≤ 2 ^ 64 := by unfold Fits at hfit; omega
  have w0 : RAMWindow (addr a) 1 := himg (addr a) (by simpa using hperm 0 (by omega))
  have w7 : RAMWindow (addr a + 7#64) 1 := himg (addr a + 7#64) (hperm 7 (by omega))
  have ha0 : (addr a).toNat = a := by
    simp only [addr, Lantern.Reference.addr, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  have ha7 : (addr a + 7#64).toNat = a + 7 := by
    rw [addr_add_nat a 7 (by omega)]
    simp only [addr, Lantern.Reference.addr, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  have hwin : RAMWindow (addr a) 8 := by
    refine ⟨w0.1, ?_⟩
    have := w7.2; rw [ha7] at this; rw [ha0]; omega
  have hspan : canReadSpan canRead (addr a) 8 = true := by
    have p0 := hperm 0 (by omega)
    have p1 := hperm 1 (by omega)
    have p2 := hperm 2 (by omega)
    have p3 := hperm 3 (by omega)
    have p4 := hperm 4 (by omega)
    have p5 := hperm 5 (by omega)
    have p6 := hperm 6 (by omega)
    have p7 := hperm 7 (by omega)
    simp only [canReadSpan, Bool.and_eq_true]
    exact ⟨by simpa using p0, by simpa using p1, by simpa [BitVec.add_assoc] using p2,
      by simpa [BitVec.add_assoc] using p3, by simpa [BitVec.add_assoc] using p4,
      by simpa [BitVec.add_assoc] using p5, by simpa [BitVec.add_assoc] using p6,
      by simpa [BitVec.add_assoc] using p7⟩
  exact ⟨hwin, hspan⟩

/-! ### Opaque Single-Step Lemmas (`step_0` .. `step_5`) -/

private theorem step_0 (m0 : SailMachine) (s0 : CPU) (base : Addr) (canRead : Addr → Nat → Bool)
    (a : Args) (hfit_v : Fits a.validator_index 8) (hal_v : a.validator_index % 8 = 0)
    (hagree0 : SailData.StateAgrees canRead m0 s0) (hboard0 : ScalarBoard m0)
    (hplaced0 : Placed base canRead s0.mem) (hpc0 : s0.pc = base + BitVec.ofNat 64 0)
    (ha0 : s0.reg 10#5 = addr a.validator_index)
    (himg : ∀ p, canRead p 1 = true → RAMWindow p 1)
    (hperm_v : ∀ k < 8, canRead (addr a.validator_index + BitVec.ofNat 64 k) 1 = true) :
    ∃ m1 : SailMachine,
      stepScalar.run m0 = .ok (some i0) m1 ∧
      ScalarBoard m1 ∧
      SailData.StateAgrees canRead m1 (cpuPut (cpuAdvance s0 4) 5#5 (read64Mem s0.mem (addr a.validator_index))) := by
  have hmod2 : s0.pc.toNat % 2 = 0 := by
    rw [hpc0]; exact pc_mod2_at base 0 hplaced0.2.1 hplaced0.1 (by rw [bytes0_size]; omega) (by decide)
  have hwin4 : RAMWindow s0.pc 4 := by
    rw [hpc0]; exact hplaced0.1.offset (k := 0) (size := 4) (by rw [bytes0_size]; omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s0.pc) 4 = true → canReadSpan canRead s0.pc 4 = true := by
    intro _; rw [hpc0]; exact canReadSpan_code base canRead hplaced0 0 4 (by rw [bytes0_size]; omega)
  have hmap2a : is_aligned_vaddr (.Virtaddr s0.pc) 4 = false → canReadSpan canRead s0.pc 2 = true := by
    intro _; rw [hpc0]; exact canReadSpan_code base canRead hplaced0 0 2 (by rw [bytes0_size]; omega)
  have hmap2b : is_aligned_vaddr (.Virtaddr s0.pc) 4 = false → canReadSpan canRead (s0.pc + 2#64) 2 = true := by
    intro _; rw [hpc0, add_off_eq]; exact canReadSpan_code base canRead hplaced0 2 2 (by rw [bytes0_size]; omega)
  have hw4 : readValue s0.mem s0.pc 4 = 0x00053283#32 := by
    rw [hpc0, readValue4_code s0.mem base 0 hplaced0 (by rw [bytes0_size]; omega), lw_00]
  have hnrvc : isRVC (readValue s0.mem s0.pc 2) = false := by
    rw [hpc0, readValue2_code s0.mem base 0 hplaced0 (by rw [bytes0_size]; omega)]; exact nrvc_00
  obtain ⟨hwin_v, hspan_v⟩ := ramWindow_of_canRead_span8 canRead a.validator_index hfit_v himg hperm_v
  have ha_eq : s0.reg 10#5 + (0#12 : BitVec 12).signExtend 64 = addr a.validator_index := by
    rw [ha0]; simp
  have hal_v' : (addr a.validator_index).toNat % 8 = 0 := by
    have hat : (addr a.validator_index).toNat = a.validator_index := by
      simp only [addr, Lantern.Reference.addr, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by unfold Fits at hfit_v; omega)
    rw [hat]; exact hal_v
  let pc1 := (cpuAdvance s0 4).pc
  let next := setNextPC m0 pc1
  have boardNext := hboard0.of_system (SystemRegistersAgree.setNextPC m0 pc1)
  have regsNext := hagree0.regs.next pc1
  have ramNext : SailData.RAMAgrees canRead s0.mem next := hagree0.ram.of_mem_eq rfl
  have hexec := execute_LOAD8_RAM next s0 10#5 5#5 0#12 boardNext regsNext ramNext
    (by rw [ha_eq]; exact hwin_v) (by rw [ha_eq]; exact hal_v') (by rw [ha_eq]; exact hspan_v)
  rw [ha_eq] at hexec
  obtain ⟨m1, hret1, hboard1, hagree1⟩ :=
    retire_gpr m0 s0 hagree0 hboard0 4 i0 5#5 (read64Mem s0.mem (addr a.validator_index)) hexec
  have hstep1 := stepScalar_base m0 m1 s0 hagree0 hboard0 hmod2 hwin4 hmap4 hmap2a hmap2b
    0x00053283#32 hw4 hnrvc i0 (dec_00 m0 hboard0.bare) hret1
  exact ⟨m1, hstep1, hboard1, hagree1⟩

private theorem step_1 (m1 : SailMachine) (s1 : CPU) (base : Addr) (canRead : Addr → Nat → Bool)
    (hagree1 : SailData.StateAgrees canRead m1 s1) (hboard1 : ScalarBoard m1)
    (hplaced1 : Placed base canRead s1.mem) (hpc1 : s1.pc = base + BitVec.ofNat 64 4) :
    ∃ m2 : SailMachine,
      stepScalar.run m1 = .ok (some i1) m2 ∧
      ScalarBoard m2 ∧
      SailData.StateAgrees canRead m2 (cpuPut (cpuAdvance s1 4) 5#5 (s1.reg 5#5 >>> 40)) := by
  have hmod2 : s1.pc.toNat % 2 = 0 := by
    rw [hpc1]; exact pc_mod2_at base 4 hplaced1.2.1 hplaced1.1 (by rw [bytes0_size]; omega) (by decide)
  have hwin4 : RAMWindow s1.pc 4 := by
    rw [hpc1]; exact hplaced1.1.offset (k := 4) (size := 4) (by rw [bytes0_size]; omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s1.pc) 4 = true → canReadSpan canRead s1.pc 4 = true := by
    intro _; rw [hpc1]; exact canReadSpan_code base canRead hplaced1 4 4 (by rw [bytes0_size]; omega)
  have hmap2a : is_aligned_vaddr (.Virtaddr s1.pc) 4 = false → canReadSpan canRead s1.pc 2 = true := by
    intro _; rw [hpc1]; exact canReadSpan_code base canRead hplaced1 4 2 (by rw [bytes0_size]; omega)
  have hmap2b : is_aligned_vaddr (.Virtaddr s1.pc) 4 = false → canReadSpan canRead (s1.pc + 2#64) 2 = true := by
    intro _; rw [hpc1, add_off_eq]; exact canReadSpan_code base canRead hplaced1 6 2 (by rw [bytes0_size]; omega)
  have hw4 : readValue s1.mem s1.pc 4 = 0x0282d293#32 := by
    rw [hpc1, readValue4_code s1.mem base 4 hplaced1 (by rw [bytes0_size]; omega), lw_04]
  have hnrvc : isRVC (readValue s1.mem s1.pc 2) = false := by
    rw [hpc1, readValue2_code s1.mem base 4 hplaced1 (by rw [bytes0_size]; omega)]; exact nrvc_04
  have hexec := exec_SHIFTIOP (setNextPC m1 (cpuAdvance s1 4).pc) s1 (hagree1.regs.next _) 40#6 5#5 5#5 .SRLI
  dsimp only at hexec
  have hsh40 : (40#6 : BitVec 6).toNat = 40 := rfl
  rw [hsh40] at hexec
  obtain ⟨m2, hret2, hboard2, hagree2⟩ :=
    retire_gpr m1 s1 hagree1 hboard1 4 i1 5#5 (s1.reg 5#5 >>> 40) hexec
  have hstep2 := stepScalar_base m1 m2 s1 hagree1 hboard1 hmod2 hwin4 hmap4 hmap2a hmap2b
    0x0282d293#32 hw4 hnrvc i1 (dec_04 m1 hboard1.bare) hret2
  exact ⟨m2, hstep2, hboard2, hagree2⟩

private theorem step_2 (m2 : SailMachine) (s2 : CPU) (base : Addr) (canRead : Addr → Nat → Bool)
    (hagree2 : SailData.StateAgrees canRead m2 s2) (hboard2 : ScalarBoard m2)
    (hplaced2 : Placed base canRead s2.mem) (hpc2 : s2.pc = base + BitVec.ofNat 64 8) :
    ∃ m3 : SailMachine,
      stepScalar.run m2 = .ok (some i2) m3 ∧
      ScalarBoard m3 ∧
      SailData.StateAgrees canRead m3 (cpuPut (cpuAdvance s2 4) 5#5 (s2.reg 5#5 &&& 1#64)) := by
  have hmod2 : s2.pc.toNat % 2 = 0 := by
    rw [hpc2]; exact pc_mod2_at base 8 hplaced2.2.1 hplaced2.1 (by rw [bytes0_size]; omega) (by decide)
  have hwin4 : RAMWindow s2.pc 4 := by
    rw [hpc2]; exact hplaced2.1.offset (k := 8) (size := 4) (by rw [bytes0_size]; omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s2.pc) 4 = true → canReadSpan canRead s2.pc 4 = true := by
    intro _; rw [hpc2]; exact canReadSpan_code base canRead hplaced2 8 4 (by rw [bytes0_size]; omega)
  have hmap2a : is_aligned_vaddr (.Virtaddr s2.pc) 4 = false → canReadSpan canRead s2.pc 2 = true := by
    intro _; rw [hpc2]; exact canReadSpan_code base canRead hplaced2 8 2 (by rw [bytes0_size]; omega)
  have hmap2b : is_aligned_vaddr (.Virtaddr s2.pc) 4 = false → canReadSpan canRead (s2.pc + 2#64) 2 = true := by
    intro _; rw [hpc2, add_off_eq]; exact canReadSpan_code base canRead hplaced2 10 2 (by rw [bytes0_size]; omega)
  have hw4 : readValue s2.mem s2.pc 4 = 0x0012f293#32 := by
    rw [hpc2, readValue4_code s2.mem base 8 hplaced2 (by rw [bytes0_size]; omega), lw_08]
  have hnrvc : isRVC (readValue s2.mem s2.pc 2) = false := by
    rw [hpc2, readValue2_code s2.mem base 8 hplaced2 (by rw [bytes0_size]; omega)]; exact nrvc_08
  have hexec := exec_ITYPE (setNextPC m2 (cpuAdvance s2 4).pc) s2 (hagree2.regs.next _) 1#12 5#5 5#5 .ANDI
  dsimp only at hexec
  have himm1 : (1#12 : BitVec 12).signExtend 64 = 1#64 := rfl
  rw [himm1] at hexec
  obtain ⟨m3, hret3, hboard3, hagree3⟩ :=
    retire_gpr m2 s2 hagree2 hboard2 4 i2 5#5 (s2.reg 5#5 &&& 1#64) hexec
  have hstep3 := stepScalar_base m2 m3 s2 hagree2 hboard2 hmod2 hwin4 hmap4 hmap2a hmap2b
    0x0012f293#32 hw4 hnrvc i2 (dec_08 m2 hboard2.bare) hret3
  exact ⟨m3, hstep3, hboard3, hagree3⟩

private theorem step_3 (m3 : SailMachine) (s3 : CPU) (base : Addr) (canRead : Addr → Nat → Bool)
    (a : Args) (hfit_o : Fits a.out 8) (hal_o : a.out % 8 = 0)
    (hagree3 : SailData.StateAgrees canRead m3 s3) (hboard3 : ScalarBoard m3)
    (hplaced3 : Placed base canRead s3.mem) (hpc3 : s3.pc = base + BitVec.ofNat 64 12)
    (ha1 : s3.reg 11#5 = addr a.out)
    (himg : ∀ p, canRead p 1 = true → RAMWindow p 1)
    (hperm_o : ∀ k < 8, canRead (addr a.out + BitVec.ofNat 64 k) 1 = true) :
    ∃ m4 : SailMachine,
      stepScalar.run m3 = .ok (some i3) m4 ∧
      ScalarBoard m4 ∧
      SailData.StateAgrees canRead m4
        { s3 with pc := (cpuAdvance s3 4).pc, mem := write64Mem s3.mem (addr a.out) (s3.reg 5#5) } := by
  have hmod2 : s3.pc.toNat % 2 = 0 := by
    rw [hpc3]; exact pc_mod2_at base 12 hplaced3.2.1 hplaced3.1 (by rw [bytes0_size]; omega) (by decide)
  have hwin4 : RAMWindow s3.pc 4 := by
    rw [hpc3]; exact hplaced3.1.offset (k := 12) (size := 4) (by rw [bytes0_size]; omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s3.pc) 4 = true → canReadSpan canRead s3.pc 4 = true := by
    intro _; rw [hpc3]; exact canReadSpan_code base canRead hplaced3 12 4 (by rw [bytes0_size]; omega)
  have hmap2a : is_aligned_vaddr (.Virtaddr s3.pc) 4 = false → canReadSpan canRead s3.pc 2 = true := by
    intro _; rw [hpc3]; exact canReadSpan_code base canRead hplaced3 12 2 (by rw [bytes0_size]; omega)
  have hmap2b : is_aligned_vaddr (.Virtaddr s3.pc) 4 = false → canReadSpan canRead (s3.pc + 2#64) 2 = true := by
    intro _; rw [hpc3, add_off_eq]; exact canReadSpan_code base canRead hplaced3 14 2 (by rw [bytes0_size]; omega)
  have hw4 : readValue s3.mem s3.pc 4 = 0x0055b023#32 := by
    rw [hpc3, readValue4_code s3.mem base 12 hplaced3 (by rw [bytes0_size]; omega), lw_0c]
  have hnrvc : isRVC (readValue s3.mem s3.pc 2) = false := by
    rw [hpc3, readValue2_code s3.mem base 12 hplaced3 (by rw [bytes0_size]; omega)]; exact nrvc_0c
  obtain ⟨hwin_o, _⟩ := ramWindow_of_canRead_span8 canRead a.out hfit_o himg hperm_o
  have ha_eq : s3.reg 11#5 + (0#12 : BitVec 12).signExtend 64 = addr a.out := by
    rw [ha1]; simp
  have hal_o' : (addr a.out).toNat % 8 = 0 := by
    have hat : (addr a.out).toNat = a.out := by
      simp only [addr, Lantern.Reference.addr, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by unfold Fits at hfit_o; omega)
    rw [hat]; exact hal_o
  obtain ⟨m4, hret4, hboard4, hagree4⟩ :=
    retire_store_8 m3 s3 hagree3 hboard3 5#5 11#5 0#12
      (by rw [ha_eq]; exact hwin_o) (by rw [ha_eq]; exact hal_o')
  rw [ha_eq] at hagree4
  have hstep4 := stepScalar_base m3 m4 s3 hagree3 hboard3 hmod2 hwin4 hmap4 hmap2a hmap2b
    0x0055b023#32 hw4 hnrvc i3 (dec_0c m3 hboard3.bare) hret4
  exact ⟨m4, hstep4, hboard4, hagree4⟩

private theorem step_4 (m4 : SailMachine) (s4 : CPU) (base : Addr) (canRead : Addr → Nat → Bool)
    (hagree4 : SailData.StateAgrees canRead m4 s4) (hboard4 : ScalarBoard m4)
    (hplaced4 : Placed base canRead s4.mem) (hpc4 : s4.pc = base + BitVec.ofNat 64 16) :
    ∃ m5 : SailMachine,
      stepScalar.run m4 = .ok (some i4) m5 ∧
      ScalarBoard m5 ∧
      SailData.StateAgrees canRead m5 (cpuPut (cpuAdvance s4 2) 10#5 0#64) := by
  have hmod2 : s4.pc.toNat % 2 = 0 := by
    rw [hpc4]; exact pc_mod2_at base 16 hplaced4.2.1 hplaced4.1 (by rw [bytes0_size]; omega) (by decide)
  have hwin2 : RAMWindow s4.pc 2 := by
    rw [hpc4]; exact hplaced4.1.offset (k := 16) (size := 2) (by rw [bytes0_size]; omega)
  have hwin4 : is_aligned_vaddr (.Virtaddr s4.pc) 4 = true → RAMWindow s4.pc 4 := by
    intro _; rw [hpc4]; exact hplaced4.1.offset (k := 16) (size := 4) (by rw [bytes0_size]; omega)
  have hmap2 : is_aligned_vaddr (.Virtaddr s4.pc) 4 = false → canReadSpan canRead s4.pc 2 = true := by
    intro _; rw [hpc4]; exact canReadSpan_code base canRead hplaced4 16 2 (by rw [bytes0_size]; omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s4.pc) 4 = true → canReadSpan canRead s4.pc 4 = true := by
    intro _; rw [hpc4]; exact canReadSpan_code base canRead hplaced4 16 4 (by rw [bytes0_size]; omega)
  have hw2 : readValue s4.mem s4.pc 2 = 0x4501#16 := by
    rw [hpc4, readValue2_code s4.mem base 16 hplaced4 (by rw [bytes0_size]; omega), lh_10]
  have hexpand : (executeSupported i4).run (setNextPC m4 (cpuAdvance s4 2).pc) =
      .ok (.ExecuteAs (.Make_instruction_I (.ITYPE (0#12, zreg, .Regidx 10#5, .ADDI))))
        (setNextPC m4 (cpuAdvance s4 2).pc) := by
    dsimp only [i4, executeSupported, executeScalar]; rfl
  have hz : zreg = .Regidx 0#5 := rfl
  have hbase := exec_ITYPE (setNextPC m4 (cpuAdvance s4 2).pc) s4 (hagree4.regs.next _) 0#12 0#5 10#5 .ADDI
  dsimp only at hbase
  have hv0 : s4.reg 0#5 + (0#12 : BitVec 12).signExtend 64 = 0#64 := by simp [CPU.reg]
  rw [hv0] at hbase
  have hexec : (executeSupported (.Make_instruction_I (.ITYPE (0#12, zreg, .Regidx 10#5, .ADDI)))).run
      (setNextPC m4 (cpuAdvance s4 2).pc) =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m4 (cpuAdvance s4 2).pc) 10#5 0#64) := by
    rw [hz]; exact hbase
  obtain ⟨m5, hret5, hboard5, hagree5⟩ :=
    retire_gpr_expanded m4 s4 hagree4 hboard4 2 i4 _ 10#5 0#64 hexpand hexec
  have hstep5 := stepScalar_rvc m4 m5 s4 hagree4 hboard4 hmod2 hwin2 hwin4 hmap2 hmap4
    0x4501#16 hw2 rvc_10 i4 (dec_10 m4 hboard4.bare) hret5
  exact ⟨m5, hstep5, hboard5, hagree5⟩

private theorem step_5 (m5 : SailMachine) (s5 : CPU) (base : Addr) (canRead : Addr → Nat → Bool)
    (hagree5 : SailData.StateAgrees canRead m5 s5) (hboard5 : ScalarBoard m5)
    (hplaced5 : Placed base canRead s5.mem) (hpc5 : s5.pc = base + BitVec.ofNat 64 18)
    (hra_even : (s5.reg 1#5).toNat % 2 = 0) :
    ∃ m6 : SailMachine,
      stepScalar.run m5 = .ok (some i5) m6 ∧
      ScalarBoard m6 ∧
      SailData.StateAgrees canRead m6 { s5 with pc := s5.reg 1#5 } := by
  have hmod2 : s5.pc.toNat % 2 = 0 := by
    rw [hpc5]; exact pc_mod2_at base 18 hplaced5.2.1 hplaced5.1 (by rw [bytes0_size]; omega) (by decide)
  have hnot4 : is_aligned_vaddr (.Virtaddr s5.pc) 4 = false := by
    apply aligned_vaddr4_false_of_mod2
    rw [hpc5, pc_mod4_at base 18 hplaced5.1 (by rw [bytes0_size]; omega)]
    have hb4 := hplaced5.2.1
    omega
  have hwin2 : RAMWindow s5.pc 2 := by
    rw [hpc5]; exact hplaced5.1.offset (k := 18) (size := 2) (by rw [bytes0_size]; omega)
  have hwin4 : is_aligned_vaddr (.Virtaddr s5.pc) 4 = true → RAMWindow s5.pc 4 := by
    intro h; simp [hnot4] at h
  have hmap2 : is_aligned_vaddr (.Virtaddr s5.pc) 4 = false → canReadSpan canRead s5.pc 2 = true := by
    intro _; rw [hpc5]; exact canReadSpan_code base canRead hplaced5 18 2 (by rw [bytes0_size]; omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s5.pc) 4 = true → canReadSpan canRead s5.pc 4 = true := by
    intro h; simp [hnot4] at h
  have hw2 : readValue s5.mem s5.pc 2 = 0x8082#16 := by
    rw [hpc5, readValue2_code s5.mem base 18 hplaced5 (by rw [bytes0_size]; omega), lh_12]
  have hexpand : (executeSupported i5).run (setNextPC m5 (cpuAdvance s5 2).pc) =
      .ok (.ExecuteAs (.Make_instruction_J (.JALR (0#12, .Regidx 1#5, zreg))))
        (setNextPC m5 (cpuAdvance s5 2).pc) := by
    simp [executeSupported, executeScalar, zeros]
  have hz : zreg = .Regidx 0#5 := rfl
  let fall := (cpuAdvance s5 2).pc
  let next := setNextPC m5 fall
  have boardNext := hboard5.of_system (SystemRegistersAgree.setNextPC m5 fall)
  have regsNext := hagree5.regs.next fall
  have hlink : next.regs.get? .nextPC = some fall := lookup_setNextPC m5 fall
  have hexec0 := run_JALR_zero next s5 regsNext boardNext 1#5 0#5 fall hlink hra_even
  have hexec : (executeSupported (.Make_instruction_J (.JALR (0#12, .Regidx 1#5, zreg)))).run next =
      .ok (.Retire_Success ())
        (writeGpr (setNextPC next (s5.reg 1#5)) 0#5 fall) := by
    rw [hz]; exact hexec0
  obtain ⟨m6, hret6, hboard6, hagree6⟩ :=
    retire_jump_expanded m5 s5 hagree5 hboard5 2 i5 _ (s5.reg 1#5) hexpand hexec
  have hstep6 := stepScalar_rvc m5 m6 s5 hagree5 hboard5 hmod2 hwin2 hwin4 hmap2 hmap4
    0x8082#16 hw2 rvc_12 i5 (dec_12 m5 hboard5.bare) hret6
  exact ⟨m6, hstep6, hboard6, hagree6⟩

/-! ### Full Function Evaluation & Determinism -/

private theorem addr_add_lt (a : Nat) (hfit : Fits a 8) (k : Nat) (hk : k < 8) :
    Within a 8 (addr a + BitVec.ofNat 64 k) := by
  rw [addr_add_nat a k (by unfold Fits at hfit; omega)]
  unfold Within
  simp only [addr, Lantern.Reference.addr, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by unfold Fits at hfit; omega)]
  omega

private theorem eval_fn (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hfix : fixEnv e)
    (hadm : Contract.Admissible (argsList a) (spec.stackBound .riscv64 m a)
      (spec.readable m a) (spec.writable m a) e m) :
    ∃ (f : Contract.Final) (evs : List Contract.Event),
      e.execRun e.sail e.cpu f.sail f.cpu evs ∧
      evs.flatMap Contract.Event.accesses =
        [{ write := false, address := addr a.validator_index, bytes := 8 },
         { write := true, address := addr a.out, bytes := 8 }] ∧
      Contract.project e f.cpu evs =
        { status := 0
          after := f.cpu.mem
          reads := Contract.dataBytes e false evs
          writes := Contract.dataBytes e true evs
          calls := []
          stack := 0
          steps := 6 } ∧
      evs.length = 6 ∧
      (∀ p, f.cpu.mem p = write64Mem m (addr a.out) (if ref m a then 1#64 else 0#64) p) ∧
      (∀ p, ¬spec.writable m a p → f.cpu.mem p = m p) ∧
      (∀ p, p ∈ Contract.dataBytes e false evs → spec.readable m a p) ∧
      (∀ p, p ∈ Contract.dataBytes e true evs → spec.writable m a p) ∧
      Contract.Returned e f := by
  obtain ⟨htext, heoff, hview_eq, hboard_eq, hplaced_eq, himg_eq, hexec_eq⟩ := hfix
  have hagree0 : SailData.StateAgrees e.canRead e.sail e.cpu := by rw [← hview_eq]; exact hadm.view
  have hboard0 : ScalarBoard e.sail := by rw [← hboard_eq]; exact hadm.board
  have hplaced0 : Placed e.base e.canRead e.cpu.mem := by rw [← hplaced_eq]; exact hadm.placed
  have himg : ∀ p, e.canRead p 1 = true → RAMWindow p 1 := by rw [← himg_eq]; exact hadm.imageRead
  obtain ⟨hal_v, hal_o, hfit_v, hfit_o, _hapart⟩ := hent
  have hpc0 : e.cpu.pc = e.base + BitVec.ofNat 64 0 := by rw [hadm.pc, heoff]
  have ha0 : e.cpu.reg 10#5 = addr a.validator_index := by
    simpa [argsList, addr, Lantern.Reference.addr] using hadm.argRegs 0 (by simp [argsList])
  have ha1 : e.cpu.reg 11#5 = addr a.out := by
    simpa [argsList, addr, Lantern.Reference.addr] using hadm.argRegs 1 (by simp [argsList])
  have hperm_v : ∀ k < 8, e.canRead (addr a.validator_index + BitVec.ofNat 64 k) 1 = true := by
    intro k hk
    apply hadm.readPerm
    change Within a.validator_index 8 (addr a.validator_index + BitVec.ofNat 64 k)
    exact addr_add_lt a.validator_index hfit_v k hk
  have hperm_o : ∀ k < 8, e.canRead (addr a.out + BitVec.ofNat 64 k) 1 = true := by
    intro k hk
    apply (hadm.writePerm _ _).1
    change Within a.out 8 (addr a.out + BitVec.ofNat 64 k)
    exact addr_add_lt a.out hfit_o k hk
  -- Step 0: ld t0, 0(a0)
  let s1 := cpuPut (cpuAdvance e.cpu 4) 5#5 (read64Mem e.cpu.mem (addr a.validator_index))
  obtain ⟨m1, hstep0, hboard1, hagree1⟩ :=
    step_0 e.sail e.cpu e.base e.canRead a hfit_v hal_v hagree0 hboard0 hplaced0 hpc0 ha0 himg hperm_v
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 4 := by
    dsimp only [s1]; rw [cpuPut_pc, cpuAdvance_pc, hpc0, add_off_eq]
  have hs1_mem : s1.mem = e.cpu.mem := by rw [cpuPut_mem, cpuAdvance_mem]
  have hplaced1 : Placed e.base e.canRead s1.mem := by rw [hs1_mem]; exact hplaced0
  -- Step 1: srli t0, t0, 40
  let s2 := cpuPut (cpuAdvance s1 4) 5#5 (s1.reg 5#5 >>> 40)
  obtain ⟨m2, hstep1, hboard2, hagree2⟩ :=
    step_1 m1 s1 e.base e.canRead hagree1 hboard1 hplaced1 hs1_pc
  have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 8 := by
    dsimp only [s2]; rw [cpuPut_pc, cpuAdvance_pc, hs1_pc, add_off_eq]
  have hs2_mem : s2.mem = e.cpu.mem := by dsimp only [s2]; rw [cpuPut_mem, cpuAdvance_mem, hs1_mem]
  have hplaced2 : Placed e.base e.canRead s2.mem := by rw [hs2_mem]; exact hplaced0
  -- Step 2: andi t0, t0, 1
  let s3 := cpuPut (cpuAdvance s2 4) 5#5 (s2.reg 5#5 &&& 1#64)
  obtain ⟨m3, hstep2, hboard3, hagree3⟩ :=
    step_2 m2 s2 e.base e.canRead hagree2 hboard2 hplaced2 hs2_pc
  have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 12 := by
    dsimp only [s3]; rw [cpuPut_pc, cpuAdvance_pc, hs2_pc, add_off_eq]
  have hs3_mem : s3.mem = e.cpu.mem := by dsimp only [s3]; rw [cpuPut_mem, cpuAdvance_mem, hs2_mem]
  have hplaced3 : Placed e.base e.canRead s3.mem := by rw [hs3_mem]; exact hplaced0
  have hs3_a1 : s3.reg 11#5 = addr a.out := by
    dsimp only [s3, s2, s1]
    rw [cpuPut_reg, ite_eq_right_of_eq_false _ _ (eq_false (by decide)), ite_eq_right_of_eq_false _ _ (eq_false (by decide)), cpuAdvance_reg,
      cpuPut_reg, ite_eq_right_of_eq_false _ _ (eq_false (by decide)), ite_eq_right_of_eq_false _ _ (eq_false (by decide)), cpuAdvance_reg,
      cpuPut_reg, ite_eq_right_of_eq_false _ _ (eq_false (by decide)), ite_eq_right_of_eq_false _ _ (eq_false (by decide)), cpuAdvance_reg, ha1]
  have hs3_t0 : s3.reg 5#5 = (if ref m a then 1#64 else 0#64) := by
    have hs1_t0 : s1.reg 5#5 = BitVec.ofNat 64 (u64At m a.validator_index) := by
      dsimp only [s1]
      rw [cpuPut_reg, ite_eq_right_of_eq_false _ _ (eq_false (by decide)), ite_eq_left_of_eq_true _ _ (eq_true rfl)]
      rw [read64Mem_eq_ofNat_u64At e.cpu.mem a.validator_index hfit_v]
      congr 2; funext p; exact hadm.memory p
    have hs2_t0 : s2.reg 5#5 = BitVec.ofNat 64 (u64At m a.validator_index) >>> 40 := by
      dsimp only [s2]
      rw [cpuPut_reg, ite_eq_right_of_eq_false _ _ (eq_false (by decide)), ite_eq_left_of_eq_true _ _ (eq_true rfl), hs1_t0]
    dsimp only [s3]
    rw [cpuPut_reg, ite_eq_right_of_eq_false _ _ (eq_false (by decide)), ite_eq_left_of_eq_true _ _ (eq_true rfl), hs2_t0, ref_if_eq_shr_and]
  -- Step 3: sd t0, 0(a1)
  let s4 : CPU := { s3 with pc := (cpuAdvance s3 4).pc, mem := write64Mem s3.mem (addr a.out) (s3.reg 5#5) }
  obtain ⟨m4, hstep3, hboard4, hagree4⟩ :=
    step_3 m3 s3 e.base e.canRead a hfit_o hal_o hagree3 hboard3 hplaced3 hs3_pc hs3_a1 himg hperm_o
  have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 16 := by
    dsimp only [s4]; rw [cpuAdvance_pc, hs3_pc, add_off_eq]
  have hs4_mem : ∀ p, s4.mem p = write64Mem m (addr a.out) (if ref m a then 1#64 else 0#64) p := by
    intro p
    dsimp only [s4, write64Mem]
    rw [hs3_t0, hs3_mem]
    have hmem_e : ∀ q, e.cpu.mem q = m q := hadm.memory
    split <;> try rfl
    split <;> try rfl
    split <;> try rfl
    split <;> try rfl
    split <;> try rfl
    split <;> try rfl
    split <;> try rfl
    split <;> try rfl
    exact hmem_e p
  have hplaced4 : Placed e.base e.canRead s4.mem := by
    refine ⟨hplaced0.1, hplaced0.2.1, fun i hi => ?_⟩
    have hp_img : image e (e.base + BitVec.ofNat 64 i) := by
      unfold image Within
      have hno := hplaced0.1.noWrap
      rw [htext, bytes0_size] at *
      rw [BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : e.base.toNat + i < 2 ^ 64)]
      omega
    have hnw : ¬spec.writable m a (e.base + BitVec.ofNat 64 i) := fun hw =>
      hadm.dataApart _ hw hp_img
    have hout : ¬Within a.out 8 (e.base + BitVec.ofNat 64 i) := hnw
    dsimp only [s4]
    rw [write64Mem_outside s3.mem a.out (s3.reg 5#5) _ hfit_o hout, hs3_mem]
    exact hplaced0.2.2 i hi
  -- Step 4: c.li a0, 0
  let s5 := cpuPut (cpuAdvance s4 2) 10#5 0#64
  obtain ⟨m5, hstep4, hboard5, hagree5⟩ :=
    step_4 m4 s4 e.base e.canRead hagree4 hboard4 hplaced4 hs4_pc
  have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 18 := by
    dsimp only [s5]; rw [cpuPut_pc, cpuAdvance_pc, hs4_pc, add_off_eq]
  have hs5_mem : s5.mem = s4.mem := by dsimp only [s5]; rw [cpuPut_mem, cpuAdvance_mem]
  have hplaced5 : Placed e.base e.canRead s5.mem := by rw [hs5_mem]; exact hplaced4
  have hs5_ra : s5.reg 1#5 = e.cpu.reg 1#5 := by
    dsimp only [s5, s4, s3, s2, s1]
    rw [cpuPut_reg, ite_eq_right_of_eq_false _ _ (eq_false (by decide)), ite_eq_right_of_eq_false _ _ (eq_false (by decide)), cpuAdvance_reg]
    change (s3.reg 1#5) = _
    rw [cpuPut_reg, ite_eq_right_of_eq_false _ _ (eq_false (by decide)), ite_eq_right_of_eq_false _ _ (eq_false (by decide)), cpuAdvance_reg,
      cpuPut_reg, ite_eq_right_of_eq_false _ _ (eq_false (by decide)), ite_eq_right_of_eq_false _ _ (eq_false (by decide)), cpuAdvance_reg,
      cpuPut_reg, ite_eq_right_of_eq_false _ _ (eq_false (by decide)), ite_eq_right_of_eq_false _ _ (eq_false (by decide)), cpuAdvance_reg]
  have hra_even : (s5.reg 1#5).toNat % 2 = 0 := by rw [hs5_ra]; exact hadm.raEven
  -- Step 5: c.jr ra
  let s6 : CPU := { s5 with pc := s5.reg 1#5 }
  obtain ⟨m6, hstep5, _hboard6, hagree6⟩ :=
    step_5 m5 s5 e.base e.canRead hagree5 hboard5 hplaced5 hs5_pc hra_even
  let evs0 : List Event :=
    [{ pc := e.cpu.pc, sp := e.cpu.reg 2, accesses := instrAccess e.cpu i0, target := none },
     { pc := s1.pc, sp := s1.reg 2, accesses := instrAccess s1 i1, target := none },
     { pc := s2.pc, sp := s2.reg 2, accesses := instrAccess s2 i2, target := none },
     { pc := s3.pc, sp := s3.reg 2, accesses := instrAccess s3 i3, target := none },
     { pc := s4.pc, sp := s4.reg 2, accesses := instrAccess s4 i4, target := none },
     { pc := s5.pc, sp := s5.reg 2, accesses := instrAccess s5 i5, target := none }]
  -- Build SailStateRun witness
  have hrun : SailStateRun e.canRead e.sail e.cpu m6 s6 evs0 := by
    refine SailStateRun.step rfl hstep0 hagree1.regs hagree1.ram (fun p _ => congrFun hs1_mem p)
      (SailStateRun.step rfl hstep1 hagree2.regs hagree2.ram (fun p _ => by rw [cpuPut_mem, cpuAdvance_mem])
        (SailStateRun.step rfl hstep2 hagree3.regs hagree3.ram (fun p _ => by rw [cpuPut_mem, cpuAdvance_mem])
          (SailStateRun.step rfl hstep3 hagree4.regs hagree4.ram ?_
            (SailStateRun.step rfl hstep4 hagree5.regs hagree5.ram (fun p _ => congrFun hs5_mem p)
              (SailStateRun.ret rfl hstep5 hagree6.regs hagree6.ram rfl)))))
    intro p hp
    have hmem_acc : (⟨true, s3.reg 11#5 + (0#12 : BitVec 12).signExtend 64, 8⟩ : DataAccess) ∈
        instrAccess s3 i3 := by simp [instrAccess]
    have hnw_raw := hp _ hmem_acc rfl
    have hout : ¬Within a.out 8 p := by
      have hmod : a.out % 2 ^ 64 = a.out := Nat.mod_eq_of_lt (by unfold Fits at hfit_o; omega)
      simpa [hs3_a1, addr, Lantern.Reference.addr, BitVec.toNat_ofNat, hmod] using hnw_raw
    exact write64Mem_outside s3.mem a.out (s3.reg 5#5) p hfit_o hout
  have hexec_w := hrun; rw [← hexec_eq] at hexec_w
  have hacc :
      ([{ pc := e.cpu.pc, sp := e.cpu.reg 2, accesses := instrAccess e.cpu i0, target := none },
        { pc := s1.pc, sp := s1.reg 2, accesses := instrAccess s1 i1, target := none },
        { pc := s2.pc, sp := s2.reg 2, accesses := instrAccess s2 i2, target := none },
        { pc := s3.pc, sp := s3.reg 2, accesses := instrAccess s3 i3, target := none },
        { pc := s4.pc, sp := s4.reg 2, accesses := instrAccess s4 i4, target := none },
        { pc := s5.pc, sp := s5.reg 2, accesses := instrAccess s5 i5, target := none }] : List Event).flatMap
        Contract.Event.accesses =
        [{ write := false, address := addr a.validator_index, bytes := 8 },
         { write := true, address := addr a.out, bytes := 8 }] := by
    simp [instrAccess, ha0, hs3_a1]
  have hs6_a0 : s6.reg 10#5 = 0#64 := by
    dsimp only [s6]; change s5.reg 10#5 = 0#64
    dsimp only [s5]; rw [cpuPut_reg, ite_eq_right_of_eq_false _ _ (eq_false (by decide)), ite_eq_left_of_eq_true _ _ (eq_true rfl)]
  have hs6_pc : s6.pc = e.cpu.reg 1#5 := by
    dsimp only [s6]; exact hs5_ra
  have hret : Contract.Returned e ⟨m6, s6⟩ := by
    refine ⟨hs6_pc, fun r hr => ?_⟩
    have hr1 : r ≠ 5 ∧ r ≠ 10 := by simp [lp64dPreservedRegs] at hr; omega
    have hlt : r < 32 := by simp [lp64dPreservedRegs] at hr; omega
    have hkr5 : BitVec.ofNat 5 r ≠ 5#5 := by
      intro h; have := congrArg BitVec.toNat h
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at this
      exact hr1.1 this
    have hkr10 : BitVec.ofNat 5 r ≠ 10#5 := by
      intro h; have := congrArg BitVec.toNat h
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at this
      exact hr1.2 this
    dsimp only [s6]; change s5.reg (BitVec.ofNat 5 r) = _
    dsimp only [s5, s4, s3, s2, s1]
    rw [cpuPut_reg]
    by_cases h0 : BitVec.ofNat 5 r = 0
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h0), show e.cpu.reg (BitVec.ofNat 5 r) = 0#64 by simp [CPU.reg, h0]]; rfl
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h0), ite_eq_right_of_eq_false _ _ (eq_false hkr10), cpuAdvance_reg]
      change (s3.reg (BitVec.ofNat 5 r)) = _
      rw [cpuPut_reg, ite_eq_right_of_eq_false _ _ (eq_false h0), ite_eq_right_of_eq_false _ _ (eq_false hkr5), cpuAdvance_reg,
        cpuPut_reg, ite_eq_right_of_eq_false _ _ (eq_false h0), ite_eq_right_of_eq_false _ _ (eq_false hkr5), cpuAdvance_reg,
        cpuPut_reg, ite_eq_right_of_eq_false _ _ (eq_false h0), ite_eq_right_of_eq_false _ _ (eq_false hkr5), cpuAdvance_reg]
  have hproj : Contract.project e s6 evs0 =
      { status := 0
        after := s6.mem
        reads := Contract.dataBytes e false evs0
        writes := Contract.dataBytes e true evs0
        calls := []
        stack := 0
        steps := 6 } := by
    have hst : (s6.reg 10).toNat = 0 := by change (s6.reg 10#5).toNat = 0; rw [hs6_a0]; rfl
    have hcalls : Contract.calls e evs0 = [] := rfl
    have hsp_all : ∀ ev ∈ evs0, ev.sp = e.cpu.reg 2 := by
      intro ev hev
      rcases List.mem_cons.mp hev with rfl | hev
      · rfl
      rcases List.mem_cons.mp hev with rfl | hev
      · dsimp only [s1]; rw [cpuPut_reg, ite_eq_right_of_eq_false _ _ (eq_false (by decide)), ite_eq_right_of_eq_false _ _ (eq_false (by decide)), cpuAdvance_reg]
      rcases List.mem_cons.mp hev with rfl | hev
      · dsimp only [s2, s1]; rw [cpuPut_reg, ite_eq_right_of_eq_false _ _ (eq_false (by decide)), ite_eq_right_of_eq_false _ _ (eq_false (by decide)), cpuAdvance_reg,
          cpuPut_reg, ite_eq_right_of_eq_false _ _ (eq_false (by decide)), ite_eq_right_of_eq_false _ _ (eq_false (by decide)), cpuAdvance_reg]
      rcases List.mem_cons.mp hev with rfl | hev
      · dsimp only [s3, s2, s1]; rw [cpuPut_reg, ite_eq_right_of_eq_false _ _ (eq_false (by decide)), ite_eq_right_of_eq_false _ _ (eq_false (by decide)), cpuAdvance_reg,
          cpuPut_reg, ite_eq_right_of_eq_false _ _ (eq_false (by decide)), ite_eq_right_of_eq_false _ _ (eq_false (by decide)), cpuAdvance_reg,
          cpuPut_reg, ite_eq_right_of_eq_false _ _ (eq_false (by decide)), ite_eq_right_of_eq_false _ _ (eq_false (by decide)), cpuAdvance_reg]
      rcases List.mem_cons.mp hev with rfl | hev
      · change s3.reg 2 = e.cpu.reg 2
        dsimp only [s3, s2, s1]
        rw [cpuPut_reg, ite_eq_right_of_eq_false _ _ (eq_false (by decide)), ite_eq_right_of_eq_false _ _ (eq_false (by decide)), cpuAdvance_reg,
          cpuPut_reg, ite_eq_right_of_eq_false _ _ (eq_false (by decide)), ite_eq_right_of_eq_false _ _ (eq_false (by decide)), cpuAdvance_reg,
          cpuPut_reg, ite_eq_right_of_eq_false _ _ (eq_false (by decide)), ite_eq_right_of_eq_false _ _ (eq_false (by decide)), cpuAdvance_reg]
      rcases List.mem_cons.mp hev with rfl | hev
      · change s5.reg 2 = e.cpu.reg 2
        dsimp only [s5]
        rw [cpuPut_reg, ite_eq_right_of_eq_false _ _ (eq_false (by decide)), ite_eq_right_of_eq_false _ _ (eq_false (by decide)), cpuAdvance_reg]
        change s3.reg 2 = e.cpu.reg 2
        dsimp only [s3, s2, s1]
        rw [cpuPut_reg, ite_eq_right_of_eq_false _ _ (eq_false (by decide)), ite_eq_right_of_eq_false _ _ (eq_false (by decide)), cpuAdvance_reg,
          cpuPut_reg, ite_eq_right_of_eq_false _ _ (eq_false (by decide)), ite_eq_right_of_eq_false _ _ (eq_false (by decide)), cpuAdvance_reg,
          cpuPut_reg, ite_eq_right_of_eq_false _ _ (eq_false (by decide)), ite_eq_right_of_eq_false _ _ (eq_false (by decide)), cpuAdvance_reg]
      · cases hev
    have hstk : Contract.stackUse e evs0 = 0 := stackUse_eq_zero_of_sp e evs0 hsp_all
    dsimp only [Contract.project]
    rw [hst, hcalls, hstk]
    rfl
  have hs6_mem : ∀ p, s6.mem p = write64Mem m (addr a.out) (if ref m a then 1#64 else 0#64) p := by
    intro p; dsimp only [s6]; rw [hs5_mem]; exact hs4_mem p
  have hunch : ∀ p, ¬spec.writable m a p → s6.mem p = m p := fun p hnw => by
    rw [hs6_mem p]; exact write64Mem_outside m a.out _ p hfit_o hnw
  have hreads : ∀ p, p ∈ Contract.dataBytes e false evs0 → spec.readable m a p := by
    intro p hp
    unfold Contract.dataBytes at hp
    rw [hacc] at hp
    simp only [List.mem_filter, Bool.and_eq_true, List.mem_flatMap, List.mem_cons,
      List.not_mem_nil, or_false, BEq.beq] at hp
    rcases hp with ⟨⟨d, hd, hmem_d⟩, _⟩
    rcases hd with ⟨rfl | rfl, hwr⟩
    · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hmem_d
      rcases hmem_d with ⟨k, hk, rfl⟩
      exact addr_add_lt a.validator_index hfit_v k hk
    · cases hwr
  have hwrites : ∀ p, p ∈ Contract.dataBytes e true evs0 → spec.writable m a p := by
    intro p hp
    unfold Contract.dataBytes at hp
    rw [hacc] at hp
    simp only [List.mem_filter, Bool.and_eq_true, List.mem_flatMap, List.mem_cons,
      List.not_mem_nil, or_false, BEq.beq] at hp
    rcases hp with ⟨⟨d, hd, hmem_d⟩, _⟩
    rcases hd with ⟨rfl | rfl, hwr⟩
    · cases hwr
    · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hmem_d
      rcases hmem_d with ⟨k, hk, rfl⟩
      exact addr_add_lt a.out hfit_o k hk
  exact ⟨⟨m6, s6⟩, evs0, hexec_w, hacc, hproj, rfl, hs6_mem, hunch, hreads, hwrites, hret⟩

private theorem ssr_deterministic {e : Contract.Env}
    {m : Lantern.Reference.Memory} {a : Args}
    (hent : spec.entry m a) (hfix : fixEnv e)
    (hadm : Contract.Admissible (argsList a) (spec.stackBound .riscv64 m a)
      (spec.readable m a) (spec.writable m a) e m)
    {f' : Contract.Final} {evs' : List Contract.Event}
    (hrun' : SailStateRun e.canRead e.sail e.cpu f'.sail f'.cpu evs') :
    ∃ (evs : List Contract.Event),
      evs' = evs ∧
      evs.flatMap Contract.Event.accesses =
        [{ write := false, address := addr a.validator_index, bytes := 8 },
         { write := true, address := addr a.out, bytes := 8 }] ∧
      f'.cpu.reg 10#5 = 0#64 ∧
      (∀ p, f'.cpu.mem p = write64Mem m (addr a.out) (if ref m a then 1#64 else 0#64) p) ∧
      (∀ p, ¬spec.writable m a p → f'.cpu.mem p = m p) ∧
      (∀ p, p ∈ Contract.dataBytes e false evs → spec.readable m a p) ∧
      (∀ p, p ∈ Contract.dataBytes e true evs → spec.writable m a p) ∧
      Contract.project e f'.cpu evs =
        { status := 0
          after := f'.cpu.mem
          reads := Contract.dataBytes e false evs
          writes := Contract.dataBytes e true evs
          calls := []
          stack := 0
          steps := 6 } ∧
      evs.length = 6 ∧
      Contract.Returned e f' := by
  obtain ⟨htext, heoff, hview_eq, hboard_eq, hplaced_eq, himg_eq, _⟩ := hfix
  have hagree0 : SailData.StateAgrees e.canRead e.sail e.cpu := by rw [← hview_eq]; exact hadm.view
  have hboard0 : ScalarBoard e.sail := by rw [← hboard_eq]; exact hadm.board
  have hplaced0 : Placed e.base e.canRead e.cpu.mem := by rw [← hplaced_eq]; exact hadm.placed
  have himg : ∀ p, e.canRead p 1 = true → RAMWindow p 1 := by rw [← himg_eq]; exact hadm.imageRead
  obtain ⟨hal_v, hal_o, hfit_v, hfit_o, _⟩ := hent
  have hpc0 : e.cpu.pc = e.base + BitVec.ofNat 64 0 := by rw [hadm.pc, heoff]
  have ha0 : e.cpu.reg 10#5 = addr a.validator_index := by
    simpa [argsList, addr, Lantern.Reference.addr] using hadm.argRegs 0 (by simp [argsList])
  have ha1 : e.cpu.reg 11#5 = addr a.out := by
    simpa [argsList, addr, Lantern.Reference.addr] using hadm.argRegs 1 (by simp [argsList])
  have hperm_v : ∀ k < 8, e.canRead (addr a.validator_index + BitVec.ofNat 64 k) 1 = true := by
    intro k hk; apply hadm.readPerm; exact addr_add_lt a.validator_index hfit_v k hk
  have hperm_o : ∀ k < 8, e.canRead (addr a.out + BitVec.ofNat 64 k) 1 = true := by
    intro k hk; apply (hadm.writePerm _ _).1; exact addr_add_lt a.out hfit_o k hk
  -- Step 0
  let s1 := cpuPut (cpuAdvance e.cpu 4) 5#5 (read64Mem e.cpu.mem (addr a.validator_index))
  obtain ⟨m1, hstep0, hboard1, hagree1⟩ :=
    step_0 e.sail e.cpu e.base e.canRead a hfit_v hal_v hagree0 hboard0 hplaced0 hpc0 ha0 himg hperm_v
  obtain ⟨s1', ev1, hev1, hreg1', hram1', hmem1', htail1⟩ := ssr_step_inv rfl hstep0 hrun'
  obtain ⟨hs1_pc', hs1_reg'⟩ := registersAgree_unique hreg1' hagree1.regs
  have hs1_mem' : ∀ p, s1'.mem p = s1.mem p := fun p => by
    have := hmem1' p (fun d hd hw => by simp [instrAccess] at hd; rcases hd with rfl; cases hw)
    rw [cpuPut_mem, cpuAdvance_mem]; exact this
  -- Step 1
  have hs1_pc : s1'.pc = e.base + BitVec.ofNat 64 4 := by
    rw [hs1_pc', cpuPut_pc, cpuAdvance_pc, hpc0, add_off_eq]
  have hs1_mem_e : s1'.mem = e.cpu.mem := funext fun p => by
    rw [hs1_mem' p]; rw [cpuPut_mem, cpuAdvance_mem]
  have hplaced1' : Placed e.base e.canRead s1'.mem := by rw [hs1_mem_e]; exact hplaced0
  let s2 := cpuPut (cpuAdvance s1' 4) 5#5 (s1'.reg 5#5 >>> 40)
  obtain ⟨m2, hstep1, hboard2, hagree2⟩ :=
    step_1 m1 s1' e.base e.canRead ⟨hreg1', hram1'⟩ hboard1 hplaced1' hs1_pc
  obtain ⟨s2', ev2, hev2, hreg2', hram2', hmem2', htail2⟩ := ssr_step_inv rfl hstep1 htail1
  obtain ⟨hs2_pc', hs2_reg'⟩ := registersAgree_unique hreg2' hagree2.regs
  have hs2_mem' : ∀ p, s2'.mem p = e.cpu.mem p := fun p => by
    have := hmem2' p (fun d hd => by simp [instrAccess] at hd)
    rw [this]; exact congrFun hs1_mem_e p
  -- Step 2
  have hs2_pc : s2'.pc = e.base + BitVec.ofNat 64 8 := by
    rw [hs2_pc', cpuPut_pc, cpuAdvance_pc, hs1_pc, add_off_eq]
  have hplaced2' : Placed e.base e.canRead s2'.mem := by
    rw [show s2'.mem = e.cpu.mem from funext hs2_mem']; exact hplaced0
  let s3 := cpuPut (cpuAdvance s2' 4) 5#5 (s2'.reg 5#5 &&& 1#64)
  obtain ⟨m3, hstep2, hboard3, hagree3⟩ :=
    step_2 m2 s2' e.base e.canRead ⟨hreg2', hram2'⟩ hboard2 hplaced2' hs2_pc
  obtain ⟨s3', ev3, hev3, hreg3', hram3', hmem3', htail3⟩ := ssr_step_inv rfl hstep2 htail2
  obtain ⟨hs3_pc', hs3_reg'⟩ := registersAgree_unique hreg3' hagree3.regs
  have hs3_mem' : ∀ p, s3'.mem p = e.cpu.mem p := fun p => by
    have := hmem3' p (fun d hd => by simp [instrAccess] at hd)
    rw [this]; exact hs2_mem' p
  have hs3_pc : s3'.pc = e.base + BitVec.ofNat 64 12 := by
    rw [hs3_pc', cpuPut_pc, cpuAdvance_pc, hs2_pc, add_off_eq]
  have hplaced3' : Placed e.base e.canRead s3'.mem := by
    rw [show s3'.mem = e.cpu.mem from funext hs3_mem']; exact hplaced0
  have hs3_a1 : s3'.reg 11#5 = addr a.out := by
    rw [hs3_reg', cpuPut_reg, ite_eq_right_of_eq_false _ _ (eq_false (by decide)), ite_eq_right_of_eq_false _ _ (eq_false (by decide)), cpuAdvance_reg,
      hs2_reg', cpuPut_reg, ite_eq_right_of_eq_false _ _ (eq_false (by decide)), ite_eq_right_of_eq_false _ _ (eq_false (by decide)), cpuAdvance_reg,
      hs1_reg', cpuPut_reg, ite_eq_right_of_eq_false _ _ (eq_false (by decide)), ite_eq_right_of_eq_false _ _ (eq_false (by decide)), cpuAdvance_reg, ha1]
  have hs3_t0 : s3'.reg 5#5 = (if ref m a then 1#64 else 0#64) := by
    have hs1_t0 : s1'.reg 5#5 = BitVec.ofNat 64 (u64At m a.validator_index) := by
      rw [hs1_reg', cpuPut_reg, ite_eq_right_of_eq_false _ _ (eq_false (by decide)), ite_eq_left_of_eq_true _ _ (eq_true rfl)]
      rw [read64Mem_eq_ofNat_u64At e.cpu.mem a.validator_index hfit_v]
      congr 2; funext p; exact hadm.memory p
    have hs2_t0 : s2'.reg 5#5 = BitVec.ofNat 64 (u64At m a.validator_index) >>> 40 := by
      rw [hs2_reg', cpuPut_reg, ite_eq_right_of_eq_false _ _ (eq_false (by decide)), ite_eq_left_of_eq_true _ _ (eq_true rfl), hs1_t0]
    rw [hs3_reg', cpuPut_reg, ite_eq_right_of_eq_false _ _ (eq_false (by decide)), ite_eq_left_of_eq_true _ _ (eq_true rfl), hs2_t0,
      ref_if_eq_shr_and]
  -- Step 3
  let s4 : CPU := { s3' with pc := (cpuAdvance s3' 4).pc, mem := write64Mem s3'.mem (addr a.out) (s3'.reg 5#5) }
  obtain ⟨m4, hstep3, hboard4, hagree4⟩ :=
    step_3 m3 s3' e.base e.canRead a hfit_o hal_o ⟨hreg3', hram3'⟩ hboard3 hplaced3' hs3_pc hs3_a1 himg hperm_o
  obtain ⟨s4', ev4, hev4, hreg4', hram4', hmem4', htail4⟩ := ssr_step_inv rfl hstep3 htail3
  obtain ⟨hs4_pc', hs4_reg'⟩ := registersAgree_unique hreg4' hagree4.regs
  have hs4_mem' : ∀ p, s4'.mem p = write64Mem m (addr a.out) (if ref m a then 1#64 else 0#64) p := by
    intro p
    by_cases hwin : Within a.out 8 p
    · have hcan : e.canRead p 1 = true := (hadm.writePerm p hwin).1
      have h1 := hram4' p hcan
      have h2 := hagree4.ram p hcan
      have heq : some (s4'.mem p) = some (s4.mem p) := h1.symm.trans h2
      injection heq with hmem_p
      rw [hmem_p]
      dsimp only [s4, write64Mem]; rw [hs3_t0]
      split <;> try rfl
      split <;> try rfl
      split <;> try rfl
      split <;> try rfl
      split <;> try rfl
      split <;> try rfl
      split <;> try rfl
      split <;> try rfl
      exact hs3_mem' p |>.trans (hadm.memory p)
    · have hout_acc : ∀ d ∈ instrAccess s3' i3, d.write = true → ¬Within d.address.toNat d.bytes p := by
        intro d hd _; simp [instrAccess] at hd; subst hd
        have hmod : a.out % 2 ^ 64 = a.out := Nat.mod_eq_of_lt (by unfold Fits at hfit_o; omega)
        rw [hs3_a1]
        simpa [addr, Lantern.Reference.addr, BitVec.toNat_ofNat, hmod] using hwin
      rw [hmem4' p hout_acc, hs3_mem' p, hadm.memory p]
      exact (write64Mem_outside m a.out _ p hfit_o hwin).symm
  -- Step 4
  have hs4_pc : s4'.pc = e.base + BitVec.ofNat 64 16 := by
    rw [hs4_pc']; dsimp only [s4]; rw [cpuAdvance_pc, hs3_pc, add_off_eq]
  have hplaced4' : Placed e.base e.canRead s4'.mem := by
    refine ⟨hplaced0.1, hplaced0.2.1, fun i hi => ?_⟩
    have hp_img : image e (e.base + BitVec.ofNat 64 i) := by
      unfold image Within
      have hno := hplaced0.1.noWrap
      rw [htext, bytes0_size] at *
      rw [BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : e.base.toNat + i < 2 ^ 64)]
      omega
    have hout : ¬Within a.out 8 (e.base + BitVec.ofNat 64 i) := fun hw =>
      hadm.dataApart _ hw hp_img
    simp only [hs4_mem']; rw [write64Mem_outside m a.out _ _ hfit_o hout, ← hadm.memory _]
    exact hplaced0.2.2 i hi
  let s5 := cpuPut (cpuAdvance s4' 2) 10#5 0#64
  obtain ⟨m5, hstep4, hboard5, hagree5⟩ :=
    step_4 m4 s4' e.base e.canRead ⟨hreg4', hram4'⟩ hboard4 hplaced4' hs4_pc
  obtain ⟨s5', ev5, hev5, hreg5', hram5', hmem5', htail5⟩ := ssr_step_inv rfl hstep4 htail4
  obtain ⟨hs5_pc', hs5_reg'⟩ := registersAgree_unique hreg5' hagree5.regs
  have hs5_mem' : ∀ p, s5'.mem p = write64Mem m (addr a.out) (if ref m a then 1#64 else 0#64) p := by
    intro p; rw [hmem5' p (fun d hd => by simp [instrAccess] at hd), hs4_mem' p]
  have hs5_pc : s5'.pc = e.base + BitVec.ofNat 64 18 := by
    rw [hs5_pc', cpuPut_pc, cpuAdvance_pc, hs4_pc, add_off_eq]
  have hplaced5' : Placed e.base e.canRead s5'.mem := by
    rw [show s5'.mem = s4'.mem from funext fun p => hmem5' p (fun d hd => by simp [instrAccess] at hd)]
    exact hplaced4'
  have hs5_ra : s5'.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs5_reg', cpuPut_reg, ite_eq_right_of_eq_false _ _ (eq_false (by decide)), ite_eq_right_of_eq_false _ _ (eq_false (by decide)), cpuAdvance_reg,
      hs4_reg']
    change s3'.reg 1#5 = _
    rw [hs3_reg', cpuPut_reg, ite_eq_right_of_eq_false _ _ (eq_false (by decide)), ite_eq_right_of_eq_false _ _ (eq_false (by decide)), cpuAdvance_reg,
      hs2_reg', cpuPut_reg, ite_eq_right_of_eq_false _ _ (eq_false (by decide)), ite_eq_right_of_eq_false _ _ (eq_false (by decide)), cpuAdvance_reg,
      hs1_reg', cpuPut_reg, ite_eq_right_of_eq_false _ _ (eq_false (by decide)), ite_eq_right_of_eq_false _ _ (eq_false (by decide)), cpuAdvance_reg]
  have hra_even : (s5'.reg 1#5).toNat % 2 = 0 := by rw [hs5_ra]; exact hadm.raEven
  -- Step 5
  obtain ⟨m6, hstep5, _hboard6, hagree6⟩ :=
    step_5 m5 s5' e.base e.canRead ⟨hreg5', hram5'⟩ hboard5 hplaced5' hs5_pc hra_even
  obtain ⟨rfl, hev6, hreg6', _hram6', hmem6'⟩ := ssr_ret_inv rfl hstep5 htail5
  obtain ⟨hs6_pc', hs6_reg'⟩ := registersAgree_unique hreg6' hagree6.regs
  have hevs_eq : evs' =
      [{ pc := e.cpu.pc, sp := e.cpu.reg 2, accesses := instrAccess e.cpu i0, target := none },
       { pc := s1'.pc, sp := s1'.reg 2, accesses := instrAccess s1' i1, target := none },
       { pc := s2'.pc, sp := s2'.reg 2, accesses := instrAccess s2' i2, target := none },
       { pc := s3'.pc, sp := s3'.reg 2, accesses := instrAccess s3' i3, target := none },
       { pc := s4'.pc, sp := s4'.reg 2, accesses := instrAccess s4' i4, target := none },
       { pc := s5'.pc, sp := s5'.reg 2, accesses := instrAccess s5' i5, target := none }] := by
    rw [hev1, hev2, hev3, hev4, hev5, hev6]
  have hacc : evs'.flatMap Contract.Event.accesses =
      [{ write := false, address := addr a.validator_index, bytes := 8 },
       { write := true, address := addr a.out, bytes := 8 }] := by
    rw [hevs_eq]; simp [instrAccess, ha0, hs3_a1]
  have hmem_f : ∀ p, f'.cpu.mem p = write64Mem m (addr a.out) (if ref m a then 1#64 else 0#64) p :=
    fun p => by rw [hmem6', hs5_mem' p]
  have hreg_a0 : f'.cpu.reg 10#5 = 0#64 := by
    rw [hs6_reg']; change s5'.reg 10#5 = 0#64; rw [hs5_reg', cpuPut_reg, ite_eq_right_of_eq_false _ _ (eq_false (by decide)), ite_eq_left_of_eq_true _ _ (eq_true rfl)]
  have hsp_all : ∀ ev ∈ evs', ev.sp = e.cpu.reg 2 := by
    rw [hevs_eq]
    intro ev hev
    have hsp1 : s1'.reg 2#5 = e.cpu.reg 2#5 := by
      rw [hs1_reg', cpuPut_reg, ite_eq_right_of_eq_false _ _ (eq_false (by decide)), ite_eq_right_of_eq_false _ _ (eq_false (by decide)), cpuAdvance_reg]
    have hsp2 : s2'.reg 2#5 = e.cpu.reg 2#5 := by
      rw [hs2_reg', cpuPut_reg, ite_eq_right_of_eq_false _ _ (eq_false (by decide)), ite_eq_right_of_eq_false _ _ (eq_false (by decide)), cpuAdvance_reg, hsp1]
    have hsp3 : s3'.reg 2#5 = e.cpu.reg 2#5 := by
      rw [hs3_reg', cpuPut_reg, ite_eq_right_of_eq_false _ _ (eq_false (by decide)), ite_eq_right_of_eq_false _ _ (eq_false (by decide)), cpuAdvance_reg, hsp2]
    have hsp4 : s4'.reg 2#5 = e.cpu.reg 2#5 := by rw [hs4_reg']; exact hsp3
    have hsp5 : s5'.reg 2#5 = e.cpu.reg 2#5 := by
      rw [hs5_reg', cpuPut_reg, ite_eq_right_of_eq_false _ _ (eq_false (by decide)), ite_eq_right_of_eq_false _ _ (eq_false (by decide)), cpuAdvance_reg, hsp4]
    rcases List.mem_cons.mp hev with rfl | hev
    · rfl
    rcases List.mem_cons.mp hev with rfl | hev
    · exact hsp1
    rcases List.mem_cons.mp hev with rfl | hev
    · exact hsp2
    rcases List.mem_cons.mp hev with rfl | hev
    · exact hsp3
    rcases List.mem_cons.mp hev with rfl | hev
    · exact hsp4
    rcases List.mem_cons.mp hev with rfl | hev
    · exact hsp5
    · cases hev
  have hproj : Contract.project e f'.cpu evs' =
      { status := 0
        after := f'.cpu.mem
        reads := Contract.dataBytes e false evs'
        writes := Contract.dataBytes e true evs'
        calls := []
        stack := 0
        steps := 6 } := by
    have hst : (f'.cpu.reg 10).toNat = 0 := by change (f'.cpu.reg 10#5).toNat = 0; rw [hreg_a0]; rfl
    have hcalls : Contract.calls e evs' = [] := by rw [hevs_eq]; rfl
    have hstk : Contract.stackUse e evs' = 0 := stackUse_eq_zero_of_sp e evs' hsp_all
    dsimp only [Contract.project]
    rw [hst, hcalls, hstk, hevs_eq]
    rfl
  have hret : Contract.Returned e f' := by
    refine ⟨by rw [hs6_pc']; exact hs5_ra, fun r hr => ?_⟩
    have hr1 : r ≠ 5 ∧ r ≠ 10 := by simp [lp64dPreservedRegs] at hr; omega
    have hlt : r < 32 := by simp [lp64dPreservedRegs] at hr; omega
    have hkr5 : BitVec.ofNat 5 r ≠ 5#5 := by
      intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at this; exact hr1.1 this
    have hkr10 : BitVec.ofNat 5 r ≠ 10#5 := by
      intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at this; exact hr1.2 this
    rw [hs6_reg']; change s5'.reg (BitVec.ofNat 5 r) = _; rw [hs5_reg', cpuPut_reg]
    by_cases h0 : BitVec.ofNat 5 r = 0
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h0), show e.cpu.reg (BitVec.ofNat 5 r) = 0#64 by simp [CPU.reg, h0]]; rfl
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h0), ite_eq_right_of_eq_false _ _ (eq_false hkr10), cpuAdvance_reg, hs4_reg']
      change s3'.reg (BitVec.ofNat 5 r) = _
      rw [hs3_reg', cpuPut_reg, ite_eq_right_of_eq_false _ _ (eq_false h0), ite_eq_right_of_eq_false _ _ (eq_false hkr5), cpuAdvance_reg,
        hs2_reg', cpuPut_reg, ite_eq_right_of_eq_false _ _ (eq_false h0), ite_eq_right_of_eq_false _ _ (eq_false hkr5), cpuAdvance_reg,
        hs1_reg', cpuPut_reg, ite_eq_right_of_eq_false _ _ (eq_false h0), ite_eq_right_of_eq_false _ _ (eq_false hkr5), cpuAdvance_reg]
  have hunch : ∀ p, ¬spec.writable m a p → f'.cpu.mem p = m p := fun p hnw => by
    rw [hmem_f p]; exact write64Mem_outside m a.out _ p hfit_o hnw
  have hreads : ∀ p, p ∈ Contract.dataBytes e false evs' → spec.readable m a p := by
    intro p hp
    unfold Contract.dataBytes at hp; rw [hacc] at hp
    simp only [List.mem_filter, Bool.and_eq_true, List.mem_flatMap, List.mem_cons,
      List.not_mem_nil, or_false, BEq.beq] at hp
    rcases hp with ⟨⟨d, hd, hmem_d⟩, _⟩
    rcases hd with ⟨rfl | rfl, hwr⟩
    · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hmem_d
      rcases hmem_d with ⟨k, hk, rfl⟩
      exact addr_add_lt a.validator_index hfit_v k hk
    · cases hwr
  have hwrites : ∀ p, p ∈ Contract.dataBytes e true evs' → spec.writable m a p := by
    intro p hp
    unfold Contract.dataBytes at hp; rw [hacc] at hp
    simp only [List.mem_filter, Bool.and_eq_true, List.mem_flatMap, List.mem_cons,
      List.not_mem_nil, or_false, BEq.beq] at hp
    rcases hp with ⟨⟨d, hd, hmem_d⟩, _⟩
    rcases hd with ⟨rfl | rfl, hwr⟩
    · cases hwr
    · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hmem_d
      rcases hmem_d with ⟨k, hk, rfl⟩
      exact addr_add_lt a.out hfit_o k hk
  refine ⟨evs', rfl, hacc, hreg_a0, hmem_f, hunch, hreads, hwrites, hproj, by rw [hevs_eq]; rfl, hret⟩

/-! ## `equal`, `publicTrace`, and `nonVacuity` -/

theorem equal : spec.Equal .riscv64 stepBound machine := by
  intro e m a hent ⟨hfix, hadm⟩
  obtain ⟨f, evs, hwalk, _hacc, hproj, _hlen, _hmem_eq, _hunch, _hreads, _hwrites, _hret⟩ :=
    eval_fn e m a hent hfix hadm
  refine ⟨⟨f, Contract.project e f.cpu evs, ⟨evs, hwalk, rfl⟩⟩, ?_⟩
  rintro f' run' ⟨evs', hwalk', rfl⟩
  have hssr' : SailStateRun e.canRead e.sail e.cpu f'.sail f'.cpu evs' := by
    rw [← hfix.2.2.2.2.2.2]; exact hwalk'
  obtain ⟨evs0, rfl, _hacc', _ha0', hmem', hunch', hreads', hwrites', hproj', _hlen', hret'⟩ :=
    ssr_deterministic hent hfix hadm hssr'
  rw [hproj']
  refine ⟨?_, hret'⟩
  refine
    { result := ⟨rfl, ?_⟩
      writes := fun p hp => Or.inl (hwrites' p hp)
      reads := fun p hp => Or.inl (hreads' p hp)
      unchanged := fun p hnw _ _ => hunch' p hnw
      rollback := fun h => absurd rfl h
      noFailedEffects := fun h => absurd rfl h
      calls := fun c hc => by simp at hc
      stack := by simp [spec]
      steps := by simp [stepBound]
      effects := rfl }
  have hf : f'.cpu.mem = write64Mem m (addr a.out) (if ref m a then 1#64 else 0#64) :=
    funext hmem'
  rw [hf]
  have hval : (if ref m a then (1#64 : BitVec 64) else 0#64).toNat = (if ref m a then 1 else 0) := by
    cases ref m a <;> decide
  rw [← hval]
  exact write64Mem_holdsU64 m a.out _ hent.2.2.2.1

private theorem dataBytes_eq_of_accesses (e₁ e₂ : Contract.Env) (write : Bool)
    (evs1 evs2 : List Contract.Event)
    (hacc : evs1.flatMap Contract.Event.accesses = evs2.flatMap Contract.Event.accesses)
    (hbase : e₁.base = e₂.base) (htb : e₁.textBytes = e₂.textBytes)
    (hsb : e₁.bound = e₂.bound) (hsp : e₁.cpu.reg 2 = e₂.cpu.reg 2) :
    Contract.dataBytes e₁ write evs1 = Contract.dataBytes e₂ write evs2 := by
  unfold Contract.dataBytes
  rw [hacc]
  congr 1
  funext p
  have hs : decide (Contract.stack e₁ p) = decide (Contract.stack e₂ p) := by
    simp only [decide_eq_decide]; unfold Contract.stack; rw [hsp, hsb]
  have hi : decide (Contract.image e₁ p) = decide (Contract.image e₂ p) := by
    simp only [decide_eq_decide]; unfold Contract.image; rw [hbase, htb]
  rw [hs, hi]

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hent1 hent2 ⟨hfix1, hadm1⟩ ⟨hfix2, hadm2⟩
    hpub _hagree hex1 hex2
  rcases hex1 with ⟨evs1, hwalk1, rfl⟩
  rcases hex2 with ⟨evs2, hwalk2, rfl⟩
  have hssr1 : SailStateRun e₁.canRead e₁.sail e₁.cpu f₁.sail f₁.cpu evs1 := by
    rw [← hfix1.2.2.2.2.2.2]; exact hwalk1
  have hssr2 : SailStateRun e₂.canRead e₂.sail e₂.cpu f₂.sail f₂.cpu evs2 := by
    rw [← hfix2.2.2.2.2.2.2]; exact hwalk2
  obtain ⟨evs1', rfl, hacc1, _, _, _, _, _, hproj1, _, _⟩ := ssr_deterministic hent1 hfix1 hadm1 hssr1
  obtain ⟨evs2', rfl, hacc2, _, _, _, _, _, hproj2, _, _⟩ := ssr_deterministic hent2 hfix2 hadm2 hssr2
  rw [hproj1, hproj2]
  obtain ⟨hbase, htext, _hoff, hsb, _hpc, _hra, hsp, _hreg⟩ := hpub
  have hdb : ∀ b, Contract.dataBytes e₁ b evs1 = Contract.dataBytes e₂ b evs2 := fun b =>
    dataBytes_eq_of_accesses e₁ e₂ b evs1 evs2 (hacc1.trans hacc2.symm) hbase htext hsb hsp
  exact ⟨hdb false, hdb true, rfl, rfl, rfl⟩

private def nvCanRead (p : Addr) (_ : Nat) : Bool :=
  decide ((0x80000000 ≤ p.toNat ∧ p.toNat < 0x80000000 + 20) ∨
          (0x80020000 ≤ p.toNat ∧ p.toNat < 0x80020008) ∨
          (0x80020100 ≤ p.toNat ∧ p.toNat < 0x80020108))

private def nvCanWrite (p : Addr) (_ : Nat) : Bool :=
  decide (0x80020100 ≤ p.toNat ∧ p.toNat < 0x80020108)

private def nvRefMem (p : Addr) : BitVec 8 :=
  if 0x80000000 ≤ p.toNat ∧ p.toNat < 0x80000000 + 20 then
    linkedByte (p.toNat - 0x80000000)
  else 0#8

private def nvKeys : List Nat :=
  (List.range 20).map (fun i => 0x80000000 + i) ++
  (List.range 8).map (fun i => 0x80020000 + i) ++
  (List.range 8).map (fun i => 0x80020100 + i)

private def nvPairs : List (Nat × BitVec 8) :=
  (List.range 20).map (fun i => (0x80000000 + i, linkedByte i)) ++
  (List.range 8).map (fun i => (0x80020000 + i, 0#8)) ++
  (List.range 8).map (fun i => (0x80020100 + i, 0#8))

private def nvMemMap : Std.ExtHashMap Nat (BitVec 8) :=
  nvPairs.foldl (fun mp (kv : Nat × BitVec 8) => mp.insert kv.1 kv.2) ∅

private theorem foldl_insert_notin (xs : List (Nat × BitVec 8))
    (mp : Std.ExtHashMap Nat (BitVec 8)) (k : Nat) (hnotin : k ∉ xs.map Prod.fst) :
    (xs.foldl (fun m (kv : Nat × BitVec 8) => m.insert kv.1 kv.2) mp).get? k = mp.get? k := by
  induction xs generalizing mp with
  | nil => rfl
  | cons hd tl ih =>
    dsimp only [List.foldl_cons]
    simp only [List.map_cons, List.mem_cons, not_or] at hnotin
    rw [ih (mp.insert hd.1 hd.2) hnotin.2]
    change (mp.insert hd.1 hd.2)[k]? = mp[k]?
    rw [Std.ExtHashMap.getElem?_insert]
    simp [Ne.symm hnotin.1]

private theorem foldl_insert_mem (xs : List (Nat × BitVec 8))
    (mp : Std.ExtHashMap Nat (BitVec 8)) (k : Nat) (v : BitVec 8)
    (hmem : (k, v) ∈ xs) (hnodup : (xs.map Prod.fst).Nodup) :
    (xs.foldl (fun m (kv : Nat × BitVec 8) => m.insert kv.1 kv.2) mp).get? k = some v := by
  induction xs generalizing mp with
  | nil => cases hmem
  | cons hd tl ih =>
    dsimp only [List.foldl_cons]
    obtain ⟨hhead, htail⟩ := List.nodup_cons.mp hnodup
    rcases List.mem_cons.mp hmem with rfl | hmem_tl
    · rw [foldl_insert_notin tl _ k hhead]
      change (mp.insert k v)[k]? = some v
      rw [Std.ExtHashMap.getElem?_insert_self]
    · exact ih (mp.insert hd.1 hd.2) hmem_tl htail

private theorem nvKeys_nodup : nvKeys.Nodup := by decide

private theorem nvPairs_nodup : (nvPairs.map Prod.fst).Nodup := by
  have h : nvPairs.map Prod.fst = nvKeys := by
    simp [nvPairs, nvKeys, List.map_append, List.map_map, Function.comp_def]
  rw [h]; exact nvKeys_nodup

private theorem nvMemMap_get?_eq :
    ∀ a : Addr, nvCanRead a 1 = true → nvMemMap.get? a.toNat = some (nvRefMem a) := by
  intro a ha
  unfold nvCanRead at ha
  simp only [decide_eq_true_eq] at ha
  rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hidx : a.toNat - 0x80000000 < 20 := by omega
    have haeq : a.toNat = 0x80000000 + (a.toNat - 0x80000000) := by omega
    unfold nvRefMem
    simp only [h1, h2, and_self, ↓reduceIte]
    have hget : nvMemMap.get? (0x80000000 + (a.toNat - 0x80000000)) =
        some (linkedByte (a.toNat - 0x80000000)) := by
      apply foldl_insert_mem nvPairs ∅ _ _ _ nvPairs_nodup
      simp only [nvPairs, List.mem_append, List.mem_map, List.mem_range]
      left; left; exact ⟨a.toNat - 0x80000000, hidx, rfl⟩
    rwa [← haeq] at hget
  · have hidx : a.toNat - 0x80020000 < 8 := by omega
    have haeq : a.toNat = 0x80020000 + (a.toNat - 0x80020000) := by omega
    unfold nvRefMem
    simp only [show ¬(0x80000000 ≤ a.toNat ∧ a.toNat < 0x80000000 + 20) by omega, ↓reduceIte]
    rw [haeq]
    apply foldl_insert_mem nvPairs ∅ _ _ _ nvPairs_nodup
    simp only [nvPairs, List.mem_append, List.mem_map, List.mem_range]
    left; right; exact ⟨a.toNat - 0x80020000, hidx, rfl⟩
  · have hidx : a.toNat - 0x80020100 < 8 := by omega
    have haeq : a.toNat = 0x80020100 + (a.toNat - 0x80020100) := by omega
    unfold nvRefMem
    simp only [show ¬(0x80000000 ≤ a.toNat ∧ a.toNat < 0x80000000 + 20) by omega, ↓reduceIte]
    rw [haeq]
    apply foldl_insert_mem nvPairs ∅ _ _ _ nvPairs_nodup
    simp only [nvPairs, List.mem_append, List.mem_map, List.mem_range]
    right; exact ⟨a.toNat - 0x80020100, hidx, rfl⟩

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  let a : Args := ⟨0x80020000, 0x80020100⟩
  let base : Addr := 0x80000000#64
  let regs0 : Reg → Addr := fun r =>
    if r = 10#5 then 0x80020000#64
    else if r = 11#5 then 0x80020100#64
    else if r = 2#5 then 0x80100000#64
    else if r = 1#5 then 0x80050000#64
    else 0#64
  let cpu0 : CPU := { pc := base, regs := regs0, mem := nvRefMem }
  let sail0 : SailMachine := scalarStateInit base regs0 nvMemMap
  let e : Contract.Env :=
    { sail := sail0
      cpu := cpu0
      base := base
      textBytes := bytes0.size
      entryOffset := 0
      bound := 0
      calleeName := fun _ => ""
      view := SailData.StateAgrees nvCanRead sail0 cpu0
      board := ScalarBoard sail0
      placed := Placed base nvCanRead cpu0.mem
      imageRead := ∀ p, nvCanRead p 1 = true → RAMWindow p 1
      canRead := nvCanRead
      canWrite := nvCanWrite
      execRun := SailStateRun nvCanRead }
  have hboard : ScalarBoard sail0 := scalarStateInit_board base regs0 nvMemMap
  have hregs : RegistersAgree sail0 cpu0 := scalarStateInit_regsAgree cpu0 nvMemMap
  have hram : SailData.RAMAgrees nvCanRead cpu0.mem sail0 := fun p hp =>
    nvMemMap_get?_eq p hp
  have hplaced : Placed base nvCanRead cpu0.mem := by
    refine ⟨⟨by decide, by decide⟩, by decide, fun i hi => ?_⟩
    rw [bytes0_size] at hi
    have hnat : (base + BitVec.ofNat 64 i).toNat = 0x80000000 + i := by
      dsimp only [base]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    constructor
    · change nvRefMem (base + BitVec.ofNat 64 i) = linkedByte i
      unfold nvRefMem
      rw [hnat]
      simp only [show 0x80000000 ≤ 0x80000000 + i ∧ 0x80000000 + i < 0x80000000 + 20 by omega,
        and_self, ↓reduceIte]
      simp
    · unfold nvCanRead
      rw [hnat]
      exact decide_eq_true (Or.inl (by omega))
  have himg : ∀ p, nvCanRead p 1 = true → RAMWindow p 1 := by
    intro p hp
    unfold nvCanRead at hp
    simp only [decide_eq_true_eq] at hp
    unfold RAMWindow
    omega
  refine ⟨e, nvRefMem, a, ?_, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
  · refine ⟨by decide, by decide, by unfold Fits a; decide, by unfold Fits a; decide,
      by unfold Apart a; left; decide⟩
  · refine
      { board := hboard
        view := ⟨hregs, hram⟩
        placed := hplaced
        imageRead := himg
        memory := fun _ => rfl
        pc := rfl
        argCount := by decide
        argRegs := fun i hi => by
          have hi2 : i < 2 := hi
          rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
            simp [e, cpu0, CPU.reg, regs0, argsList, a]
        argFit := fun x hx => by
          simp [argsList, a] at hx
          rcases hx with rfl | rfl <;> decide
        spAligned := by decide
        stackBound := rfl
        stackRAM := by decide
        raEven := by decide
        stackApart := fun p hp => by simp [Contract.stack, e, cpu0, CPU.reg, regs0] at hp; omega
        dataApart := fun p hw hc => by
          change 0x80020100 ≤ p.toNat ∧ p.toNat < 0x80020108 at hw
          unfold Contract.image Within at hc
          dsimp only [e, base] at hc
          rw [bytes0_size] at hc
          change 0x80000000 ≤ p.toNat ∧ p.toNat < 0x80000000 + 20 at hc
          omega
        stackPerm := fun p hp => by simp [Contract.stack, e, cpu0, CPU.reg, regs0] at hp; omega
        readPerm := fun p hp => by
          change 0x80020000 ≤ p.toNat ∧ p.toNat < 0x80020008 at hp
          dsimp only [e]; unfold nvCanRead
          exact decide_eq_true (Or.inr (Or.inl hp))
        writePerm := fun p hp => by
          change 0x80020100 ≤ p.toNat ∧ p.toNat < 0x80020108 at hp
          exact ⟨decide_eq_true (Or.inr (Or.inr hp)), decide_eq_true hp⟩ }

end Lantern.Proofs.RISCV64.lantern_is_builder_index

namespace Lantern.RISCV64.lantern_is_builder_index

abbrev machine : Lantern.Contract.Machine Lantern.Reference.IsBuilderIndex.Args :=
  Lantern.Proofs.RISCV64.lantern_is_builder_index.machine

abbrev stepBound : Lantern.Reference.Memory → Lantern.Reference.IsBuilderIndex.Args → Nat :=
  Lantern.Proofs.RISCV64.lantern_is_builder_index.stepBound

theorem equal : Lantern.Reference.IsBuilderIndex.spec.Equal .riscv64 stepBound machine :=
  Lantern.Proofs.RISCV64.lantern_is_builder_index.equal

theorem publicTrace : Lantern.Reference.IsBuilderIndex.spec.PublicTrace machine :=
  Lantern.Proofs.RISCV64.lantern_is_builder_index.publicTrace

theorem nonVacuity :
    ∃ e m a, Lantern.Reference.IsBuilderIndex.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.RISCV64.lantern_is_builder_index.nonVacuity

end Lantern.RISCV64.lantern_is_builder_index
end

