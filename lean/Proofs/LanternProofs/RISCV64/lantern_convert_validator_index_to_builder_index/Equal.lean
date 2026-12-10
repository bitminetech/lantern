import LanternModels.RISCV64
import LanternModels.RISCV64.lantern_convert_validator_index_to_builder_indexImage
import LanternProofs.RISCV64.Contract
import LanternProofs.RISCV64.Helpers
import LanternProofs.RISCV64.SailDataHelpers
import LanternReference.ConvertValidatorIndexToBuilderIndex

/-!
Formal verification of `lantern_convert_validator_index_to_builder_index` on RISC-V
(`RV64GC`, LP64D) against `Lantern.Reference.ConvertValidatorIndexToBuilderIndex.spec`,
executing on the pinned Sail model (`Lantern.Models.RISCV64.stepScalar`) via
`Lantern.Proofs.RISCV64.Helpers` and `Lantern.Proofs.RISCV64.SailData`.
-/
noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_convert_validator_index_to_builder_index

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models.RISCV64
open Lantern.Models.RISCV64.lantern_convert_validator_index_to_builder_index (bytes0)
open Lantern.Proofs.RISCV64
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData
open Lantern.Reference
open Lantern.Reference.ConvertValidatorIndexToBuilderIndex
open Lantern.Contract

set_option maxHeartbeats 4000000
set_option maxRecDepth 262144

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 8

/-! ### Code Image & Exact Decodes -/

def linkedByte (i : Nat) : BitVec 8 :=
  if h : i < bytes0.size then bytes0[i].toBitVec else 0#8

private theorem bytes0_size : bytes0.size = 24 := by decide

private theorem lw_00 : wordAt linkedByte 0 = 0x00053283#32 := by decide
private theorem lh_04 : halfAt linkedByte 4 = 0x4305#16 := by decide
private theorem lh_06 : halfAt linkedByte 6 = 0x1322#16 := by decide
private theorem lw_08 : wordAt linkedByte 8 = 0xfff34313#32 := by decide
private theorem lw_0c : wordAt linkedByte 12 = 0x0062f2b3#32 := by decide
private theorem lw_10 : wordAt linkedByte 16 = 0x0055b023#32 := by decide
private theorem lh_14 : halfAt linkedByte 20 = 0x4501#16 := by decide
private theorem lh_16 : halfAt linkedByte 22 = 0x8082#16 := by decide

private abbrev i0 : instruction := .Make_instruction_L (.LOAD (0#12, .Regidx 10#5, .Regidx 5#5, false, 8))
private abbrev i1 : instruction := .Make_instruction_C (.C_LI (1#6, .Regidx 6#5))
private abbrev i2 : instruction := .Make_instruction_C (.C_SLLI (40#6, .Regidx 6#5))
private abbrev i3 : instruction := .Make_instruction_I (.ITYPE (0xfff#12, .Regidx 6#5, .Regidx 6#5, .XORI))
private abbrev i4 : instruction := .Make_instruction_R (.RTYPE (.Regidx 6#5, .Regidx 5#5, .Regidx 5#5, .AND))
private abbrev i5 : instruction := .Make_instruction_S (.STORE (0#12, .Regidx 5#5, .Regidx 11#5, 8))
private abbrev i6 : instruction := .Make_instruction_C (.C_LI (0#6, .Regidx 10#5))
private abbrev i7 : instruction := .Make_instruction_C (.C_JR (.Regidx 1#5))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_00 (m : SailMachine) (hb : BareMachine m) :
    (encdec_backwards 0x00053283#32).run m = .ok i0 m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_04 (m : SailMachine) (hb : BareMachine m) :
    (encdec_compressed_backwards 0x4305#16).run m = .ok i1 m := by
  simp (config := {decide := true}) [encdec_compressed_backwards, run_andM, run_encdec_reg_ok,
    Functions.xlen, run_zca_ok m hb, Sail.BitVec.extractLsb, BitVec.extractLsb]

private theorem dec_06 (m : SailMachine) (hb : BareMachine m) :
    (encdec_compressed_backwards 0x1322#16).run m = .ok i2 m := by
  simp (config := {decide := true}) [encdec_compressed_backwards, run_andM, run_encdec_reg_ok,
    Functions.xlen, run_zca_ok m hb, Sail.BitVec.extractLsb, BitVec.extractLsb]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_08 (m : SailMachine) (hb : BareMachine m) :
    (encdec_backwards 0xfff34313#32).run m = .ok i3 m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_0c (m : SailMachine) (hb : BareMachine m) :
    (encdec_backwards 0x0062f2b3#32).run m = .ok i4 m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_10 (m : SailMachine) (hb : BareMachine m) :
    (encdec_backwards 0x0055b023#32).run m = .ok i5 m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_14 (m : SailMachine) (hb : BareMachine m) :
    (encdec_compressed_backwards 0x4501#16).run m = .ok i6 m := by
  simp (config := {decide := true}) [encdec_compressed_backwards, run_andM, run_encdec_reg_ok,
    Functions.xlen, run_zca_ok m hb, Sail.BitVec.extractLsb, BitVec.extractLsb]

private theorem dec_16 (m : SailMachine) (hb : BareMachine m) :
    (encdec_compressed_backwards 0x8082#16).run m = .ok i7 m := by
  simp (config := {decide := true}) [encdec_compressed_backwards, bne_regidx,
    run_andM, run_encdec_reg_ok, zreg, zero_extend, Sail.BitVec.zeroExtend,
    Functions.xlen, run_zca_ok m hb, Sail.BitVec.extractLsb, BitVec.extractLsb]

/-! ### Code Placement, Trace, and Memory Helpers -/

def CodePlaced (base : Addr) (mem : Lantern.Reference.Memory) : Prop :=
  RAMWindow base 24 ∧ base.toNat % 4 = 0 ∧
  ∀ i < 24, mem (base + BitVec.ofNat 64 i) = linkedByte i

def ImageReadable (base : Addr) (canRead : Addr → Nat → Bool) : Prop :=
  ∀ i < 24, canRead (base + BitVec.ofNat 64 i) 1 = true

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

def instrAccess (s : CPU) : instruction → List DataAccess
  | .Make_instruction_L (.LOAD (0#12, .Regidx 10#5, .Regidx 5#5, false, 8)) =>
      [⟨false, s.reg 10#5, 8⟩]
  | .Make_instruction_S (.STORE (0#12, .Regidx 5#5, .Regidx 11#5, 8)) =>
      [⟨true, s.reg 11#5, 8⟩]
  | _ => []

private theorem instrAccess_i0 (s : CPU) : instrAccess s i0 = [⟨false, s.reg 10#5, 8⟩] := rfl
private theorem instrAccess_i1 (s : CPU) : instrAccess s i1 = [] := rfl
private theorem instrAccess_i2 (s : CPU) : instrAccess s i2 = [] := rfl
private theorem instrAccess_i3 (s : CPU) : instrAccess s i3 = [] := rfl
private theorem instrAccess_i4 (s : CPU) : instrAccess s i4 = [] := rfl
private theorem instrAccess_i5 (s : CPU) : instrAccess s i5 = [⟨true, s.reg 11#5, 8⟩] := rfl
private theorem instrAccess_i6 (s : CPU) : instrAccess s i6 = [] := rfl
private theorem instrAccess_i7 (s : CPU) : instrAccess s i7 = [] := rfl

def cpuStep (s : CPU) : instruction → CPU
  | .Make_instruction_L (.LOAD (0#12, .Regidx 10#5, .Regidx 5#5, false, 8)) =>
      cpuPut (cpuAdvance s 4) 5#5 (read64Mem s.mem (s.reg 10#5))
  | .Make_instruction_C (.C_LI (1#6, .Regidx 6#5)) =>
      cpuPut (cpuAdvance s 2) 6#5 1#64
  | .Make_instruction_C (.C_SLLI (40#6, .Regidx 6#5)) =>
      cpuPut (cpuAdvance s 2) 6#5 (s.reg 6#5 <<< 40)
  | .Make_instruction_I (.ITYPE (0xfff#12, .Regidx 6#5, .Regidx 6#5, .XORI)) =>
      cpuPut (cpuAdvance s 4) 6#5 (s.reg 6#5 ^^^ 0xffffffffffffffff#64)
  | .Make_instruction_R (.RTYPE (.Regidx 6#5, .Regidx 5#5, .Regidx 5#5, .AND)) =>
      cpuPut (cpuAdvance s 4) 5#5 (s.reg 5#5 &&& s.reg 6#5)
  | .Make_instruction_S (.STORE (0#12, .Regidx 5#5, .Regidx 11#5, 8)) =>
      { cpuAdvance s 4 with mem := store64Mem s.mem (s.reg 11#5) (s.reg 5#5) }
  | .Make_instruction_C (.C_LI (0#6, .Regidx 10#5)) =>
      cpuPut (cpuAdvance s 2) 10#5 0#64
  | .Make_instruction_C (.C_JR (.Regidx 1#5)) =>
      { s with pc := s.reg 1#5 }
  | _ => s

private theorem cpuStep_i0 (s : CPU) :
    cpuStep s i0 = cpuPut (cpuAdvance s 4) 5#5 (read64Mem s.mem (s.reg 10#5)) := rfl
private theorem cpuStep_i1 (s : CPU) :
    cpuStep s i1 = cpuPut (cpuAdvance s 2) 6#5 1#64 := rfl
private theorem cpuStep_i2 (s : CPU) :
    cpuStep s i2 = cpuPut (cpuAdvance s 2) 6#5 (s.reg 6#5 <<< 40) := rfl
private theorem cpuStep_i3 (s : CPU) :
    cpuStep s i3 = cpuPut (cpuAdvance s 4) 6#5 (s.reg 6#5 ^^^ 0xffffffffffffffff#64) := rfl
private theorem cpuStep_i4 (s : CPU) :
    cpuStep s i4 = cpuPut (cpuAdvance s 4) 5#5 (s.reg 5#5 &&& s.reg 6#5) := rfl
private theorem cpuStep_i5 (s : CPU) :
    cpuStep s i5 = { cpuAdvance s 4 with mem := store64Mem s.mem (s.reg 11#5) (s.reg 5#5) } := rfl
private theorem cpuStep_i6 (s : CPU) :
    cpuStep s i6 = cpuPut (cpuAdvance s 2) 10#5 0#64 := rfl
private theorem cpuStep_i7 (s : CPU) :
    cpuStep s i7 = { s with pc := s.reg 1#5 } := rfl

private theorem cpuPut_reg_ne (s : CPU) {r r' : Reg} (h0 : r' ≠ 0) (hne : r' ≠ r) (v : Addr) :
    (cpuPut s r v).reg r' = s.reg r' := by
  rw [cpuPut_reg, ite_eq_right h0, ite_eq_right hne]

private theorem cpuPut_reg_eq (s : CPU) {r : Reg} (h0 : r ≠ 0) (v : Addr) :
    (cpuPut s r v).reg r = v := by
  rw [cpuPut_reg, ite_eq_right h0, ite_eq_left rfl]

private theorem cpuStep_i5_reg (s : CPU) (r : Reg) : (cpuStep s i5).reg r = s.reg r := rfl
private theorem cpuStep_i7_reg (s : CPU) (r : Reg) : (cpuStep s i7).reg r = s.reg r := rfl

def isRetIns : instruction → Bool
  | .Make_instruction_C (.C_JR (.Regidx 1#5)) => true
  | _ => false

inductive SailStateRun (canRead : Addr → Nat → Bool) :
    SailMachine → CPU → SailMachine → CPU → List Event → Prop
  | ret {m m' : SailMachine} {s : CPU} {ins : instruction}
      (hret : isRetIns ins = true)
      (hstep : stepScalar.run m = .ok (some ins) m')
      (hagree : StateAgrees canRead m' (cpuStep s ins)) :
      SailStateRun canRead m s m' (cpuStep s ins)
        [{ pc := s.pc, sp := s.reg 2, accesses := instrAccess s ins, target := none }]
  | step {m m1 m' : SailMachine} {s s' : CPU} {ins : instruction} {evs : List Event}
      (hnret : isRetIns ins = false)
      (hstep : stepScalar.run m = .ok (some ins) m1)
      (hagree : StateAgrees canRead m1 (cpuStep s ins))
      (htail : SailStateRun canRead m1 (cpuStep s ins) m' s' evs) :
      SailStateRun canRead m s m' s'
        ({ pc := s.pc, sp := s.reg 2, accesses := instrAccess s ins, target := none } :: evs)

private theorem ssr_unique {canRead : Addr → Nat → Bool}
    {m m1 m2 : SailMachine} {s s1 s2 : CPU} {evs1 evs2 : List Event}
    (h1 : SailStateRun canRead m s m1 s1 evs1)
    (h2 : SailStateRun canRead m s m2 s2 evs2) :
    m1 = m2 ∧ s1 = s2 ∧ evs1 = evs2 := by
  induction h1 generalizing m2 s2 evs2 with
  | ret hret1 hstep1 _ =>
    cases h2 with
    | ret _ hstep2 _ =>
      rw [hstep1] at hstep2
      injection hstep2 with hopt hm
      cases hopt; cases hm
      exact ⟨rfl, rfl, rfl⟩
    | step hnret2 hstep2 _ _ =>
      rw [hstep1] at hstep2
      injection hstep2 with hopt
      injection hopt with hins
      subst hins
      simp [hret1] at hnret2
  | step hnret1 hstep1 _ _ ih =>
    cases h2 with
    | ret hret2 hstep2 _ =>
      rw [hstep1] at hstep2
      injection hstep2 with hopt
      injection hopt with hins
      subst hins
      simp [hret2] at hnret1
    | step _ hstep2 _ htail2 =>
      rw [hstep1] at hstep2
      injection hstep2 with hopt hm
      cases hopt; cases hm
      obtain ⟨hm', hs', hevs'⟩ := ih htail2
      exact ⟨hm', hs', by rw [hevs']⟩

def fixEnv (e : Env) : Prop :=
  e.textBytes = bytes0.size ∧
  e.entryOffset = 0 ∧
  e.view = StateAgrees e.canRead e.sail e.cpu ∧
  e.board = (ScalarBoard e.sail ∧ ∀ p, e.canRead p 1 = true → RAMWindow p 1) ∧
  e.placed = CodePlaced e.base e.cpu.mem ∧
  e.imageRead = ImageReadable e.base e.canRead ∧
  e.execRun = SailStateRun e.canRead

def machine : Lantern.Contract.Machine Args :=
  Lantern.Proofs.RISCV64.Contract.machine spec argsList fixEnv

private theorem addr_add_nat (a k : Nat) (hfit : a + k < 2 ^ 64) :
    addr a + BitVec.ofNat 64 k = addr (a + k) := by
  apply BitVec.eq_of_toNat_eq
  simp [addr, Lantern.Reference.addr, BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : a < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
    Nat.mod_eq_of_lt hfit]

private theorem within_of_add {a n j : Nat} (hfit : Fits a n) (hj : j < n) :
    Within a n (addr a + BitVec.ofNat 64 j) := by
  rw [addr_add_nat a j (by unfold Fits at hfit; omega)]
  dsimp only [Within, addr, Lantern.Reference.addr]
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit; omega)]
  omega

private theorem ramWindow_8_of_pointwise {canRead : Addr → Nat → Bool}
    (hram : ∀ p, canRead p 1 = true → RAMWindow p 1)
    (a : Nat) (hfit : Fits a 8)
    (hall : ∀ j < 8, canRead (addr a + BitVec.ofNat 64 j) 1 = true) :
    RAMWindow (addr a) 8 := by
  have h0 := hram _ (hall 0 (by omega))
  have h7 := hram _ (hall 7 (by omega))
  rw [BitVec.add_zero] at h0
  have ha7 : (addr a + BitVec.ofNat 64 7).toNat = (addr a).toNat + 7 := by
    rw [addr_add_nat a 7 (by unfold Fits at hfit; omega)]
    simp [addr, Lantern.Reference.addr, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by unfold Fits at hfit; omega : a < 2 ^ 64),
      Nat.mod_eq_of_lt (by unfold Fits at hfit; omega : a + 7 < 2 ^ 64)]
  have h72 := h7.2
  rw [ha7] at h72
  exact ⟨h0.1, by omega⟩

private theorem toNat_append {n m : Nat} (hi : BitVec n) (lo : BitVec m) :
    (hi.append lo).toNat = hi.toNat * 2 ^ m + lo.toNat := by
  change (hi ++ lo).toNat = hi.toNat * 2 ^ m + lo.toNat
  simp only [BitVec.toNat_append, Nat.shiftLeft_eq]
  have h1 : lo.toNat < 2 ^ m := lo.isLt
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_or]
  by_cases hk : k < m
  · have hp : 2 ^ m = 2 ^ (m - k) * 2 ^ k := by
      rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
    have hm_div : (hi.toNat * 2 ^ m) / 2 ^ k = hi.toNat * 2 ^ (m - k) := by
      rw [hp, ← Nat.mul_assoc, Nat.mul_div_cancel _ (Nat.pow_pos (by decide))]
    have h0 : (hi.toNat * 2 ^ m).testBit k = false := by
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hm_div]
      have hpos : 0 < m - k := by omega
      have h2 : 2 ^ (m - k) = 2 * 2 ^ (m - k - 1) := by
        rw [show m - k = m - k - 1 + 1 from by omega, Nat.pow_succ', Nat.add_sub_cancel]
      rw [h2, ← Nat.mul_assoc, Nat.mul_comm _ 2, Nat.mul_assoc]
      simp [Nat.mul_mod_right]
    have hsum : (hi.toNat * 2 ^ m + lo.toNat).testBit k = lo.toNat.testBit k := by
      rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
      have heq : hi.toNat * 2 ^ m + lo.toNat =
          lo.toNat + (hi.toNat * 2 ^ (m - k)) * 2 ^ k := by
        rw [hp, ← Nat.mul_assoc, Nat.add_comm]
      have hpos : 0 < m - k := by omega
      have h2 : 2 ^ (m - k) = 2 * 2 ^ (m - k - 1) := by
        rw [show m - k = m - k - 1 + 1 from by omega, Nat.pow_succ', Nat.add_sub_cancel]
      rw [heq, Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide)), h2, ← Nat.mul_assoc,
        Nat.mul_comm _ 2, Nat.mul_assoc]
      simp [Nat.add_mul_mod_self_left]
    rw [h0, hsum, Bool.false_or]
  · have hlo : lo.toNat.testBit k = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) (by omega)))
    have hp : 2 ^ k = 2 ^ m * 2 ^ (k - m) := by
      rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
    have hdiv : (hi.toNat * 2 ^ m + lo.toNat) / 2 ^ k = (hi.toNat * 2 ^ m) / 2 ^ k := by
      have hdm := Nat.div_add_mod hi.toNat (2 ^ (k - m))
      have hm : hi.toNat % 2 ^ (k - m) < 2 ^ (k - m) := Nat.mod_lt hi.toNat (Nat.pow_pos (by decide : 0 < 2))
      have h1' : (hi.toNat % 2 ^ (k - m)) * 2 ^ m ≤ (2 ^ (k - m) - 1) * 2 ^ m :=
        Nat.mul_le_mul_right _ (by omega)
      have hp1 : 1 ≤ 2 ^ (k - m) := Nat.pow_pos (by decide)
      have hm2 : 2 ^ m ≤ 2 ^ k := by rw [hp]; exact Nat.le_mul_of_pos_right _ hp1
      have h2' : (2 ^ (k - m) - 1) * 2 ^ m + 2 ^ m = 2 ^ k := by
        rw [Nat.sub_mul, Nat.one_mul, Nat.mul_comm (2 ^ (k - m)) (2 ^ m), ← hp]
        omega
      have hlt_k : (hi.toNat % 2 ^ (k - m)) * 2 ^ m + lo.toNat < 2 ^ k := by
        have hs : (hi.toNat % 2 ^ (k - m)) * 2 ^ m + lo.toNat < (2 ^ (k - m) - 1) * 2 ^ m + 2 ^ m :=
          Nat.add_lt_add_of_le_of_lt h1' h1
        omega
      have heq1 : hi.toNat * 2 ^ m + lo.toNat =
          ((hi.toNat % 2 ^ (k - m)) * 2 ^ m + lo.toNat) + (hi.toNat / 2 ^ (k - m)) * 2 ^ k := by
        calc hi.toNat * 2 ^ m + lo.toNat
            = (2 ^ (k - m) * (hi.toNat / 2 ^ (k - m)) + hi.toNat % 2 ^ (k - m)) * 2 ^ m + lo.toNat := by
              rw [hdm]
          _ = (2 ^ (k - m) * (hi.toNat / 2 ^ (k - m))) * 2 ^ m +
              (hi.toNat % 2 ^ (k - m)) * 2 ^ m + lo.toNat := by
              rw [Nat.add_mul]
          _ = (hi.toNat % 2 ^ (k - m)) * 2 ^ m + lo.toNat +
              (hi.toNat / 2 ^ (k - m)) * (2 ^ m * 2 ^ (k - m)) := by
              rw [Nat.mul_comm (2 ^ (k - m)) (hi.toNat / 2 ^ (k - m)), Nat.mul_assoc,
                Nat.mul_comm (2 ^ (k - m)) (2 ^ m)]; omega
          _ = _ := by rw [← hp]
      have heq2 : hi.toNat * 2 ^ m =
          (hi.toNat % 2 ^ (k - m)) * 2 ^ m + (hi.toNat / 2 ^ (k - m)) * 2 ^ k := by
        calc hi.toNat * 2 ^ m
            = (2 ^ (k - m) * (hi.toNat / 2 ^ (k - m)) + hi.toNat % 2 ^ (k - m)) * 2 ^ m := by
              rw [hdm]
          _ = (hi.toNat % 2 ^ (k - m)) * 2 ^ m +
              (hi.toNat / 2 ^ (k - m)) * (2 ^ m * 2 ^ (k - m)) := by
              rw [Nat.add_mul, Nat.mul_comm (2 ^ (k - m)) (hi.toNat / 2 ^ (k - m)),
                Nat.mul_assoc, Nat.mul_comm (2 ^ (k - m)) (2 ^ m)]; omega
          _ = _ := by rw [← hp]
      have hlt_m : (hi.toNat % 2 ^ (k - m)) * 2 ^ m < 2 ^ k := by
        have hpos_m : 0 < 2 ^ m := Nat.pow_pos (by decide)
        calc (hi.toNat % 2 ^ (k - m)) * 2 ^ m
            ≤ (2 ^ (k - m) - 1) * 2 ^ m := h1'
          _ < (2 ^ (k - m) - 1) * 2 ^ m + 2 ^ m := Nat.lt_add_of_pos_right hpos_m
          _ = 2 ^ k := h2' 
      rw [heq1, heq2, Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide)),
        Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide)),
        Nat.div_eq_of_lt hlt_k, Nat.div_eq_of_lt hlt_m]
    have hsum : (hi.toNat * 2 ^ m + lo.toNat).testBit k = (hi.toNat * 2 ^ m).testBit k := by
      rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, hdiv]
    rw [hlo, Bool.or_false, hsum]

private theorem read64Mem_toNat_u64At (m : Lantern.Reference.Memory) (a : Nat) (hfit : Fits a 8) :
    (read64Mem m (addr a)).toNat = u64At m a := by
  have ha : ∀ j < 8, addr a + BitVec.ofNat 64 j = addr (a + j) := fun j _ =>
    addr_add_nat a j (by unfold Fits at hfit; omega)
  simp only [read64Mem,
    ha 7 (by omega), ha 6 (by omega), ha 5 (by omega), ha 4 (by omega),
    ha 3 (by omega), ha 2 (by omega), ha 1 (by omega)]
  simp only [toNat_append, u64At, readLE, byteAt, UInt8.toNat]
  rw [show a + 1 + 1 = a + 2 from rfl, show a + 2 + 1 = a + 3 from rfl,
    show a + 3 + 1 = a + 4 from rfl, show a + 4 + 1 = a + 5 from rfl,
    show a + 5 + 1 = a + 6 from rfl, show a + 6 + 1 = a + 7 from rfl]
  omega

private theorem u64At_store64Mem (m : Lantern.Reference.Memory) (a : Nat) (v : BitVec 64)
    (hfit : Fits a 8) :
    u64At (store64Mem m (addr a) v) a = v.toNat := by
  have ha : ∀ j < 8, addr a + BitVec.ofNat 64 j = addr (a + j) := fun j _ =>
    addr_add_nat a j (by unfold Fits at hfit; omega)
  have ne : ∀ i j : Nat, i < 8 → j < 8 → i ≠ j → addr (a + i) ≠ addr (a + j) := by
    intro i j hi hj hij heq
    have h1 := congrArg BitVec.toNat heq
    simp [addr, Lantern.Reference.addr, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by unfold Fits at hfit; omega : a + i < 2 ^ 64),
      Nat.mod_eq_of_lt (by unfold Fits at hfit; omega : a + j < 2 ^ 64)] at h1
    exact hij (by omega)
  have hb : ∀ j < 8, (byteAt (store64Mem m (addr a) v) (a + j)).toNat =
      (v.toNat / 2 ^ (8 * j)) % 256 := by
    intro j hj
    unfold byteAt store64Mem
    simp only [UInt8.toNat]
    rw [ha 7 (by omega), ha 6 (by omega), ha 5 (by omega), ha 4 (by omega),
      ha 3 (by omega), ha 2 (by omega), ha 1 (by omega)]
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [ite_eq_right (by simpa using ne 0 7 (by omega) (by omega) (by omega)),
        ite_eq_right (by simpa using ne 0 6 (by omega) (by omega) (by omega)),
        ite_eq_right (by simpa using ne 0 5 (by omega) (by omega) (by omega)),
        ite_eq_right (by simpa using ne 0 4 (by omega) (by omega) (by omega)),
        ite_eq_right (by simpa using ne 0 3 (by omega) (by omega) (by omega)),
        ite_eq_right (by simpa using ne 0 2 (by omega) (by omega) (by omega)),
        ite_eq_right (by simpa using ne 0 1 (by omega) (by omega) (by omega)),
        ite_eq_left (by simp), BitVec.extractLsb'_toNat]
      simp
    · rw [ite_eq_right (ne 1 7 (by omega) (by omega) (by omega)),
        ite_eq_right (ne 1 6 (by omega) (by omega) (by omega)),
        ite_eq_right (ne 1 5 (by omega) (by omega) (by omega)),
        ite_eq_right (ne 1 4 (by omega) (by omega) (by omega)),
        ite_eq_right (ne 1 3 (by omega) (by omega) (by omega)),
        ite_eq_right (ne 1 2 (by omega) (by omega) (by omega)),
        ite_eq_left rfl, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
    · rw [ite_eq_right (ne 2 7 (by omega) (by omega) (by omega)),
        ite_eq_right (ne 2 6 (by omega) (by omega) (by omega)),
        ite_eq_right (ne 2 5 (by omega) (by omega) (by omega)),
        ite_eq_right (ne 2 4 (by omega) (by omega) (by omega)),
        ite_eq_right (ne 2 3 (by omega) (by omega) (by omega)),
        ite_eq_left rfl, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
    · rw [ite_eq_right (ne 3 7 (by omega) (by omega) (by omega)),
        ite_eq_right (ne 3 6 (by omega) (by omega) (by omega)),
        ite_eq_right (ne 3 5 (by omega) (by omega) (by omega)),
        ite_eq_right (ne 3 4 (by omega) (by omega) (by omega)),
        ite_eq_left rfl, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
    · rw [ite_eq_right (ne 4 7 (by omega) (by omega) (by omega)),
        ite_eq_right (ne 4 6 (by omega) (by omega) (by omega)),
        ite_eq_right (ne 4 5 (by omega) (by omega) (by omega)),
        ite_eq_left rfl, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
    · rw [ite_eq_right (ne 5 7 (by omega) (by omega) (by omega)),
        ite_eq_right (ne 5 6 (by omega) (by omega) (by omega)),
        ite_eq_left rfl, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
    · rw [ite_eq_right (ne 6 7 (by omega) (by omega) (by omega)),
        ite_eq_left rfl, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
    · rw [ite_eq_left rfl, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  have h0 : (byteAt (store64Mem m (addr a) v) a).toNat = (v.toNat / 2 ^ (8 * 0)) % 256 := by
    simpa using hb 0 (by omega)
  have h1 := hb 1 (by omega); have h2 := hb 2 (by omega); have h3 := hb 3 (by omega)
  have h4 := hb 4 (by omega); have h5 := hb 5 (by omega); have h6 := hb 6 (by omega)
  have h7 := hb 7 (by omega)
  have hvlt : v.toNat < 2 ^ 64 := v.isLt
  simp only [u64At, readLE]
  rw [show a + 1 + 1 = a + 2 from rfl, show a + 2 + 1 = a + 3 from rfl,
    show a + 3 + 1 = a + 4 from rfl, show a + 4 + 1 = a + 5 from rfl,
    show a + 5 + 1 = a + 6 from rfl, show a + 6 + 1 = a + 7 from rfl,
    h0, h1, h2, h3, h4, h5, h6, h7]
  omega

private theorem store64Mem_outside (m : Lantern.Reference.Memory) (a : Nat) (v : BitVec 64)
    (p : Address) (hfit : Fits a 8) (hnw : ¬Within a 8 p) :
    store64Mem m (addr a) v p = m p := by
  have n : ∀ j < 8, p ≠ addr a + BitVec.ofNat 64 j := by
    intro j hj heq
    apply hnw
    rw [heq]
    exact within_of_add hfit hj
  unfold store64Mem
  rw [ite_eq_right (n 7 (by omega)),
    ite_eq_right (n 6 (by omega)),
    ite_eq_right (n 5 (by omega)),
    ite_eq_right (n 4 (by omega)),
    ite_eq_right (n 3 (by omega)),
    ite_eq_right (n 2 (by omega)),
    ite_eq_right (n 1 (by omega)),
    ite_eq_right (by simpa using n 0 (by omega))]

/-! ### Fetch Helpers from `CodePlaced` & `ImageReadable` -/

private theorem code_readValue_2 {base : Addr} {mem : Lantern.Reference.Memory}
    (hpl : CodePlaced base mem) {off : Nat} (hoff : off + 2 ≤ 24) :
    readValue mem (base + BitVec.ofNat 64 off) 2 = halfAt linkedByte off := by
  rw [readValue_two, read16Mem]
  have h0 := hpl.2.2 off (by omega)
  have h1 := hpl.2.2 (off + 1) (by omega)
  have had : base + BitVec.ofNat 64 off + 1#64 = base + BitVec.ofNat 64 (off + 1) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [had, h0, h1]
  rfl

private theorem code_readValue_4 {base : Addr} {mem : Lantern.Reference.Memory}
    (hpl : CodePlaced base mem) {off : Nat} (hoff : off + 4 ≤ 24) :
    readValue mem (base + BitVec.ofNat 64 off) 4 = wordAt linkedByte off := by
  rw [readValue_four, read32Mem]
  have h0 := hpl.2.2 off (by omega)
  have h1 := hpl.2.2 (off + 1) (by omega)
  have h2 := hpl.2.2 (off + 2) (by omega)
  have h3 := hpl.2.2 (off + 3) (by omega)
  have ha1 : base + BitVec.ofNat 64 off + 1#64 = base + BitVec.ofNat 64 (off + 1) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have ha2 : base + BitVec.ofNat 64 off + 2#64 = base + BitVec.ofNat 64 (off + 2) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have ha3 : base + BitVec.ofNat 64 off + 3#64 = base + BitVec.ofNat 64 (off + 3) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [ha1, ha2, ha3, h0, h1, h2, h3]
  rfl

private theorem canReadSpan_of_all {canRead : Addr → Nat → Bool}
    (a : Addr) (n : Nat) (h : ∀ j < n, canRead (a + BitVec.ofNat 64 j) 1 = true) :
    canReadSpan canRead a n = true := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    simp only [canReadSpan, Bool.and_eq_true]
    refine ⟨by simpa using h 0 (by omega), ih (a + 1#64) (fun j hj => ?_)⟩
    have hadd : a + 1#64 + BitVec.ofNat 64 j = a + BitVec.ofNat 64 (j + 1) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm 1 j]
    rw [hadd]
    exact h (j + 1) (by omega)

private theorem code_canReadSpan {base : Addr} {canRead : Addr → Nat → Bool}
    (him : ImageReadable base canRead) {off n : Nat} (hoff : off + n ≤ 24) :
    canReadSpan canRead (base + BitVec.ofNat 64 off) n = true := by
  apply canReadSpan_of_all
  intro j hj
  have hadd : base + BitVec.ofNat 64 off + BitVec.ofNat 64 j = base + BitVec.ofNat 64 (off + j) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [hadd]
  exact him (off + j) (by omega)

private theorem pc_mod2_zero {base : Addr} (hal : base.toNat % 4 = 0) {off : Nat} (heven : off % 2 = 0)
    (hwin : RAMWindow base 24) (hoff : off < 24) :
    (base + BitVec.ofNat 64 off).toNat % 2 = 0 := by
  have hno := hwin.noWrap
  have hoff64 : off < 2 ^ 64 := by omega
  have hsum : base.toNat + off < 2 ^ 64 := by omega
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hoff64, Nat.mod_eq_of_lt hsum]
  omega

private theorem pc_align4_false {base : Addr} (hal : base.toNat % 4 = 0) {off : Nat} (hmod : off % 4 = 2)
    (hwin : RAMWindow base 24) (hoff : off < 24) :
    is_aligned_vaddr (.Virtaddr (base + BitVec.ofNat 64 off)) 4 = false := by
  have hno := hwin.noWrap
  have hoff64 : off < 2 ^ 64 := by omega
  have hsum : base.toNat + off < 2 ^ 64 := by omega
  have hnat : (base + BitVec.ofNat 64 off).toNat = base.toNat + off := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hoff64, Nat.mod_eq_of_lt hsum]
  simp only [is_aligned_vaddr, Sail.BitVec.toNatInt]
  rw [Int.ofNat_eq_natCast, Int.tmod_eq_emod_of_nonneg (Int.natCast_nonneg _), ← Int.natCast_emod, hnat]
  have hm : (base.toNat + off) % 4 ≠ 0 := by omega
  exact decide_eq_false (by omega)

/-! ### Opaque Per-Instruction Step Lemmas (`step_0` .. `step_7`) -/

private theorem step_0 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (a : Args)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced base s.mem) (him : ImageReadable base canRead)
    (hpc : s.pc = base + 0#64)
    (ha0 : s.reg 10#5 = addr a.validatorIndex)
    (hfit_v : Fits a.validatorIndex 8) (hal_v : a.validatorIndex % 8 = 0)
    (hwin_v : RAMWindow (addr a.validatorIndex) 8)
    (hspan_v : canReadSpan canRead (addr a.validatorIndex) 8 = true) :
    ∃ m', stepScalar.run m = .ok (some i0) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s i0) := by
  have hread4 : readValue s.mem s.pc 4 = 0x00053283#32 := by
    rw [hpc]; exact (code_readValue_4 hpl (by omega)).trans lw_00
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, code_readValue_2 hpl (by omega)]; decide
  have hwin4 : RAMWindow s.pc 4 := hpc ▸ hpl.1.offset (by omega)
  have hmod2 : s.pc.toNat % 2 = 0 := hpc ▸ pc_mod2_zero hpl.2.1 (by omega) hpl.1 (by omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun _ =>
    hpc ▸ code_canReadSpan him (by omega)
  have hmap2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
    hpc ▸ code_canReadSpan him (by omega)
  have hmap2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead (s.pc + 2#64) 2 = true := fun _ => by
    rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact code_canReadSpan him (by omega)
  have hdec := dec_00 m hboard.bare
  have hadd : s.reg 10#5 + (0#12 : BitVec 12).signExtend 64 = s.reg 10#5 := by
    rw [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]
  have hea : s.reg 10#5 + (0#12 : BitVec 12).signExtend 64 = addr a.validatorIndex := by
    rw [hadd, ha0]
  have hal_a : (s.reg 10#5 + (0#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
    rw [hea]
    simp [addr, Lantern.Reference.addr, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by unfold Fits at hfit_v; omega : a.validatorIndex < 2 ^ 64), hal_v]
  let pc' := (cpuAdvance s 4).pc
  let next := setNextPC m pc'
  have hret : ∃ m', (retireScalar 4 i0).run m = .ok true m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s i0) := by
    refine retire_gpr m s hagree hboard 4 i0 5#5 (read64Mem s.mem (s.reg 10#5)) ?_
    exact hadd ▸ execute_LOAD8_RAM next s 10#5 5#5 0#12
      (hboard.of_system (SystemRegistersAgree.setNextPC m pc'))
      (hagree.regs.next pc') (hagree.ram.of_mem_eq rfl)
      (hea ▸ hwin_v) hal_a (hea ▸ hspan_v)
  obtain ⟨m', hret', hb', hag'⟩ := hret
  exact ⟨m', stepScalar_base m m' s hagree hboard hmod2 hwin4 hmap4 hmap2a hmap2b
    0x00053283#32 hread4 hnrvc i0 (by simp [ext_decode, hdec]) hret', hb', hag'⟩

private theorem step_1 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced base s.mem) (him : ImageReadable base canRead)
    (hpc : s.pc = base + 4#64) :
    ∃ m', stepScalar.run m = .ok (some i1) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s i1) := by
  have hread2 : readValue s.mem s.pc 2 = 0x4305#16 := by
    rw [hpc]; exact (code_readValue_2 hpl (by omega)).trans lh_04
  have hwin2 : RAMWindow s.pc 2 := hpc ▸ hpl.1.offset (by omega)
  have hwin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun _ =>
    hpc ▸ hpl.1.offset (by omega)
  have hmod2 : s.pc.toNat % 2 = 0 := hpc ▸ pc_mod2_zero hpl.2.1 (by omega) hpl.1 (by omega)
  have hmap2 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
    hpc ▸ code_canReadSpan him (by omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun _ =>
    hpc ▸ code_canReadSpan him (by omega)
  have hdec := dec_04 m hboard.bare
  let exp : instruction := .Make_instruction_I (.ITYPE (1#12, zreg, .Regidx 6#5, .ADDI))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported i1).run next = .ok (.ExecuteAs exp) next := by
    dsimp only [executeSupported, executeScalar]
    simp [exp, sign_extend, Sail.BitVec.signExtend, zreg]
  have hexec : (executeSupported exp).run next = .ok (.Retire_Success ()) (writeGpr next 6#5 1#64) := by
    have he := exec_ITYPE next s (hagree.regs.next pc') 1#12 0#5 6#5 .ADDI
    have h0 : s.reg 0#5 = 0#64 := rfl
    have hval : s.reg 0#5 + (1#12 : BitVec 12).signExtend 64 = 1#64 := by rw [h0]; decide
    dsimp only at he
    rw [hval] at he
    exact he
  obtain ⟨m', hret', hb', hag'⟩ := retire_gpr_expanded m s hagree hboard 2 i1 exp 6#5 1#64 hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hmod2 hwin2 hwin4 hmap2 hmap4
    0x4305#16 hread2 (by decide) i1 (by simp [ext_decode_compressed, hdec]) hret', hb', hag'⟩

private theorem step_2 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced base s.mem) (him : ImageReadable base canRead)
    (hpc : s.pc = base + 6#64) :
    ∃ m', stepScalar.run m = .ok (some i2) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s i2) := by
  have hread2 : readValue s.mem s.pc 2 = 0x1322#16 := by
    rw [hpc]; exact (code_readValue_2 hpl (by omega)).trans lh_06
  have hwin2 : RAMWindow s.pc 2 := hpc ▸ hpl.1.offset (by omega)
  have hwin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun h =>
    absurd h (by rw [hpc, pc_align4_false hpl.2.1 (by omega) hpl.1 (by omega)]; decide)
  have hmod2 : s.pc.toNat % 2 = 0 := hpc ▸ pc_mod2_zero hpl.2.1 (by omega) hpl.1 (by omega)
  have hmap2 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
    hpc ▸ code_canReadSpan him (by omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun h =>
    absurd h (by rw [hpc, pc_align4_false hpl.2.1 (by omega) hpl.1 (by omega)]; decide)
  have hdec := dec_06 m hboard.bare
  let exp : instruction := .Make_instruction_S (.SHIFTIOP (40#6, .Regidx 6#5, .Regidx 6#5, .SLLI))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported i2).run next = .ok (.ExecuteAs exp) next := by
    dsimp only [executeSupported, executeScalar]
    rfl
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ()) (writeGpr next 6#5 (s.reg 6#5 <<< 40)) := by
    have he := exec_SHIFTIOP next s (hagree.regs.next pc') 40#6 6#5 6#5 .SLLI
    simpa using he
  obtain ⟨m', hret', hb', hag'⟩ :=
    retire_gpr_expanded m s hagree hboard 2 i2 exp 6#5 (s.reg 6#5 <<< 40) hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hmod2 hwin2 hwin4 hmap2 hmap4
    0x1322#16 hread2 (by decide) i2 (by simp [ext_decode_compressed, hdec]) hret', hb', hag'⟩

private theorem step_3 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced base s.mem) (him : ImageReadable base canRead)
    (hpc : s.pc = base + 8#64) :
    ∃ m', stepScalar.run m = .ok (some i3) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s i3) := by
  have hread4 : readValue s.mem s.pc 4 = 0xfff34313#32 := by
    rw [hpc]; exact (code_readValue_4 hpl (by omega)).trans lw_08
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, code_readValue_2 hpl (by omega)]; decide
  have hwin4 : RAMWindow s.pc 4 := hpc ▸ hpl.1.offset (by omega)
  have hmod2 : s.pc.toNat % 2 = 0 := hpc ▸ pc_mod2_zero hpl.2.1 (by omega) hpl.1 (by omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun _ =>
    hpc ▸ code_canReadSpan him (by omega)
  have hmap2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
    hpc ▸ code_canReadSpan him (by omega)
  have hmap2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead (s.pc + 2#64) 2 = true := fun _ => by
    rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact code_canReadSpan him (by omega)
  have hdec := dec_08 m hboard.bare
  let pc' := (cpuAdvance s 4).pc
  let next := setNextPC m pc'
  have hexec : (executeSupported i3).run next =
      .ok (.Retire_Success ()) (writeGpr next 6#5 (s.reg 6#5 ^^^ 0xffffffffffffffff#64)) := by
    have he := exec_ITYPE next s (hagree.regs.next pc') 0xfff#12 6#5 6#5 .XORI
    have hse : (0xfff#12 : BitVec 12).signExtend 64 = 0xffffffffffffffff#64 := by decide
    dsimp only at he
    rw [hse] at he
    exact he
  obtain ⟨m', hret', hb', hag'⟩ :=
    retire_gpr m s hagree hboard 4 i3 6#5 (s.reg 6#5 ^^^ 0xffffffffffffffff#64) hexec
  exact ⟨m', stepScalar_base m m' s hagree hboard hmod2 hwin4 hmap4 hmap2a hmap2b
    0xfff34313#32 hread4 hnrvc i3 (by simp [ext_decode, hdec]) hret', hb', hag'⟩

private theorem step_4 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced base s.mem) (him : ImageReadable base canRead)
    (hpc : s.pc = base + 12#64) :
    ∃ m', stepScalar.run m = .ok (some i4) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s i4) := by
  have hread4 : readValue s.mem s.pc 4 = 0x0062f2b3#32 := by
    rw [hpc]; exact (code_readValue_4 hpl (by omega)).trans lw_0c
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, code_readValue_2 hpl (by omega)]; decide
  have hwin4 : RAMWindow s.pc 4 := hpc ▸ hpl.1.offset (by omega)
  have hmod2 : s.pc.toNat % 2 = 0 := hpc ▸ pc_mod2_zero hpl.2.1 (by omega) hpl.1 (by omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun _ =>
    hpc ▸ code_canReadSpan him (by omega)
  have hmap2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
    hpc ▸ code_canReadSpan him (by omega)
  have hmap2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead (s.pc + 2#64) 2 = true := fun _ => by
    rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact code_canReadSpan him (by omega)
  have hdec := dec_0c m hboard.bare
  let pc' := (cpuAdvance s 4).pc
  let next := setNextPC m pc'
  have hexec : (executeSupported i4).run next =
      .ok (.Retire_Success ()) (writeGpr next 5#5 (s.reg 5#5 &&& s.reg 6#5)) := by
    exact exec_RTYPE next s (hagree.regs.next pc') 6#5 5#5 5#5 .AND
  obtain ⟨m', hret', hb', hag'⟩ :=
    retire_gpr m s hagree hboard 4 i4 5#5 (s.reg 5#5 &&& s.reg 6#5) hexec
  exact ⟨m', stepScalar_base m m' s hagree hboard hmod2 hwin4 hmap4 hmap2a hmap2b
    0x0062f2b3#32 hread4 hnrvc i4 (by simp [ext_decode, hdec]) hret', hb', hag'⟩

private theorem step_5 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (a : Args)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced base s.mem) (him : ImageReadable base canRead)
    (hpc : s.pc = base + 16#64)
    (ha1 : s.reg 11#5 = addr a.out)
    (hfit_o : Fits a.out 8) (hal_o : a.out % 8 = 0)
    (hwin_o : RAMWindow (addr a.out) 8) :
    ∃ m', stepScalar.run m = .ok (some i5) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s i5) := by
  have hread4 : readValue s.mem s.pc 4 = 0x0055b023#32 := by
    rw [hpc]; exact (code_readValue_4 hpl (by omega)).trans lw_10
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, code_readValue_2 hpl (by omega)]; decide
  have hwin4 : RAMWindow s.pc 4 := hpc ▸ hpl.1.offset (by omega)
  have hmod2 : s.pc.toNat % 2 = 0 := hpc ▸ pc_mod2_zero hpl.2.1 (by omega) hpl.1 (by omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun _ =>
    hpc ▸ code_canReadSpan him (by omega)
  have hmap2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
    hpc ▸ code_canReadSpan him (by omega)
  have hmap2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead (s.pc + 2#64) 2 = true := fun _ => by
    rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact code_canReadSpan him (by omega)
  have hdec := dec_10 m hboard.bare
  have hadd : s.reg 11#5 + (0#12 : BitVec 12).signExtend 64 = s.reg 11#5 := by
    rw [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]
  have hea : s.reg 11#5 + (0#12 : BitVec 12).signExtend 64 = addr a.out := by rw [hadd, ha1]
  have hal_a : (s.reg 11#5 + (0#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
    rw [hea]
    simp [addr, Lantern.Reference.addr, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by unfold Fits at hfit_o; omega : a.out < 2 ^ 64), hal_o]
  have hret := retire_store_8 m s hagree hboard 5#5 11#5 0#12 (hea ▸ hwin_o) hal_a
  obtain ⟨m', hret', hb', hag'⟩ := hret
  have hcpu_eq :
      { pc := (cpuAdvance s 4).pc
        regs := s.regs
        mem := fun p =>
          if p = (s.reg 11#5 + (0#12 : BitVec 12).signExtend 64) + 7#64 then (s.reg 5#5).extractLsb' 56 8
          else if p = (s.reg 11#5 + (0#12 : BitVec 12).signExtend 64) + 6#64 then (s.reg 5#5).extractLsb' 48 8
          else if p = (s.reg 11#5 + (0#12 : BitVec 12).signExtend 64) + 5#64 then (s.reg 5#5).extractLsb' 40 8
          else if p = (s.reg 11#5 + (0#12 : BitVec 12).signExtend 64) + 4#64 then (s.reg 5#5).extractLsb' 32 8
          else if p = (s.reg 11#5 + (0#12 : BitVec 12).signExtend 64) + 3#64 then (s.reg 5#5).extractLsb' 24 8
          else if p = (s.reg 11#5 + (0#12 : BitVec 12).signExtend 64) + 2#64 then (s.reg 5#5).extractLsb' 16 8
          else if p = (s.reg 11#5 + (0#12 : BitVec 12).signExtend 64) + 1#64 then (s.reg 5#5).extractLsb' 8 8
          else if p = s.reg 11#5 + (0#12 : BitVec 12).signExtend 64 then (s.reg 5#5).extractLsb' 0 8
          else s.mem p } = cpuStep s i5 := by
    rw [cpuStep_i5]
    dsimp only [cpuAdvance]
    unfold store64Mem
    simp only [hadd]
  rw [hcpu_eq] at hag'
  exact ⟨m', stepScalar_base m m' s hagree hboard hmod2 hwin4 hmap4 hmap2a hmap2b
    0x0055b023#32 hread4 hnrvc i5 (by simp [ext_decode, hdec]) hret', hb', hag'⟩

private theorem step_6 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced base s.mem) (him : ImageReadable base canRead)
    (hpc : s.pc = base + 20#64) :
    ∃ m', stepScalar.run m = .ok (some i6) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s i6) := by
  have hread2 : readValue s.mem s.pc 2 = 0x4501#16 := by
    rw [hpc]; exact (code_readValue_2 hpl (by omega)).trans lh_14
  have hwin2 : RAMWindow s.pc 2 := hpc ▸ hpl.1.offset (by omega)
  have hwin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun _ =>
    hpc ▸ hpl.1.offset (by omega)
  have hmod2 : s.pc.toNat % 2 = 0 := hpc ▸ pc_mod2_zero hpl.2.1 (by omega) hpl.1 (by omega)
  have hmap2 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
    hpc ▸ code_canReadSpan him (by omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun _ =>
    hpc ▸ code_canReadSpan him (by omega)
  have hdec := dec_14 m hboard.bare
  let exp : instruction := .Make_instruction_I (.ITYPE (0#12, zreg, .Regidx 10#5, .ADDI))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported i6).run next = .ok (.ExecuteAs exp) next := by
    dsimp only [executeSupported, executeScalar]
    simp [exp, sign_extend, Sail.BitVec.signExtend, zreg]
  have hexec : (executeSupported exp).run next = .ok (.Retire_Success ()) (writeGpr next 10#5 0#64) := by
    have he := exec_ITYPE next s (hagree.regs.next pc') 0#12 0#5 10#5 .ADDI
    have h0 : s.reg 0#5 = 0#64 := rfl
    have hval : s.reg 0#5 + (0#12 : BitVec 12).signExtend 64 = 0#64 := by rw [h0]; decide
    dsimp only at he
    rw [hval] at he
    exact he
  obtain ⟨m', hret', hb', hag'⟩ := retire_gpr_expanded m s hagree hboard 2 i6 exp 10#5 0#64 hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hmod2 hwin2 hwin4 hmap2 hmap4
    0x4501#16 hread2 (by decide) i6 (by simp [ext_decode_compressed, hdec]) hret', hb', hag'⟩

private theorem step_7 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced base s.mem) (him : ImageReadable base canRead)
    (hpc : s.pc = base + 22#64)
    (hra : (s.reg 1#5).toNat % 2 = 0) :
    ∃ m', stepScalar.run m = .ok (some i7) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s i7) := by
  have hread2 : readValue s.mem s.pc 2 = 0x8082#16 := by
    rw [hpc]; exact (code_readValue_2 hpl (by omega)).trans lh_16
  have hwin2 : RAMWindow s.pc 2 := hpc ▸ hpl.1.offset (by omega)
  have hwin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun h =>
    absurd h (by rw [hpc, pc_align4_false hpl.2.1 (by omega) hpl.1 (by omega)]; decide)
  have hmod2 : s.pc.toNat % 2 = 0 := hpc ▸ pc_mod2_zero hpl.2.1 (by omega) hpl.1 (by omega)
  have hmap2 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
    hpc ▸ code_canReadSpan him (by omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun h =>
    absurd h (by rw [hpc, pc_align4_false hpl.2.1 (by omega) hpl.1 (by omega)]; decide)
  have hdec := dec_16 m hboard.bare
  let exp : instruction := .Make_instruction_J (.JALR (0#12, .Regidx 1#5, zreg))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported i7).run next = .ok (.ExecuteAs exp) next := by
    dsimp only [executeSupported, executeScalar]
    rfl
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ()) (writeGpr (setNextPC next (s.reg 1#5)) 0#5 pc') := by
    exact run_JALR_zero next s (hagree.regs.next pc')
      (hboard.of_system (SystemRegistersAgree.setNextPC m pc')) 1#5 0#5 pc'
      (lookup_setNextPC m pc') hra
  obtain ⟨m', hret', hb', hag'⟩ :=
    retire_jump_expanded m s hagree hboard 2 i7 exp (s.reg 1#5) hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hmod2 hwin2 hwin4 hmap2 hmap4
    0x8082#16 hread2 (by decide) i7 (by simp [ext_decode_compressed, hdec]) hret', hb', hag'⟩

/-! ### Execution Evaluation -/

private theorem eval_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hfix : fixEnv e)
    (hadm : Contract.Admissible (argsList a) (spec.stackBound .riscv64 m a)
      (spec.readable m a) (spec.writable m a) e m) :
    ∃ mf sf evs,
      SailStateRun e.canRead e.sail e.cpu mf sf evs ∧
      Contract.dataBytes e false evs =
        (DataAccess.addresses ⟨false, addr a.validatorIndex, 8⟩).filter
          (fun p => !decide (Contract.stack e p) && !decide (Contract.image e p)) ∧
      Contract.dataBytes e true evs =
        (DataAccess.addresses ⟨true, addr a.out, 8⟩).filter
          (fun p => !decide (Contract.stack e p) && !decide (Contract.image e p)) ∧
      Contract.project e sf evs =
        { status := 0
          after := sf.mem
          reads := Contract.dataBytes e false evs
          writes := Contract.dataBytes e true evs
          calls := []
          effects := []
          stack := 0
          steps := 8 } ∧
      evs.length = 8 ∧
      (∀ p ∈ Contract.dataBytes e false evs, spec.readable m a p) ∧
      (∀ p ∈ Contract.dataBytes e true evs, spec.writable m a p) ∧
      HoldsU64 sf.mem a.out (ref m a) ∧
      (∀ p, ¬spec.writable m a p → sf.mem p = m p) ∧
      Contract.Returned e ⟨mf, sf⟩ := by
  obtain ⟨htext, heoff, hview_eq, hboard_eq, hpl_eq, him_eq, _hexec⟩ := hfix
  obtain ⟨hal_v, hal_o, hfit_v, hfit_o, _hapart⟩ := hent
  have hboard_pair : ScalarBoard e.sail ∧ ∀ p, e.canRead p 1 = true → RAMWindow p 1 :=
    hboard_eq ▸ hadm.board
  have hboard0 : ScalarBoard e.sail := hboard_pair.1
  have hram_win : ∀ p, e.canRead p 1 = true → RAMWindow p 1 := hboard_pair.2
  have hagree0 : StateAgrees e.canRead e.sail e.cpu := hview_eq ▸ hadm.view
  have hpl0 : CodePlaced e.base e.cpu.mem := hpl_eq ▸ hadm.placed
  have him0 : ImageReadable e.base e.canRead := him_eq ▸ hadm.imageRead
  have hpc0 : e.cpu.pc = e.base + 0#64 := by rw [hadm.pc, heoff]
  have ha0 : e.cpu.reg 10#5 = addr a.validatorIndex := by
    simpa [argsList, addr] using hadm.argRegs 0 (by simp [argsList])
  have ha1 : e.cpu.reg 11#5 = addr a.out := by
    simpa [argsList, addr] using hadm.argRegs 1 (by simp [argsList])
  have hperm_v : ∀ j < 8, e.canRead (addr a.validatorIndex + BitVec.ofNat 64 j) 1 = true :=
    fun j hj => hadm.readPerm _ (within_of_add hfit_v hj)
  have hperm_o : ∀ j < 8, e.canRead (addr a.out + BitVec.ofNat 64 j) 1 = true :=
    fun j hj => (hadm.writePerm _ (within_of_add hfit_o hj)).1
  have hwin_v : RAMWindow (addr a.validatorIndex) 8 :=
    ramWindow_8_of_pointwise hram_win a.validatorIndex hfit_v hperm_v
  have hwin_o : RAMWindow (addr a.out) 8 :=
    ramWindow_8_of_pointwise hram_win a.out hfit_o hperm_o
  have hspan_v : canReadSpan e.canRead (addr a.validatorIndex) 8 = true :=
    canReadSpan_of_all (addr a.validatorIndex) 8 hperm_v
  -- Step 0: ld t0, 0(a0)
  obtain ⟨m1, hstep0, hboard1, hagree1⟩ :=
    step_0 e.sail e.cpu e.base a hboard0 hagree0 hpl0 him0 hpc0 ha0 hfit_v hal_v hwin_v hspan_v
  let s1 := cpuStep e.cpu i0
  have hs1_eq : s1 = cpuPut (cpuAdvance e.cpu 4) 5#5 (read64Mem e.cpu.mem (e.cpu.reg 10#5)) :=
    cpuStep_i0 e.cpu
  have hs1_pc : s1.pc = e.base + 4#64 := by
    rw [hs1_eq]; dsimp [cpuPut, cpuAdvance]; rw [hpc0, BitVec.add_assoc]; rfl
  have hs1_mem : s1.mem = e.cpu.mem := by rw [hs1_eq]; rfl
  have hs1_pl : CodePlaced e.base s1.mem := by rw [hs1_mem]; exact hpl0
  -- Step 1: c.li t1, 1
  obtain ⟨m2, hstep1, hboard2, hagree2⟩ := step_1 m1 s1 e.base hboard1 hagree1 hs1_pl him0 hs1_pc
  let s2 := cpuStep s1 i1
  have hs2_eq : s2 = cpuPut (cpuAdvance s1 2) 6#5 1#64 := cpuStep_i1 s1
  have hs2_pc : s2.pc = e.base + 6#64 := by
    rw [hs2_eq]; dsimp [cpuPut, cpuAdvance]; rw [hs1_pc, BitVec.add_assoc]; rfl
  have hs2_mem : s2.mem = s1.mem := by rw [hs2_eq]; rfl
  have hs2_pl : CodePlaced e.base s2.mem := by rw [hs2_mem]; exact hs1_pl
  -- Step 2: c.slli t1, 40
  obtain ⟨m3, hstep2, hboard3, hagree3⟩ := step_2 m2 s2 e.base hboard2 hagree2 hs2_pl him0 hs2_pc
  let s3 := cpuStep s2 i2
  have hs3_eq : s3 = cpuPut (cpuAdvance s2 2) 6#5 (s2.reg 6#5 <<< 40) := cpuStep_i2 s2
  have hs3_pc : s3.pc = e.base + 8#64 := by
    rw [hs3_eq]; dsimp [cpuPut, cpuAdvance]; rw [hs2_pc, BitVec.add_assoc]; rfl
  have hs3_mem : s3.mem = s2.mem := by rw [hs3_eq]; rfl
  have hs3_pl : CodePlaced e.base s3.mem := by rw [hs3_mem]; exact hs2_pl
  -- Step 3: xori t1, t1, -1
  obtain ⟨m4, hstep3, hboard4, hagree4⟩ := step_3 m3 s3 e.base hboard3 hagree3 hs3_pl him0 hs3_pc
  let s4 := cpuStep s3 i3
  have hs4_eq : s4 = cpuPut (cpuAdvance s3 4) 6#5 (s3.reg 6#5 ^^^ 0xffffffffffffffff#64) := cpuStep_i3 s3
  have hs4_pc : s4.pc = e.base + 12#64 := by
    rw [hs4_eq]; dsimp [cpuPut, cpuAdvance]; rw [hs3_pc, BitVec.add_assoc]; rfl
  have hs4_mem : s4.mem = s3.mem := by rw [hs4_eq]; rfl
  have hs4_pl : CodePlaced e.base s4.mem := by rw [hs4_mem]; exact hs3_pl
  -- Step 4: and t0, t0, t1
  obtain ⟨m5, hstep4, hboard5, hagree5⟩ := step_4 m4 s4 e.base hboard4 hagree4 hs4_pl him0 hs4_pc
  let s5 := cpuStep s4 i4
  have hs5_eq : s5 = cpuPut (cpuAdvance s4 4) 5#5 (s4.reg 5#5 &&& s4.reg 6#5) := cpuStep_i4 s4
  have hs5_pc : s5.pc = e.base + 16#64 := by
    rw [hs5_eq]; dsimp [cpuPut, cpuAdvance]; rw [hs4_pc, BitVec.add_assoc]; rfl
  have hs5_mem : s5.mem = s4.mem := by rw [hs5_eq]; rfl
  have hs5_pl : CodePlaced e.base s5.mem := by rw [hs5_mem]; exact hs4_pl
  have hs5_a1 : s5.reg 11#5 = addr a.out := by
    rw [hs5_eq, cpuPut_reg_ne _ (r := 5#5) (r' := 11#5) (by decide) (by decide), cpuAdvance_reg,
      hs4_eq, cpuPut_reg_ne _ (r := 6#5) (r' := 11#5) (by decide) (by decide), cpuAdvance_reg,
      hs3_eq, cpuPut_reg_ne _ (r := 6#5) (r' := 11#5) (by decide) (by decide), cpuAdvance_reg,
      hs2_eq, cpuPut_reg_ne _ (r := 6#5) (r' := 11#5) (by decide) (by decide), cpuAdvance_reg,
      hs1_eq, cpuPut_reg_ne _ (r := 5#5) (r' := 11#5) (by decide) (by decide), cpuAdvance_reg, ha1]
  -- Step 5: sd t0, 0(a1)
  obtain ⟨m6, hstep5, hboard6, hagree6⟩ :=
    step_5 m5 s5 e.base a hboard5 hagree5 hs5_pl him0 hs5_pc hs5_a1 hfit_o hal_o hwin_o
  let s6 := cpuStep s5 i5
  have hs6_eq : s6 = { cpuAdvance s5 4 with mem := store64Mem s5.mem (s5.reg 11#5) (s5.reg 5#5) } :=
    cpuStep_i5 s5
  have hs6_pc : s6.pc = e.base + 20#64 := by
    rw [hs6_eq]; dsimp [cpuAdvance]; rw [hs5_pc, BitVec.add_assoc]; rfl
  have hs6_pl : CodePlaced e.base s6.mem := by
    refine ⟨hpl0.1, hpl0.2.1, fun i hi => ?_⟩
    have hnw : ¬Within a.out 8 (e.base + BitVec.ofNat 64 i) := by
      intro hw
      apply hadm.dataApart _ hw
      unfold Contract.image Within
      rw [htext, bytes0_size]
      have hno := hpl0.1.noWrap
      have hi64 : i < 2 ^ 64 := by omega
      have hnat : (e.base + BitVec.ofNat 64 i).toNat = e.base.toNat + i := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi64, Nat.mod_eq_of_lt (by omega)]
      rw [hnat]
      exact ⟨Nat.le_add_right _ _, by omega⟩
    rw [hs6_eq]; dsimp only
    rw [hs5_a1, store64Mem_outside _ a.out _ _ hfit_o hnw]
    have hmem5 : s5.mem = e.cpu.mem := by rw [hs5_mem, hs4_mem, hs3_mem, hs2_mem, hs1_mem]
    rw [hmem5]
    exact hpl0.2.2 i hi
  -- Step 6: c.li a0, 0
  obtain ⟨m7, hstep6, hboard7, hagree7⟩ := step_6 m6 s6 e.base hboard6 hagree6 hs6_pl him0 hs6_pc
  let s7 := cpuStep s6 i6
  have hs7_eq : s7 = cpuPut (cpuAdvance s6 2) 10#5 0#64 := cpuStep_i6 s6
  have hs7_pc : s7.pc = e.base + 22#64 := by
    rw [hs7_eq]; dsimp [cpuPut, cpuAdvance]; rw [hs6_pc, BitVec.add_assoc]; rfl
  have hs7_mem : s7.mem = s6.mem := by rw [hs7_eq]; rfl
  have hs7_pl : CodePlaced e.base s7.mem := by rw [hs7_mem]; exact hs6_pl
  have hs7_ra : (s7.reg 1#5).toNat % 2 = 0 := by
    have hr1 : s7.reg 1#5 = e.cpu.reg 1#5 := by
      rw [hs7_eq, cpuPut_reg_ne _ (r := 10#5) (r' := 1#5) (by decide) (by decide), cpuAdvance_reg,
        cpuStep_i5_reg,
        hs5_eq, cpuPut_reg_ne _ (r := 5#5) (r' := 1#5) (by decide) (by decide), cpuAdvance_reg,
        hs4_eq, cpuPut_reg_ne _ (r := 6#5) (r' := 1#5) (by decide) (by decide), cpuAdvance_reg,
        hs3_eq, cpuPut_reg_ne _ (r := 6#5) (r' := 1#5) (by decide) (by decide), cpuAdvance_reg,
        hs2_eq, cpuPut_reg_ne _ (r := 6#5) (r' := 1#5) (by decide) (by decide), cpuAdvance_reg,
        hs1_eq, cpuPut_reg_ne _ (r := 5#5) (r' := 1#5) (by decide) (by decide), cpuAdvance_reg]
    rw [hr1]
    exact hadm.raEven
  -- Step 7: c.jr ra
  obtain ⟨m8, hstep7, _hboard8, hagree8⟩ :=
    step_7 m7 s7 e.base hboard7 hagree7 hs7_pl him0 hs7_pc hs7_ra
  let s8 := cpuStep s7 i7
  have hs8_eq : s8 = { s7 with pc := s7.reg 1#5 } := cpuStep_i7 s7
  let evs : List Event :=
    [ { pc := e.cpu.pc, sp := e.cpu.reg 2, accesses := instrAccess e.cpu i0, target := none },
      { pc := s1.pc, sp := s1.reg 2, accesses := instrAccess s1 i1, target := none },
      { pc := s2.pc, sp := s2.reg 2, accesses := instrAccess s2 i2, target := none },
      { pc := s3.pc, sp := s3.reg 2, accesses := instrAccess s3 i3, target := none },
      { pc := s4.pc, sp := s4.reg 2, accesses := instrAccess s4 i4, target := none },
      { pc := s5.pc, sp := s5.reg 2, accesses := instrAccess s5 i5, target := none },
      { pc := s6.pc, sp := s6.reg 2, accesses := instrAccess s6 i6, target := none },
      { pc := s7.pc, sp := s7.reg 2, accesses := instrAccess s7 i7, target := none } ]
  have hrun : SailStateRun e.canRead e.sail e.cpu m8 s8 evs := by
    exact SailStateRun.step rfl hstep0 hagree1
      (SailStateRun.step rfl hstep1 hagree2
      (SailStateRun.step rfl hstep2 hagree3
      (SailStateRun.step rfl hstep3 hagree4
      (SailStateRun.step rfl hstep4 hagree5
      (SailStateRun.step rfl hstep5 hagree6
      (SailStateRun.step rfl hstep6 hagree7
      (SailStateRun.ret rfl hstep7 hagree8)))))))
  have hs5_t0 : s5.reg 5#5 = BitVec.ofNat 64 (ref m a) := by
    have ht0 : s5.reg 5#5 =
        read64Mem e.cpu.mem (addr a.validatorIndex) &&& ((1#64 <<< 40) ^^^ 0xffffffffffffffff#64) := by
      have h1_t0 : s1.reg 5#5 = read64Mem e.cpu.mem (addr a.validatorIndex) := by
        rw [hs1_eq, cpuPut_reg_eq _ (r := 5#5) (by decide), ha0]
      have h2_t0 : s2.reg 5#5 = s1.reg 5#5 := by
        rw [hs2_eq, cpuPut_reg_ne _ (r := 6#5) (r' := 5#5) (by decide) (by decide), cpuAdvance_reg]
      have h3_t0 : s3.reg 5#5 = s2.reg 5#5 := by
        rw [hs3_eq, cpuPut_reg_ne _ (r := 6#5) (r' := 5#5) (by decide) (by decide), cpuAdvance_reg]
      have h4_t0 : s4.reg 5#5 = s3.reg 5#5 := by
        rw [hs4_eq, cpuPut_reg_ne _ (r := 6#5) (r' := 5#5) (by decide) (by decide), cpuAdvance_reg]
      have h2_t1 : s2.reg 6#5 = 1#64 := by
        rw [hs2_eq, cpuPut_reg_eq _ (r := 6#5) (by decide)]
      have h3_t1 : s3.reg 6#5 = 1#64 <<< 40 := by
        rw [hs3_eq, cpuPut_reg_eq _ (r := 6#5) (by decide), h2_t1]
      have h4_t1 : s4.reg 6#5 = (1#64 <<< 40) ^^^ 0xffffffffffffffff#64 := by
        rw [hs4_eq, cpuPut_reg_eq _ (r := 6#5) (by decide), h3_t1]
      rw [hs5_eq, cpuPut_reg_eq _ (r := 5#5) (by decide), h4_t0, h3_t0, h2_t0, h1_t0, h4_t1]
    have hread : read64Mem e.cpu.mem (addr a.validatorIndex) = BitVec.ofNat 64 (u64At m a.validatorIndex) := by
      apply BitVec.eq_of_toNat_eq
      rw [read64Mem_toNat_u64At _ a.validatorIndex hfit_v, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (u64At_lt m a.validatorIndex)]
      congr 1; funext p; exact hadm.memory p
    rw [ht0, hread]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (ref_lt m a), ref_eq_clear40]
    have hmask : ((1#64 <<< 40) ^^^ 0xffffffffffffffff#64) = ~~~(1#64 <<< 40) := by decide
    rw [hmask]
  have hs8_mem : s8.mem = store64Mem e.cpu.mem (addr a.out) (BitVec.ofNat 64 (ref m a)) := by
    have h5m : s5.mem = e.cpu.mem := by rw [hs5_mem, hs4_mem, hs3_mem, hs2_mem, hs1_mem]
    have h7m : s7.mem = s6.mem := by rw [hs7_eq]; rfl
    rw [hs8_eq]; dsimp only; rw [h7m, hs6_eq]; dsimp only; rw [h5m, hs5_a1, hs5_t0]
  have hholds : HoldsU64 s8.mem a.out (ref m a) := by
    refine ⟨ref_lt m a, ?_⟩
    rw [hs8_mem, u64At_store64Mem _ a.out _ hfit_o, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (ref_lt m a)]
  have hout : ∀ p, ¬spec.writable m a p → s8.mem p = m p := by
    intro p hnw
    rw [hs8_mem, store64Mem_outside _ a.out _ p hfit_o hnw]
    exact hadm.memory p
  have hret : Contract.Returned e ⟨m8, s8⟩ := by
    refine ⟨?_, ?_⟩
    · change s8.reg 1#5 = e.cpu.reg 1#5
      rw [cpuStep_i7_reg, hs7_eq, cpuPut_reg_ne _ (r := 10#5) (r' := 1#5) (by decide) (by decide),
        cpuAdvance_reg, cpuStep_i5_reg,
        hs5_eq, cpuPut_reg_ne _ (r := 5#5) (r' := 1#5) (by decide) (by decide), cpuAdvance_reg,
        hs4_eq, cpuPut_reg_ne _ (r := 6#5) (r' := 1#5) (by decide) (by decide), cpuAdvance_reg,
        hs3_eq, cpuPut_reg_ne _ (r := 6#5) (r' := 1#5) (by decide) (by decide), cpuAdvance_reg,
        hs2_eq, cpuPut_reg_ne _ (r := 6#5) (r' := 1#5) (by decide) (by decide), cpuAdvance_reg,
        hs1_eq, cpuPut_reg_ne _ (r := 5#5) (r' := 1#5) (by decide) (by decide), cpuAdvance_reg]
    · intro r hr
      have hr_mem : r ∈ lp64dPreservedRegs := hr
      have hdisj : r ≠ 0 ∧ r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 10 ∧ r < 32 := by
        simp [lp64dPreservedRegs] at hr_mem
        rcases hr_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          decide
      have hne_val : ∀ k : Nat, k < 32 → r ≠ k → BitVec.ofNat 5 r ≠ BitVec.ofNat 5 k := by
        intro k hk hne heq
        have ht := congrArg BitVec.toNat heq
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdisj.2.2.2.2, Nat.mod_eq_of_lt hk] at ht
        exact hne ht
      have hne0 : BitVec.ofNat 5 r ≠ 0 := hne_val 0 (by omega) hdisj.1
      have hne5 : BitVec.ofNat 5 r ≠ 5#5 := hne_val 5 (by omega) hdisj.2.1
      have hne6 : BitVec.ofNat 5 r ≠ 6#5 := hne_val 6 (by omega) hdisj.2.2.1
      have hne10 : BitVec.ofNat 5 r ≠ 10#5 := hne_val 10 (by omega) hdisj.2.2.2.1
      change s8.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)
      rw [cpuStep_i7_reg, hs7_eq, cpuPut_reg_ne _ hne0 hne10, cpuAdvance_reg, cpuStep_i5_reg,
        hs5_eq, cpuPut_reg_ne _ hne0 hne5, cpuAdvance_reg,
        hs4_eq, cpuPut_reg_ne _ hne0 hne6, cpuAdvance_reg,
        hs3_eq, cpuPut_reg_ne _ hne0 hne6, cpuAdvance_reg,
        hs2_eq, cpuPut_reg_ne _ hne0 hne6, cpuAdvance_reg,
        hs1_eq, cpuPut_reg_ne _ hne0 hne5, cpuAdvance_reg]
  have hev_r : Contract.dataBytes e false evs =
      (DataAccess.addresses ⟨false, addr a.validatorIndex, 8⟩).filter
        (fun p => !decide (Contract.stack e p) && !decide (Contract.image e p)) := by
    unfold Contract.dataBytes
    dsimp only [evs]
    rw [instrAccess_i0, instrAccess_i1, instrAccess_i2, instrAccess_i3,
      instrAccess_i4, instrAccess_i5, instrAccess_i6, instrAccess_i7, ha0]
    simp only [List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append,
      List.append_nil, List.filter_cons, List.filter_nil]
    rfl
  have hev_w : Contract.dataBytes e true evs =
      (DataAccess.addresses ⟨true, addr a.out, 8⟩).filter
        (fun p => !decide (Contract.stack e p) && !decide (Contract.image e p)) := by
    unfold Contract.dataBytes
    dsimp only [evs]
    rw [instrAccess_i0, instrAccess_i1, instrAccess_i2, instrAccess_i3,
      instrAccess_i4, instrAccess_i5, instrAccess_i6, instrAccess_i7, hs5_a1]
    simp only [List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append,
      List.append_nil, List.filter_cons, List.filter_nil]
    rfl
  have hcalls : Contract.calls e evs = [] := by
    unfold Contract.calls
    dsimp only [evs]
    simp only [List.filterMap_cons, List.filterMap_nil, Option.map_none]
  have hstk : Contract.stackUse e evs = 0 := by
    apply stackUse_eq_zero_of_sp
    intro ev hev
    have hsp1 : s1.reg 2 = e.cpu.reg 2 := by
      rw [hs1_eq, cpuPut_reg_ne _ (r := 5#5) (r' := 2) (by decide) (by decide), cpuAdvance_reg]
    have hsp2 : s2.reg 2 = s1.reg 2 := by
      rw [hs2_eq, cpuPut_reg_ne _ (r := 6#5) (r' := 2) (by decide) (by decide), cpuAdvance_reg]
    have hsp3 : s3.reg 2 = s2.reg 2 := by
      rw [hs3_eq, cpuPut_reg_ne _ (r := 6#5) (r' := 2) (by decide) (by decide), cpuAdvance_reg]
    have hsp4 : s4.reg 2 = s3.reg 2 := by
      rw [hs4_eq, cpuPut_reg_ne _ (r := 6#5) (r' := 2) (by decide) (by decide), cpuAdvance_reg]
    have hsp5 : s5.reg 2 = s4.reg 2 := by
      rw [hs5_eq, cpuPut_reg_ne _ (r := 5#5) (r' := 2) (by decide) (by decide), cpuAdvance_reg]
    have hsp6 : s6.reg 2 = s5.reg 2 := cpuStep_i5_reg s5 2
    have hsp7 : s7.reg 2 = s6.reg 2 := by
      rw [hs7_eq, cpuPut_reg_ne _ (r := 10#5) (r' := 2) (by decide) (by decide), cpuAdvance_reg]
    simp only [evs, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rfl
    · exact hsp1
    · exact hsp2.trans hsp1
    · exact hsp3.trans (hsp2.trans hsp1)
    · exact hsp4.trans (hsp3.trans (hsp2.trans hsp1))
    · exact hsp5.trans (hsp4.trans (hsp3.trans (hsp2.trans hsp1)))
    · exact hsp6.trans (hsp5.trans (hsp4.trans (hsp3.trans (hsp2.trans hsp1))))
    · exact hsp7.trans (hsp6.trans (hsp5.trans (hsp4.trans (hsp3.trans (hsp2.trans hsp1)))))
  have hs8_a0 : s8.reg 10 = 0#64 := by
    change s8.reg 10#5 = 0#64
    rw [cpuStep_i7_reg, hs7_eq, cpuPut_reg_eq _ (r := 10#5) (by decide)]
  have hlen_evs : evs.length = 8 := by
    dsimp only [evs]
    simp only [List.length_cons, List.length_nil]
  have hproj : Contract.project e s8 evs =
      { status := 0
        after := s8.mem
        reads := Contract.dataBytes e false evs
        writes := Contract.dataBytes e true evs
        calls := []
        effects := []
        stack := 0
        steps := 8 } := by
    unfold Contract.project
    rw [hs8_a0, hcalls, hstk, hlen_evs, show (0#64 : BitVec 64).toNat = 0 from rfl]
  refine ⟨m8, s8, evs, hrun, hev_r, hev_w, hproj, hlen_evs, ?_, ?_, hholds, hout, hret⟩
  · intro p hp
    rw [hev_r] at hp
    simp only [List.mem_filter, DataAccess.addresses, List.mem_map, List.mem_range,
      Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hp
    rcases hp.1 with ⟨j, hj, rfl⟩
    exact within_of_add hfit_v hj
  · intro p hp
    rw [hev_w] at hp
    simp only [List.mem_filter, DataAccess.addresses, List.mem_map, List.mem_range,
      Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hp
    rcases hp.1 with ⟨j, hj, rfl⟩
    exact within_of_add hfit_o hj

theorem equal : spec.Equal .riscv64 stepBound machine := by
  intro e m a hent ⟨hfix, hadm⟩
  obtain ⟨mf, sf, evs, hrun, _hr, _hw, hproj, _hlen, hr_ok, hw_ok, hholds, hout, hret⟩ :=
    eval_fn e m a hent hfix hadm
  have hexec : SailStateRun e.canRead e.sail e.cpu mf sf evs := hrun
  refine ⟨⟨⟨mf, sf⟩, Contract.project e sf evs, ⟨evs, hfix.2.2.2.2.2.2 ▸ hexec, rfl⟩⟩, ?_⟩
  intro f' run' ⟨evs', hrun', hproj'⟩
  have hrun'' : SailStateRun e.canRead e.sail e.cpu f'.sail f'.cpu evs' := hfix.2.2.2.2.2.2 ▸ hrun'
  obtain ⟨hm_eq, hs_eq, rfl⟩ := ssr_unique hrun hrun''
  have hf_eq : f' = ⟨mf, sf⟩ := by
    cases f'
    dsimp at hm_eq hs_eq
    subst hm_eq; subst hs_eq
    rfl
  subst hf_eq
  rw [hproj', hproj]
  refine ⟨?_, hret⟩
  refine
    { result := ⟨rfl, hholds⟩
      writes := fun p hp => Or.inl (hw_ok p hp)
      reads := fun p hp => Or.inl (hr_ok p hp)
      unchanged := fun p hnw _ _ => hout p hnw
      rollback := fun hnz => by simp at hnz
      noFailedEffects := fun hnz => by simp at hnz
      calls := fun c hc => by nomatch hc
      stack := by dsimp [spec, stackBound]; simp
      steps := by simp [stepBound]
      effects := rfl }

private theorem filter_pred_eq (e₁ e₂ : Env)
    (hbase : e₁.base = e₂.base) (htext : e₁.textBytes = e₂.textBytes)
    (hsp : e₁.cpu.reg 2 = e₂.cpu.reg 2) (hb : e₁.bound = e₂.bound) :
    (fun p => !decide (Contract.stack e₁ p) && !decide (Contract.image e₁ p)) =
    (fun p => !decide (Contract.stack e₂ p) && !decide (Contract.image e₂ p)) := by
  funext p
  have hs : decide (Contract.stack e₁ p) = decide (Contract.stack e₂ p) := by
    simp only [decide_eq_decide]; unfold Contract.stack; rw [hsp, hb]
  have hi : decide (Contract.image e₁ p) = decide (Contract.image e₂ p) := by
    simp only [decide_eq_decide]; unfold Contract.image; rw [hbase, htext]
  rw [hs, hi]

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hent1 hent2 ⟨hfix1, hadm1⟩ ⟨hfix2, hadm2⟩
    hpub _hagree hex1 hex2
  obtain ⟨mf1, sf1, evs1, hrun1, hr1, hw1, hproj1, _, _, _, _, _, _⟩ :=
    eval_fn e₁ m₁ a hent1 hfix1 hadm1
  obtain ⟨mf2, sf2, evs2, hrun2, hr2, hw2, hproj2, _, _, _, _, _, _⟩ :=
    eval_fn e₂ m₂ a hent2 hfix2 hadm2
  rcases hex1 with ⟨evs1', h1', rfl⟩
  rcases hex2 with ⟨evs2', h2', rfl⟩
  have h1'' : SailStateRun e₁.canRead e₁.sail e₁.cpu f₁.sail f₁.cpu evs1' := hfix1.2.2.2.2.2.2 ▸ h1'
  have h2'' : SailStateRun e₂.canRead e₂.sail e₂.cpu f₂.sail f₂.cpu evs2' := hfix2.2.2.2.2.2.2 ▸ h2'
  obtain ⟨hm1_eq, hs1_eq, rfl⟩ := ssr_unique hrun1 h1''
  obtain ⟨hm2_eq, hs2_eq, rfl⟩ := ssr_unique hrun2 h2''
  have hf1_eq : f₁ = ⟨mf1, sf1⟩ := by
    cases f₁; dsimp at hm1_eq hs1_eq; subst hm1_eq; subst hs1_eq; rfl
  have hf2_eq : f₂ = ⟨mf2, sf2⟩ := by
    cases f₂; dsimp at hm2_eq hs2_eq; subst hm2_eq; subst hs2_eq; rfl
  subst hf1_eq; subst hf2_eq
  obtain ⟨hbase, htext, _heoff, hb_eq, _hpc_eq, _hra_eq, hsp_eq, _⟩ := hpub
  have hpred_eq := filter_pred_eq e₁ e₂ hbase htext hsp_eq hb_eq
  rw [hproj1, hproj2]
  refine ⟨?_, ?_, rfl, rfl, rfl⟩
  · rw [hr1, hr2, hpred_eq]
  · rw [hw1, hw2, hpred_eq]

section Witness

private def nvBase : Addr := 0x80001000#64
private def nvArgs : Args := ⟨0x80002000, 0x80002010⟩
private def nvSp : Addr := 0x80003000#64
private def nvRa : Addr := 0x80004000#64

private def nvCanRead (p : Addr) (n : Nat) : Bool :=
  (List.range n).all fun i =>
    let q := (p + BitVec.ofNat 64 i).toNat
    (0x80001000 ≤ q && q < 0x80001018) ||
    (0x80002000 ≤ q && q < 0x80002008) ||
    (0x80002010 ≤ q && q < 0x80002018)

private def nvCanWrite (p : Addr) (n : Nat) : Bool :=
  (List.range n).all fun i =>
    let q := (p + BitVec.ofNat 64 i).toNat
    (0x80002010 ≤ q && q < 0x80002018)

private def nvInitMem : Lantern.Reference.Memory := fun p =>
  if 0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001018 then linkedByte (p.toNat - 0x80001000)
  else 0#8

private def nvCPU : CPU :=
  { pc := nvBase
    regs := fun r =>
      if r = 1#5 then nvRa
      else if r = 2#5 then nvSp
      else if r = 10#5 then addr nvArgs.validatorIndex
      else if r = 11#5 then addr nvArgs.out
      else 0#64
    mem := nvInitMem }

private def nvAddrs : List Nat :=
  (List.range 24).map (0x80001000 + ·) ++
  (List.range 8).map (0x80002000 + ·) ++
  (List.range 8).map (0x80002010 + ·)

private def nvSailMem : Std.ExtHashMap Nat (BitVec 8) :=
  Std.ExtHashMap.ofList (nvAddrs.map fun q => (q, nvInitMem (BitVec.ofNat 64 q)))

private def nvSail : SailMachine :=
  scalarStateInit nvCPU.pc nvCPU.reg nvSailMem

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  let e : Env :=
    { sail := nvSail
      cpu := nvCPU
      base := nvBase
      textBytes := bytes0.size
      entryOffset := 0
      bound := 0
      calleeName := fun _ => ""
      view := StateAgrees nvCanRead nvSail nvCPU
      board := ScalarBoard nvSail ∧ ∀ p, nvCanRead p 1 = true → RAMWindow p 1
      placed := CodePlaced nvBase nvCPU.mem
      imageRead := ImageReadable nvBase nvCanRead
      canRead := nvCanRead
      canWrite := nvCanWrite
      execRun := SailStateRun nvCanRead }
  have hnodup : nvAddrs.Pairwise (fun a b => (a == b) = false) := by decide
  have hram : RAMAgrees nvCanRead nvCPU.mem nvSail := by
    intro p hp
    have hp' : (0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001018) ∨
               (0x80002000 ≤ p.toNat ∧ p.toNat < 0x80002008) ∨
               (0x80002010 ≤ p.toNat ∧ p.toNat < 0x80002018) := by
      simpa [nvCanRead, BitVec.add_zero, Nat.mod_eq_of_lt p.isLt, or_assoc] using hp
    have hmem_in : p.toNat ∈ nvAddrs := by
      simp only [nvAddrs, List.mem_append, List.mem_map, List.mem_range]
      rcases hp' with h | h | h
      · left; left; exact ⟨p.toNat - 0x80001000, by omega, by omega⟩
      · left; right; exact ⟨p.toNat - 0x80002000, by omega, by omega⟩
      · right; exact ⟨p.toNat - 0x80002010, by omega, by omega⟩
    have hkv : (p.toNat, nvInitMem p) ∈ nvAddrs.map fun q => (q, nvInitMem (BitVec.ofNat 64 q)) :=
      List.mem_map.mpr ⟨p.toNat, hmem_in, by simp⟩
    have hpair : (nvAddrs.map fun q => (q, nvInitMem (BitVec.ofNat 64 q))).Pairwise
        (fun a b => (a.1 == b.1) = false) := by
      rw [List.pairwise_map]; exact hnodup
    change (nvSailMem)[p.toNat]? = some (nvCPU.mem p)
    exact Std.ExtHashMap.getElem?_ofList_of_mem (beq_self_eq_true p.toNat) hpair hkv
  have hview : StateAgrees nvCanRead nvSail nvCPU :=
    ⟨scalarStateInit_regsAgree nvCPU nvSailMem, hram⟩
  have hboard : ScalarBoard nvSail ∧ ∀ p, nvCanRead p 1 = true → RAMWindow p 1 := by
    refine ⟨scalarStateInit_board nvCPU.pc nvCPU.reg nvSailMem, fun p hp => ?_⟩
    have hp' : (0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001018) ∨
               (0x80002000 ≤ p.toNat ∧ p.toNat < 0x80002008) ∨
               (0x80002010 ≤ p.toNat ∧ p.toNat < 0x80002018) := by
      simpa [nvCanRead, BitVec.add_zero, Nat.mod_eq_of_lt p.isLt, or_assoc] using hp
    rcases hp' with h | h | h <;> exact ⟨by omega, by omega⟩
  have hpl : CodePlaced nvBase nvCPU.mem := by
    refine ⟨⟨by decide, by decide⟩, by decide, fun i hi => ?_⟩
    have hnat : (nvBase + BitVec.ofNat 64 i).toNat = 0x80001000 + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, show nvBase.toNat = 0x80001000 from rfl,
        Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
    have hcond : 0x80001000 ≤ 0x80001000 + i ∧ 0x80001000 + i < 0x80001018 := by omega
    dsimp only [nvCPU, nvInitMem]
    rw [hnat, ite_eq_left hcond, Nat.add_sub_cancel_left]
  have him : ImageReadable nvBase nvCanRead := by
    intro i hi
    have hnat : (nvBase + BitVec.ofNat 64 i).toNat = 0x80001000 + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, show nvBase.toNat = 0x80001000 from rfl,
        Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
    dsimp only [nvCanRead]
    rw [show List.range 1 = [0] from rfl]
    simp only [List.all_cons, List.all_nil, Bool.and_true, BitVec.add_zero, hnat,
      Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    left; left; omega
  refine ⟨e, nvInitMem, nvArgs, ?_, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
  · refine ⟨by decide, by decide, by unfold Fits nvArgs; decide, by unfold Fits nvArgs; decide,
      by unfold Apart nvArgs; left; decide⟩
  · refine
      { board := hboard
        view := hview
        placed := hpl
        imageRead := him
        memory := fun _ => rfl
        pc := rfl
        argCount := by decide
        argRegs := fun i hi => by
          have hi2 : i < 2 := hi
          rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> rfl
        argFit := fun x hx => by
          simp [argsList, nvArgs] at hx
          rcases hx with rfl | rfl <;> decide
        spAligned := by decide
        stackBound := rfl
        stackRAM := ⟨by decide, by decide⟩
        raEven := by decide
        stackApart := fun p hp => by simp [Contract.stack, e, nvCPU, CPU.reg, nvSp] at hp; omega
        dataApart := fun p hw hc => by
          change 0x80002010 ≤ p.toNat ∧ p.toNat < 0x80002018 at hw
          unfold Contract.image Within at hc
          dsimp only [e, nvBase] at hc
          rw [bytes0_size] at hc
          have hb : (0x80001000#64 : BitVec 64).toNat = 0x80001000 := rfl
          rw [hb] at hc
          omega
        stackPerm := fun p hp => by simp [Contract.stack, e, nvCPU, CPU.reg, nvSp] at hp; omega
        readPerm := fun p hp => by
          change 0x80002000 ≤ p.toNat ∧ p.toNat < 0x80002008 at hp
          simp [e, nvCanRead, Nat.mod_eq_of_lt p.isLt, hp]
        writePerm := fun p hp => by
          change 0x80002010 ≤ p.toNat ∧ p.toNat < 0x80002018 at hp
          refine ⟨by simp [e, nvCanRead, Nat.mod_eq_of_lt p.isLt, hp],
            by simp [e, nvCanWrite, Nat.mod_eq_of_lt p.isLt, hp]⟩ }

end Witness

end Lantern.Proofs.RISCV64.lantern_convert_validator_index_to_builder_index

namespace Lantern.RISCV64.lantern_convert_validator_index_to_builder_index

abbrev machine : Lantern.Contract.Machine Lantern.Reference.ConvertValidatorIndexToBuilderIndex.Args :=
  Lantern.Proofs.RISCV64.lantern_convert_validator_index_to_builder_index.machine

abbrev stepBound : Lantern.Reference.Memory → Lantern.Reference.ConvertValidatorIndexToBuilderIndex.Args → Nat :=
  Lantern.Proofs.RISCV64.lantern_convert_validator_index_to_builder_index.stepBound

theorem equal : Lantern.Reference.ConvertValidatorIndexToBuilderIndex.spec.Equal .riscv64 stepBound machine :=
  Lantern.Proofs.RISCV64.lantern_convert_validator_index_to_builder_index.equal

theorem publicTrace : Lantern.Reference.ConvertValidatorIndexToBuilderIndex.spec.PublicTrace machine :=
  Lantern.Proofs.RISCV64.lantern_convert_validator_index_to_builder_index.publicTrace

theorem nonVacuity :
    ∃ e m a, Lantern.Reference.ConvertValidatorIndexToBuilderIndex.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.RISCV64.lantern_convert_validator_index_to_builder_index.nonVacuity

end Lantern.RISCV64.lantern_convert_validator_index_to_builder_index
end
