import LanternProofs.RISCV64.lantern_can_builder_cover_bid.Environment

/-! A concrete minimal entry and memory for the full declared ABI. The finite
Sail RAM is initialized symbolically, so checking the witness does not
evaluate the entire memory map. -/

namespace Lantern.Proofs.RISCV64.lantern_can_builder_cover_bid

open Lantern.Models Lantern.Models.RISCV64
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem
open Lantern.Reference (Memory Address Within Fits addr)
open Lantern.Reference.CanBuilderCoverBid
open Lantern.Reference.CanBuilderCoverBid (Args spec)

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

private def wArgs : AbiArgs :=
  { preset := .minimal, state := 0x80020000, builderIndex := 0x80030000,
    bidAmount := 0x80040000, out := 0x80050000, stateBytes := 0x3948 }

private def wPlace : Placement :=
  ⟨0x80001000#64, 0x80001000#64 + 0x1000#64, 1#20, 0xfa8#12⟩

private def wRefMem (q : Addr) : BitVec 8 :=
  let i := q.toNat
  if 0x80001000 ≤ i ∧ i < 0x80001000 + (objectBytes .minimal).size then
    linkedByte .minimal wPlace.upperImmediate wPlace.lowerImmediate (i - 0x80001000)
  else if 0x80002000 ≤ i ∧ i < 0x80002000 + CalleeTrace.presetTextBytes .minimal then
    CalleeTrace.linkedByte .minimal (i - 0x80002000)
  else if i = wArgs.state ∨ i = wArgs.state + buildersOffset .minimal ∨
      i = wArgs.state + 0x2d18 ∨ i = wArgs.state + beaconStateMinBytes .minimal then 0x48#8
  else if i = wArgs.state + 1 ∨ i = wArgs.state + buildersOffset .minimal + 1 ∨
      i = wArgs.state + 0x2d18 + 1 ∨ i = wArgs.state + beaconStateMinBytes .minimal + 1 then 0x39#8
  else 0#8

private def fillRam : Nat → Std.ExtHashMap Nat (BitVec 8)
  | 0 => ∅
  | k + 1 =>
      (fillRam k).insert (0x80000000 + k) (wRefMem (addr (0x80000000 + k)))

private theorem fillRam_get (n q : Nat) (hlo : 0x80000000 ≤ q) (hhi : q < 0x80000000 + n) :
    (fillRam n).get? q = some (wRefMem (addr q)) := by
  induction n with
  | zero => omega
  | succ k ih =>
    rw [fillRam]
    change ((fillRam k).insert (0x80000000 + k) (wRefMem (addr (0x80000000 + k))))[q]? = _
    rw [Std.ExtHashMap.getElem?_insert]
    by_cases hq : 0x80000000 + k = q
    · simp [hq]
    · have hno : (0x80000000 + k == q) = false :=
        Bool.eq_false_iff.mpr (fun ht => hq (beq_iff_eq.mp ht))
      simp only [hno, Bool.false_eq_true, ite_false]
      exact ih (by omega)

attribute [irreducible] fillRam

private def wReg (r : Reg) : Addr :=
  if r = 1#5 then 0x80003000#64
  else if r = 2#5 then 0x80070000#64
  else if r = 10#5 then addr wArgs.state
  else if r = 11#5 then addr wArgs.builderIndex
  else if r = 12#5 then addr wArgs.bidAmount
  else if r = 13#5 then addr wArgs.out
  else 0#64

private def wCpu : CPU := ⟨wPlace.caller, wReg, wRefMem⟩
@[irreducible] private def wSail : SailMachine := scalarStateInit wCpu.pc wCpu.reg (fillRam 0x80000000)
private def wEnv : Env := callerEnv .minimal wPlace wSail wCpu

private theorem wPlaceValid : wPlace.Valid .minimal := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_⟩
  unfold Placement.CallReach
  decide +kernel

private theorem wCode : codeMem wPlace .minimal wCpu := by
  refine ⟨?_, wPlaceValid.2.1, wPlaceValid.2.2.2.1, ?_⟩
  · intro i hi
    change wRefMem (wPlace.caller + addr i) = _
    have size : (objectBytes .minimal).size = 272 := by decide
    rw [size] at hi
    have haddr : (wPlace.caller + addr i).toNat = 0x80001000 + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega)]
      change (0x80001000 + i) % 2 ^ 64 = _
      exact Nat.mod_eq_of_lt (by omega)
    unfold wRefMem
    simp only [haddr, size, show 0x80001000 ≤ 0x80001000 + i by omega,
      show 0x80001000 + i < 0x80001000 + 272 by omega, and_self, ite_true, Nat.add_sub_cancel_left]
  · intro i hi
    change wRefMem (wPlace.callee + addr i) = _
    have size : CalleeTrace.presetTextBytes .minimal = 114 := by decide
    have callerSize : (objectBytes .minimal).size = 272 := by decide
    rw [size] at hi
    have haddr : (wPlace.callee + addr i).toNat = 0x80002000 + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega)]
      change (0x80002000 + i) % 2 ^ 64 = _
      exact Nat.mod_eq_of_lt (by omega)
    unfold wRefMem
    simp only [haddr, callerSize, size, show ¬(0x80001000 ≤ 0x80002000 + i ∧ 0x80002000 + i < 0x80001000 + 272) by omega,
      show 0x80002000 ≤ 0x80002000 + i by omega, show 0x80002000 + i < 0x80002000 + 114 by omega,
      and_self, ite_true, ite_false, Nat.add_sub_cancel_left]

private theorem wEntry : abiSpec.entry wRefMem wArgs := by
  change abiEntry wRefMem wArgs
  unfold abiEntry StateLayout
  simp only [Fits, Lantern.Reference.Apart]
  simp only [wArgs]
  refine ⟨by decide, ?_, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide⟩
  refine ⟨by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

private theorem wFits (q : Addr) (h : Within wArgs.state wArgs.stateBytes q) :
    RAMWindow q 1 ∧ ¬stack wEnv q := by
  change 0x80020000 ≤ q.toNat ∧ q.toNat < 0x80020000 + 0x3948 at h
  change RAMWindow q 1 ∧ ¬(0x80070000 - 112 ≤ q.toNat ∧ q.toNat < 0x80070000)
  exact ⟨⟨by omega, by omega⟩, by omega⟩

theorem fullWitness : ∃ (e : Env) (m : Memory) (a : AbiArgs),
    abiSpec.entry m a ∧ machine.admissible e m a.toArgs ∧
      ∀ q, Within a.state a.stateBytes q → e.canRead q 1 = true ∧ ¬stack e q := by
  refine ⟨wEnv, wRefMem, wArgs, wEntry, ⟨wPlace, rfl, wPlaceValid, ?_, ?_, ?_⟩, ?_⟩
  · have hb : ScalarBoard wSail := by rw [wSail]; exact scalarStateInit_board _ _ _
    refine ⟨hb, ?_, wCode, ?_, fun _ => rfl, rfl, by decide, ?_,
      ?_, by decide, rfl, by decide, by decide, ?_, ?_, ?_, ?_, ?_⟩
    · change StateAgrees ramWindowPred wSail wCpu
      rw [wSail]
      refine ⟨scalarStateInit_regsAgree _ _, ?_⟩
      intro q hq
      have hr : RAMWindow q 1 := of_decide_eq_true hq
      change (fillRam 0x80000000).get? q.toNat = some (wRefMem q)
      have hg := fillRam_get 0x80000000 q.toNat hr.1 (by have := hr.2; omega)
      simpa only [addr, BitVec.ofNat_toNat, BitVec.setWidth_eq] using hg
    · intro q hq
      have hr := wPlaceValid.1
      unfold Within at hq
      exact decide_eq_true ⟨Nat.le_trans hr.1 hq.1, by have := hr.2; omega⟩
    · intro i hi
      change i < 4 at hi
      interval_cases i <;> rfl
    · intro x hx
      change x ∈ [0x80020000, 0x80030000, 0x80040000, 0x80050000] at hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> decide
    · intro q hq
      change 0x80070000 - 112 ≤ q.toNat ∧ q.toNat < 0x80070000 at hq
      have hf : fetchBytes .minimal = 274 := by decide
      have hb := footprint_readable (p := q) wEntry
      refine ⟨?_, ?_, ?_⟩
      · change ¬Within 0x80001000 (fetchBytes .minimal) q
        rw [hf]
        unfold Within
        omega
      · intro hr
        rcases hb hr with ho | ho | ho
        · exact (wFits q ho).2 hq
        · change Within 0x80030000 8 q at ho
          unfold Within at ho
          omega
        · change Within 0x80040000 8 q at ho
          unfold Within at ho
          omega
      · change ¬Within 0x80050000 8 q
        unfold Within
        omega
    · intro q hq
      change Within 0x80050000 8 q at hq
      change ¬Within 0x80001000 (fetchBytes .minimal) q
      have hf : fetchBytes .minimal = 274 := by decide
      rw [hf]
      unfold Within at hq ⊢
      omega
    · intro q hq
      change 0x80070000 - 112 ≤ q.toNat ∧ q.toNat < 0x80070000 at hq
      have hp : RAMWindow q 1 := ⟨by omega, by omega⟩
      exact ⟨decide_eq_true hp, decide_eq_true hp⟩
    · intro q hq
      rcases footprint_readable wEntry hq with hr | hr | hr
      · exact decide_eq_true (wFits q hr).1
      · change Within 0x80030000 8 q at hr
        unfold Within at hr
        exact decide_eq_true (show RAMWindow q 1 from ⟨by omega, by omega⟩)
      · change Within 0x80040000 8 q at hr
        unfold Within at hr
        exact decide_eq_true (show RAMWindow q 1 from ⟨by omega, by omega⟩)
    · intro q hq
      change Within 0x80050000 8 q at hq
      unfold Within at hq
      have hp : RAMWindow q 1 := ⟨by omega, by omega⟩
      exact ⟨decide_eq_true hp, decide_eq_true hp⟩
  · intro q hq
    change 0x80070000 - 112 ≤ q.toNat ∧ q.toNat < 0x80070000 at hq
    change ¬Within 0x80002000 (CalleeTrace.fetchTextBytes .minimal) q
    have hf : CalleeTrace.fetchTextBytes .minimal = 116 := by decide
    rw [hf]
    unfold Within
    omega
  · intro q hq
    change Within 0x80050000 8 q at hq
    change ¬Within 0x80002000 (CalleeTrace.fetchTextBytes .minimal) q
    have hf : CalleeTrace.fetchTextBytes .minimal = 116 := by decide
    rw [hf]
    unfold Within at hq ⊢
    omega
  · intro q hq
    exact ⟨decide_eq_true (wFits q hq).1, (wFits q hq).2⟩

end Lantern.Proofs.RISCV64.lantern_can_builder_cover_bid
