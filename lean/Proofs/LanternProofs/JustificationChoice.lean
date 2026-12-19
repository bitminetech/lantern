import LanternProofs.JustificationSpans

namespace Lantern.Proofs.WeighJustificationAndFinalization

open Lantern.Models Lantern.Contract
open Lantern.Reference Lantern.Reference.WeighJustificationAndFinalization
open EthLib.Consensus (Checkpoint weighJustificationAndFinalization justifyCheckpoint
  getCurrentEpoch getPreviousEpoch finalizes shiftJustificationBits liftAccessor liftArith
  getBlockRoot getBlockRootAtSlot readCircular computeStartSlotAtEpoch)
open EthLib.Base.Uint64 (mulChecked addChecked saturatingSub)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

variable {m b c : Memory} {a : Args} {p n i j k : Nat}


def chosen0 (_a : Args) : Nat := 0
def chosen1 (a : Args) := if matchRule a 14 1 3 then cell a 1 else chosen0 a
def chosen2 (a : Args) := if matchRule a 6 1 2 then cell a 1 else chosen1 a
def chosen3 (a : Args) := if matchRule a 7 6 2 then cell a 6 else chosen2 a
def chosen4 (a : Args) := if matchRule a 3 6 1 then cell a 6 else chosen3 a

def remaining4 (a : Args) : Except Transition (StateAt a) := .ok (updated a)
def remaining3 (a : Args) : Except Transition (StateAt a) :=
  if tooLarge a 3 6 1 then .error overflow else remaining4 a
def remaining2 (a : Args) : Except Transition (StateAt a) :=
  if tooLarge a 7 6 2 then .error overflow else remaining3 a
def remaining1 (a : Args) : Except Transition (StateAt a) :=
  if tooLarge a 6 1 2 then .error overflow else remaining2 a
def remaining0 (a : Args) : Except Transition (StateAt a) :=
  if tooLarge a 14 1 3 then .error overflow else remaining1 a

theorem sourceEq (a : Args) : source a = chosen4 a := by
  unfold source finalIndex chosen4 chosen3 chosen2 chosen1 chosen0
  cases matchRule a 14 1 3 <;> cases matchRule a 6 1 2 <;>
    cases matchRule a 7 6 2 <;> cases matchRule a 3 6 1 <;> rfl

theorem skip0 (a : Args) (off : bits a &&& 14 ≠ 14) :
    remaining0 a = remaining1 a ∧ chosen1 a = chosen0 a := by
  simp [remaining0,tooLarge,chosen1,matchRule,enabled,off]

theorem fail0 (a : Args) (onMask : ¬ (bits a &&& 14) ≠ 14)
    (high : 2^64 ≤ (a.words 1).toNat+3) :
    remaining0 a = .error overflow := by
  have on' : enabled a 14 = true := decide_eq_true (Classical.not_not.mp onMask)
  rw [remaining0,ite_eq_left (show tooLarge a 14 1 3 from ⟨on',high⟩)]

theorem valid0 (a : Args) (high : ¬ 2^64 ≤ (a.words 1).toNat+3) :
    remaining0 a = remaining1 a := by
  rw [remaining0,ite_eq_right (show ¬tooLarge a 14 1 3 from fun h => high h.2)]

theorem mismatch0 (a : Args) (no : (a.words 1).toNat+3 ≠ current a) :
    chosen1 a = chosen0 a := by
  simp [chosen1,matchRule,no]

theorem hit0 (a : Args) (onMask : ¬ (bits a &&& 14) ≠ 14)
    (yes : ¬ (a.words 1).toNat+3 ≠ current a) : chosen1 a = cell a 1 := by
  simp [chosen1,matchRule,enabled,Classical.not_not.mp onMask,Classical.not_not.mp yes]

theorem skip1 (a : Args) (off : bits a &&& 6 ≠ 6) :
    remaining1 a = remaining2 a ∧ chosen2 a = chosen1 a := by
  simp [remaining1,tooLarge,chosen2,matchRule,enabled,off]

theorem fail1 (a : Args) (onMask : ¬ (bits a &&& 6) ≠ 6)
    (high : 2^64 ≤ (a.words 1).toNat+2) :
    remaining1 a = .error overflow := by
  have on' : enabled a 6 = true := decide_eq_true (Classical.not_not.mp onMask)
  rw [remaining1,ite_eq_left (show tooLarge a 6 1 2 from ⟨on',high⟩)]

theorem valid1 (a : Args) (high : ¬ 2^64 ≤ (a.words 1).toNat+2) :
    remaining1 a = remaining2 a := by
  rw [remaining1,ite_eq_right (show ¬tooLarge a 6 1 2 from fun h => high h.2)]

theorem mismatch1 (a : Args) (no : (a.words 1).toNat+2 ≠ current a) :
    chosen2 a = chosen1 a := by
  simp [chosen2,matchRule,no]

theorem hit1 (a : Args) (onMask : ¬ (bits a &&& 6) ≠ 6)
    (yes : ¬ (a.words 1).toNat+2 ≠ current a) : chosen2 a = cell a 1 := by
  simp [chosen2,matchRule,enabled,Classical.not_not.mp onMask,Classical.not_not.mp yes]

theorem skip2 (a : Args) (off : bits a &&& 7 ≠ 7) :
    remaining2 a = remaining3 a ∧ chosen3 a = chosen2 a := by
  simp [remaining2,tooLarge,chosen3,matchRule,enabled,off]

theorem fail2 (a : Args) (onMask : ¬ (bits a &&& 7) ≠ 7)
    (high : 2^64 ≤ (a.words 6).toNat+2) :
    remaining2 a = .error overflow := by
  have on' : enabled a 7 = true := decide_eq_true (Classical.not_not.mp onMask)
  rw [remaining2,ite_eq_left (show tooLarge a 7 6 2 from ⟨on',high⟩)]

theorem valid2 (a : Args) (high : ¬ 2^64 ≤ (a.words 6).toNat+2) :
    remaining2 a = remaining3 a := by
  rw [remaining2,ite_eq_right (show ¬tooLarge a 7 6 2 from fun h => high h.2)]

theorem mismatch2 (a : Args) (no : (a.words 6).toNat+2 ≠ current a) :
    chosen3 a = chosen2 a := by
  simp [chosen3,matchRule,no]

theorem hit2 (a : Args) (onMask : ¬ (bits a &&& 7) ≠ 7)
    (yes : ¬ (a.words 6).toNat+2 ≠ current a) : chosen3 a = cell a 6 := by
  simp [chosen3,matchRule,enabled,Classical.not_not.mp onMask,Classical.not_not.mp yes]

theorem skip3 (a : Args) (off : bits a &&& 3 ≠ 3) :
    remaining3 a = remaining4 a ∧ chosen4 a = chosen3 a := by
  simp [remaining3,tooLarge,chosen4,matchRule,enabled,off]

theorem fail3 (a : Args) (onMask : ¬ (bits a &&& 3) ≠ 3)
    (high : 2^64 ≤ (a.words 6).toNat+1) :
    remaining3 a = .error overflow := by
  have on' : enabled a 3 = true := decide_eq_true (Classical.not_not.mp onMask)
  rw [remaining3,ite_eq_left (show tooLarge a 3 6 1 from ⟨on',high⟩)]

theorem valid3 (a : Args) (high : ¬ 2^64 ≤ (a.words 6).toNat+1) :
    remaining3 a = remaining4 a := by
  rw [remaining3,ite_eq_right (show ¬tooLarge a 3 6 1 from fun h => high h.2)]

theorem mismatch3 (a : Args) (no : (a.words 6).toNat+1 ≠ current a) :
    chosen4 a = chosen3 a := by
  simp [chosen4,matchRule,no]

theorem hit3 (a : Args) (onMask : ¬ (bits a &&& 3) ≠ 3)
    (yes : ¬ (a.words 6).toNat+1 ≠ current a) : chosen4 a = cell a 6 := by
  simp [chosen4,matchRule,enabled,Classical.not_not.mp onMask,Classical.not_not.mp yes]

end Lantern.Proofs.WeighJustificationAndFinalization
