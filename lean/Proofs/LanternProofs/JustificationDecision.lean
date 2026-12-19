import LanternProofs.JustificationRules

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


def prior (a : Args) :=
  if enoughPrev a then selected a (previous a) else checkpoint a.words 6
def check (a : Args) (b : Bool) (e : Nat) (rest : Except Transition (StateAt a)) :=
  if b then
    if a.slot.toNat ≤ firstSlot a e then .error (unavailable a e)
    else if 2^64 ≤ firstSlot a e + history a then .error overflow
    else rest
  else rest

def second (a : Args) : Except Transition (StateAt a) :=
  if 2^64 ≤ 3*a.right.toNat then .error overflow else
  check a (enoughCurr a) (current a) (complete a)
def decision (a : Args) : Except Transition (StateAt a) :=
  if 2^64 ≤ 3*a.left.toNat ∨ 2^64 ≤ 2*a.total.toNat then .error overflow else
  check a (enoughPrev a) (previous a) (second a)

theorem withRoot (a : Args) (b : Bool) (cp : Checkpoint)
    (lo : previous a ≤ n) (hi : n ≤ current a) (k : Checkpoint → Except Transition (StateAt a)) :
    (justifyCheckpoint (initial a) b n.toUInt64 cp >>= k) =
    check a b n (k (if b then selected a n else cp)) := by
  rw [rootStep a b cp lo hi]
  unfold check
  split
  · split <;> first | rfl | split <;> rfl
  · rfl

def voted (a : Args) (b c : Bool) :=
  let x := shiftJustificationBits (initial a).justificationBits
  (x.set 1 (b || x[1]) (by decide)).set 0 c (by decide)

def later (a : Args) (cp : Checkpoint) : Except Transition (StateAt a) := do
  let w ← liftAccessor (liftArith (mulChecked a.right 3))
  let c ← justifyCheckpoint (initial a) (decide (a.total*2 ≤ w)) (current a).toUInt64 cp
  settle a (voted a (decide (a.total*2 ≤ a.left*3)) (decide (a.total*2 ≤ w))) c

theorem triple (x : UInt64) :
    liftAccessor (liftArith (mulChecked x 3)) =
    if 2^64 ≤ 3*x.toNat then .error overflow else .ok (x*3) := by
  unfold mulChecked
  by_cases h : 2^64 ≤ 3*x.toNat
  · rw [ite_eq_left h,ite_eq_right (by change ¬(_*3 < _);omega)];rfl
  · rw [ite_eq_right h,ite_eq_left (by change _*3 < _;omega)];rfl

theorem double (x : UInt64) :
    liftAccessor (liftArith (mulChecked x 2)) =
    if 2^64 ≤ 2*x.toNat then .error overflow else .ok (x*2) := by
  unfold mulChecked
  by_cases h : 2^64 ≤ 2*x.toNat
  · rw [ite_eq_left h,ite_eq_right (by change ¬(_*2 < _);omega)];rfl
  · rw [ite_eq_right h,ite_eq_left (by change _*2 < _;omega)];rfl

theorem laterEq (hl : 3*a.left.toNat < 2^64) (ht : 2*a.total.toNat < 2^64) : later a (prior a) = second a := by
  rw [later,triple,second]
  by_cases bad : 2^64 ≤ 3*a.right.toNat
  · rw [ite_eq_left bad,ite_eq_left bad];rfl
  rw [ite_eq_right bad,ite_eq_right bad]
  change (justifyCheckpoint (initial a) (decide (a.total*2 ≤ a.right*3))
    (current a).toUInt64 (prior a) >>= settle a (voted a (decide (a.total*2 ≤ a.left*3)) (decide (a.total*2 ≤ a.right*3)))) = _
  rw [compareWeights _ _ hl ht,compareWeights _ _ (by omega) ht,withRoot a _ _ (Nat.sub_le _ 1) (Nat.le_refl _)]
  change check a (enoughCurr a) (current a)
    (settle a (vector a) (if enoughCurr a then selected a (current a) else prior a)) = _
  rw [prior,newCurrentEq,settled]

theorem reference (a : Args) : ref a = decision a := by
  rw [ref,weighJustificationAndFinalization]
  simp only [priorEpoch,nowEpoch,triple a.left,double a.total]
  unfold decision
  by_cases lp : 2^64 ≤ 3*a.left.toNat
  · rw [ite_eq_left lp,ite_eq_left (Or.inl lp)];rfl
  by_cases lt : 2^64 ≤ 2*a.total.toNat
  · simp only [lp,lt,or_true,↓reduceIte];rfl
  rw [ite_eq_right lp,ite_eq_right (not_or.mpr ⟨lp,lt⟩)]
  simp only [ite_eq_right lt]
  change (justifyCheckpoint (initial a) (decide (a.total*2 ≤ a.left*3))
    (previous a).toUInt64 (checkpoint a.words 6) >>= later a) = _
  have ht := Nat.lt_of_not_le lt
  rw [compareWeights _ _ (by omega) ht,withRoot a _ _ (Nat.le_refl _) (Nat.sub_le _ 1)]
  change check a (enoughPrev a) (previous a) (later a (prior a)) = _
  rw [laterEq (by omega) ht]

end Lantern.Proofs.WeighJustificationAndFinalization
