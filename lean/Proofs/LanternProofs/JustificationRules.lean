import LanternProofs.JustificationBits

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


abbrev Transition := EthLib.Consensus.TransitionError
def overflow : Transition := .accessor (.arith .overflow)
def unavailable (a : Args) (e : Nat) : Transition :=
  .accessor (.slotOutOfRange (firstSlot a e).toUInt64 a.slot)
def prevPick (a : Args) := if enoughPrev a then previous a+1 else 0
def pick (a : Args) := if enoughCurr a then current a+1 else prevPick a
def newCurrent (a : Args) : Checkpoint :=
  if pick a = 0 then checkpoint a.words 6 else selected a (pick a - 1)

def finalIndex (a : Args) :=
  if matchRule a 7 6 2 || matchRule a 3 6 1 then 6
  else if matchRule a 14 1 3 || matchRule a 6 1 2 then 1 else 11
def updated (a : Args) : StateAt a :=
  {initial a with
    previousJustifiedCheckpoint := checkpoint a.words 6
    currentJustifiedCheckpoint := newCurrent a
    justificationBits := ⟨flags (bits a)⟩
    finalizedCheckpoint := checkpoint a.words (finalIndex a) }

def complete (a : Args) : Except Transition (StateAt a) :=
  if tooLarge a 14 1 3 then .error overflow
  else if tooLarge a 6 1 2 then .error overflow
  else if tooLarge a 7 6 2 then .error overflow
  else if tooLarge a 3 6 1 then .error overflow
  else .ok (updated a)

def settle (a : Args) (v : Vector Bool EthLib.Consensus.JUSTIFICATION_BITS_LENGTH.toNat) (cp : Checkpoint) : Except Transition (StateAt a) := do
  let p := (initial a).previousJustifiedCheckpoint
  let c := (initial a).currentJustifiedCheckpoint
  let e := (current a).toUInt64
  let p3 ← finalizes (v[1] && v[2] && v[3]) p.epoch 3 e
  let p2 ← finalizes (v[1] && v[2]) p.epoch 2 e
  let c2 ← finalizes (v[0] && v[1] && v[2]) c.epoch 2 e
  let c1 ← finalizes (v[0] && v[1]) c.epoch 1 e
  let f := if c2 || c1 then c else if p3 || p2 then p else (initial a).finalizedCheckpoint
  return {initial a with
    previousJustifiedCheckpoint := c
    currentJustifiedCheckpoint := cp
    justificationBits := ⟨v⟩
    finalizedCheckpoint := f }

theorem settled (a : Args) : settle a (vector a) (newCurrent a) = complete a := by
  obtain ⟨m1,m2,m3,m4⟩ := masks a
  have p : (initial a).previousJustifiedCheckpoint.epoch = a.words 1 := rfl
  have c : (initial a).currentJustifiedCheckpoint.epoch = a.words 6 := rfl
  simp only [settle,m1,m3]
  simp only [m2,m4,p,c,rule,show (1:UInt64).toNat = 1 from rfl,
    show (2:UInt64).toNat = 2 from rfl,show (3:UInt64).toNat = 3 from rfl]
  unfold complete
  by_cases h1 : tooLarge a 14 1 3
  · simp only [h1,↓reduceIte];rfl
  by_cases h2 : tooLarge a 6 1 2
  · simp only [h1,h2,↓reduceIte];rfl
  by_cases h3 : tooLarge a 7 6 2
  · simp only [h1,h2,h3,↓reduceIte];rfl
  by_cases h4 : tooLarge a 3 6 1
  · simp only [h1,h2,h3,h4,↓reduceIte];rfl
  simp only [h1,h2,h3,h4,↓reduceIte,bind,Except.bind,pure,Except.pure,updated,vectorEq]
  have f :
      (if matchRule a 7 6 2 || matchRule a 3 6 1 then (initial a).currentJustifiedCheckpoint
       else if matchRule a 14 1 3 || matchRule a 6 1 2 then (initial a).previousJustifiedCheckpoint
       else (initial a).finalizedCheckpoint) = checkpoint a.words (finalIndex a) := by
    unfold finalIndex
    split <;> first | rfl | split <;> rfl
  rw [f] <;> rfl

theorem compareWeights (x y : UInt64)
    (hl : 3*x.toNat < 2^64) (ht : 2*y.toNat < 2^64) :
    decide (y*2 ≤ x*3) = decide (2*y.toNat ≤ 3*x.toNat) := by
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,decide_eq_true_eq,UInt64.le_iff_toNat_le]
  rw [mulNat _ _ (by change _*2 < _;omega),mulNat _ _ (by change _*3 < _;omega)]
  rw [Nat.mul_comm _ (UInt64.toNat 2),Nat.mul_comm _ (UInt64.toNat 3)]
  rfl

theorem rootStep (a : Args) (b : Bool) (cp : Checkpoint)
    (lo : previous a ≤ n) (hi : n ≤ current a) :
    justifyCheckpoint (initial a) b n.toUInt64 cp =
      if b then
        if a.slot.toNat ≤ firstSlot a n then .error (unavailable a n)
        else if 2^64 ≤ firstSlot a n + history a then .error overflow
        else .ok (selected a n)
      else .ok cp := by
  cases b
  · rfl
  simp only [justifyCheckpoint,atEpoch lo hi,↓reduceIte]
  split <;> first | rfl | split <;> rfl

theorem newCurrentEq (a : Args) : (if enoughCurr a then selected a (current a)
    else if enoughPrev a then selected a (previous a) else checkpoint a.words 6) = newCurrent a := by
  by_cases h : enoughCurr a = true <;> by_cases k : enoughPrev a = true <;>
    simp [newCurrent,pick,prevPick,h,k]

end Lantern.Proofs.WeighJustificationAndFinalization
