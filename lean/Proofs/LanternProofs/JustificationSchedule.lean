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


inductive Block where
  | doubleLeft
  | tripleLeft
  | twiceTotal
  | threshold
  | genesis
  | back
  | previousSlot
  | previousLimit
  | markPrevious
  | doubleRight
  | tripleRight
  | currentTest
  | currentSlot
  | currentLimit
  | markCurrent
  | begin
  | mask0
  | add0
  | compare0
  | select0
  | mask1
  | add1
  | compare1
  | select1
  | mask2
  | add2
  | compare2
  | select2
  | mask3
  | add3
  | compare3
  | select3
  | final
  | commit0
  | commit1
  | commit2
  | commit3
  | commit4
  | writeBits
  | move0
  | move1
  | move2
  | move3
  | move4
  | new
  | epoch
  | locate
  | root0
  | root1
  | root2
  | root3
  | done
  | slotError
  | overflow

abbrev Tape := List Block
inductive EndAt where
  | done | slotError | overflow

abbrev Plan := EndAt × Tape

def enter (x : Block) (p : Plan) : Plan := (p.1,x::p.2)

def viaOverflow (_a : Args) : Plan := (.overflow,[.overflow])
theorem boundOverflow (a : Args) : (viaOverflow a).2.length ≤ 1 := by exact of_decide_eq_true rfl

def viaSlotError (_a : Args) : Plan := (.slotError,[.slotError])
theorem boundSlotError (a : Args) : (viaSlotError a).2.length ≤ 2 := by exact of_decide_eq_true rfl

def viaDone (_a : Args) : Plan := (.done,[.done])
theorem boundDone (a : Args) : (viaDone a).2.length ≤ 3 := by exact of_decide_eq_true rfl

def viaRoot3 (a : Args) : Plan :=
  enter .root3 (viaDone a)
theorem boundRoot3 (a : Args) : (viaRoot3 a).2.length ≤ 4 := by
  simp only [viaRoot3,enter,List.length_cons]
  have := boundDone a
  omega

def viaRoot2 (a : Args) : Plan :=
  enter .root2 (viaRoot3 a)
theorem boundRoot2 (a : Args) : (viaRoot2 a).2.length ≤ 5 := by
  simp only [viaRoot2,enter,List.length_cons]
  have := boundRoot3 a
  omega

def viaRoot1 (a : Args) : Plan :=
  enter .root1 (viaRoot2 a)
theorem boundRoot1 (a : Args) : (viaRoot1 a).2.length ≤ 6 := by
  simp only [viaRoot1,enter,List.length_cons]
  have := boundRoot2 a
  omega

def viaRoot0 (a : Args) : Plan :=
  enter .root0 (viaRoot1 a)
theorem boundRoot0 (a : Args) : (viaRoot0 a).2.length ≤ 7 := by
  simp only [viaRoot0,enter,List.length_cons]
  have := boundRoot1 a
  omega

def viaLocate (a : Args) : Plan :=
  enter .locate (viaRoot0 a)
theorem boundLocate (a : Args) : (viaLocate a).2.length ≤ 8 := by
  simp only [viaLocate,enter,List.length_cons]
  have := boundRoot0 a
  omega

def viaEpoch (a : Args) : Plan :=
  enter .epoch (viaLocate a)
theorem boundEpoch (a : Args) : (viaEpoch a).2.length ≤ 9 := by
  simp only [viaEpoch,enter,List.length_cons]
  have := boundLocate a
  omega

def viaNew (a : Args) : Plan :=
  enter .new (if pick a = 0 then viaDone a else viaEpoch a)
theorem boundNew (a : Args) : (viaNew a).2.length ≤ 10 := by
  simp only [viaNew,enter,List.length_cons]
  have h := boundDone a
  have := boundEpoch a
  split <;> omega

def viaMove4 (a : Args) : Plan :=
  enter .move4 (viaNew a)
theorem boundMove4 (a : Args) : (viaMove4 a).2.length ≤ 11 := by
  simp only [viaMove4,enter,List.length_cons]
  have := boundNew a
  omega

def viaMove3 (a : Args) : Plan :=
  enter .move3 (viaMove4 a)
theorem boundMove3 (a : Args) : (viaMove3 a).2.length ≤ 12 := by
  simp only [viaMove3,enter,List.length_cons]
  have := boundMove4 a
  omega

def viaMove2 (a : Args) : Plan :=
  enter .move2 (viaMove3 a)
theorem boundMove2 (a : Args) : (viaMove2 a).2.length ≤ 13 := by
  simp only [viaMove2,enter,List.length_cons]
  have := boundMove3 a
  omega

def viaMove1 (a : Args) : Plan :=
  enter .move1 (viaMove2 a)
theorem boundMove1 (a : Args) : (viaMove1 a).2.length ≤ 14 := by
  simp only [viaMove1,enter,List.length_cons]
  have := boundMove2 a
  omega

def viaMove0 (a : Args) : Plan :=
  enter .move0 (viaMove1 a)
theorem boundMove0 (a : Args) : (viaMove0 a).2.length ≤ 15 := by
  simp only [viaMove0,enter,List.length_cons]
  have := boundMove1 a
  omega

def viaWriteBits (a : Args) : Plan :=
  enter .writeBits (viaMove0 a)
theorem boundWriteBits (a : Args) : (viaWriteBits a).2.length ≤ 16 := by
  simp only [viaWriteBits,enter,List.length_cons]
  have := boundMove0 a
  omega

def viaCommit4 (a : Args) : Plan :=
  enter .commit4 (viaWriteBits a)
theorem boundCommit4 (a : Args) : (viaCommit4 a).2.length ≤ 17 := by
  simp only [viaCommit4,enter,List.length_cons]
  have := boundWriteBits a
  omega

def viaCommit3 (a : Args) : Plan :=
  enter .commit3 (viaCommit4 a)
theorem boundCommit3 (a : Args) : (viaCommit3 a).2.length ≤ 18 := by
  simp only [viaCommit3,enter,List.length_cons]
  have := boundCommit4 a
  omega

def viaCommit2 (a : Args) : Plan :=
  enter .commit2 (viaCommit3 a)
theorem boundCommit2 (a : Args) : (viaCommit2 a).2.length ≤ 19 := by
  simp only [viaCommit2,enter,List.length_cons]
  have := boundCommit3 a
  omega

def viaCommit1 (a : Args) : Plan :=
  enter .commit1 (viaCommit2 a)
theorem boundCommit1 (a : Args) : (viaCommit1 a).2.length ≤ 20 := by
  simp only [viaCommit1,enter,List.length_cons]
  have := boundCommit2 a
  omega

def viaCommit0 (a : Args) : Plan :=
  enter .commit0 (viaCommit1 a)
theorem boundCommit0 (a : Args) : (viaCommit0 a).2.length ≤ 21 := by
  simp only [viaCommit0,enter,List.length_cons]
  have := boundCommit1 a
  omega

def viaFinal (a : Args) : Plan :=
  enter .final (if source a = 0 then viaWriteBits a else viaCommit0 a)
theorem boundFinal (a : Args) : (viaFinal a).2.length ≤ 22 := by
  simp only [viaFinal,enter,List.length_cons]
  have h := boundWriteBits a
  have := boundCommit0 a
  split <;> omega

def viaSelect3 (a : Args) : Plan :=
  enter .select3 (viaFinal a)
theorem boundSelect3 (a : Args) : (viaSelect3 a).2.length ≤ 23 := by
  simp only [viaSelect3,enter,List.length_cons]
  have := boundFinal a
  omega

def viaCompare3 (a : Args) : Plan :=
  enter .compare3 (if (a.words 6).toNat+1 ≠ current a then viaFinal a else viaSelect3 a)
theorem boundCompare3 (a : Args) : (viaCompare3 a).2.length ≤ 24 := by
  simp only [viaCompare3,enter,List.length_cons]
  have h := boundFinal a
  have := boundSelect3 a
  split <;> omega

def viaAdd3 (a : Args) : Plan :=
  enter .add3 (if 2^64 ≤ (a.words 6).toNat+1 then viaOverflow a else viaCompare3 a)
theorem boundAdd3 (a : Args) : (viaAdd3 a).2.length ≤ 25 := by
  simp only [viaAdd3,enter,List.length_cons]
  have h := boundOverflow a
  have := boundCompare3 a
  split <;> omega

def viaMask3 (a : Args) : Plan :=
  enter .mask3 (if (bits a &&& 3) ≠ 3 then viaFinal a else viaAdd3 a)
theorem boundMask3 (a : Args) : (viaMask3 a).2.length ≤ 26 := by
  simp only [viaMask3,enter,List.length_cons]
  have h := boundFinal a
  have := boundAdd3 a
  split <;> omega

def viaSelect2 (a : Args) : Plan :=
  enter .select2 (viaMask3 a)
theorem boundSelect2 (a : Args) : (viaSelect2 a).2.length ≤ 27 := by
  simp only [viaSelect2,enter,List.length_cons]
  have := boundMask3 a
  omega

def viaCompare2 (a : Args) : Plan :=
  enter .compare2 (if (a.words 6).toNat+2 ≠ current a then viaMask3 a else viaSelect2 a)
theorem boundCompare2 (a : Args) : (viaCompare2 a).2.length ≤ 28 := by
  simp only [viaCompare2,enter,List.length_cons]
  have h := boundMask3 a
  have := boundSelect2 a
  split <;> omega

def viaAdd2 (a : Args) : Plan :=
  enter .add2 (if 2^64 ≤ (a.words 6).toNat+2 then viaOverflow a else viaCompare2 a)
theorem boundAdd2 (a : Args) : (viaAdd2 a).2.length ≤ 29 := by
  simp only [viaAdd2,enter,List.length_cons]
  have h := boundOverflow a
  have := boundCompare2 a
  split <;> omega

def viaMask2 (a : Args) : Plan :=
  enter .mask2 (if (bits a &&& 7) ≠ 7 then viaMask3 a else viaAdd2 a)
theorem boundMask2 (a : Args) : (viaMask2 a).2.length ≤ 30 := by
  simp only [viaMask2,enter,List.length_cons]
  have h := boundMask3 a
  have := boundAdd2 a
  split <;> omega

def viaSelect1 (a : Args) : Plan :=
  enter .select1 (viaMask2 a)
theorem boundSelect1 (a : Args) : (viaSelect1 a).2.length ≤ 31 := by
  simp only [viaSelect1,enter,List.length_cons]
  have := boundMask2 a
  omega

def viaCompare1 (a : Args) : Plan :=
  enter .compare1 (if (a.words 1).toNat+2 ≠ current a then viaMask2 a else viaSelect1 a)
theorem boundCompare1 (a : Args) : (viaCompare1 a).2.length ≤ 32 := by
  simp only [viaCompare1,enter,List.length_cons]
  have h := boundMask2 a
  have := boundSelect1 a
  split <;> omega

def viaAdd1 (a : Args) : Plan :=
  enter .add1 (if 2^64 ≤ (a.words 1).toNat+2 then viaOverflow a else viaCompare1 a)
theorem boundAdd1 (a : Args) : (viaAdd1 a).2.length ≤ 33 := by
  simp only [viaAdd1,enter,List.length_cons]
  have h := boundOverflow a
  have := boundCompare1 a
  split <;> omega

def viaMask1 (a : Args) : Plan :=
  enter .mask1 (if (bits a &&& 6) ≠ 6 then viaMask2 a else viaAdd1 a)
theorem boundMask1 (a : Args) : (viaMask1 a).2.length ≤ 34 := by
  simp only [viaMask1,enter,List.length_cons]
  have h := boundMask2 a
  have := boundAdd1 a
  split <;> omega

def viaSelect0 (a : Args) : Plan :=
  enter .select0 (viaMask1 a)
theorem boundSelect0 (a : Args) : (viaSelect0 a).2.length ≤ 35 := by
  simp only [viaSelect0,enter,List.length_cons]
  have := boundMask1 a
  omega

def viaCompare0 (a : Args) : Plan :=
  enter .compare0 (if (a.words 1).toNat+3 ≠ current a then viaMask1 a else viaSelect0 a)
theorem boundCompare0 (a : Args) : (viaCompare0 a).2.length ≤ 36 := by
  simp only [viaCompare0,enter,List.length_cons]
  have h := boundMask1 a
  have := boundSelect0 a
  split <;> omega

def viaAdd0 (a : Args) : Plan :=
  enter .add0 (if 2^64 ≤ (a.words 1).toNat+3 then viaOverflow a else viaCompare0 a)
theorem boundAdd0 (a : Args) : (viaAdd0 a).2.length ≤ 37 := by
  simp only [viaAdd0,enter,List.length_cons]
  have h := boundOverflow a
  have := boundCompare0 a
  split <;> omega

def viaMask0 (a : Args) : Plan :=
  enter .mask0 (if (bits a &&& 14) ≠ 14 then viaMask1 a else viaAdd0 a)
theorem boundMask0 (a : Args) : (viaMask0 a).2.length ≤ 38 := by
  simp only [viaMask0,enter,List.length_cons]
  have h := boundMask1 a
  have := boundAdd0 a
  split <;> omega

def viaBegin (a : Args) : Plan :=
  enter .begin (viaMask0 a)
theorem boundBegin (a : Args) : (viaBegin a).2.length ≤ 39 := by
  simp only [viaBegin,enter,List.length_cons]
  have := boundMask0 a
  omega

def viaMarkCurrent (a : Args) : Plan :=
  enter .markCurrent (viaBegin a)
theorem boundMarkCurrent (a : Args) : (viaMarkCurrent a).2.length ≤ 40 := by
  simp only [viaMarkCurrent,enter,List.length_cons]
  have := boundBegin a
  omega

def viaCurrentLimit (a : Args) : Plan :=
  enter .currentLimit (if 2^64 ≤ firstSlot a (current a)+history a then viaOverflow a else viaMarkCurrent a)
theorem boundCurrentLimit (a : Args) : (viaCurrentLimit a).2.length ≤ 41 := by
  simp only [viaCurrentLimit,enter,List.length_cons]
  have h := boundOverflow a
  have := boundMarkCurrent a
  split <;> omega

def viaCurrentSlot (a : Args) : Plan :=
  enter .currentSlot (if a.slot.toNat ≤ firstSlot a (current a) then viaSlotError a else viaCurrentLimit a)
theorem boundCurrentSlot (a : Args) : (viaCurrentSlot a).2.length ≤ 42 := by
  simp only [viaCurrentSlot,enter,List.length_cons]
  have h := boundSlotError a
  have := boundCurrentLimit a
  split <;> omega

def viaCurrentTest (a : Args) : Plan :=
  enter .currentTest (if (a.right.toNat+a.right.toNat)+a.right.toNat < (a.total.toNat+a.total.toNat) then viaBegin a else viaCurrentSlot a)
theorem boundCurrentTest (a : Args) : (viaCurrentTest a).2.length ≤ 43 := by
  simp only [viaCurrentTest,enter,List.length_cons]
  have h := boundBegin a
  have := boundCurrentSlot a
  split <;> omega

def viaTripleRight (a : Args) : Plan :=
  enter .tripleRight (if 2^64 ≤ (a.right.toNat+a.right.toNat)+a.right.toNat then viaOverflow a else viaCurrentTest a)
theorem boundTripleRight (a : Args) : (viaTripleRight a).2.length ≤ 44 := by
  simp only [viaTripleRight,enter,List.length_cons]
  have h := boundOverflow a
  have := boundCurrentTest a
  split <;> omega

def viaDoubleRight (a : Args) : Plan :=
  enter .doubleRight (if 2^64 ≤ (a.right.toNat+a.right.toNat) then viaOverflow a else viaTripleRight a)
theorem boundDoubleRight (a : Args) : (viaDoubleRight a).2.length ≤ 45 := by
  simp only [viaDoubleRight,enter,List.length_cons]
  have h := boundOverflow a
  have := boundTripleRight a
  split <;> omega

def viaMarkPrevious (a : Args) : Plan :=
  enter .markPrevious (viaDoubleRight a)
theorem boundMarkPrevious (a : Args) : (viaMarkPrevious a).2.length ≤ 46 := by
  simp only [viaMarkPrevious,enter,List.length_cons]
  have := boundDoubleRight a
  omega

def viaPreviousLimit (a : Args) : Plan :=
  enter .previousLimit (if 2^64 ≤ firstSlot a (previous a)+history a then viaOverflow a else viaMarkPrevious a)
theorem boundPreviousLimit (a : Args) : (viaPreviousLimit a).2.length ≤ 47 := by
  simp only [viaPreviousLimit,enter,List.length_cons]
  have h := boundOverflow a
  have := boundMarkPrevious a
  split <;> omega

def viaPreviousSlot (a : Args) : Plan :=
  enter .previousSlot (if a.slot.toNat ≤ firstSlot a (previous a) then viaSlotError a else viaPreviousLimit a)
theorem boundPreviousSlot (a : Args) : (viaPreviousSlot a).2.length ≤ 48 := by
  simp only [viaPreviousSlot,enter,List.length_cons]
  have h := boundSlotError a
  have := boundPreviousLimit a
  split <;> omega

def viaBack (a : Args) : Plan :=
  enter .back (viaPreviousSlot a)
theorem boundBack (a : Args) : (viaBack a).2.length ≤ 49 := by
  simp only [viaBack,enter,List.length_cons]
  have := boundPreviousSlot a
  omega

def viaGenesis (a : Args) : Plan :=
  enter .genesis (if current a = 0 then viaPreviousSlot a else viaBack a)
theorem boundGenesis (a : Args) : (viaGenesis a).2.length ≤ 50 := by
  simp only [viaGenesis,enter,List.length_cons]
  have h := boundPreviousSlot a
  have := boundBack a
  split <;> omega

def viaThreshold (a : Args) : Plan :=
  enter .threshold (if (a.left.toNat+a.left.toNat)+a.left.toNat < (a.total.toNat+a.total.toNat) then viaDoubleRight a else viaGenesis a)
theorem boundThreshold (a : Args) : (viaThreshold a).2.length ≤ 51 := by
  simp only [viaThreshold,enter,List.length_cons]
  have h := boundDoubleRight a
  have := boundGenesis a
  split <;> omega

def viaTwiceTotal (a : Args) : Plan :=
  enter .twiceTotal (if 2^64 ≤ (a.total.toNat+a.total.toNat) then viaOverflow a else viaThreshold a)
theorem boundTwiceTotal (a : Args) : (viaTwiceTotal a).2.length ≤ 52 := by
  simp only [viaTwiceTotal,enter,List.length_cons]
  have h := boundOverflow a
  have := boundThreshold a
  split <;> omega

def viaTripleLeft (a : Args) : Plan :=
  enter .tripleLeft (if 2^64 ≤ (a.left.toNat+a.left.toNat)+a.left.toNat then viaOverflow a else viaTwiceTotal a)
theorem boundTripleLeft (a : Args) : (viaTripleLeft a).2.length ≤ 53 := by
  simp only [viaTripleLeft,enter,List.length_cons]
  have h := boundOverflow a
  have := boundTwiceTotal a
  split <;> omega

def viaDoubleLeft (a : Args) : Plan :=
  enter .doubleLeft (if 2^64 ≤ (a.left.toNat+a.left.toNat) then viaOverflow a else viaTripleLeft a)
theorem boundDoubleLeft (a : Args) : (viaDoubleLeft a).2.length ≤ 54 := by
  simp only [viaDoubleLeft,enter,List.length_cons]
  have h := boundOverflow a
  have := boundTripleLeft a
  split <;> omega

inductive Schedule (a : Args) : EndAt → Tape → Prop
  | go : Schedule a (viaDoubleLeft a).1 (viaDoubleLeft a).2
theorem scheduleExists (a : Args) : ∃ last path, Schedule a last path := ⟨_,_,.go⟩
theorem Schedule.bounds {last : EndAt} {path : Tape} (h : Schedule a last path) :
    path.length ≤ 54 := by
  cases h
  exact boundDoubleLeft a

end Lantern.Proofs.WeighJustificationAndFinalization
