import LanternProofs.ComputeCommittee
import LanternProofs.ForkDataRoot

namespace Lantern.Reference.ComputeCommittee
open Lantern.Contract
open ShuffledIndex (seedAt readWordEq inside)
open ForkDataRoot (Wrote)
open GetRandaoMix (u64At_lt)
variable {m b f g : Memory} {a : Args} {i k d n s : Nat} {q : Address}

structure Layout (m : Memory) (a : Args) : Prop where
  entry : Entry m a
  valid : Valid m a
  enough : Enough m a

def slot (a : Args) (i : Nat) := a.out+24+8*i
def source (a : Args) (j : Nat) := a.input+24+8*j
def Source (a : Args) (q : Address) :=
  Within a.input a.inputBytes q ∨ Within a.seed 32 q ∨ Within a.index 8 q ∨
    Within a.count 8 q ∨ Within a.work a.workBytes q

theorem Source.read (h : Source a q) : Readable a q := by
  exact h.imp_right (fun z => z.imp_right (fun w => w.imp_right (fun v => v.imp_right Or.inl)))

theorem Source.sep (h : Source a q) (he : Entry m a) : ¬ Writable a q := by
  have := he.outInput
  have := he.outSeed
  have := he.outIndex
  have := he.outCount
  have := he.workOut
  unfold Source at h
  unfold Writable
  unfold Within at *
  unfold Apart at *
  omega

theorem Entry.inputCount (he : Entry m a) : Fits (a.input+16) 8 := by
  have := he.inputFit
  have := he.inputRoom
  unfold Fits at *
  omega

theorem Entry.inputRead (he : Entry m a) (h : Within (a.input+16) 8 q) :
    Readable a q := by
  have := he.inputRoom
  exact .inl (by unfold Within at *;omega)

theorem Entry.sourceFit (he : Entry m a) (hi : i < len m a) :
    Fits (source a i) 8 := by
  have := he.inputFit
  have := he.inputRoom
  unfold source
  unfold Fits at *
  omega

theorem Entry.sourceRead (he : Entry m a) (hi : i < len m a)
    (h : Within (source a i) 8 q) : Source a q := by
  have := he.inputRoom
  unfold source at h
  exact .inl (by unfold Within at *;omega)

theorem Layout.outFit (l : Layout m a) (hi : i+k ≤ 24+8*width m a) : Fits (a.out+i) k := by
  have := l.enough
  have := l.entry.outFit
  unfold Enough at *
  unfold Fits at *
  omega

theorem Layout.outRange (l : Layout m a) (hi : i+k ≤ 24+8*width m a)
    (hq : Within (a.out+i) k q) : Writable a q := by
  have := l.enough
  unfold Enough at *
  unfold Writable
  unfold Within at *
  omega

theorem Layout.slotFit (l : Layout m a) (hi : i < width m a) : Fits (slot a i) 8 := by
  unfold slot;rw [Nat.add_assoc];exact l.outFit (by omega)

theorem Layout.slotRange (l : Layout m a) (hi : i < width m a)
    (hq : Within (slot a i) 8 q) : Writable a q := by
  unfold slot at hq;rw [Nat.add_assoc] at hq;exact l.outRange (by omega) hq

structure Filled (m : Memory) (a : Args) (b : Memory) (i : Nat) : Prop where
  size : u64At b a.out = a.outBytes
  offset : u64At b (a.out+8) = 24
  count : u64At b (a.out+16) = width m a
  values : ∀ k < i, u64At b (slot a k) = memberAt m a k

theorem beginList (l : Layout m a) (same : ∀ q, Readable a q → b q = m q)
    (off : Wrote b f (a.out+8) 8 24) (num : Wrote f g (a.out+16) 8 (width m a)) :
    Filled m a g 0 := by
  constructor
  · refine Eq.trans (readWordEq (l.outFit (i := 0) (by omega)) ?_) l.entry.outSize
    intro q hq
    rw [num.frame q (by unfold Within at *;omega),off.frame q (by unfold Within at *;omega)]
    exact same q (.inr (.inr (.inr (.inr (.inr hq)))))
  · exact (readWordEq (l.outFit (by omega)) (fun q hq =>
      num.frame q (by unfold Within at *;omega))).trans off.value
  · exact num.value
  · intro k hk;omega

theorem Filled.keep (h : Filled m a b i) (l : Layout m a) (hi : i ≤ width m a)
    (same : ∀ q, Writable a q → f q = b q) : Filled m a f i := by
  refine ⟨?_,?_,?_,?_⟩
  · exact (readWordEq (l.outFit (i := 0) (by omega))
      (fun _ o => same _ (l.outRange (i := 0) (by omega) o))).trans h.size
  · exact (readWordEq (l.outFit (by omega)) (fun _ o => same _ (l.outRange (by omega) o))).trans h.offset
  · exact (readWordEq (l.outFit (by omega)) (fun _ o => same _ (l.outRange (by omega) o))).trans h.count
  · intro k hk
    exact (readWordEq (l.slotFit (by omega)) (fun _ o => same _ (l.slotRange (by omega) o))).trans (h.values k hk)

theorem Filled.step (h : Filled m a b i) (l : Layout m a) (hi : i < width m a)
    (w : Wrote b f (slot a i) 8 (memberAt m a i)) : Filled m a f (i+1) := by
  refine ⟨?_,?_,?_,?_⟩
  · exact (readWordEq (l.outFit (i := 0) (by omega)) (fun _ o =>
      w.frame _ (by unfold slot Within at *;omega))).trans h.size
  · exact (readWordEq (l.outFit (by omega)) (fun _ o =>
      w.frame _ (by unfold slot Within at *;omega))).trans h.offset
  · exact (readWordEq (l.outFit (by omega)) (fun _ o =>
      w.frame _ (by unfold slot Within at *;omega))).trans h.count
  · intro k hk
    by_cases eq : k = i
    · subst k;exact w.value
    exact (readWordEq (l.slotFit (by omega)) (fun _ z => w.frame _
      (by unfold slot Within at *;omega))).trans (h.values k (by omega))

theorem success (l : Layout m a) (h : Filled m a b (width m a)) :
    result m a Status.OK b := by
  refine .inl ⟨rfl,_,accepted l.entry l.valid,h.size,h.offset,?_,?_,?_,?_⟩
  · rw [membersSize];exact h.count
  · rw [membersSize];exact l.enough
  · rw [membersSize];exact Nat.le_trans (widthLe l.valid) l.entry.inputLimit
  · intro i hi
    rw [membersSize] at hi
    have fit : memberAt m a i < 2^64 := u64At_lt m _
    refine (h.values i hi).trans ?_
    simp [members,Nat.mod_eq_of_lt fit]

def Failure (m : Memory) (a : Args) (s : Nat) :=
  (¬Valid m a ∧ s = (if u64At m a.count = 0 then Status.INVALID_SHUFFLED_INDEX
                    else if Products m a then Status.INVALID_SHUFFLED_INDEX else Status.INVALID_OVERFLOW)) ∨
  (Valid m a ∧ ¬Enough m a ∧ s = Status.BUFFER_TOO_SMALL)

theorem failure (he : Entry m a) (bad : Failure m a s) (same : ∀ q, Writable a q → b q = m q) :
    result m a s b := by
  refine .inr ⟨?_,fun _ hj => same _ (inside he.outFit hj)⟩
  rcases bad with ⟨v,rfl⟩|⟨v,small,rfl⟩
  · exact .inl (rejected he v)
  · exact .inr ⟨rfl,small,_,accepted he v⟩

end Lantern.Reference.ComputeCommittee
