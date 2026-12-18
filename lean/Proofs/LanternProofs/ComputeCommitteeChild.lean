import LanternProofs.ComputeCommitteeMemory

namespace Lantern.Reference.ComputeCommittee
open ShuffledIndex (seedAt inside readWordEq)
open GetRandaoMix (u64At_lt)
variable {m b f : Memory} {a : Args} {d i j n z : Nat} {q : Address}

def args (a : Args) (d : Nat) : ShuffledIndex.Args :=
  ⟨a.preset,d+8,d,a.seed,a.work,d+16,a.workBytes⟩

theorem apartOfWithin {p k : Nat} (fit : Fits d n) (_other : Fits p k) (nz : n > 0) (pos : k > 0)
    (sep : ∀ q, Within d n q → Within p k q → False) : Apart d n p k := by
  by_cases h : max d p < 2^64
  · have atMax := sep (addr (max d p))
    simp only [Within,BitVec.toNat_ofNat,Nat.mod_eq_of_lt h] at atMax
    unfold Apart
    apply Classical.byContradiction
    intro hno
    exact atMax ⟨Nat.le_max_left _ _,by omega⟩ ⟨Nat.le_max_right _ _,by omega⟩
  · unfold Fits at *;unfold Apart;omega

theorem childEntry (he : Entry m a) (fit : Fits d 24) (al : d%8 = 0)
    (apart : ∀ q, Within d 24 q → Source a q → False)
    (same : ∀ q, Source a q → b q = m q) :
    ShuffledIndex.Entry b (args a d) := by
  have seed := apartOfWithin fit he.seedFit (by decide) (by decide) (fun q u v => apart q u (.inr (.inl v)))
  have work := apartOfWithin fit he.workFit (by decide) (by have := he.workHeader;omega) (fun q u v => apart q u (.inr (.inr (.inr (.inr v)))))
  have size : u64At b a.work = a.workBytes := by
    have := he.workFit
    have := he.workHeader
    unfold Fits at *
    refine (readWordEq (by unfold Fits;omega) ?_).trans he.workSize
    intro q hq
    exact same q (.inr (.inr (.inr (.inr (by unfold Within at *;omega)))))
  refine ⟨?_,?_,he.seedFit,he.workFit,?_,?_,al,he.seedAlign,he.workAlign,?_,
    ?_,?_,?_,?_,?_,he.workSeed,?_,he.workHeader,size⟩ <;>
    simp only [args,Fits,Apart] at * <;> omega

theorem childRead (h : ShuffledIndex.Readable (args a d) q) :
    Within d 16 q ∨ Source a q := by
  rcases h with i|n|s|w
  · left;simp only [args,Within] at *;omega
  · left;simp only [args,Within] at *;omega
  · exact .inr (.inr (.inl s))
  · exact .inr (.inr (.inr (.inr (.inr w))))

theorem seedKeep (he : Entry m a) (same : ∀ q, Source a q → b q = m q) :
    seedAt b a.seed = seedAt m a.seed := by
  have fit := he.seedFit
  apply congrArg Vector.ofFn
  funext k
  unfold byteAt
  rw [same _ (.inr (.inl (inside fit k.isLt)))]

structure CallData (m : Memory) (a : Args) (i d : Nat) (b : Memory) : Prop where
  count : u64At b d = len m a
  index : u64At b (d+8) = start m a + i
  seed : seedAt b a.seed = seedAt m a.seed

theorem childValue (l : Layout m a) (hi : i < width m a)
    (h : CallData m a i d b) (r : ShuffledIndex.result b (args a d) z f) :
    z = Status.OK ∧ u64At f (d+16) = selected m a i := by
  have ok : ShuffledIndex.Accepted b (args a d) := by
    simp only [ShuffledIndex.Accepted,args,h.index,h.count]
    exact ⟨inRange l.valid hi,l.entry.inputLimit⟩
  have accepted := ShuffledIndex.accepted ok
  have eq : ShuffledIndex.finalIndex b (args a d) = selected m a i := by
    simp only [ShuffledIndex.finalIndex,args,h.count,h.index,h.seed,selected]
  rw [eq] at accepted
  rcases r with ⟨status,x,refx,held⟩|⟨_,⟨err,bad⟩,_⟩
  · rw [accepted] at refx
    cases refx
    have lt := Nat.lt_trans (selectedLt l.valid hi) (u64At_lt m (a.input+16))
    exact ⟨status,held.2.trans (ShuffledIndex.ofNatValue lt)⟩
  · rw [accepted] at bad
    contradiction

theorem sourceValue (l : Layout m a) (hi : i < width m a)
    (same : ∀ q, Source a q → b q = m q) :
    u64At b (source a (selected m a i)) = memberAt m a i :=
  readWordEq (l.entry.sourceFit (selectedLt l.valid hi))
    (fun _ h => same _ (l.entry.sourceRead (selectedLt l.valid hi) h))

end Lantern.Reference.ComputeCommittee
