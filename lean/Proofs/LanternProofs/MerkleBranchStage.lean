import LanternProofs.MerkleBranch

namespace Lantern.Reference.MerkleBranch

open ForkDataRoot (Wrote)
variable {m b c : Memory} {x y d p n j : Nat}

/-- One load/store per word, alternating between the two children. -/
def dest (d j : Nat) := d+24+32*(j%2)+8*(j/2)
def src (x y j : Nat) := (if j%2 = 0 then x else y)+8*(j/2)

structure Staged (m b : Memory) (d x y n : Nat) : Prop where
  frame : ∀ z, ¬Within (d+24) 72 z → b z = m z
  word : ∀ j, j < n → u64At b (dest d j) = u64At m (src x y j)

theorem stageStart (m : Memory) (d x y : Nat) : Staged m m d x y 0 :=
  ⟨fun _ _ => rfl,fun _ h => absurd h (Nat.not_lt_zero _)⟩

theorem stageFit (fit : Fits d 128) (hn : n < 8) : Fits (dest d n) 8 := by
  unfold dest Fits at *
  omega

theorem Staged.next (h : Staged m b d x y n) (fit : Fits d 128) (hn : n < 8)
    (w : Wrote b c (dest d n) 8 (u64At m (src x y n))) : Staged m c d x y (n+1) := by
  constructor
  · intro z hz
    exact (w.frame z (by unfold Within dest at *;omega)).trans (h.frame z hz)
  · intro j hj
    by_cases eq : j = n
    · subst j;exact w.value
    have le : j < n := by omega
    refine (readWordEq (stageFit fit (by omega : j < 8)) ?_).trans (h.word j le)
    intro z hz
    apply w.frame
    intro bad
    unfold Within dest at hz bad
    by_cases same : j%2 = n%2 <;> omega

theorem sameRoot (a b : Memory) (p q : Nat)
    (q0 : u64At a p = u64At b q) (q1 : u64At a (p+8) = u64At b (q+8))
    (q2 : u64At a (p+16) = u64At b (q+16)) (q3 : u64At a (p+24) = u64At b (q+24)) :
    rootAt a p = rootAt b q :=
  foldZero.mp (by simp only [fold,diffZero,chunkEq]; exact ⟨⟨⟨⟨trivial,q0⟩,q1⟩,q2⟩,q3⟩)

theorem Staged.finish (h : Staged m b d x y 8) (fit : Fits d 128)
    (w : Wrote b c (d+88) 8 64) :
    PairReady c d (rootAt m x) (rootAt m y) ∧
    ∀ z, ¬Within (d+24) 72 z → c z = m z := by
  have ok (j) (hj : j < 8) : u64At c (dest d j) = u64At m (src x y j) := by
    refine (readWordEq (stageFit fit hj) ?_).trans (h.word j hj)
    intro z hz
    apply w.frame
    unfold Within dest at *
    omega
  refine ⟨⟨⟨by decide,w.value⟩,?_,?_⟩,fun z hz =>
    (w.frame z (by unfold Within at *;omega)).trans (h.frame z hz)⟩
  · exact sameRoot _ _ _ _ (ok 0 (by decide)) (ok 2 (by decide)) (ok 4 (by decide)) (ok 6 (by decide))
  · exact sameRoot _ _ _ _ (ok 1 (by decide)) (ok 3 (by decide)) (ok 5 (by decide)) (ok 7 (by decide))

end Lantern.Reference.MerkleBranch
