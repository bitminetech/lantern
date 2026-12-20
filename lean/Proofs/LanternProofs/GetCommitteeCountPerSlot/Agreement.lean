import LanternProofs.GetCommitteeCountPerSlot.Count

namespace Lantern.Reference.GetCommitteeCountPerSlot

open Lantern.Models Lantern.Contract
open GetActiveValidatorIndices (validatorsCountAt validatorsPartOffsetAt collectActive)

attribute [local irreducible] count seed required keyMatches
set_option maxHeartbeats 1000000
variable {a : Args} {m : Memory} {i n : Nat}

def total (m : Memory) (a : Args) := validatorsCountAt a.preset m a.state
def tally (m : Memory) (a : Args) := active a.preset m a.state a.epoch
def answer (m : Memory) (a : Args) := (count a.preset m a.state a.epoch).toNat

theorem countLt (he : Entry m a) : total m a < 2^58 := by
  have e := he.extent
  have f := he.stateFit
  unfold Fits at f
  unfold total
  omega

theorem scratchLt (he : Entry m a) : required m a < 2^64 := by
  have h := countLt he
  unfold total at h
  unfold required
  omega

theorem scan (he : Entry m a) :
    answer m a = countOf a.preset (tally m a (total m a)) :=
  countFromActive (Nat.lt_trans (countLt he) (by decide))

theorem small (he : Entry m a) (lo : total m a < 2 * 2^divisorShift a.preset) :
    answer m a = 1 := by
  rw [scan he]
  exact threshold (Nat.lt_of_le_of_lt activeBound lo)

theorem stop (he : Entry m a) (hi : i ≤ total m a)
    (enough : maximum a.preset * 2^divisorShift a.preset ≤ tally m a i) :
    answer m a = maximum a.preset := by
  rw [scan he]
  apply saturated
  apply Nat.le_trans enough
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hi
  rw [hd,tally,active,active,GetActiveValidatorIndices.collectActive_add,List.length_append]
  exact Nat.le_add_right ..

theorem activeMatches (c : Cache m a) (lt : i < 4) (k : keyMatches m a i) :
    u64At m (row a i+16) = tally m a (total m a) := by
  have same := (c.sound i lt k).2.length_eq
  rw [cachedIndices,List.length_map,List.length_range,
    GetActiveValidatorIndices.ref_length_eq_collectActive] at same
  exact same

theorem cached (he : Entry m a) (present : a.cache ≠ 0)
    (lt : i < 4) (k : keyMatches m a i) :
    answer m a = countOf a.preset (u64At m (row a i+16)) := by
  have c := he.cache
  rw [ite_eq_right present] at c
  rw [activeMatches c lt k,scan he]

theorem searchFound {f : CommitteeFind.Args} {j : Nat}
    (found : CommitteeFind.search m f j n ≠ CommitteeFind.missing) :
    let r := CommitteeFind.search m f j n
    j ≤ r ∧ r < j+n ∧ CommitteeFind.hit m f r := by
  induction n generalizing j with
  | zero => exact (found rfl).elim
  | succ n ih =>
    dsimp only
    rw [CommitteeFind.more] at found ⊢
    split at found
    · rename_i hk
      rw [ite_eq_left hk]
      exact ⟨Nat.le_refl _,by omega,hk⟩
    · rename_i hk
      rw [ite_eq_right hk]
      obtain ⟨h1,h2,h3⟩ := ih found
      exact ⟨by omega,by omega,h3⟩

theorem foundIndex {f : CommitteeFind.Args} (four : f.count = 4)
    (found : CommitteeFind.ref m f ≠ CommitteeFind.missing) :
    CommitteeFind.ref m f < 4 ∧ CommitteeFind.hit m f (CommitteeFind.ref m f) := by
  rw [CommitteeFind.ref_eq] at found ⊢
  have h := searchFound found
  rw [Nat.zero_add,four] at h
  rw [four]
  exact h.2

end Lantern.Reference.GetCommitteeCountPerSlot
