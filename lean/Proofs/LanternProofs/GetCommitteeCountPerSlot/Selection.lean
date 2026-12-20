import LanternProofs.GetCommitteeCountPerSlot.Header
import LanternProofs.GetCommitteeCountPerSlot.Dispatch

namespace Lantern.Reference.GetCommitteeCountPerSlot

open Lantern.Models
attribute [local irreducible] count seed required keyMatches tally total answer
set_option maxHeartbeats 1600000
variable {a : Args} {m b f : Memory} {i j q : Nat}

def selected (a : Args) (i : Nat) := if i = CommitteeFind.missing then 0 else row a i

/-- The private query is followed by the index produced by committee_find
and the table base saved by its caller. -/
structure Selection (m b : Memory) (a : Args) (q i : Nat) : Prop where
  width : u64At b (q+216) = stride a
  index : u64At b (q+224) = i
  table : u64At b (q+232) = a.cache+24
  cache : Cache m a
  hit : i ≠ CommitteeFind.missing →
    i < 4 ∧ Completed m a (u64At m (row a i+16))

theorem selection (he : Entry m a) (present : a.cache ≠ 0)
    (table : SameBytes m b a.cache a.cacheBytes) (query : Query m b a (q+96))
    (pointer : u64At b (q+232) = a.cache+24)
    (width : SameBytes b f (q+216) 8) (save : SameBytes b f (q+232) 8)
    (out : u64At f (q+224) = CommitteeFind.ref b (probe a (q+96))) :
    Selection m f a q (CommitteeFind.ref b (probe a (q+96))) := by
  have c := he.cache
  rw [ite_eq_right present] at c
  refine ⟨(sameRead width).trans query.step,out,(sameRead save).trans pointer,c,?_⟩
  intro ok
  obtain ⟨lt,correct⟩ := fromProbe he present table query rfl ok
  have hi := c.reaches lt
  have lo : a.cache ≤ row a (CommitteeFind.ref b (probe a (q+96))) := by unfold row;omega
  rw [sameWord table (x := row a (CommitteeFind.ref b (probe a (q+96)))+16)
    (by omega) (by omega)] at correct
  exact ⟨lt,GetRandaoMix.u64At_lt _ _,correct⟩

theorem Selection.bound (s : Selection m b a q i) : i < 2^64 :=
  s.index ▸ GetRandaoMix.u64At_lt _ _

theorem Selection.indexTest (s : Selection m b a q i) :
    addr i = -1 ↔ i = CommitteeFind.missing := by
  constructor
  · intro h
    have v := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt s.bound] at v
    exact v
  · intro h;rw [h];rfl

theorem Selection.zero (s : Selection m b a q i) :
    addr (selected a i) = 0 ↔ i = CommitteeFind.missing := by
  unfold selected
  by_cases h : i = CommitteeFind.missing
  · rw [ite_eq_left h];exact iff_of_true rfl h
  rw [ite_eq_right h]
  have hi := s.cache.reaches (s.hit h).1
  have limit := s.cache.extent
  have lo : a.cache+24 ≤ row a i := Nat.le_add_right ..
  have bound : row a i < 2^64 := by unfold Fits at limit;omega
  refine iff_of_false (fun t => ?_) h
  have v := congrArg BitVec.toNat t
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt bound] at v
  change row a i = 0 at v
  omega

theorem Selection.address (s : Selection m b a q i) :
    (if addr i = -1 then 0 else addr i * addr (stride a) + addr (a.cache+24)) =
      addr (selected a i) := by
  simp only [s.indexTest,selected]
  split
  · rfl
  · simp only [row,addr,BitVec.ofNat_add,BitVec.ofNat_mul,BitVec.add_comm]

theorem Selection.input (s : Selection m b a q i) (hit : i ≠ CommitteeFind.missing) :
    Input a m (row a i+16) (u64At m (row a i+16)) := by
  have hi := s.cache.reaches (s.hit hit).1
  have limit := s.cache.extent
  have lo : a.cache+24 ≤ row a i := Nat.le_add_right ..
  have al := s.cache.aligned
  have width : stride a % 8 = 0 := by unfold stride;omega
  have off : i*stride a % 8 = 0 := by rw [Nat.mul_mod,width,Nat.mul_zero]
  refine ⟨by unfold Fits at *;omega,by unfold row;omega,fun _ h => .inr (.inr (.inr ?_)),rfl⟩
  unfold Within at *
  omega

theorem tally_agree (he : Entry m a) (hs : SameBytes m b a.state a.extent)
    (ep : SameBytes m b a.epoch 8) (hj : j ≤ total m a) : tally b a j = tally m a j := by
  have start := (stateHeader he hs).2.1
  induction j with
  | zero => unfold tally;rfl
  | succ j ih =>
    have alive : live b a j = live m a j := by
      apply propext
      unfold live
      rw [cursorEq b,start,← cursorEq m]
      exact liveAt he hj hs ep
    rw [liveStep,liveStep,ih (by omega)]
    simp only [alive]

theorem tally_route (he : Entry m a) (hs : SameBytes m b a.state a.extent)
    (ep : SameBytes m b a.epoch 8) :
    tally b a (route b a 0).length = tally m a (route m a 0).length := by
  rw [route_agree he hs ep]
  exact tally_agree he hs ep route_length

end Lantern.Reference.GetCommitteeCountPerSlot
