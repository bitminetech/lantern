import LanternProofs.GetCommitteeCountPerSlot.Space

namespace Lantern.Reference.GetCommitteeCountPerSlot

open Lantern.Models
open GetActiveValidatorIndices (validatorsOffset validatorsCountOffset)
attribute [local irreducible] count seed keyMatches
set_option maxHeartbeats 2000000

variable {a : Args} {m b : Memory} {i j n fuel : Nat}

def entered (m : Memory) (a : Args) (i : Nat) :=
  u64At m (cursor m a i+104) ≤ u64At m a.epoch
def unexited (m : Memory) (a : Args) (i : Nat) :=
  u64At m a.epoch < u64At m (cursor m a i+112)
instance (m : Memory) (a : Args) (i : Nat) : Decidable (entered m a i) := by
  unfold entered;infer_instance
instance (m : Memory) (a : Args) (i : Nat) : Decidable (unexited m a i) := by
  unfold unexited;infer_instance

/-- All information needed to derive the addresses, branches and exit of a scan iteration. -/
structure Lap where
  ptr : Nat
  started : Bool
  active : Bool
  saturated : Bool
  remaining : Bool
  deriving DecidableEq

def lap (m : Memory) (a : Args) (i : Nat) : Lap :=
  ⟨cursor m a i,decide (entered m a i),decide (live m a i),
    decide (cutoff a.preset ≤ tally m a (i+1)),decide (i+1 < total m a)⟩

def Lap.next (l : Lap) := !l.saturated && l.remaining

theorem next_iff : (lap m a i).next = true ↔
    tally m a (i+1) < cutoff a.preset ∧ i+1 < total m a := by
  simp [Lap.next,lap]

theorem Scanning.next (sc : Scanning m a i) (run : (lap m a i).next = true) :
    Scanning m a (i+1) :=
  sc.more (next_iff.mp run).1 (by have := (next_iff.mp run).2;omega)

theorem Scanning.finish (he : Entry m a) (sc : Scanning m a i) (done : (lap m a i).next = false) :
    Completed m a (tally m a (i+1)) := by
  have h : ¬ (lap m a i).next = true := by rw [done];decide
  rw [next_iff] at h
  have := sc.index
  exact sc.done he (by omega)

def itinerary (m : Memory) (a : Args) (i : Nat) : Nat → List Lap
  | 0 => []
  | k+1 =>
    let cur := lap m a i
    cur :: (if cur.next then itinerary m a (i+1) k else [])

def route (m : Memory) (a : Args) (i : Nat) := itinerary m a i (total m a - i)

theorem route_step (sc : Scanning m a i) : route m a i =
    lap m a i :: (if (lap m a i).next then route m a (i+1) else []) := by
  have := sc.index
  unfold route
  rw [show total m a-i = (total m a-(i+1))+1 by omega,itinerary]

theorem route_length : (route m a i).length ≤ total m a-i := by
  suffices ∀ k i, (itinerary m a i k).length ≤ k from this _ _
  intro k
  induction k with
  | zero => intro i;exact Nat.le_refl _
  | succ k ih =>
    intro i
    rw [itinerary]
    rw [List.length_cons]
    apply Nat.succ_le_succ
    split
    · exact ih _
    · exact Nat.zero_le _

theorem route_prop {P : Lap → Prop} (sc : Scanning m a i)
    (each : ∀ j, Scanning m a j → P (lap m a j)) : ∀ l ∈ route m a i, P l := by
  suffices ∀ k j, Scanning m a j → ∀ l ∈ itinerary m a j k, P l from this _ _ sc
  intro k
  induction k with
  | zero => simp [itinerary]
  | succ k ih =>
    intro j hj l hl
    rw [itinerary] at hl
    rcases List.mem_cons.mp hl with rfl|more
    · exact each j hj
    split at more
    · rename_i next
      exact ih _ (hj.next next) _ more
    · contradiction

theorem route_cost {α : Type} (sc : Scanning m a i) (log : Lap → List α)
    (bound : ∀ j, Scanning m a j → (log (lap m a j)).length ≤ n) :
    ((route m a i).flatMap log).length ≤ n*(total m a-i) := by
  refine Nat.le_trans ?_ (Nat.mul_le_mul_left n route_length)
  have h := route_prop (P := fun l => (log l).length ≤ n) sc bound
  generalize route m a i = xs at h ⊢
  induction xs with
  | nil => simp
  | cons l ls ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ,Nat.add_comm]
    exact Nat.add_le_add (ih fun u hu => h u (List.mem_cons_of_mem l hu)) (h l (by simp))

theorem stateHeader (he : Entry m a) (hs : SameBytes m b a.state a.extent) :
    total b a = total m a ∧ baseOffset b a = baseOffset m a ∧ required b a = required m a := by
  have room := headerRoom he
  have len : total b a = total m a := sameWord (x := a.state + (validatorsOffset a.preset+8)) hs
    (by omega) (by omega)
  refine ⟨len,sameWord (x := a.state+validatorsOffset a.preset) hs (by omega) (by omega),?_⟩
  change 1048576+24+total b a*8 = 1048576+24+total m a*8
  rw [len]

theorem lap_agree (he : Entry m a) (hs : SameBytes m b a.state a.extent)
    (ep : SameBytes m b a.epoch 8) (lt : i < total m a) :
    lap b a i = lap m a i := by
  obtain ⟨len,start,_⟩ := stateHeader he hs
  have ptr (j : Nat) : cursor b a j = cursor m a j := by rw [cursorEq,cursorEq,start]
  have alive (j : Nat) (hj : j < total m a) : live b a j = live m a j := by
    apply propext
    unfold live
    rw [ptr]
    exact liveAt he hj hs ep
  have counts (j : Nat) (hj : j ≤ total m a) : tally b a j = tally m a j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [liveStep,liveStep,ih (by omega)]
      simp only [alive j hj]
  have room := cursorRoom he lt
  have first : entered b a i = entered m a i := by
    unfold entered
    rw [ptr,sameWord (x := cursor m a i+104) hs (by omega) (by omega),
      show u64At b a.epoch = u64At m a.epoch from sameRead ep]
  simp only [lap,first,alive i lt,len,ptr,counts (i+1) lt]

theorem route_agree (he : Entry m a) (hs : SameBytes m b a.state a.extent)
    (ep : SameBytes m b a.epoch 8) : route b a i = route m a i := by
  unfold route
  rw [(stateHeader he hs).1]
  by_cases hi : i ≤ total m a
  · suffices ∀ k j, j+k ≤ total m a → itinerary b a j k = itinerary m a j k from this _ _ (by omega)
    intro k
    induction k with
    | zero => intro j _;rfl
    | succ k ih =>
      intro j h
      rw [itinerary,itinerary,lap_agree he hs ep (by omega : j < total m a),ih (j+1) (by omega)]
  · rw [Nat.sub_eq_zero_of_le (by omega)]
    rfl

section
variable {S T : Type} (segment : S → S → List T → Prop) (log : Lap → List T)
    (invariant : Nat → S → Prop) (finished : Nat → S → Prop)

/-- Compose instruction-level iteration proofs. Each iteration must either
supply the next invariant or reach the post-loop PC with the exact tally. -/
theorem runScan (he : Entry m a)
    (join : ∀ {s t u x y}, segment s t x → segment t u y → segment s u (x++y))
    (step : ∀ j s, Scanning m a j → invariant j s →
      ∃ t, segment s t (log (lap m a j)) ∧
        (if (lap m a j).next then invariant (j+1) t else finished (tally m a (j+1)) t))
    {s : S} (sc : Scanning m a i) (init : invariant i s) :
    ∃ t n, segment s t ((route m a i).flatMap log) ∧ finished n t ∧ Completed m a n ∧ n = tally m a (i+(route m a i).length) := by
  suffices ∀ k j s, total m a - j ≤ k → Scanning m a j → invariant j s →
      ∃ t n, segment s t ((route m a j).flatMap log) ∧ finished n t ∧ Completed m a n ∧ n = tally m a (j+(route m a j).length) from
    this _ i s (Nat.le_refl _) sc init
  intro k
  induction k with
  | zero => intro j s le h _;have := h.index;omega
  | succ k ih =>
    intro j s le h valid
    obtain ⟨mid,part,progress⟩ := step j s h valid
    rw [route_step h,List.flatMap_cons]
    cases go : (lap m a j).next with
    | false =>
      rw [go] at progress
      simp only [Bool.false_eq_true,↓reduceIte,List.flatMap_nil,List.append_nil] at progress ⊢
      exact ⟨mid,_,part,progress,h.finish he go,rfl⟩
    | true =>
      rw [go,ite_eq_left rfl] at progress
      rw [ite_eq_left rfl]
      obtain ⟨t,n,tail,post,correct,eq⟩ := ih (j+1) mid (by omega) (h.next go) progress
      refine ⟨t,n,join part tail,post,correct,?_⟩
      rw [List.length_cons,show j+((route m a (j+1)).length+1) = j+1+(route m a (j+1)).length by omega,eq]

end
end Lantern.Reference.GetCommitteeCountPerSlot
