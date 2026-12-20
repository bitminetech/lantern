import LanternProofs.StorePrune.Execution

namespace Lantern.Reference.StorePrune
open Lantern.Models
open Lantern.Reference.GetCommitteeCountPerSlot (Before Stored sameRead)
open Lantern.Reference.GetCurrentStoreEpoch (u64At_lt)
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {m b c d : Memory} {a : Args} {i j k f p n x : Nat} {q : Address}
def outcome (m : Memory) (a : Args) :=
  if required a ≤ a.room then
    match find m a a.blocks with
    | none => Outcome.unknown
    | some _ => Outcome.success
  else Outcome.short

theorem statusNat (v : Outcome) : (addr v.status).toNat = v.status := by cases v <;> decide

theorem outcomeOf {v : Outcome} (h : result m a v.status b) : v = outcome m a := by
  unfold outcome
  unfold result at h
  split
  · rename_i yes
    rw [ite_eq_left yes] at h
    cases eq : find m a a.blocks <;> rw [eq] at h <;>
      cases v <;> first | rfl | (exfalso;have absurd := h.1;revert absurd;decide)
  · rename_i no
    rw [ite_eq_right no] at h
    cases v <;> first | rfl | (exfalso;have absurd := h.1;revert absurd;decide)

theorem commonPath (he : Entry m a) (hb : Entry b a) (eq : ∀ q, Readable a q → m q = b q) :
    path m a = path b a ∧ outcome m a = outcome b a := by
  obtain ⟨walk,hit⟩ := samePath he hb eq
  refine ⟨walk,?_⟩
  unfold outcome;rw [hit]

end Lantern.Reference.StorePrune
