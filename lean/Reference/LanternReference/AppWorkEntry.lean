import LanternReference.AppBufFind

namespace Lantern.Reference.AppWorkEntry

open Lantern.Models Lantern.Contract EthLib.Base
export NodeFindHandle (Args argsList Readable Entry atIndex hit alignedAt word
  countBound nextIndex fitAt hit_iff missing)

/-- BufferId zero requests no buffer. A present id denotes the first matching
    record, numbered from one so neither sentinel can denote a live record. -/
def lookup (key : Nat) (handle : Nat → Nat) (first n : Nat) : Nat :=
  (((List.range' first n).find? (fun j => handle j == key)).map (· + 1)).getD missing

def ref (m : Memory) (a : Args) : Nat :=
  let key := SeenSize.ethRead m a.query 8
  if key = 0 then 0 else
    lookup key (fun i => SeenSize.ethRead m (atIndex a i) 8) 0 a.count

def search (m : Memory) (a : Args) (i n : Nat) :=
  lookup (u64At m a.query) (fun j => u64At m (atIndex a j)) i n

theorem empty (m : Memory) (a : Args) (i : Nat) : search m a i 0 = missing := rfl

theorem more (m : Memory) (a : Args) (i n : Nat) :
    search m a i (n+1) = if hit m a i then i+1 else search m a (i+1) n := by
  by_cases eq : u64At m (atIndex a i) = u64At m a.query
  · simp [search,lookup,List.range'_succ,hit,eq]
  · simp [search,lookup,List.range'_succ,hit,eq]

theorem ref_eq (m : Memory) (a : Args) :
    ref m a = if u64At m a.query = 0 then 0 else search m a 0 a.count := by
  simp only [ref,search,SeenSize.ethRead_eq,u64At]
  rfl

theorem indexBound {m : Memory} {a : Args} (he : Entry m a) (i : Nat) (hi : i < a.count) :
    i+1 < missing := by
  have fit := he.tableFit
  unfold Fits at fit
  have h := Nat.mul_le_mul_left a.count (he.room (by omega))
  unfold missing
  omega

theorem searchBound {m : Memory} {a : Args} (h : Entry m a) (i n : Nat)
    (total : i+n = a.count) : search m a i n < 2^64 := by
  induction n generalizing i with
  | zero => rw [empty]; decide
  | succ k ih =>
    rw [more]
    split
    · have := countBound h; omega
    · exact ih (i+1) (by omega)

def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  status = Status.OK ∧ HoldsU64 m' a.out (ref m a)

def spec : Spec Args where
  name := "lantern_app_work_entry"
  entry := Entry
  readable := fun _ a x => Readable a x
  writable := fun _ a x => Within a.out 8 x
  state := fun _ _ _ => False
  resourceFootprint := fun _ _ _ => False
  result := result
  sufficient := fun _ _ => True
  secret := fun _ _ _ => False
  callees := []
  effects := fun _ _ _ es => es = []
  stackBound
    | .x86_64, _, _ => 8
    | _, _, _ => 0

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro m a status m' _ _ h
  have hz : status = Status.OK := h.1
  rw [hz]
  decide

abbrev ControlTrace (machine : Machine Args)
    (executed : machine.Env → machine.Final → List Address → Prop) : Prop :=
  ∀ (e₁ e₂ : machine.Env) (m₁ m₂ : Memory) (a : Args) (f₁ f₂ : machine.Final)
    (pcs₁ pcs₂ : List Address), Entry m₁ a → Entry m₂ a →
    machine.admissible e₁ m₁ a → machine.admissible e₂ m₂ a → machine.samePublic e₁ e₂ →
    (∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) →
    executed e₁ f₁ pcs₁ → executed e₂ f₂ pcs₂ → pcs₁ = pcs₂

end Lantern.Reference.AppWorkEntry
