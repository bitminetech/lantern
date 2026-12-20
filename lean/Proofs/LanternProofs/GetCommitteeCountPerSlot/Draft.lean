import LanternProofs.GetCommitteeCountPerSlot.Selection

namespace Lantern.Reference.GetCommitteeCountPerSlot
open Lantern.Models
attribute [local irreducible] count seed required keyMatches
set_option maxHeartbeats 1200000

variable {a : Args} {m b f t : Memory} {q i j p n v : Nat} {stk text : Address → Prop}

structure Stored (m b : Memory) (p n v : Nat) : Prop where
  value : readLE b p n = v
  away : ∀ x, ¬Within p n x → b x = m x

theorem Stored.before (h : Stored b f p n v) (prev : Before stk m b)
    (inStack : ∀ x, Within p n x → stk x) : Before stk m f :=
  fun x hx => (h.away x fun bad => hx (inStack x bad)).trans (prev x hx)

theorem Stored.kept (h : Stored b f p n v) (fit : Fits i j)
    (apart : Apart p n i j) : SameBytes b f i j := by
  intro k hk
  have eq : (addr (i+k)).toNat = i+k := Nat.mod_eq_of_lt (by unfold Fits at fit;omega)
  exact h.away _ (by unfold Within;rw [eq];unfold Apart at apart;omega)

theorem capacityInput (c : Cache m a) : Input a m (a.cache+8) a.capacity := by
  have sz := c.room
  have fit := c.extent
  have al := c.aligned
  exact ⟨by unfold Fits at *;omega,by omega,fun _ w => .inr (.inr (.inr (by
    unfold Within at *;omega))),c.cap⟩

theorem Cache.strideBound (c : Cache m a) : stride a < 2^64 ∧ a.cache+24 < 2^64 := by
  have sz := c.room
  have fit := c.extent
  unfold Fits at fit
  unfold stride at *
  omega

/-- The 16 words consumed by committee_find, in wire order. -/
def payload (m b : Memory) (a : Args) (q i : Nat) :=
  if i = 0 then 1 else if i = 1 then u64At m a.epoch else if i = 2 then 4
  else if i = 15 then stride a else u64At b (q+8*(i-3))

theorem payloadLt (c : Cache m a) : payload m b a q i < 2^64 := by
  unfold payload
  split
  · decide
  split
  · exact GetRandaoMix.u64At_lt _ _
  split
  · decide
  split
  · exact c.strideBound.1
  · exact GetRandaoMix.u64At_lt _ _

/-- The source key is unchanged while the query is assembled in ascending
address order. The final two slots are for the returned index and table base. -/
structure Draft (m b f : Memory) (a : Args) (q i : Nat) : Prop where
  fit : Fits q 240
  source : SameBytes b f q 96
  written : ∀ j, j < i → u64At f (q+96+8*j) = payload m b a q j

theorem Draft.start (d : Space a stk text q) : Draft m b b a q 0 :=
  ⟨d.fit,fun _ _ => rfl,fun _ h => False.elim (Nat.not_lt_zero _ h)⟩

theorem Draft.get (d : Draft m b f a q i) (j : Nat) (lt : j < 12) :
    u64At f (q+8*j) = payload m b a q (j+3) := by
  rw [sameWord d.source (by omega) (by omega)]
  simp [payload,show j+3 ≠ 15 by omega,show j+3 ≠ 1 by omega,show j+3 ≠ 2 by omega]

theorem Draft.push (d : Draft m b f a q i)
    (s : Stored f t (q+96+8*i) 8 (payload m b a q i)) (lt : i < 16) :
    Draft m b t a q (i+1) := by
  have ft := d.fit
  unfold Fits at ft
  refine ⟨d.fit,fun k hk => (s.kept (i := q) (j := 96) (by unfold Fits;omega)
    (Or.inr (by omega)) k hk).trans (d.source k hk),?_⟩
  intro j hj
  by_cases eq : j = i
  · subst j;exact s.value
  exact (sameRead (s.kept (by unfold Fits;omega) (Or.inr (by omega)))).trans (d.written _ (by omega))

theorem Draft.seal (d : Draft m b f a q 16)
    (s : Stored f t (q+232) 8 (a.cache+24)) (key : Key m b a q) :
    Query m t a (q+96) ∧ u64At t (q+232) = a.cache+24 := by
  have ft := d.fit
  unfold Fits at ft
  have all (j : Nat) (hj : j < 16) : u64At t (q+96+8*j) = payload m b a q j :=
    (sameRead (s.kept (by unfold Fits;omega) (Or.inr (by omega)))).trans (d.written _ hj)
  refine ⟨queryComplete key (all 0 (by decide)) (all 1 (by decide)) (all 2 (by decide))
    ?_ (all 15 (by decide)),s.value⟩
  intro j hj
  rw [show q+120+8*j = q+96+8*(j+3) by omega,all _ (by omega)]
  simp [payload,show j+3 ≠ 15 by omega,show j+3 ≠ 1 by omega,show j+3 ≠ 2 by omega]

end Lantern.Reference.GetCommitteeCountPerSlot
