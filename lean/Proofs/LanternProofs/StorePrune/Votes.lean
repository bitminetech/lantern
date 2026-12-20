import LanternProofs.StorePrune.Index

namespace Lantern.Reference.StorePrune
open Lantern.Models
open Lantern.Reference.GetCommitteeCountPerSlot (Before Stored sameRead)
open Lantern.Reference.GetCurrentStoreEpoch (u64At_lt)
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {m b c d : Memory} {a : Args} {i j k f p n x : Nat} {q : Address}
theorem voterBounds (h : Entry m a) (hi : i < a.validators) :
    row a a.blocks ≤ voter a i ∧ voter a i + 32 ≤ a.store+a.extent ∧
    (voter a i+8)%8 = 0 ∧ Fits (voter a i+8) 8 := by
  have sz := extent h
  have al := h.storeAligned
  have ao := h.aligned
  unfold voter Fits;omega

theorem Relocated.frame (h : Entry m a) (hi : i < a.blocks)
    (inv : Relocated m b a f i) (away : Away b c p n)
    (ap : p+n ≤ base a ∨ row a a.blocks ≤ p) : Relocated m c a f i := by
  intro off al ht
  have le := rank_le m a f i
  have bd := rowBounds h (i:=rank m a f i) (by omega)
  have fit := (rowWord h (i:=rank m a f i) (by omega) ht al).1
  rw [away.word fit (by unfold Apart;omega)]
  exact inv off al ht

structure Votes (m b : Memory) (a : Args) (f i : Nat) : Prop where
  entries : Table m b a f a.blocks
  rows : ∀ j, j < a.blocks → keep m a f j → Relocated m b a f j
  done : ∀ j, j < i → latest b a j = remap m a f (latest m a j)
  outside : ∀ q, Within a.store a.extent q →
    ¬Within (base a) (rank m a f a.blocks * stride a.preset) q →
    (∀ j, j < i → ¬Within (voter a j+8) 8 q) → b q = m q

theorem Votes.start (inv : Rows m b a f a.blocks) : Votes m b a f 0 :=
  ⟨inv.entries,inv.done,fun _ hj => False.elim (Nat.not_lt_zero _ hj),
    fun q hq away _ => inv.outside q hq away⟩

theorem Votes.read (h : Entry m a) (inv : Votes m b a f i) (hi : i < a.validators) :
    latest b a i = latest m a i := by
  have sz := extent h
  have bd := voterBounds h hi
  have endRows := row_le a (rank_le m a f a.blocks)
  unfold latest
  apply wordEq bd.2.2.2
  intro q hq
  apply inv.outside
  · unfold Within at *;omega
  · unfold row at endRows bd
    unfold Within at *;omega
  intro j hj
  unfold Within voter at *
  omega

theorem Votes.advance (h : Entry m a) (ok : required a ≤ a.room)
    (hi : i < a.validators) (inv : Votes m b a f i)
    (away : Away b c (voter a i+8) 8)
    (value : latest c a i = remap m a f (latest m a i)) : Votes m c a f (i+1) := by
  have sz := extent h
  have bd := voterBounds h hi
  refine ⟨inv.entries.preserve h ok away (by omega) (by omega),
    fun j hj live => (inv.rows j hj live).frame h hj away (.inr (by omega)),?_,?_⟩
  · intro j hj
    by_cases same : j = i
    · subst j;exact value
    have fit := (voterBounds h (i:=j) (by omega)).2.2.2
    unfold latest
    rw [away.word fit (by unfold Apart voter;omega)]
    exact inv.done j (by omega)
  intro q hq older diff
  exact (away q (diff i (by omega))).trans (inv.outside q hq older fun j hj => diff j (by omega))

theorem Votes.skip (h : Entry m a) (ok : required a ≤ a.room) (hi : i < a.validators)
    (inv : Votes m b a f i) (out : a.blocks ≤ latest m a i) : Votes m b a f (i+1) := by
  apply inv.advance h ok hi (fun _ _ => rfl)
  rw [remap,ite_eq_right (Nat.not_lt.mpr out)]
  exact inv.read h hi

theorem Votes.publish (h : Entry m a) (inv : Votes m b a f a.validators)
    (write : Stored b c (a.store+272) 8 (rank m a f a.blocks)) :
    Compact m c a f := by
  have aw : Away b c (a.store+272) 8 := write.away
  refine ⟨write.value,fun j hj live => (inv.rows j hj live).frame h hj aw
    (.inl (by unfold base;rw [show fixed = 2224 by rfl];omega)),?_,?_⟩
  · intro j hj
    have sz := extent h
    have bd := voterBounds h hj
    unfold latest
    rw [aw.word bd.2.2.2 (by unfold Apart;omega)]
    exact inv.done j hj
  intro q hq stable
  refine (write.away q fun hw => stable (.inl hw)).trans (inv.outside q hq
    (fun hit => stable (.inr (.inl hit))) ?_)
  exact fun j hj hit => stable (.inr (.inr ⟨j,hj,hit⟩))

end Lantern.Reference.StorePrune
