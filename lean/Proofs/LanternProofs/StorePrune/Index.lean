import LanternProofs.StorePrune.Bounds

namespace Lantern.Reference.StorePrune
open Lantern.Models
open Lantern.Reference.GetCommitteeCountPerSlot (Before Stored sameRead)
open Lantern.Reference.GetCurrentStoreEpoch (u64At_lt)
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {m b c d : Memory} {a : Args} {i j k f p n x : Nat} {q : Address}
def Away (b c : Memory) (p n : Nat) := ∀ q, ¬Within p n q → c q = b q

theorem Away.word (hw : Away b c p n) (fit : Fits i 8) (ap : Apart p n i 8) :
    u64At c i = u64At b i := by
  apply wordEq fit
  intro q hq
  apply hw
  unfold Within at *
  unfold Apart at ap
  omega

theorem Away.grow (hw : Away b c p n) (lo : i ≤ p) (hi : p+n ≤ i+j) :
    Away b c i j := by
  intro q hq;apply hw;unfold Within at *;omega

theorem Away.trans (h : Away b c p n) (k : Away c d p n) : Away b d p n :=
  fun q hn => (k q hn).trans (h q hn)

def Table (m b : Memory) (a : Args) (f n : Nat) :=
  ∀ j, j < n → u64At b (cell a j) = remap m a f j

structure Mapping (m b : Memory) (a : Args) (f i : Nat) : Prop where
  entries : Table m b a f i
  store : ∀ q, Within a.store a.extent q → b q = m q

theorem Mapping.start (store : ∀ q, Within a.store a.extent q → b q = m q) :
    Mapping m b a f 0 := ⟨fun _ hj => False.elim (Nat.not_lt_zero _ hj),store⟩

theorem Mapping.append (h : Entry m a) (ok : required a ≤ a.room)
    (hi : i < a.blocks) (inv : Mapping m b a f i)
    (hw : Stored b c (cell a i) 8 (remap m a f i)) : Mapping m c a f (i+1) := by
  constructor
  · intro j hj
    by_cases eq : j = i
    · subst j;exact hw.value
    have keep := hw.kept (tableWord h ok (i:=j) (by omega)).1 (by unfold Apart cell;omega)
    exact (sameRead keep).trans (inv.entries j (by omega))
  intro q hq
  have ap := tableApart h ok
  refine (hw.away q ?_).trans (inv.store q hq)
  intro hw
  have hit := (tableWord h ok hi).2.2 _ hw
  unfold Apart at ap
  unfold Within at *
  omega

theorem Table.preserve (h : Entry m a) (ok : required a ≤ a.room)
    (inv : Table m b a f a.blocks) (hw : Away b c p n)
    (lo : a.store ≤ p) (hi : p+n ≤ a.store+a.extent) :
    Table m c a f a.blocks := by
  intro j hj
  have ap := tableApart h ok
  have fit := (tableWord h ok hj).1
  unfold Apart at ap
  exact (hw.word fit (by unfold Apart cell;omega)).trans (inv j hj)

def parentIndex (m : Memory) (a : Args) (f i : Nat) :=
  if i = f then missing else remap m a f (parent m a i)

def payloadIndex (m : Memory) (a : Args) (f i : Nat) :=
  remap m a f (payloadParent m a i)

/-- The copy stage may skip an identity move. Both cases preserve everything
outside the selected destination and transport every aligned node word. -/
structure Moved (b c : Memory) (a : Args) (src dst : Nat) : Prop where
  away : Away b c (row a dst) (stride a.preset)
  words : ∀ off, off%8 = 0 → off+8 ≤ stride a.preset →
    u64At c (row a dst+off) = u64At b (row a src+off)

theorem Moved.same (b : Memory) (a : Args) (src : Nat) : Moved b b a src src :=
  ⟨fun _ _ => rfl,fun _ _ _ => rfl⟩

structure Rows (m b : Memory) (a : Args) (f i : Nat) : Prop where
  entries : Table m b a f a.blocks
  done : ∀ j, j < i → keep m a f j → Relocated m b a f j
  outside : ∀ q, Within a.store a.extent q →
    ¬Within (base a) (rank m a f i * stride a.preset) q → b q = m q

theorem Rows.start (h : Entry m a) (hf : f < a.blocks) (inv : Mapping m b a f a.blocks) :
    Rows m b a f f := by
  refine ⟨inv.entries,?_,fun q hq _ => inv.store q hq⟩
  intro j hj live
  rw [earlier h (by omega) hj] at live
  contradiction

theorem Rows.skip (inv : Rows m b a f i) (dead : keep m a f i = false) :
    Rows m b a f (i+1) := by
  refine ⟨inv.entries,?_,?_⟩
  · intro j hj live
    by_cases eq : j = i
    · subst j;rw [dead] at live;contradiction
    exact inv.done j (by omega) live
  rw [rank,dead]
  exact inv.outside

theorem Rows.read (h : Entry m a) (inv : Rows m b a f i) (hi : i < a.blocks)
    (hp : p%8 = 0) (ht : p+8 ≤ stride a.preset) :
    u64At b (row a i+p) = u64At m (row a i+p) := by
  obtain ⟨fit,_,inside⟩ := rowWord h hi ht hp
  apply wordEq fit
  intro q hq
  apply inv.outside q (inside q hq)
  have le := row_le a (rank_le m a f i)
  unfold row at le hq
  unfold Within at hq ⊢
  omega

theorem Rows.advance (h : Entry m a) (ok : required a ≤ a.room)
    (hi : i < a.blocks) (inv : Rows m b a f i) (live : keep m a f i)
    (away : Away b c (row a (rank m a f i)) (stride a.preset))
    (now : Relocated m c a f i) : Rows m c a f (i+1) := by
  have dst := rank_le m a f i
  have bound := rowBounds h (i:=rank m a f i) (by omega)
  have sz := extent h
  have start : a.store ≤ base a := Nat.le_add_right ..
  refine ⟨inv.entries.preserve h ok away (by omega) (by omega),?_,?_⟩
  · intro j hj old
    by_cases eq : i = j
    · subst j;exact now
    intro off al ht
    have lt := rank_lt (show j < i by omega) old
    have separate := separated a lt
    have fit := (rowWord h (i:=rank m a f j) (by omega) ht al).1
    rw [away.word fit (by unfold Apart;omega)]
    exact inv.done j (by omega) old off al ht
  intro q hq outside
  rw [rank,ite_eq_left live,Nat.succ_mul] at outside
  unfold Within at outside
  exact (away q (by unfold Within row;omega)).trans (inv.outside q hq (by unfold Within;omega))

theorem Rows.move (h : Entry m a) (ok : required a ≤ a.room)
    (hi : i < a.blocks) (inv : Rows m b a f i) (live : keep m a f i)
    (copy : Moved b c a i (rank m a f i)) {e : Memory}
    (one : Stored c d (row a (rank m a f i)+80) 8 (parentIndex m a f i))
    (two : Stored d e (row a (rank m a f i)+264) 8 (payloadIndex m a f i)) :
    Rows m e a f (i+1) := by
  have sz := (stride_bounds a.preset).1
  have dst := rank_le m a f i
  have first : Away c d _ _ := one.away
  have last : Away d e _ _ := two.away
  apply inv.advance h ok hi live
    ((copy.away.trans (first.grow (by omega) (by omega))).trans (last.grow (by omega) (by omega)))
  intro off al ht
  have fit := (rowWord h (i:=rank m a f i) (by omega) ht al).1
  by_cases fst : off = 80
  · subst off
    rw [last.word fit (by unfold Apart;omega),ite_eq_left rfl]
    exact one.value
  rw [ite_eq_right fst]
  by_cases snd : off = 264
  · subst off;rw [ite_eq_left rfl];exact two.value
  rw [ite_eq_right snd,last.word fit (by unfold Apart;omega),first.word fit (by unfold Apart;omega),
      copy.words off al ht,inv.read h hi al ht]

end Lantern.Reference.StorePrune
