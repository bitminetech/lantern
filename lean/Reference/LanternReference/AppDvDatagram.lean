import LanternReference.SeenSize
import LanternReference.EpochReset

namespace Lantern.Reference.AppDvDatagram

open Lantern.Models Lantern.Contract

structure Args where
  preset : Preset
  event : Nat
  socket : Nat
  out : Nat
  flag : Nat
  bytes : Nat
  kind : Nat
  source : Nat
  target : Nat
  size : Nat
  capacity : Nat
  used : Nat
  deriving DecidableEq, Repr

def argsList (a : Args) := [a.event,a.socket,a.out,a.flag]
def padded (n : Nat) := (n+7)/8*8
def record (a : Args) := 56 + padded a.size
def words (a : Args) := 7 + (a.size+7)/8
def dst (a : Args) := a.out + a.used + 24
def dest (a : Args) (i : Nat) := dst a + i*8
def src (a : Args) (i : Nat) := a.event + i*8 + 8
def Readable (a : Args) (p : Address) :=
  Within a.event a.bytes p ∨ Within a.socket 8 p ∨ Within a.out a.capacity p

def Routed (a : Args) := a.kind = 24 ∧ a.source = a.target
def Wanted (a : Args) := Routed a ∧ a.size ≤ 1280
def Room (a : Args) := record a ≤ a.capacity-24-a.used
def Enough (a : Args) := Wanted a → Room a
instance (a : Args) : Decidable (Routed a) := by unfold Routed;infer_instance
instance (a : Args) : Decidable (Wanted a) := by unfold Wanted;infer_instance
instance (a : Args) : Decidable (Room a) := by unfold Room;infer_instance
instance (a : Args) : Decidable (Enough a) := by unfold Enough;infer_instance

def Writable (a : Args) (p : Address) :=
  Within a.flag 8 p ∨ (Wanted a ∧ Room a ∧ (Within (a.out+16) 8 p ∨ Within (dst a) (record a) p))

structure Entry (m : Memory) (a : Args) : Prop where
  eventFit : Fits a.event a.bytes
  eventAligned : a.event % 8 = 0
  extent : 16 ≤ a.bytes
  socketFit : Fits a.socket 8
  socketAligned : a.socket % 8 = 0
  outFits : Fits a.out a.capacity
  outAligned : a.out % 8 = 0
  flagFit : Fits a.flag 8
  flagAligned : a.flag % 8 = 0
  apartEvent : Apart a.out a.capacity a.event a.bytes
  apartSocket : Apart a.out a.capacity a.socket 8
  flagEvent : Apart a.flag 8 a.event a.bytes
  flagSocket : Apart a.flag 8 a.socket 8
  flagQueue : Apart a.flag 8 a.out a.capacity
  bytesEq : u64At m a.event = a.bytes
  kindEq : u64At m (a.event+8) = a.kind
  targetEq : u64At m a.socket = a.target
  datagram : a.kind = 24 → u64At m (a.event+16) = a.source ∧
    u64At m (a.event+56) = a.size ∧ a.bytes = 64 + padded a.size
  capacityEq : u64At m a.out = a.capacity
  usedEq : u64At m (a.out+16) = a.used
  occupied : 24+a.used ≤ a.capacity
  alignedUsed : a.used % 8 = 0

/-- The discv5 endpoint stores port before family. The last three header
words and padded datagram retain the shell event's byte order. -/
def word (m : Memory) (a : Args) (i : Nat) :=
  if i = 0 then record a
  else if i = 1 then 1
  else if i = 2 then SeenSize.ethRead m (a.event+32) 8
  else if i = 3 then SeenSize.ethRead m (a.event+24) 8
  else SeenSize.ethRead m (src a i) 8

def Values (m f : Memory) (a : Args) (n : Nat) :=
  ∀ i, i < n → HoldsU64 f (dest a i) (word m a i)
structure Copied (m f : Memory) (a : Args) (n : Nat) : Prop where
  values : Values m f a n
  frame : ∀ p, ¬Within (dst a) (n*8) p → f p = m p

def result (m : Memory) (a : Args) (status : Nat) (f : Memory) :=
  if Wanted a then
    if Room a then status = Status.OK ∧ HoldsU64 f a.flag 1 ∧
      HoldsU64 f (a.out+16) (a.used+record a) ∧ Values m f a (words a)
    else status = Status.BUFFER_TOO_SMALL ∧ f = m
  else status = Status.OK ∧ HoldsU64 f a.flag (if Routed a then 1 else 0)
def Post (m : Memory) (a : Args) (status : Nat) (f : Memory) :=
  result m a status f ∧ ∀ p, ¬Writable a p → f p = m p

theorem rollback {m f : Memory} {a : Args} {status : Nat}
    (h : result m a status f) (bad : status ≠ 0) (p : Address) : f p = m p := by
  unfold result at h
  split at h
  · split at h
    · exact (bad h.1).elim
    · exact congrFun h.2 p
  · exact (bad h.1).elim

def spec : Spec Args where
  name := "lantern_app_dv_datagram"
  entry := Entry
  readable := fun _ a x => Readable a x
  writable := fun _ a x => Writable a x
  state := fun _ a => Within a.out a.capacity
  resourceFootprint := fun _ _ _ => False
  result := result
  sufficient := fun _ a => Enough a
  secret := fun _ _ _ => False
  callees := []
  effects := fun _ _ _ es => es = []
  stackBound
    | .x86_64, _, _ => 8
    | _, _, _ => 0

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro m a status f _ hs h
  change Enough a at hs
  change result m a status f at h
  unfold result at h
  split at h
  · rename_i yes
    rw [ite_eq_left (hs yes)] at h
    rw [h.1];decide
  · rw [h.1];decide

abbrev ControlTrace (machine : Machine Args)
    (executed : machine.Env → machine.Final → List Address → Prop) : Prop :=
  ∀ (e₁ e₂ : machine.Env) (m₁ m₂ : Memory) (a : Args) (f₁ f₂ : machine.Final)
    (pcs₁ pcs₂ : List Address), Entry m₁ a → Entry m₂ a →
    machine.admissible e₁ m₁ a → machine.admissible e₂ m₂ a → machine.samePublic e₁ e₂ →
    (∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) →
    executed e₁ f₁ pcs₁ → executed e₂ f₂ pcs₂ → pcs₁ = pcs₂


variable {m f g z : Memory} {a : Args} {i j : Nat}

theorem width (a : Args) : words a * 8 = record a := by unfold words record padded;omega

theorem Entry.span (h : Entry m a) (k : a.kind = 24) :
    a.bytes = record a + 8 := by rw [(h.datagram k).2.2];unfold record;omega

theorem Entry.usedBound (h : Entry m a) (ok : Room a) : a.used + record a < 2^64 := by
  have := h.outFits;have := h.occupied;unfold Room Fits at *;omega

theorem Entry.destFit (h : Entry m a) (ok : Room a) (hi : i < words a) :
    Fits (dest a i) 8 := by
  have := h.outFits;have := width a
  unfold Room Fits dest dst at *;omega

theorem Entry.flagApart (h : Entry m a) (ok : Room a) (hi : i < words a) :
    Apart a.flag 8 (dest a i) 8 := by
  have := h.flagQueue;have := width a
  unfold Room Apart dest dst at *;omega

theorem Copied.load (c : Copied m f a i) (h : Entry m a) (ok : Room a)
    (hi : i ≤ words a) {d : Nat} (hd : d+8 ≤ a.bytes) :
    u64At f (a.event+d) = u64At m (a.event+d) := by
  apply GetMaxPayloadGasLimit.u64At_congr
  intro j hj
  apply c.frame
  have := h.apartEvent;have := h.eventFit;have := width a
  unfold Room Within Fits Apart dst at *
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

theorem empty (m : Memory) (a : Args) : Copied m m a 0 :=
  ⟨fun _ h => by omega,fun _ _ => rfl⟩

theorem keepWord {p v q w : Nat} (y : EpochReset.Write f p v g) (fit : Fits q 8)
    (apart : Apart p 8 q 8) (old : HoldsU64 f q w) : HoldsU64 g q w := by
  refine ⟨old.1,Eq.trans (GetMaxPayloadGasLimit.u64At_congr ?_) old.2⟩
  intro i hi
  apply y.frame
  unfold Within Fits Apart at *
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega


theorem Copied.push (c : Copied m f a i) (h : Entry m a) (ok : Room a)
    (hi : i < words a) {v : Nat} (value : word m a i = v)
    (w : EpochReset.Write f (dest a i) v g) :
    Copied m g a (i+1) := by
  constructor
  · intro j hj
    by_cases lt : j < i
    · exact keepWord w (h.destFit ok (by omega)) (.inr (by unfold dest;omega)) (c.values j lt)
    · have : j = i := by omega
      subst j;rw [value];exact w.holds
  · intro q nq
    exact (w.frame q (by unfold dest Within at *;omega)).trans
      (c.frame q (by unfold Within at *;omega))

theorem Copied.finish (c : Copied m f a (words a)) (h : Entry m a)
    (yes : Wanted a) (ok : Room a)
    (u : EpochReset.Write f (a.out+16) (a.used+record a) g) (w : EpochReset.Write g a.flag 1 z) :
    Post m a 0 z := by
  have := h.occupied;have := h.outFits;have := h.flagQueue
  unfold Fits Apart at *
  refine ⟨?_,?_⟩
  · unfold result;rw [ite_eq_left yes,ite_eq_left ok]
    refine ⟨rfl,w.holds,keepWord w (by unfold Fits;omega) (by unfold Apart;omega) u.holds,?_⟩
    intro i hi
    exact keepWord w (h.destFit ok hi) (h.flagApart ok hi)
      (keepWord u (h.destFit ok hi) (.inl (by unfold dest dst;omega)) (c.values i hi))
  · intro p hp
    exact (w.frame p (fun hw => hp (.inl hw))).trans
      ((u.frame p (fun hu => hp (.inr ⟨yes,ok,.inl hu⟩))).trans
        (c.frame p (by rw [width];exact fun hc => hp (.inr ⟨yes,ok,.inr hc⟩))))

theorem reject (m : Memory) (a : Args) (yes : Wanted a) (bad : ¬Room a) :
    Post m a 1 m := by
  refine ⟨?_,fun _ _ => rfl⟩
  unfold result;rw [ite_eq_left yes,ite_eq_right bad];exact ⟨rfl,rfl⟩

theorem skipped (no : ¬Routed a) (w : EpochReset.Write m a.flag 0 f) :
    Post m a 0 f := by
  refine ⟨?_,fun p hp => w.frame p (fun h => hp (.inl h))⟩
  unfold result
  rw [ite_eq_right (show ¬Wanted a from fun h => no h.1),ite_eq_right no]
  exact ⟨rfl,w.holds⟩

theorem dropped (matchSocket : Routed a) (large : 1280 < a.size)
    (w : EpochReset.Write m a.flag 1 f) : Post m a 0 f := by
  refine ⟨?_,fun p hp => w.frame p (fun h => hp (.inl h))⟩
  unfold result
  rw [ite_eq_right (show ¬Wanted a from fun h => Nat.not_le.mpr large h.2),ite_eq_left matchSocket]
  exact ⟨rfl,w.holds⟩

theorem port (m : Memory) (a : Args) : word m a 2 = u64At m (a.event+32) := by
  simp [word,SeenSize.ethRead_eq,u64At]

theorem family (m : Memory) (a : Args) : word m a 3 = u64At m (a.event+24) := by
  simp [word,SeenSize.ethRead_eq,u64At]

theorem payload (m : Memory) (a : Args) (lo : 4 ≤ i) :
    word m a i = u64At m (src a i) := by
  simp [word,show i ≠ 0 by omega,show i ≠ 1 by omega,show i ≠ 2 by omega,
    show i ≠ 3 by omega,SeenSize.ethRead_eq,u64At]

end Lantern.Reference.AppDvDatagram
