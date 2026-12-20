import LanternProofs.GetCommitteeCountPerSlot.Layout

namespace Lantern.Reference.GetCommitteeCountPerSlot
open Lantern.Contract Lantern.Models
attribute [local irreducible] count seed required keyMatches

variable {a : Args} {m b f : Memory} {q base n len : Nat} {p : Address}
  {stk text : Address → Prop}

/-- The 240-byte area shared by the seed, committee-key and search calls.
The return slot, saved registers and the child stack are outside this area. -/
structure Space (a : Args) (stk text : Address → Prop) (q : Nat) : Prop where
  aligned : q % 8 = 0
  fit : Fits q 240
  temp : ∀ p, Within q 240 p → stk p
  apart : ∀ p, stk p → ¬text p ∧ ¬Readable a p ∧ ¬Within a.out 8 p
  out : ∀ p, Within a.out 8 p → ¬text p

theorem separate {u v : Nat} (ft : Fits q 240) (fv : Fits u v) (hv : 0 < v)
    (h : ∀ p, Within q 240 p → ¬Within u v p) : Apart q 240 u v := by
  unfold Fits at ft fv
  unfold Apart
  by_cases bad : q + 240 ≤ u ∨ u + v ≤ q
  · exact bad
  exfalso
  have id : (addr (max q u)).toNat = max q u := Nat.mod_eq_of_lt (by omega)
  exact h (addr (max q u)) (by unfold Within;rw [id];omega) (by unfold Within;rw [id];omega)

theorem Space.localArea (d : Space a stk text q) (he : Entry m a) : Local a q := by
  refine ⟨d.aligned,d.fit,?_,?_,?_⟩
  · have sz := keyRoom he
    exact separate d.fit he.stateFit (by omega) fun p hp w =>
      (d.apart p (d.temp p hp)).2.1 (.inl w)
  · exact separate d.fit he.epochFit (by decide) fun p hp w =>
      (d.apart p (d.temp p hp)).2.1 (.inr (.inl w))
  · have c := he.cache
    split at c
    · unfold Apart;omega
    · have := c.room
      exact separate d.fit c.extent (by omega) fun p hp w =>
        (d.apart p (d.temp p hp)).2.1 (.inr (.inr (.inr w)))

structure Access (a : Args) (q : Nat) (r w : Address → Prop) : Prop where
  read : ∀ p, r p → Readable a p ∨ Within q 240 p
  write : ∀ p, w p → Within q 240 p

theorem seedAccess (a : Args) (q : Nat) (b : Memory) :
    Access a q (GetSeed.readable b (seedArgs a q)) (GetSeed.writable b (seedArgs a q)) := by
  constructor
  · rintro p (s|e|d)
    · exact .inl (.inl s)
    · exact .inl (.inr (.inl e))
    · right
      change Within (q+32) 4 p at d
      unfold Within at *;omega
  · intro p h
    change Within q 32 p at h
    unfold Within at *;omega

theorem keyAccess (he : Entry m a) (q : Nat) :
    Access a q (CommitteeKey.Readable (keyArgs m a q))
      (CommitteeKey.Writable (keyArgs m a q)) := by
  constructor
  · rintro p (s|e|d)
    · have := keyRoom he
      change Within a.state (184+32*CommitteeKey.window a.preset) p at s
      exact .inl (.inl (by unfold Within at *;omega))
    · exact .inl (.inr (.inl e))
    · right
      change Within q 96 p at d
      unfold Within at *;omega
  · intro p h
    change Within (q+32) 64 p at h
    unfold Within at *;omega

theorem findAccess (hc : Cache m a) (q : Nat) :
    Access a q (CommitteeFind.Readable (probe a (q+96))) (Within (probe a (q+96)).out 8) := by
  constructor
  · rintro p (s|d)
    · have := hc.room
      change Within (a.cache+24) (4*stride a) p at s
      exact .inl (.inr (.inr (.inr (by unfold Within at *;omega))))
    · right
      change Within (q+96) 128 p at d
      unfold Within at *;omega
  · intro p h
    change Within (q+96+128) 8 p at h
    unfold Within at *;omega

/-- The caller's input and executable bytes survive temporary writes and child calls. -/
def Before (stk : Address → Prop) (m b : Memory) :=
  ∀ p, ¬stk p → b p = m p

theorem Before.refl (stk : Address → Prop) (m : Memory) : Before stk m m := fun _ _ => rfl

theorem Before.trans (x : Before stk m b) (y : Before stk b f) : Before stk m f :=
  fun p hp => (y p hp).trans (x p hp)

theorem Before.read (hb : Before stk m b) (d : Space a stk text q)
    (fit : Fits base n) (h : ∀ p, Within base n p → Readable a p) : SameBytes m b base n := by
  intro i hi
  have nat : (addr (base + i)).toNat = base + i := Nat.mod_eq_of_lt (by unfold Fits at fit;omega)
  exact hb _ fun hs => (d.apart _ hs).2.1 (h _ (by unfold Within;rw [nat];omega))

theorem Before.state (hb : Before stk m b) (d : Space a stk text q) (he : Entry m a) :
    SameBytes m b a.state a.extent := hb.read d he.stateFit fun _ h => .inl h

theorem Before.epoch (hb : Before stk m b) (d : Space a stk text q) (he : Entry m a) :
    SameBytes m b a.epoch 8 := hb.read d he.epochFit fun _ h => .inr (.inl h)

theorem Before.cache (hb : Before stk m b) (d : Space a stk text q) (hc : Cache m a) :
    SameBytes m b a.cache a.cacheBytes := hb.read d hc.extent fun _ h => .inr (.inr (.inr h))

theorem Before.code (hb : Before stk m b) (d : Space a stk text q)
    (hp : text p) : b p = m p := hb p fun hs => (d.apart _ hs).1 hp

structure After (stk : Address → Prop) (a : Args) (m b : Memory) : Prop where
  same : ∀ p, ¬stk p → ¬Within a.out 8 p → b p = m p

theorem Before.after (hb : Before stk m b) (a : Args) : After stk a m b :=
  ⟨fun _ hs _ => hb _ hs⟩

theorem After.code (hb : After stk a m b) (d : Space a stk text q)
    (hp : text p) : b p = m p :=
  hb.same p (fun hs => (d.apart _ hs).1 hp) (fun w => d.out _ w hp)

end Lantern.Reference.GetCommitteeCountPerSlot
