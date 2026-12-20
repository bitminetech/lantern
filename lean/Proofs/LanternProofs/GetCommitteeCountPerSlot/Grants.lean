import LanternProofs.GetCommitteeCountPerSlot.Selection

namespace Lantern.Reference.GetCommitteeCountPerSlot
open Lantern.Models
attribute [local irreducible] count seed required keyMatches total answer
set_option maxHeartbeats 1600000

variable {a : Args} {m b : Memory} {q : Nat}
  {stk text child image read write : Address → Prop}

def ArgsFit (xs : List Nat) := ∀ x ∈ xs, x < 2^64

theorem seedFit (he : Entry m a) (l : Local a q) : ArgsFit (GetSeed.argsList (seedArgs a q)) := by
  have hs := he.stateFit
  have sz := keyRoom he
  have ep := he.epochFit
  have ft := l.fits
  change ArgsFit [a.state,a.epoch,q+32,q]
  unfold Fits at hs ep ft
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl <;> omega

theorem keyFit (he : Entry m a) (l : Local a q) : ArgsFit (CommitteeKey.argsList (keyArgs m a q)) := by
  intro x hx
  apply seedFit he l
  change x ∈ [a.state,a.epoch,q] at hx
  change x ∈ [a.state,a.epoch,q+32,q]
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx ⊢
  exact hx.imp_right (fun h => h.imp_right Or.inr)

theorem findFit (hc : Cache m a) (l : Local a q) :
    ArgsFit (CommitteeFind.argsList (probe a (q+96))) := by
  have ft := l.fits
  have fc := hc.extent
  have room := hc.room
  have width : 152 ≤ stride a := by unfold stride;omega
  change ArgsFit [a.cache+24,q+96,q+96+128]
  unfold Fits at ft fc
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl <;> omega

/-- The child frame is below the caller's private temporary area. -/
structure Nested (stk child : Address → Prop) (q : Nat) : Prop where
  inside : ∀ p, child p → stk p
  below : ∀ p, child p → p.toNat < q

theorem Nested.stackApart (n : Nested stk child q) (d : Space a stk text q)
    (sub : ∀ p, image p → text p) (access : Access a q read write) :
    ∀ p, child p → ¬image p ∧ ¬read p ∧ ¬write p := by
  intro p hp
  have out : ¬Within q 240 p := fun h => (Nat.not_lt_of_le h.1) (n.below p hp)
  have bd := d.apart p (n.inside p hp)
  exact ⟨fun h => bd.1 (sub p h),fun h => (access.read p h).elim bd.2.1 out,
    fun h => out (access.write p h)⟩

theorem Access.dataApart (access : Access a q read write) (d : Space a stk text q)
    (sub : ∀ p, image p → text p) : ∀ p, write p → ¬image p :=
  fun p h hi => (d.apart p (d.temp p (access.write p h))).1 (sub p hi)

theorem Access.before (access : Access a q read write) (d : Space a stk text q)
    (n : Nested stk child q) (keep : ∀ p, ¬write p → ¬child p → b p = m p) :
    Before stk m b := fun p h => keep p (fun w => h (d.temp p (access.write p w)))
      (fun c => h (n.inside p c))

theorem Nested.preserved (n : Nested stk child q) {p len : Nat}
    (fit : Fits q 240) (lo : q ≤ p) (hi : p + len ≤ q+240)
    (safe : ∀ x, Within p len x → ¬write x)
    (keep : ∀ t, ¬write t → ¬child t → b t = m t) : SameBytes m b p len := by
  intro j hj
  have eq : (addr (p+j)).toNat = p+j := Nat.mod_eq_of_lt (by unfold Fits at fit;omega)
  apply keep
  · exact safe _ (by unfold Within;rw [eq];omega)
  · intro h
    have below := n.below _ h
    rw [eq] at below
    omega

end Lantern.Reference.GetCommitteeCountPerSlot
