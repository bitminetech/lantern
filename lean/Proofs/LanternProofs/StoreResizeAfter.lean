import LanternReference.StoreCopy
import LanternProofs.ForkDataRoot
import LanternProofs.StoreResizeMemory

namespace Lantern.Proofs.StoreCopy

open Lantern.Models Lantern.Contract
open Lantern.Reference Lantern.Reference.StoreCopy
open Lantern.Reference.StoreSize (nodeStride validatorStride fixedBytes)
open Lantern.Reference.ForkDataRoot (Wrote)

set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

variable {m b c : Memory} {a : Args} {p n i j k : Nat}

private theorem readLE_congr (m m' : Memory) (a b : Nat) :
    ∀ w, (∀ i < w, m' (addr (a + i)) = m (addr (b + i))) → readLE m' a w = readLE m b w
  | 0, _ => rfl
  | w + 1, h => by
    have h0 : m' (addr a) = m (addr b) := by simpa using h 0 (by omega)
    have hb : byteAt m' a = byteAt m b := UInt8.eq_of_toBitVec_eq h0
    have htail : readLE m' (a + 1) w = readLE m (b + 1) w :=
      readLE_congr m m' (a + 1) (b + 1) w fun i hi => by
        have hi' := h (i + 1) (by omega)
        rwa [show a + (i + 1) = (a + 1) + i by omega,
             show b + (i + 1) = (b + 1) + i by omega] at hi'
    simp [readLE, hb, htail]

variable {d f g u : Memory}

structure Fixed (m : Memory) (a : Args) (b : Memory) : Prop where
  first : Copied m b (a.store+8) (a.out+8) 256
  base : u64At b (a.out+264) = 2224
  len : u64At b (a.out+272) = a.blocks
  offset : u64At b (a.out+280) = start a
  count : u64At b (a.out+288) = a.validators
  last : Copied m b (a.store+296) (a.out+296) 1928

theorem Fixed.keep (he : Entry m a) (en : sufficient a) (h : Fixed m a b)
    (fr : Outside b c p n) (lo : a.out+2224 ≤ p) : Fixed m a c := by
  have := bounds he
  have := enough en
  refine ⟨fr.copy h.first ?_ ?_,(fr.read ?_ ?_).trans h.base,(fr.read ?_ ?_).trans h.len,
    (fr.read ?_ ?_).trans h.offset,(fr.read ?_ ?_).trans h.count,fr.copy h.last ?_ ?_⟩ <;>
    simp only [Fits,Apart] <;> omega

theorem fixed (he : Entry m a) (en : sufficient a) (mv : Moved m b (a.store+8) (a.out+8) 2216)
    (w : Wrote b c (a.out+264) 8 2224) (x : Wrote c d (a.out+280) 8 (start a))
    (y : Wrote d f (a.out+288) 8 a.validators) : Unchanged m a f ∧ Fixed m a f := by
  have := bounds he
  have := enough en
  have fw : Outside b c (a.out+264) 8 := w.frame
  have fx : Outside c d (a.out+280) 8 := x.frame
  have fy : Outside d f (a.out+288) 8 := y.frame
  have h := ((regions he en).1.moved he (b:=m) (fun _ _ => rfl) mv).1
  have len : u64At b (a.out+272) = a.blocks := by
    rw [← he.blocks]
    apply readLE_congr
    intro l hl
    have eq := mv.copied (264+l) (by omega)
    rwa [show a.out+8+(264+l) = a.out+272+l by omega,
         show a.store+8+(264+l) = a.store+272+l by omega] at eq
  have last : Copied m b (a.store+296) (a.out+296) 1928 := by
    intro l hl
    have eq := mv.copied (288+l) (by omega)
    rwa [show a.out+8+(288+l) = a.out+296+l by omega,
         show a.store+8+(288+l) = a.store+296+l by omega] at eq
  have first : Copied m b (a.store+8) (a.out+8) 256 := fun j hj => mv.copied j (by omega)
  refine ⟨((h.push (outSpan he en (by decide) (by decide) (by decide)) w).push
    (outSpan he en (by decide) (by decide) (by decide)) x).push
    (outSpan he en (by decide) (by decide) (by decide)) y,
    fy.copy (fx.copy (fw.copy first ?_ ?_) ?_ ?_) ?_ ?_,
    (fy.read ?_ ?_).trans ((fx.read ?_ ?_).trans w.value),
    (fy.read ?_ ?_).trans ((fx.read ?_ ?_).trans ((fw.read ?_ ?_).trans len)),
    (fy.read ?_ ?_).trans x.value,y.value,
    fy.copy (fx.copy (fw.copy last ?_ ?_) ?_ ?_) ?_ ?_⟩ <;> simp only [Fits,Apart] <;> omega

structure Progress (m : Memory) (a : Args) (b : Memory) (i : Nat) : Prop where
  frame : Unchanged m a b
  fixed : Fixed m a b
  blocks : Copied m b (blocksAt a) (a.out+2224) (live a)
  entries : Copied m b (votesAt a) (a.out+start a) (used a)
  blank : ∀ j, a.count ≤ j → j < i → Blank b (cell a j)

theorem relocated (he : Entry m a) (en : sufficient a) (same : Unchanged m a b)
    (h : Fixed m a b) (mv : Moved b c (blocksAt a) (a.out+2224) (live a))
    (cp : Moved c d (votesAt a) (a.out+start a) (used a)) :
    Progress m a d a.count := by
  obtain ⟨_,r,v⟩ := regions he en
  obtain ⟨fr,blocks⟩ := r.moved he same mv
  obtain ⟨fr',entries⟩ := v.moved he fr cp
  have := bounds he
  have := enough en
  exact ⟨fr',(h.keep he en mv.frame (by omega)).keep he en cp.frame (by omega),
    cp.frame.copy blocks (by unfold Fits;omega) (.inl (by omega)),entries,
    fun _ lo hi => (Nat.not_lt_of_ge lo hi).elim⟩

theorem filled {q : Nat} (fit : Fits q 32)
    (w : Wrote b c q 8 0) (x : Wrote c d (q+8) 8 (2^64-1))
    (y : Wrote d f (q+16) 8 0) (z : Wrote f g (q+24) 8 0) :
    Outside b g q 32 ∧ Blank g q := by
  have fw : Outside b c q 8 := w.frame
  have fx : Outside c d (q+8) 8 := x.frame
  have fy : Outside d f (q+16) 8 := y.frame
  have fz : Outside f g (q+24) 8 := z.frame
  refine ⟨((fw.append fx).append fy).append fz,
    (fz.read ?_ ?_).trans ((fy.read ?_ ?_).trans ((fx.read ?_ ?_).trans w.value)),
    (fz.read ?_ ?_).trans ((fy.read ?_ ?_).trans x.value),
    (fz.read ?_ ?_).trans y.value,z.value⟩ <;> simp only [Fits,Apart] at * <;> omega

theorem Progress.push (he : Entry m a) (en : sufficient a) (h : Progress m a b i)
    (lo : a.count ≤ i) (hi : i < a.validators) (fr : Outside b c (cell a i) 32)
    (ok : Blank c (cell a i)) : Progress m a c (i+1) := by
  have := bounds he
  have := enough en
  have := sizes a
  refine ⟨fun q hq => (fr q (fun w => hq ⟨en,.inr ?_⟩)).trans (h.frame q hq),
    h.fixed.keep he en fr ?_,fr.copy h.blocks ?_ ?_,fr.copy h.entries ?_ ?_,?_⟩
  all_goals try simp only [Fits,Apart,Within,cell,show validatorStride = 32 from rfl] at *;omega
  intro j hj lt
  by_cases eq : j = i
  · subst j;exact ok
  obtain ⟨a0,a1,a2,a3⟩ := h.blank j hj (by omega)
  refine ⟨(fr.read ?_ ?_).trans a0,(fr.read ?_ ?_).trans a1,(fr.read ?_ ?_).trans a2,
    (fr.read ?_ ?_).trans a3⟩ <;> simp only [Fits,Apart,cell,show validatorStride = 32 from rfl] <;> omega

theorem Progress.done (he : Entry m a) (en : sufficient a) (h : Progress m a b a.validators) :
    Unchanged m a b ∧ Result m a 0 b := by
  have cap : u64At b a.out = a.capacity := by
    rw [← he.capacity]
    apply GetMaxPayloadGasLimit.readLE_congr
    intro j hj
    have := AddBuilderToRegistry.atByte (headerSpan he).fit hj
    have := enough en
    apply h.frame
    rintro ⟨_,w⟩
    unfold Within at *;omega
  refine ⟨h.frame,fitsRoom_iff he,?_⟩
  rw [ite_eq_left en]
  exact ⟨rfl,cap,h.fixed.first,h.fixed.base,h.fixed.len,h.fixed.offset,h.fixed.count,
    h.fixed.last,h.blocks,h.entries,h.blank⟩

end Lantern.Proofs.StoreCopy
