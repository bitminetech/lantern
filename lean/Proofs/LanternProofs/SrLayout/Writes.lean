import LanternReference.SaturatingSub
import LanternProofs.SrLayout.Access

namespace Lantern.Reference.SrLayout
open Lantern.Models Lantern.Contract

set_option maxHeartbeats 4000000
set_option maxRecDepth 40000
set_option linter.unusedSimpArgs false

variable {a : Args} {m b c d : Memory} {i j k n p h pos : Nat} {r : Row} {rs : List Row}

def RegionOK (a : Args) (p n : Nat) :=
  Fits p n ∧ ∀ q, Within p n q → Writable a q

def Preserves (b c : Memory) (p n : Nat) :=
  ∀ q, Within p n q → c q = b q

def Frame (a : Args) (b c : Memory) (p n : Nat) :=
  ∀ q, Writable a q → ¬Within p n q → c q = b q

theorem RegionOK.sub (ok : RegionOK a p n) (lo : p ≤ i) (hi : i+j ≤ p+n) : RegionOK a i j := by
  obtain ⟨h,m⟩ := ok
  unfold Fits at h
  refine ⟨by unfold Fits;omega,fun q hq => m q ?_⟩
  unfold Within at *;omega

theorem Preserves.sub (eq : Preserves b c p n) (lo : p ≤ i) (hi : i+j ≤ p+n) :
    Preserves b c i j := by
  intro q hq
  apply eq
  unfold Within at *;omega

theorem Preserves.bytes (eq : Preserves b c p n) (hf : Fits p n) : SameBytes b c p n :=
  fun _ hj => eq _ (byteIn hf hj)

theorem Preserves.word (eq : Preserves b c p 8) (hf : Fits p 8) :
    u64At c p = u64At b p := SaturatingSub.u64At_of_sameBytes (eq.bytes hf)

theorem Preserves.written {vs : List Nat} (hp : Preserves b c p (8*vs.length))
    (fit : Fits p (8*vs.length)) (hw : Written b p vs) : Written c p vs := by
  induction vs generalizing p with
  | nil => trivial
  | cons v vs ih =>
    rw [List.length_cons] at hp fit
    unfold Fits at fit
    have one := hp.sub (i := p) (j := 8) (by omega) (by omega)
    exact ⟨⟨hw.1.1,(one.word (by unfold Fits;omega)).trans hw.1.2⟩,
      ih (hp.sub (by omega) (by omega)) (by unfold Fits;omega) hw.2⟩

theorem Frame.keep (f : Frame a b c p n) (ok : RegionOK a i j) (dis : Apart p n i j) :
    Preserves b c i j := by
  intro q hq
  apply f _ (ok.2 q hq)
  unfold Apart at dis
  unfold Within at *;omega

theorem Frame.append (f : Frame a b c p n) (g : Frame a c d (p+n) j) :
    Frame a b d p (n+j) := by
  intro q hq out
  unfold Within at out
  exact (g q hq (by unfold Within;omega)).trans (f q hq (by unfold Within;omega))

structure Put (a : Args) (b c : Memory) (p v : Nat) : Prop where
  grant : Grant a true p
  hold : HoldsU64 c p v
  frame : Frame a b c p 8

theorem Put.ok {v} (p0 : Put a b c p v) : RegionOK a p 8 := ⟨p0.grant.fits,p0.grant.inside⟩

structure Fill (a : Args) (b c : Memory) (p : Nat) (vs : List Nat) : Prop where
  holds : Written c p vs
  frame : Frame a b c p (8*vs.length)

theorem Fill.nil (a : Args) (b : Memory) (p : Nat) : Fill a b b p [] :=
  ⟨trivial,fun _ _ _ => rfl⟩

theorem Put.cons {v vs} (now : Put a b c p v) (next : Fill a c d (p+8) vs) :
    Fill a b d p (v::vs) := by
  have eq := next.frame.keep now.ok (by unfold Apart;omega)
  refine ⟨⟨⟨now.hold.1,(eq.word now.grant.fits).trans now.hold.2⟩,next.holds⟩,?_⟩
  rw [List.length_cons,show 8*(vs.length+1)=8+8*vs.length by omega]
  exact now.frame.append next.frame

structure Clear (a : Args) (b c : Memory) (p n : Nat) : Prop where
  holds : ∀ i < n, u64At c (p+8*i) = 0
  frame : Frame a b c p (8*n)

theorem Clear.nil (a : Args) (b : Memory) (p : Nat) : Clear a b b p 0 :=
  ⟨fun _ h => (Nat.not_lt_zero _ h).elim,fun _ _ _ => rfl⟩

theorem Put.clear (now : Put a b c p 0) (next : Clear a c d (p+8) n) :
    Clear a b d p (n+1) := by
  have eq := next.frame.keep now.ok (by unfold Apart;omega)
  refine ⟨?_,?_⟩
  · intro i hi
    cases i with
    | zero => exact (eq.word now.grant.fits).trans now.hold.2
    | succ i =>
      rw [show p+8*(i+1)=p+8+8*i by omega]
      exact next.holds i (by omega)
  · rw [show 8*(n+1)=8+8*n by omega]
    exact now.frame.append next.frame

end Lantern.Reference.SrLayout
