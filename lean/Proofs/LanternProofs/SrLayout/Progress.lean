import LanternReference.SaturatingSub
import LanternProofs.SrLayout.Writes

namespace Lantern.Reference.SrLayout
open Lantern.Models Lantern.Contract

set_option maxHeartbeats 4000000
set_option maxRecDepth 40000
set_option linter.unusedSimpArgs false

variable {a : Args} {m b c d : Memory} {i j k n p h pos : Nat} {r : Row} {rs : List Row}

def Done (m : Memory) (a : Args) (b : Memory) :=
  a.trees ≠ 0 → Written b a.trees (headers a.count (header a.rows) a.rows) ∧
    Contents m b a.base a.count (header a.rows) a.rows

/-- Header words grow from the beginning of the tree area. Dirty writes
grow from the first byte after the header. The two prefixes never overlap. -/
def PrefixBytes (a : Args) (h pos : Nat) (q : Address) :=
  Within a.trees (h-24) q ∨ Within (a.base+header a.rows) (pos-header a.rows) q

structure Progress (m : Memory) (a : Args) (h pos : Nat) (rs : List Row) (b : Memory) : Prop where
  fresh : a.trees ≠ 0 → ∀ q, Within a.trees a.extent q → ¬PrefixBytes a h pos q → b q = m q
  finish : a.trees ≠ 0 → ∀ c, (∀ q, PrefixBytes a h pos q → c q = b q) →
    Written c (a.base+h) (headers a.count pos rs) → Contents m c a.base a.count pos rs → Done m a c

theorem Progress.start (he : Entry m a) (same : ∀ q, Writable a q → b q = m q) :
    Progress m a 24 (header a.rows) a.rows b := by
  refine ⟨fun _ q h _ => same q (.inr h),?_⟩
  intro nz c _ hw hc _
  rw [(he.region nz).1] at hw
  exact ⟨hw,hc⟩

theorem Progress.null (_pr : Progress m a h pos (r::rs) b) (z : a.trees = 0) :
    Progress m a (h+48) (r.next a.count pos) rs b :=
  ⟨fun nz => (nz z).elim,fun nz => (nz z).elim⟩

theorem Progress.done (pr : Progress m a h pos [] b) : Done m a b := by
  intro nz
  exact pr.finish nz b (fun _ _ => rfl) trivial trivial nz

theorem Entry.subTrees (he : Entry m a) (out : a.trees ≠ 0)
    (lo : a.base+24 ≤ p) (hi : p+n ≤ a.base+a.need) : RegionOK a p n := by
  obtain ⟨h1,h2,h3,_⟩ := he.region out
  refine ⟨by unfold Fits;omega,fun q hq => Or.inr ?_⟩
  unfold Within at *;omega

theorem Progress.advance (he : Entry m a) (cur : Cursor m a h pos (r::rs))
    (pr : Progress m a h pos (r::rs) b) (out : a.trees ≠ 0)
    (row : Fill a b c (a.base+h) (r.fields a.count pos))
    (zero : Clear a c d (a.base+r.dirty a.count pos) (levels (r.cap a.count)).2) :
    Progress m a (h+48) (r.next a.count pos) rs d := by
  obtain ⟨start,endEq,fit,_⟩ := he.region out
  have floor := cur.floor
  have hh := cur.hdr
  rw [List.length_cons] at hh
  obtain ⟨data,left,mid,right⟩ := cur.bitsBounds
  have dirty : r.dirty a.count pos = pos + 32*(levels (r.cap a.count)).1 := rfl
  have bits : r.afterBits a.count pos = r.dirty a.count pos + 8*(levels (r.cap a.count)).2 := rfl
  have last : r.next a.count pos = r.afterBits a.count pos + r.cap a.count*r.width := rfl
  have rowFrame : Frame a b c (a.base+h) 48 := row.frame
  have keep (q : Address) (inside : Within a.trees a.extent q)
      (h1 : ¬Within (a.base+h) 48 q) (h2 : ¬Within (a.base+r.dirty a.count pos) (8*(levels (r.cap a.count)).2) q) :
      d q = b q := (zero.frame q (.inr inside) h2).trans (rowFrame q (.inr inside) h1)
  constructor
  · intro _ q inside outside
    apply Eq.trans (keep q inside ?_ ?_) (pr.fresh out q inside ?_) <;>
      unfold PrefixBytes Within at * <;> omega
  intro _ f later tail rest
  refine pr.finish out f ?_ ?_ ?_
  · intro q hq
    refine (later q ?_).trans (keep q ?_ ?_ ?_) <;> unfold PrefixBytes Within at * <;> omega
  · have same : Preserves c f (a.base+h) 48 := by
      intro q hq
      refine (later q ?_).trans (zero.frame q (.inr ?_) ?_) <;> unfold PrefixBytes Within at * <;> omega
    have hd := Preserves.written (vs := r.fields a.count pos) same
      (show Fits (a.base+h) 48 by unfold Fits;omega) row.holds
    rw [headers]
    simp only [Row.fields,List.cons_append,List.nil_append,Written] at hd ⊢
    rw [← Nat.add_assoc] at tail
    exact ⟨hd.1,hd.2.1,hd.2.2.1,hd.2.2.2.1,hd.2.2.2.2.1,hd.2.2.2.2.2.1,tail⟩
  · have untouched (q : Address)
        (range : a.base+pos ≤ q.toNat ∧ q.toNat < a.base+r.next a.count pos)
        (outside : q.toNat < a.base+r.dirty a.count pos ∨ a.base+r.afterBits a.count pos ≤ q.toNat) :
        f q = m q := by
      refine (later q ?_).trans ((keep q ?_ ?_ ?_).trans (pr.fresh out q ?_ ?_)) <;>
        unfold PrefixBytes Within at * <;> omega
    refine ⟨?_,?_,?_,rest⟩
    · intro i hi
      have h := byteIn (p := a.base+pos) (n := 32*(levels (r.cap a.count)).1) (by unfold Fits;omega) hi
      unfold Within at h
      exact untouched _ (by omega) (by omega)
    · intro i hi
      have ok := cur.dirtyWord he out hi
      have eq : Preserves d f (a.base+r.dirty a.count pos+8*i) 8 := by
        intro q hq
        apply later
        unfold Within at hq
        unfold PrefixBytes Within;omega
      exact (eq.word ok.fits).trans (zero.holds i hi)
    · intro i hi
      have h := byteIn (p := a.base+r.afterBits a.count pos) (n := r.cap a.count*r.width) (by unfold Fits;omega) hi
      unfold Within at h
      exact untouched _ (by omega) (by omega)

theorem Progress.publish (he : Entry m a) (cur : Cursor m a h pos [])
    (pr : Progress m a h pos [] b) (sz : Put a b c a.size a.need) :
    result m a 0 c := by
  refine ⟨rfl,sz.hold,?_⟩
  intro out
  refine pr.finish out c ?_ trivial trivial out
  intro q hq
  have := he.treesSize
  obtain ⟨lo,hi,_,_⟩ := he.region out
  have hdr := cur.hdr
  have posEq : pos = a.need := cur.endEq
  have := cur.data
  unfold PrefixBytes Within at hq
  have := cur.floor
  have := show 24 ≤ header a.rows by unfold header;omega
  simp only [List.length_nil,Nat.mul_zero,Nat.add_zero] at hdr
  apply sz.frame q (.inr (by unfold Within;omega))
  unfold Apart at *
  unfold Within;omega

end Lantern.Reference.SrLayout
