import LanternProofs.SrLayout.Bounds

namespace Lantern.Reference.SrLayout
open Lantern.Models Lantern.Contract

set_option maxHeartbeats 4000000
set_option maxRecDepth 40000
set_option linter.unusedSimpArgs false

variable {a : Args} {m b c d : Memory} {i j k n p h pos : Nat} {r : Row} {rs : List Row}

def Args.base (a : Args) := a.trees - 24

def Access (a : Args) (w : Bool) := if w then Writable a else Readable a

structure Grant (a : Args) (w : Bool) (p : Nat) : Prop where
  fits : Fits p 8
  aligned : p % 8 = 0
  inside : ∀ q, Within p 8 q → Access a w q

theorem byteIn (fit : Fits p n) (lt : i < n) : Within p n (addr (p+i)) := by
  unfold Within
  unfold Fits at fit
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega

theorem Grant.byte {w : Bool} (g : Grant a w p) (lt : i < 8) : Access a w (addr p + addr i) := by
  rw [← BitVec.ofNat_add]
  exact g.inside _ (byteIn g.fits lt)

theorem Entry.countWord (he : Entry m a) : Grant a false a.validators :=
  ⟨he.countFit,he.countAligned,fun _ h => Or.inl h⟩

theorem Entry.sizeWord (he : Entry m a) : Grant a true a.size :=
  ⟨he.sizeFit,he.sizeAligned,fun _ h => Or.inl h⟩

theorem Entry.fixedWord (he : Entry m a) : Grant a false a.table := by
  have hf := he.tableFit
  unfold Fits header at hf
  refine ⟨by unfold Fits;omega,he.tableAligned,fun q h => Or.inr ?_⟩
  unfold Within header at *;omega

theorem Entry.apart (he : Entry m a) {q : Address} (h : Readable a q) : ¬Writable a q := by
  have := he.sizeCount
  have := he.sizeTable
  have := he.treesCount
  have := he.treesTable
  unfold Readable Within at h
  unfold Writable Within
  unfold Apart at *
  omega

theorem Cursor.tableWord (cur : Cursor m a h pos (r::rs)) (he : Entry m a)
    (le : i+8 ≤ 48) (al : i%8=0) : Grant a false (a.table+h+i) := by
  have hh := cur.hdr
  rw [List.length_cons] at hh
  have := he.tableAligned
  have := cur.hAlign
  have := he.tableFit
  unfold Fits at this
  refine ⟨by unfold Fits;omega,by omega,fun q hq => Or.inr ?_⟩
  unfold Within at *;omega

theorem Entry.region (he : Entry m a) (out : a.trees ≠ 0) :
    a.base + 24 = a.trees ∧ a.base + a.need = a.trees + a.extent ∧ a.base + a.need ≤ 2^64 ∧
    a.base % 8 = 0 := by
  obtain ⟨b,f⟩ := he.foot out
  have := (needBounds a).1
  unfold header at this
  have := he.treesAligned
  unfold Args.base
  rw [Args.extent,ite_eq_right out];omega

theorem Entry.treeWord (he : Entry m a) (out : a.trees ≠ 0) (lo : a.base+24 ≤ p)
    (hi : p+8 ≤ a.base+a.need) (al : p%8=0) : Grant a true p := by
  obtain ⟨b,z,w,_⟩ := he.region out
  refine ⟨by unfold Fits;omega,al,fun q hq => Or.inr ?_⟩
  unfold Within at *;omega

theorem Cursor.headerWord (cur : Cursor m a h pos (r::rs)) (he : Entry m a)
    (out : a.trees ≠ 0) (le : i+8 ≤ 48) (al : i%8=0) : Grant a true (a.base+h+i) := by
  have := cur.floor
  have := cur.hAlign
  have := (he.region out).2.2.2
  have := (needBounds a).1
  have hh := cur.hdr
  rw [List.length_cons] at hh
  exact he.treeWord out (by omega) (by omega) (by omega)

theorem Cursor.bitsBounds (cur : Cursor m a h pos (r::rs)) :
    header a.rows ≤ pos ∧ pos ≤ r.dirty a.count pos ∧
    r.dirty a.count pos + 8*(levels (r.cap a.count)).2 ≤ r.next a.count pos ∧
    r.next a.count pos ≤ a.need := by
  have b := r.bounds a.count pos
  exact ⟨cur.data,b.1,b.2.2,cur.next.bound⟩

theorem Cursor.dirtyWord (cur : Cursor m a h pos (r::rs)) (he : Entry m a)
    (out : a.trees ≠ 0) (lt : i < (levels (r.cap a.count)).2) :
    Grant a true (a.base+r.dirty a.count pos+8*i) := by
  obtain ⟨lo,mid,hi,b⟩ := cur.bitsBounds
  have := cur.pAlign
  have := (he.region out).2.2.2
  unfold header at lo
  exact he.treeWord out (by omega) (by omega) (by unfold Row.dirty;omega)

theorem Cursor.last (cur : Cursor m a h pos (r::rs)) :
    addr (a.table+h+48) = addr (a.table+header a.rows) ↔ rs = [] := by
  have hh := cur.hdr
  rw [List.length_cons] at hh
  have len := (tableBounds a.preset a.fork).2.1
  change a.rows.length ≤ 164 at len
  unfold addr
  rw [Nat.add_assoc,BitVec.ofNat_add a.table (h+48),BitVec.ofNat_add a.table (header a.rows),BitVec.add_right_inj]
  have small : h+48 < 2^64 := by unfold header at hh;omega
  have fit : header a.rows < 2^64 := by unfold header;omega
  rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt fit,← List.length_eq_zero_iff]
  omega

end Lantern.Reference.SrLayout
