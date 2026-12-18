import LanternReference.SaturatingSub
import LanternReference.StateCopySize

namespace Lantern.Reference.StateCopySize
open Lantern.Models Lantern.Contract

set_option maxHeartbeats 3000000
set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false

variable {a : Args} {m b c : Memory} {i j k n p h pos q : Nat} {z : Part} {rs : List Part} {ns : List Nat}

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


theorem Entry.sizeWord (he : Entry m a) : Grant a true a.size :=
  ⟨he.sizeFit,he.sizeAligned,fun _ h => h⟩

theorem Entry.fixedWord (he : Entry m a) : Grant a false a.table := by
  have hf := he.tableFit
  unfold Fits tableBytes at hf
  refine ⟨by unfold Fits;omega,he.tableAligned,fun q h => Or.inr (Or.inr ?_)⟩
  unfold Within tableBytes at *;omega

theorem Entry.apart (he : Entry m a) {x : Address} (hx : Readable a x) : ¬Writable a x := by
  have := he.apartRoom
  have := he.apartTable
  have := he.apartState
  unfold Readable Within at hx
  unfold Writable Within
  unfold Apart at *
  omega

structure Cursor (m : Memory) (a : Args) (h : Nat) (ps : List Part) : Prop where
  hdr : h + 48*ps.length + 8 = tableBytes a.parts
  aligned : h%8 = 0
  shape : ∃ lo, Layout m a (a.table+h) lo ps

theorem Entry.start (he : Entry m a) : Cursor m a 8 a.parts :=
  ⟨by unfold tableBytes;omega,by decide,a.fixed,he.layout⟩

theorem Cursor.next (cur : Cursor m a h (z::rs)) : Cursor m a (h+48) rs := by
  obtain ⟨lo,_,_,_,tail⟩ := cur.shape
  have h1 := cur.hdr
  rw [List.length_cons] at h1
  refine ⟨by omega,by have := cur.aligned;omega,z.offset+z.used,?_⟩
  rw [← Nat.add_assoc]
  exact tail

theorem Cursor.valid (cur : Cursor m a h (z::rs)) : z.Valid m a := by
  obtain ⟨_,_,hz,_⟩ := cur.shape
  exact hz
theorem Cursor.loaded (cur : Cursor m a h (z::rs)) : z.row.Loaded m (a.table+h) := by
  obtain ⟨_,hz,_⟩ := cur.shape
  exact hz
theorem Cursor.stop (cur : Cursor m a h []) : u64At m (a.table+h) = 0 := by
  obtain ⟨_,hz⟩ := cur.shape
  exact hz

theorem Cursor.firstWord (cur : Cursor m a h rs) (he : Entry m a) :
    Grant a false (a.table+h) := by
  have := cur.hdr
  have := cur.aligned
  have := he.tableAligned
  have := he.tableFit
  unfold Fits at this
  refine ⟨by unfold Fits;omega,by omega,fun q hq => Or.inr (Or.inr ?_)⟩
  unfold Within at *;omega

theorem Cursor.tableWord (cur : Cursor m a h (z::rs)) (he : Entry m a)
    (le : i+8 ≤ 48) (al : i%8=0) : Grant a false (a.table+h+i) := by
  have hh := cur.hdr
  rw [List.length_cons] at hh
  have := he.tableAligned
  have := cur.aligned
  have := he.tableFit
  unfold Fits at this
  refine ⟨by unfold Fits;omega,by omega,fun q hq => Or.inr (Or.inr ?_)⟩
  unfold Within at *;omega

theorem Entry.stateWord (he : Entry m a)
    (lo : a.state ≤ p) (hi : p+8 ≤ a.state+a.extent) (al : p%8=0) : Grant a false p := by
  have := he.stateFit
  unfold Fits at this
  refine ⟨by unfold Fits;omega,al,fun q hq => Or.inl ?_⟩
  unfold Within at *;omega

theorem Cursor.offsetWord (cur : Cursor m a h (z::rs)) (he : Entry m a) :
    Grant a false (a.state+z.row.field) := by
  have := cur.valid.fieldFit
  have := cur.valid.fieldAligned
  have := he.stateAligned
  have := he.prefixFits
  exact he.stateWord (by omega) (by omega) (by omega)

theorem Cursor.countWord (cur : Cursor m a h (z::rs)) (he : Entry m a) :
    Grant a false (a.state+z.row.field+8) := by
  have := cur.valid.fieldFit
  have := cur.valid.fieldAligned
  have := he.stateAligned
  have := he.prefixFits
  exact he.stateWord (by omega) (by omega) (by omega)

theorem Cursor.roomWord (cur : Cursor m a h (z::rs)) (he : Entry m a) :
    Grant a false (a.room+z.row.room) := by
  have := cur.valid.roomFit
  have := cur.valid.roomAligned
  have := he.roomAligned
  have := he.roomFit
  unfold Fits at this
  refine ⟨by unfold Fits;omega,by omega,fun q hq => Or.inr (Or.inl ?_)⟩
  unfold Within at *;omega

structure Scan (m : Memory) (a : Args) (z : Part) (i : Nat) (ns : List Nat) : Prop where
  sum : i + ns.sum = z.used
  length : ns.length ≤ z.count
  aligned : i%8 = 0
  headers : Headers m (a.state+z.offset+i) ns

theorem Scan.start (v : z.Valid m a) (hz : z.row.stride = 0) :
    Scan m a z 0 z.sizes :=
  ⟨by simp [Part.used,hz],by have := (v.nested hz).1;omega,rfl,(v.nested hz).2⟩

theorem Scan.next (s : Scan m a z i (n::ns)) : Scan m a z (i+n) ns := by
  obtain ⟨_,al,_,rest⟩ := s.headers
  have := s.aligned
  have hh := s.length
  rw [List.length_cons] at hh
  refine ⟨by rw [Nat.add_assoc];exact s.sum,by omega,by omega,?_⟩
  rw [← Nat.add_assoc];exact rest

theorem Scan.word (s : Scan m a z i (n::ns)) (he : Entry m a) (v : z.Valid m a) :
    Grant a false (a.state+z.offset+i) := by
  have hh := s.sum
  rw [List.sum_cons] at hh
  have := s.headers.1
  have := s.aligned
  have := he.stateAligned
  have := v.aligned
  have := v.covers
  exact he.stateWord (by omega) (by omega) (by omega)

theorem Scan.read (s : Scan m a z i (n::ns)) : u64At m (a.state+z.offset+i) = n :=
  s.headers.2.2.1

theorem addrNat {n : Nat} (h : n < 2^64) : (addr n).toNat = n :=
  (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt h)

theorem notZero (lo : 0 < n) (hi : n < 2^64) : addr n ≠ 0 := by
  intro eq
  have := addrNat hi
  rw [eq] at this
  change 0 = n at this;omega

theorem addrPlus (p n : Nat) : addr p + addr n = addr (p+n) := (BitVec.ofNat_add ..).symm

theorem addrMinus (le : n ≤ p) : addr p - addr n = addr (p-n) := by
  have eq := addrPlus (p-n) n
  rw [Nat.sub_add_cancel le] at eq
  bv_omega

theorem addrMul (p n : Nat) : addr p * addr n = addr (p*n) := (BitVec.ofNat_mul ..).symm

theorem leftShift (n i : Nat) : addr n <<< i = addr (2^i*n) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.shiftLeft_eq]
  rw [Nat.mul_comm (n % _),Nat.mul_mod_mod]

theorem rightShift (n i : Nat) (h : n < 2^64) : addr n >>> i = addr (n/2^i) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight,addrNat h,Nat.shiftRight_eq_div_pow,
    addrNat (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) h)]


end Lantern.Reference.StateCopySize
