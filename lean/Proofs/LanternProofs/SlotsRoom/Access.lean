import LanternReference.SaturatingSub
import LanternReference.SlotsRoom

namespace Lantern.Reference.SlotsRoom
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


theorem Entry.outWord (he : Entry m a) : Grant a true a.out :=
  ⟨he.outFit,he.outAligned,fun _ h => h⟩

theorem Entry.slotWord (he : Entry m a) : Grant a false a.slot :=
  ⟨he.slotFit,he.slotAligned,fun _ h => Or.inr (Or.inl h)⟩

theorem Entry.extraWord (he : Entry m a) : Grant a false a.extra :=
  ⟨he.extraFit,he.extraAligned,fun _ h => Or.inr (Or.inr (Or.inr (Or.inl h)))⟩

theorem Entry.scratchWord (he : Entry m a) : Grant a false a.scratch := by
  have := he.header
  have := he.scratchFit
  unfold Fits at this
  exact ⟨by unfold Fits;omega,he.scratchAligned,fun _ h => Or.inr (Or.inr (Or.inl h))⟩

theorem Entry.shiftWord (he : Entry m a) (k : Nat) (hk : k = 0 ∨ k = 8) :
    Grant a false (a.table+k) := by
  have := he.tableAligned
  have := he.tableFit
  unfold Fits tableBytes at this
  refine ⟨by unfold Fits;omega,by omega,fun q h => Or.inr (Or.inr (Or.inr (Or.inr ?_)))⟩
  unfold Within tableBytes at *;omega

theorem Entry.apart (he : Entry m a) {x : Address} (hx : Readable a x) : ¬Writable a x := by
  have := he.apartExtra
  have := he.apartSlot
  have := he.apartScratch
  have := he.header
  have := he.apartTable
  have := he.apartState
  unfold Readable Within at hx
  unfold Writable Within
  unfold Apart at *
  omega

structure Cursor (m : Memory) (a : Args) (h : Nat) (ps : List Part) : Prop where
  hdr : h + 40*ps.length + 48 = tableBytes a.parts
  aligned : h%8 = 0
  shape : Layout m a (a.table+h) ps

theorem Entry.start (he : Entry m a) : Cursor m a 16 a.parts :=
  ⟨by unfold tableBytes;omega,by decide,he.layout⟩

theorem Cursor.next (cur : Cursor m a h (z::rs)) : Cursor m a (h+40) rs := by
  obtain ⟨_,_,tail⟩ := cur.shape
  have h1 := cur.hdr
  rw [List.length_cons] at h1
  refine ⟨by omega,by have := cur.aligned;omega,?_⟩
  rw [← Nat.add_assoc]
  exact tail

theorem Cursor.valid (cur : Cursor m a h (z::rs)) : z.Valid m a := by
  obtain ⟨_,hz,_⟩ := cur.shape
  exact hz
theorem Cursor.loaded (cur : Cursor m a h (z::rs)) : z.row.Loaded m (a.table+h) := by
  obtain ⟨hz,_⟩ := cur.shape
  exact hz
theorem Cursor.stop (cur : Cursor m a h []) : u64At m (a.table+h) = 0 := by
  exact (show Trailer m a (a.table+h) from cur.shape).stop

theorem Cursor.firstWord (cur : Cursor m a h rs) (he : Entry m a) :
    Grant a false (a.table+h) := by
  have := cur.hdr
  have := cur.aligned
  have := he.tableAligned
  have := he.tableFit
  unfold Fits at this
  refine ⟨by unfold Fits;omega,by omega,fun q hq => Or.inr (Or.inr (Or.inr (Or.inr ?_)))⟩
  unfold Within at *;omega

theorem Cursor.tableWord (cur : Cursor m a h (z::rs)) (he : Entry m a)
    (le : i+8 ≤ 40) (al : i%8=0) : Grant a false (a.table+h+i) := by
  have hh := cur.hdr
  rw [List.length_cons] at hh
  have := he.tableAligned
  have := cur.aligned
  have := he.tableFit
  unfold Fits at this
  refine ⟨by unfold Fits;omega,by omega,fun q hq => Or.inr (Or.inr (Or.inr (Or.inr ?_)))⟩
  unfold Within at *;omega

theorem Entry.stateWord (he : Entry m a)
    (lo : a.state ≤ p) (hi : p+8 ≤ a.state+a.extent) (al : p%8=0) : Grant a false p := by
  have := he.stateFit
  unfold Fits at this
  refine ⟨by unfold Fits;omega,al,fun q hq => Or.inl ?_⟩
  unfold Within at *;omega

theorem Cursor.offsetWord (cur : Cursor m a h (z::rs)) (he : Entry m a) :
    Grant a false (a.state+z.row.field) := by
  have := cur.valid.fit
  have := cur.valid.aligned
  have := he.stateAligned
  exact he.stateWord (by omega) (by omega) (by omega)

theorem Cursor.countWord (cur : Cursor m a h (z::rs)) (he : Entry m a) :
    Grant a false (a.state+z.row.field+8) := by
  have := cur.valid.fit
  have := cur.valid.aligned
  have := he.stateAligned
  exact he.stateWord (by omega) (by omega) (by omega)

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


theorem Cursor.trailer (cur : Cursor m a h []) : Trailer m a (a.table+h) := cur.shape

theorem Cursor.endWord (cur : Cursor m a h []) (he : Entry m a)
    (le : i+8 ≤ 48) (al : i%8=0) : Grant a false (a.table+h+i) := by
  have hh := cur.hdr
  rw [List.length_nil] at hh
  have := he.tableAligned
  have := cur.aligned
  have := he.tableFit
  unfold Fits at this
  refine ⟨by unfold Fits;omega,by omega,fun q hq => Or.inr (Or.inr (Or.inr (Or.inr ?_)))⟩
  unfold Within at *;omega


theorem Cursor.followingWord (cur : Cursor m a h (z::rs)) (he : Entry m a) :
    Grant a false (a.state+z.row.following) := by
  have := cur.valid.nextFit
  have := cur.valid.nextAligned
  have := he.stateAligned
  exact he.stateWord (by omega) (by omega) (by omega)

theorem Entry.nowWord (he : Entry m a) : Grant a false (a.state+48) := by
  have := he.slotInside
  have := he.stateAligned
  exact he.stateWord (by omega) (by omega) (by omega)

theorem Entry.regWord (he : Entry m a) : Grant a false (a.state+a.reg) := by
  have := he.regFit
  have := he.regAligned
  have := he.stateAligned
  exact he.stateWord (by omega) (by omega) (by omega)

theorem Pending.refWord (v : Pending m a) (he : Entry m a) (le : i+8 ≤ 32) (al : i%8=0) :
    Grant a false (a.state+a.prev+i) := by
  have := v.fit
  have := v.aligned
  have := he.stateAligned
  exact he.stateWord (by omega) (by omega) (by omega)

structure Walk (m : Memory) (a : Args) (p : Nat) (ns : List Nat) : Prop where
  lo : a.state ≤ p
  hi : p + ns.sum ≤ a.state+a.extent
  aligned : p%8 = 0
  remain : Nested m p ns

theorem Pending.start (v : Pending m a) (he : Entry m a) : Walk m a (a.state+a.current) a.sizes := by
  have := v.endFit
  have := v.dataAligned
  have := he.stateAligned
  exact ⟨by omega,by omega,by omega,v.shape⟩

theorem Walk.read (w : Walk m a p (n::ns)) : u64At m p = n := by
  obtain ⟨h,_⟩ := w.remain
  exact h

theorem Walk.next (w : Walk m a p (n::ns)) : Walk m a (p+n) ns := by
  obtain ⟨_,_,al,tail⟩ := w.remain
  have := w.lo
  have := w.aligned
  have hi := w.hi
  rw [List.sum_cons] at hi
  exact ⟨by omega,by omega,by omega,tail⟩

theorem Walk.word (w : Walk m a p (n::ns)) (he : Entry m a) : Grant a false p := by
  obtain ⟨_,lower,_⟩ := w.remain
  have hi := w.hi
  rw [List.sum_cons] at hi
  exact he.stateWord w.lo (by omega) w.aligned

end Lantern.Reference.SlotsRoom
