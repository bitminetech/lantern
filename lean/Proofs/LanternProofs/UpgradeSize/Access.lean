import LanternReference.SaturatingSub
import LanternReference.UpgradeSize

namespace Lantern.Reference.UpgradeSize
open Lantern.Models Lantern.Contract
open StateCopySize (Row)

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
  hdr : h + 48*ps.length + 32 = tableBytes a.parts
  aligned : h%8 = 0
  shape : Layout m a (a.table+h) ps

theorem Entry.start (he : Entry m a) : Cursor m a 8 a.parts :=
  ⟨by unfold tableBytes;omega,by decide,he.layout⟩

theorem Cursor.next (cur : Cursor m a h (z::rs)) : Cursor m a (h+48) rs := by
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
    (le : i+8 ≤ 32) (al : i%8=0) : Grant a false (a.table+h+i) := by
  have hh := cur.hdr
  rw [List.length_nil] at hh
  have := he.tableAligned
  have := cur.aligned
  have := he.tableFit
  unfold Fits at this
  refine ⟨by unfold Fits;omega,by omega,fun q hq => Or.inr (Or.inr ?_)⟩
  unfold Within at *;omega

theorem Source.credWord (v : Source m a) (he : Entry m a) (lt : i < a.count) :
    Grant a false (a.item i+48) := by
  have := he.stateAligned
  have := v.dataAligned
  have hh := v.bound
  unfold Args.item Args.data Args.stride
  unfold Args.stride at hh
  split at hh <;> rename_i h <;> simp only [h,↓reduceIte] <;>
    exact he.stateWord (by omega) (by omega) (by omega)

theorem Source.actWord (v : Source m a) (he : Entry m a) (lt : i < a.count)
    (ne : a.other ≠ 0) : Grant a false (a.item i+104) := by
  have := he.stateAligned
  have := v.dataAligned
  have hh := v.bound
  simp only [Args.item,Args.data,Args.stride,ne,↓reduceIte] at hh ⊢
  exact he.stateWord (by omega) (by omega) (by omega)

theorem Source.payWord (v : Source m a) (he : Entry m a) (lt : i < a.count)
    (ne : a.other ≠ 0) : Grant a false (a.pay i) := by
  have := he.stateAligned
  have := v.payAligned
  have := v.funded ne
  unfold Args.pay Args.funds
  exact he.stateWord (by omega) (by omega) (by omega)

end Lantern.Reference.UpgradeSize
