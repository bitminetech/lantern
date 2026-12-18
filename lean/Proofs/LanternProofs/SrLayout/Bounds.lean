import LanternReference.SrLayout

namespace Lantern.Reference.SrLayout
open Lantern.Models Lantern.Contract

set_option maxHeartbeats 4000000
set_option maxRecDepth 40000
set_option linter.unusedSimpArgs false

variable {a : Args} {m b c d : Memory} {i j k n p h pos : Nat} {r : Row} {rs : List Row}

def Row.Valid (r : Row) :=
  r.shift ≤ 5 ∧ r.fixed ≤ 2^40 ∧ r.width ≤ 4096 ∧ r.width % 8 = 0 ∧
  r.prior ≤ 2^40 ∧ r.limit ≤ 2^40

instance (r : Row) : Decidable r.Valid := by unfold Row.Valid;infer_instance

theorem tableBounds (p : Preset) (f : Fork) :
    0 < (tableFor p f).length ∧ (tableFor p f).length ≤ 164 ∧
      ∀ r ∈ tableFor p f, r.Valid := by
  cases p <;> cases f <;> decide

theorem Entry.countBound (he : Entry m a) : a.count ≤ 2^40 :=
  Nat.le_trans he.valid (show (StoreSize.parameters a.preset).VALIDATOR_REGISTRY_LIMIT.toNat ≤ 2^40 from
    (by cases a.preset <;> decide))

theorem Row.Valid.bias (hv : r.Valid) : r.bias ≤ 31 := by
  have := Nat.pow_le_pow_right (by decide : 0 < 2) hv.1
  unfold Row.bias;omega

theorem Row.Valid.cap (hv : r.Valid) (n : Nat) : r.cap n ≤ 2^40 :=
  Nat.le_trans (Nat.min_le_right ..) hv.2.2.2.2.2

theorem levelBounds (n : Nat) : (levels n).2 ≤ (levels n).1 ∧ (levels n).1 ≤ 3*n := by
  rw [levels]
  split
  · simp only;omega
  · have ih := levelBounds ((n+1)/2)
    simp only
    omega
termination_by n
decreasing_by omega

theorem Row.bounds (r : Row) (n pos : Nat) :
    pos ≤ r.dirty n pos ∧ r.dirty n pos ≤ r.afterBits n pos ∧ r.afterBits n pos ≤ r.next n pos := by
  unfold Row.next Row.afterBits Row.dirty
  omega

theorem Row.nextAligned (hv : r.Valid) (n : Nat) (hp : pos%8=0) : r.next n pos % 8 = 0 := by
  have mul : r.cap n * r.width % 8 = 0 := by rw [Nat.mul_mod,hv.2.2.2.1];simp
  unfold Row.next Row.afterBits Row.dirty
  omega

theorem Row.stepBound (hv : r.Valid) (n pos : Nat) : r.next n pos ≤ pos+2^53 := by
  have mul := Nat.mul_le_mul (hv.cap n) hv.2.2.1
  have := levelBounds (r.cap n)
  have := hv.cap n
  unfold Row.next Row.afterBits Row.dirty;omega

theorem finishMono (n pos : Nat) (rs : List Row) : pos ≤ finish n pos rs := by
  induction rs generalizing pos with
  | nil => exact Nat.le_refl _
  | cons r rs ih =>
    obtain ⟨h,k,l⟩ := r.bounds n pos
    exact Nat.le_trans (Nat.le_trans h (Nat.le_trans k l)) (ih _)

theorem finishBound (n pos : Nat) (hv : ∀ r ∈ rs, r.Valid) :
    finish n pos rs ≤ pos + rs.length * 2^53 := by
  induction rs generalizing pos with
  | nil => simp [finish]
  | cons r rs ih =>
    have := Row.stepBound (hv r (by simp)) n pos
    have := ih (r.next n pos) (fun s hs => hv s (List.mem_cons_of_mem _ hs))
    rw [finish,List.length_cons];omega

theorem needBounds (a : Args) : header a.rows ≤ a.need ∧ a.need < 2^61 := by
  have ⟨_,len,valid⟩ := tableBounds a.preset a.fork
  refine ⟨finishMono ..,?_⟩
  have := finishBound a.count (header a.rows) valid
  unfold Args.need Args.rows header at *
  omega

theorem Entry.foot (he : Entry m a) (out : a.trees ≠ 0) :
    a.trees-24+24 = a.trees ∧ a.trees-24 + a.need ≤ 2^64 := by
  have f := he.treesFit
  have := he.prefixRoom out
  have := (needBounds a).1
  unfold header at this
  rw [Args.extent,ite_eq_right out] at f
  unfold Fits at f
  omega

structure Cursor (m : Memory) (a : Args) (h pos : Nat) (rs : List Row) : Prop where
  floor : 24 ≤ h
  hdr : h + 48*rs.length = header a.rows
  data : header a.rows ≤ pos
  hAlign : h%8 = 0
  pAlign : pos%8 = 0
  endEq : finish a.count pos rs = a.need
  valid : ∀ r ∈ rs, r.Valid
  encoded : Encoded m (a.table+h) rs

theorem Cursor.start (he : Entry m a) : Cursor m a 24 (header a.rows) a.rows :=
  ⟨by decide,rfl,Nat.le_refl _,by decide,by unfold header;omega,rfl,
    (tableBounds ..).2.2,he.encoded⟩

theorem Cursor.good (cur : Cursor m a h pos (r::rs)) : r.Valid := cur.valid r (by simp)

theorem Cursor.bound (cur : Cursor m a h pos rs) : pos ≤ a.need :=
  cur.endEq ▸ finishMono a.count pos rs

theorem Cursor.next (cur : Cursor m a h pos (r::rs)) :
    Cursor m a (h+48) (r.next a.count pos) rs := by
  have h0 := cur.floor
  have h1 := cur.hdr
  rw [List.length_cons] at h1
  have ha := cur.hAlign
  have ⟨l,j,k⟩ := r.bounds a.count pos
  refine ⟨by omega,by omega,Nat.le_trans cur.data (Nat.le_trans l (Nat.le_trans j k)),by omega,
    Row.nextAligned cur.good _ cur.pAlign,cur.endEq,fun t ht => cur.valid t (List.mem_cons_of_mem _ ht),?_⟩
  rw [← Nat.add_assoc]
  exact cur.encoded.2

theorem Cursor.head (cur : Cursor m a h pos (r::rs)) : r.encoded m (a.table+h) :=
  cur.encoded.1

end Lantern.Reference.SrLayout
