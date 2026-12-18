import LanternReference.ProduceSlashed
import LanternProofs.ProduceTakesSlashing

namespace Lantern.Reference.ProduceSlashed
open Lantern.Models Lantern.Contract
open EthLib.Consensus (ValidatorIndex)

set_option maxHeartbeats 500000

variable {a : Args} {m b c : Memory} {p n j : Nat} {r : Record} {rs : List Record}

structure Span (a : Args) (p n : Nat) : Prop where
  fits : Fits p n
  aligned : p % 8 = 0
  inside : ∀ q, Within p n q → Readable a q

theorem Span.byte (z : Span a p n) (h : j < n) : Readable a (addr (p+j)) := by
  apply z.inside
  have := z.fits
  unfold Fits at this
  unfold Within
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

theorem Span.add (z : Span a p n) (h : j < n) : Readable a (addr p+addr j) := by
  rw [← BitVec.ofNat_add];exact z.byte h

theorem Entry.index (he : Entry m a) : Span a a.index 8 :=
  ⟨he.indexFit,he.indexAligned,fun _ h => Or.inl h⟩

theorem Entry.length (he : Entry m a) : Span a a.length 8 :=
  ⟨he.lengthFit,he.lengthAligned,fun _ h => Or.inr (.inr h)⟩

theorem Entry.outside (he : Entry m a) {q : Address} (h : Readable a q) :
    ¬Within a.out 8 q := by
  have := he.apartIndex
  have := he.apartRecords
  have := he.apartLength
  unfold Apart at *
  unfold Readable Within at *
  omega

structure Input (a : Args) (m b : Memory) : Prop where
  read : ∀ q, Readable a q → b q = m q

theorem Input.initial (a : Args) (m : Memory) : Input a m m := ⟨fun _ _ => rfl⟩

theorem Input.store (x : Input a m b) (he : Entry m a)
    (h : ∀ q, ¬Within a.out 8 q → c q = b q) : Input a m c :=
  ⟨fun q hq => (h q (he.outside hq)).trans (x.read q hq)⟩

theorem Input.word (x : Input a m b) (s : Span a p 8) :
    u64At b p = u64At m p :=
  GetMaxPayloadGasLimit.u64At_congr fun _ h => x.read _ (s.byte h)

structure Cursor (m : Memory) (a : Args) (p : Nat) (rs : List Record) : Prop where
  start : a.records ≤ p
  endPos : p + used rs = a.records + used a.draft
  aligned : p % 8 = 0
  data : Records m a p rs

theorem Cursor.startAt (he : Entry m a) : Cursor m a a.records a.draft :=
  ⟨Nat.le_refl _,rfl,he.recordsAligned,he.recordsEq⟩

theorem Cursor.small (h : Cursor m a p rs) (he : Entry m a) : used rs < 2^32 := by
  have := he.small; have := h.start; have := h.endPos; omega

theorem Cursor.positive (_h : Cursor m a p (r :: rs)) :
    0 < used (r :: rs) := by rw [used,stride];omega

theorem Cursor.head (h : Cursor m a p (r :: rs)) : Encoded m a p r := h.data.1

theorem Cursor.next (h : Cursor m a p (r :: rs)) : Cursor m a (p+stride r) rs := by
  have := h.aligned
  refine ⟨Nat.le_trans h.start (Nat.le_add_right ..),?_,?_,h.data.2⟩
  · rw [Nat.add_assoc]; exact h.endPos
  · unfold stride roundUp8;omega

theorem Cursor.room (h : Cursor m a p (r::rs)) :
    p+16+r.size ≤ a.records+used a.draft := by
  have hx := h.endPos
  rw [used,stride,roundUp8] at hx
  omega

theorem Cursor.span (h : Cursor m a p (r::rs)) (he : Entry m a) {k w : Nat}
    (al : k%8 = 0) (off : k+w ≤ 16+r.size) : Span a (p+k) w := by
  have := h.room;have := h.start;have := h.aligned;have := he.recordsFit
  unfold Fits at *
  refine ⟨by unfold Fits;omega,by omega,fun q hq => Or.inr (.inl ?_)⟩
  unfold Within at *
  omega

theorem Cursor.kind (h : Cursor m a p (r::rs)) (he : Entry m a) : Span a p 8 :=
  h.span he (k := 0) (by decide) (by omega)

theorem Cursor.size (h : Cursor m a p (r::rs)) (he : Entry m a) : Span a (p+8) 8 :=
  h.span he (by decide) (by omega)

theorem Cursor.proposer (h : Cursor m a p (r::rs)) (he : Entry m a) (hk : r.kind = 5) :
    Span a (p+24) 8 :=
  h.span he (by decide) (by have := (h.head.proposer hk).1;omega)

theorem Cursor.valueBound (h : Cursor m a p (r::rs)) :
    r.kind < 2^64 ∧ r.size < 2^64 := by
  rw [← h.head.kind,← h.head.size]
  exact ⟨SeenSize.u64At_lt .., SeenSize.u64At_lt ..⟩

theorem Cursor.covers (h : Cursor m a p (r::rs)) (he : Entry m a)
    (hk : r.kind = 6) {q : Address} (hr : ProduceInSlashing.Readable (child a p r) q) :
    Readable a q := by
  rcases hr with hi | hr
  · exact Or.inl hi
  · have z : Span a p (16+r.size) := h.span he (k := 0) (by decide) (by omega)
    rw [(h.head.attester hk).1] at z
    exact z.inside q hr

open ProduceInSlashing (mid total base indices scan needle value) in
theorem Cursor.invoke (h : Cursor m a p (r::rs)) (he : Entry m a)
    (input : Input a m b) (hk : r.kind = 6) :
    ProduceInSlashing.Entry b (child a p r) ∧
    ProduceInSlashing.ref b (child a p r) = (hit a.key r).toNat := by
  let d := child a p r
  obtain ⟨len,off1,off2,in1,in2,left,right⟩ := h.head.attester hk
  have totalEq : total d = r.size := len.symm
  have midEq : mid d + 228 + 8*d.second = r.size := totalEq
  have firstEq : mid d = 236 + 8*d.first := rfl
  have small := h.small he
  rw [used,stride,roundUp8] at small
  have room := h.room
  have start := h.start
  have fit := he.recordsFit
  have apart := he.apartRecords
  unfold Fits at fit
  unfold Apart at apart
  have bytes (k j : Nat) (hj : j < 4) (le : k+4 ≤ r.size) :
      b (addr (p+16+k+j)) = m (addr (p+16+k+j)) := by
    apply input.read
    apply Or.inr;apply Or.inl
    unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    omega
  have at32 (k : Nat) (le : k+4 ≤ r.size) :
      u32At b (p+16+k) = u32At m (p+16+k) :=
    GetMaxPayloadGasLimit.readLE_congr fun j hj => bytes k j hj le
  have agree (k t : Nat) (le : k+8*t ≤ r.size) :
      indices b d k t = indices m d k t := by
    induction t generalizing k with
    | zero => rfl
    | succ t ih =>
      have hd : value b d k = value m d k := by
        apply GetMaxPayloadGasLimit.u64At_congr
        intro j hj
        apply input.read
        apply Or.inr;apply Or.inl
        change Within a.records (used a.draft) (addr (p+16+k+j))
        unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
        omega
      rw [indices,indices,hd,ih (k+8) (by omega)]
  change ProduceInSlashing.Entry b d ∧ ProduceInSlashing.ref b d = _
  constructor
  · refine ⟨he.indexFit,he.indexAligned,?_,h.aligned,he.outFit,he.outAligned,he.apartIndex,?_,
      by omega,?_,(at32 0 (by omega)).trans off1,(at32 4 (by omega)).trans off2,
      (at32 8 (by omega)).trans in1,(at32 (mid d) (by omega)).trans in2⟩
    · change p+(16+total d) ≤ 2^64;omega
    · change a.out+8 ≤ p ∨ p+(16+total d) ≤ a.out;omega
    · exact (input.word (h.size he)).trans (h.head.size.trans len)
  · have key : UInt64.ofNat (needle b d) = a.key := by
      unfold needle
      change UInt64.ofNat (u64At b a.index) = a.key
      rw [input.word he.index,he.indexEq,UInt64.ofNat_toNat]
    have lhs : scan b d 236 d.first = true ↔ a.key ∈ r.first := by
      rw [ProduceInSlashing.scan_iff,key,agree _ _ (by omega),left]
    have rhs : scan b d (mid d+228) d.second = true ↔ a.key ∈ r.second := by
      rw [ProduceInSlashing.scan_iff,key,agree _ _ (by omega),right]
    simp only [ProduceInSlashing.ref,hit,hk,show ¬(6:Nat) = 5 by decide,
      ite_false,ite_true,← lhs,← rhs]
    cases scan b d 236 d.first <;> cases scan b d (mid d+228) d.second <;> decide

theorem stepSize (r : Record) : (addr r.size + 23 &&& (-8#64)) = addr (stride r) := by
  change (addr r.size + addr 23 &&& _) = _
  rw [← BitVec.ofNat_add]
  exact ProduceTakesSlashing.padded _

theorem remaining (r : Record) (rs : List Record) :
    addr (used (r::rs)) - addr (stride r) = addr (used rs) := by
  unfold addr; rw [used,BitVec.ofNat_add,BitVec.add_comm,BitVec.add_sub_cancel]

end Lantern.Reference.ProduceSlashed
