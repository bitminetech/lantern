import LanternReference.AppDvDatagram

namespace Lantern.Proofs.AppDvDatagram

open Lantern.Models Lantern.Contract Lantern.Reference Lantern.Reference.AppDvDatagram

structure Input (a : Args) (p : Nat) : Prop where
  fit : Fits p 8
  aligned : p % 8 = 0
  allow : ∀ q, Within p 8 q → Readable a q

structure Output (a : Args) (p : Nat) : Prop where
  fit : Fits p 8
  aligned : p % 8 = 0
  allow : ∀ q, Within p 8 q → Writable a q
  loc : p = a.flag ∨ (a.out ≤ p ∧ p + 8 ≤ a.out + a.capacity)

variable {m : Memory} {a : Args} {i j : Nat}

theorem Input.permit {p : Nat} (c : Input a p) (j : Nat) (hj : j < 8) :
    Readable a (addr p + addr j) := by
  have hf := c.fit
  unfold Fits at hf
  apply c.allow
  unfold Within
  rw [← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

theorem Output.permit {p : Nat} (c : Output a p) (j : Nat) (hj : j < 8) :
    Writable a (addr p + addr j) := by
  have hf := c.fit
  unfold Fits at hf
  apply c.allow
  unfold Within
  rw [← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega


theorem eventCell (h : Entry m a) (d : Nat) (al : d%8 = 0) (hd : d+8 ≤ a.bytes) :
    Input a (a.event+d) := by
  have := h.eventFit;have := h.eventAligned
  unfold Fits at *
  refine ⟨by unfold Fits;omega,by omega,?_⟩
  intro q hq;left;unfold Within at *;omega

theorem header (h : Entry m a) (d : Nat) (hd : d = 0 ∨ d = 16) :
    Input a (a.out+d) := by
  have := h.outAligned;have := h.occupied;have := h.outFits
  unfold Fits at *
  refine ⟨by unfold Fits;omega,by omega,?_⟩
  intro q hq;right;right;unfold Within at *;omega

theorem socketCell (h : Entry m a) : Input a a.socket :=
  ⟨h.socketFit,h.socketAligned,fun _ hq => .inr (.inl hq)⟩

theorem sourceRoom (h : Entry m a) (k : a.kind = 24) (hi : i < words a) :
    i*8+8+8 ≤ a.bytes := by have := h.span k;have := width a;omega

theorem bodyRoom (h : Entry m a) (k : a.kind = 24) : 64 ≤ a.bytes := by
  rw [(h.datagram k).2.2];omega

theorem srcCell (h : Entry m a) (k : a.kind = 24) (hi : i < words a) :
    Input a (src a i) := by
  unfold src;rw [Nat.add_assoc]
  exact eventCell h _ (by omega) (sourceRoom h k hi)

theorem destCell (h : Entry m a) (yes : Wanted a) (ok : Room a) (hi : i < words a) :
    Output a (dest a i) := by
  have := h.outAligned;have := h.alignedUsed;have := width a
  refine ⟨h.destFit ok hi,by unfold dest dst;omega,?_,.inr ?_⟩
  · intro q hq;exact .inr ⟨yes,ok,.inr (by unfold dest Within at *;omega)⟩
  · unfold Room at ok;unfold dest dst;omega

theorem usedCell (h : Entry m a) (yes : Wanted a) (ok : Room a) :
    Output a (a.out+16) := by
  have := h.occupied;have := h.outAligned
  exact ⟨(header h 16 (by decide)).fit,by omega,fun _ hq => .inr ⟨yes,ok,.inl hq⟩,.inr (by omega)⟩

theorem flagCell (h : Entry m a) : Output a a.flag :=
  ⟨h.flagFit,h.flagAligned,fun _ hq => .inl hq,.inl rfl⟩

theorem addEight (i : Nat) : addr (i*8) + addr 8 = addr ((i+1)*8) := by
  rw [← BitVec.ofNat_add,Nat.succ_mul]

theorem sizeEq (h : Entry m a) (k : a.kind = 24) :
    addr a.bytes - 8#64 = addr (record a) := by
  rw [h.span k];unfold addr;rw [BitVec.ofNat_add];bv_omega

theorem countBound (h : Entry m a) (k : a.kind = 24) : a.size < 2^64 :=
  (h.datagram k).2.1 ▸ SeenSize.u64At_lt m _

theorem recordBound (h : Entry m a) (k : a.kind = 24) : record a < 2^64 := by
  have := h.eventFit;have := h.span k;unfold Fits at *;omega

theorem limitEq (h : Entry m a) (k : a.kind = 24) (hi : i ≤ words a) :
    addr (i*8) ≠ addr (record a) ↔ i < words a := by
  have := recordBound h k;have := width a
  rw [ne_eq,← BitVec.toNat_inj,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
  omega

theorem eqAddr {x y : Nat} (hx : x < 2^64) (hy : y < 2^64) : addr x = addr y ↔ x = y := by
  rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy]

theorem eqKind (h : Entry m a) : addr a.kind = 24#64 ↔ a.kind = 24 :=
  eqAddr (h.kindEq ▸ SeenSize.u64At_lt m _) (by decide : 24 < 2^64)
theorem eqSocket (h : Entry m a) (k : a.kind = 24) :
    addr a.source = addr a.target ↔ a.source = a.target :=
  eqAddr ((h.datagram k).1 ▸ SeenSize.u64At_lt m _) (h.targetEq ▸ SeenSize.u64At_lt m _)

theorem freeEq (h : Entry m a) :
    addr a.capacity - 24#64 - addr a.used = addr (a.capacity-24-a.used) := by
  have := h.occupied
  have add : a.capacity = a.capacity - 24 - a.used + a.used + 24 := by omega
  conv => lhs;lhs;lhs;rw [add]
  unfold addr
  rw [BitVec.ofNat_add,BitVec.ofNat_add]
  bv_omega


theorem shortEq (h : Entry m a) (k : a.kind = 24) :
    (addr (a.capacity-24-a.used)).toNat < (addr (record a)).toNat ↔ ¬Room a := by
  have := h.outFits
  unfold Fits at *
  rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (recordBound h k),Nat.mod_eq_of_lt (by omega)]
  unfold Room;omega

theorem loadSource {f : Memory} (c : Copied m f a i) (h : Entry m a)
    (k : a.kind = 24) (ok : Room a) (hi : i < words a) :
    u64At f (src a i) = u64At m (src a i) := by
  unfold src;rw [Nat.add_assoc]
  exact c.load h ok (Nat.le_of_lt hi) (sourceRoom h k hi)

end Lantern.Proofs.AppDvDatagram
