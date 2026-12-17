import LanternReference.NodeP2pAppend

namespace Lantern.Proofs.NodeP2pAppend

open Lantern.Models Lantern.Contract Lantern.Reference Lantern.Reference.NodeP2pAppend

structure Input (a : Args) (p : Nat) : Prop where
  fit : Fits p 8
  aligned : p % 8 = 0
  allow : ∀ q, Within p 8 q → Readable a q

structure Output (a : Args) (p : Nat) : Prop where
  fit : Fits p 8
  aligned : p % 8 = 0
  allow : ∀ q, Within p 8 q → Writable a q
  loc : a.out ≤ p ∧ p + 8 ≤ a.out + a.capacity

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

theorem query (h : Entry m a) (d : Nat) (hd : d = 0 ∨ d = 8) :
    Input a (a.query+d) := by
  have := h.queryFit;have := h.queryAligned
  unfold Fits at *
  refine ⟨by unfold Fits;omega,by omega,?_⟩
  intro q hq;right;left;unfold Within at *;omega

theorem header (h : Entry m a) (d : Nat) (hd : d = 0 ∨ d = 16) :
    Input a (a.out+d) := by
  have := h.outAligned;have := h.occupied
  refine ⟨h.fitHeader (by omega),by omega,?_⟩
  intro q hq;right;right;unfold Within at *;omega

theorem lengthCell (h : Entry m a) (hi : i < count m a) : Input a (atIndex m a i) :=
  ⟨h.fit hi (d := 0) (by have := (h.valid hi).1;omega),h.aligned hi,
    h.within hi (d := 0) (by have := (h.valid hi).1;omega)⟩

theorem kindCell (h : Entry m a) (hi : i < count m a) : Input a (atIndex m a i+8) :=
  ⟨h.fit hi (h.valid hi).1,by have := h.aligned hi;omega,h.within hi (h.valid hi).1⟩

theorem innerCell (h : Entry m a) (hi : i < count m a) (k : kind m a i = 8) :
    Input a (atIndex m a i+16) := by
  have := (h.valid hi).2.2 k
  exact ⟨h.fit hi (by omega),by have := h.aligned hi;omega,h.within hi (by omega)⟩

theorem srcCell (h : Entry m a) (hi : i < count m a) (k : kind m a i = 8)
    (hj : j < pieces m a i) : Input a (src m a i j) :=
  ⟨h.sourceFit hi k hj,h.sourceAligned hi,h.sourceWithin hi k hj⟩

theorem destCell (h : Entry m a) (ok : Enough a) (hi : i < count m a) (k : kind m a i = 8)
    (hj : j < pieces m a i) : Output a (dest m a i j) := by
  have := h.roomDest ok hi k hj
  exact ⟨h.destFit ok hi k hj,h.destAligned,h.allow ok hi k hj,by omega⟩

theorem usedCell (h : Entry m a) : Output a (a.out+16) := by
  have := h.occupied;have := h.outAligned
  exact ⟨h.fitHeader (by decide),by omega,fun _ hq => .inl hq,by omega⟩

theorem endBound (h : Entry m a) (ok : Enough a) : a.used+a.added < 2^64 := by
  have := h.outFits;have := h.occupied;unfold Fits Enough at *;omega

theorem kindDiff (m : Memory) (a : Args) (i : Nat) :
    addr (kind m a i) + (-8#64) ≠ 0#64 ↔ kind m a i ≠ 8 := by
  simp only [ne_eq,← kindEq]
  bv_omega

theorem freeEq (h : Entry m a) :
    addr a.capacity - 24#64 - addr a.used = addr (a.capacity-24-a.used) := by
  have := h.occupied
  have add : a.capacity = a.capacity - 24 - a.used + a.used + 24 := by omega
  conv => lhs;lhs;lhs;rw [add]
  unfold addr
  rw [BitVec.ofNat_add,BitVec.ofNat_add]
  bv_omega

theorem shortEq (h : Entry m a) :
    (addr (a.capacity-24-a.used)).toNat < (addr a.added).toNat ↔ ¬Enough a := by
  have := h.outFits
  have b : a.added < 2^64 := h.addedEq ▸ SeenSize.u64At_lt m _
  unfold Fits at *
  rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt b,
      Nat.mod_eq_of_lt (by omega)]
  unfold Enough;omega

def leftBytes (m : Memory) (a : Args) (i j : Nat) := (pieces m a i-j)*8
theorem startLength (h : Entry m a) (hi : i < count m a) (k : kind m a i = 8) :
    leftBytes m a i 0 = inside m a i := (pieceBytes h hi k).2

theorem leftStep (hj : j < pieces m a i) :
    addr (leftBytes m a i j) - 8#64 = addr (leftBytes m a i (j+1)) := by
  have t : leftBytes m a i j = leftBytes m a i (j+1)+8 := by unfold leftBytes;omega
  rw [t];unfold addr;rw [BitVec.ofNat_add];bv_omega

theorem leftNe (h : Entry m a) (hi : i < count m a) (k : kind m a i = 8)
    (hj : j ≤ pieces m a i) :
    addr (leftBytes m a i j) ≠ 0#64 ↔ j < pieces m a i := by
  have := (pieceBytes h hi k).2
  have : inside m a i < 2^64 := SeenSize.u64At_lt _ _
  unfold leftBytes
  rw [ne_eq,← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),BitVec.toNat_zero]
  omega

theorem nextSource (m : Memory) (a : Args) (i j : Nat) :
    src m a i j+8 = src m a i (j+1) := by unfold src;omega
theorem nextUsed (m : Memory) (a : Args) (i j : Nat) :
    usedAt m a i j+8 = usedAt m a i (j+1) := by unfold usedAt;omega

end Lantern.Proofs.NodeP2pAppend
