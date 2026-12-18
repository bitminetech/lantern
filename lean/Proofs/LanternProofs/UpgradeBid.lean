import LanternReference.UpgradeBid
import LanternProofs.ForkDataRoot

namespace Lantern.Proofs.UpgradeBid

open Lantern.Reference Lantern.Reference.UpgradeBid Lantern.Models
open Lantern.Reference.ForkDataRoot (Wrote)
set_option maxHeartbeats 1400000

variable {a : Args} {m b c : Memory} {p n j : Nat}

structure Input (a : Args) (p n : Nat) : Prop where
  low : a.pre ≤ p
  high : p + n ≤ a.pre + a.extent

theorem fixed (e : Entry m a) : descriptor a.preset + 16 ≤ a.offset ∧ 112 ≤ a.offset := by
  have h := e.prefixFits
  cases hp : a.preset <;> simp only [hp,descriptor,StateCopySize.fixed] at h ⊢ <;> omega

theorem Input.fit (e : Entry m a) (h : Input a p n) : Fits p n :=
  Nat.le_trans h.high e.preFits

theorem Input.read (h : Input a p n) (q : Address) (t : Within p n q) : Readable a q :=
  .inl ⟨Nat.le_trans h.low t.1,Nat.lt_of_lt_of_le t.2 h.high⟩

theorem fromPre (he : Entry m a) (h : Input a p n) (hc : Copied m a j b) :
    readLE b p n = readLE m p n := by
  have fit := h.fit he
  have sep := he.apartPre
  apply GetMaxPayloadGasLimit.readLE_congr
  intro i hi
  apply hc.frame
  obtain ⟨lo,high⟩ := h
  unfold Writable Within
  unfold Fits at fit
  unfold Apart room at sep
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

theorem output (hj : j < 31) (q : Address) (h : Within (a.bid+j*8) 8 q) :
    Writable a q := offsetWrite (by omega) h

theorem record (hc : Copied m a j b) (he : Entry m a) (hj : j < 31)
    {x : Nat} (bound : x < 2^64) (w : Wrote b c (a.bid+j*8) 8 x)
    (eq : field m a j = x) : Copied m a (j+1) c := by
  apply hc.next he hj _ w.frame
  rw [eq]
  exact ⟨bound,w.value⟩

private theorem readLE_add (m : Memory) :
    ∀ (k n p : Nat), readLE m p (k + n) = readLE m p k + 256 ^ k * readLE m (p + k) n
  | 0, n, p => by simp [readLE]
  | k + 1, n, p => by
    rw [Nat.add_right_comm, readLE, readLE, readLE_add m k n (p + 1)]
    have hp : p + 1 + k = p + (k + 1) := by omega
    rw [hp, Nat.pow_succ', Nat.mul_add, ← Nat.mul_assoc]
    omega

theorem join32 (m : Memory) (p : Nat) :
    addr (readLE m p 4) + (addr (readLE m (p+4) 4) <<< 32) = addr (u64At m p) := by
  change _ = addr (readLE m p (4+4))
  unfold addr
  rw [readLE_add,Nat.mul_comm (256^4),BitVec.ofNat_add,BitVec.ofNat_mul]
  rw [BitVec.shiftLeft_eq_mul_twoPow]
  rfl

end Lantern.Proofs.UpgradeBid
