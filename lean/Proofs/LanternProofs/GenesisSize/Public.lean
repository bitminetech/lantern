import LanternProofs.GenesisSize.Arithmetic
import LanternReference.SaturatingSub

namespace Lantern.Proofs.GenesisSize

open Lantern.Reference Lantern.Reference.GenesisSize

theorem fieldByte {m : Memory} {a : Args} (he : entry m a) {off j : Nat}
    (hb : off+8 ≤ 80) (hj : j < 8) : readable m a (BitVec.ofNat 64 (a.room+off)+BitVec.ofNat 64 j) := by
  right
  have hf := he.2.2.2.1
  unfold Within Fits at *
  rw [← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

theorem depositByte {m : Memory} {a : Args} (he : entry m a) {j : Nat}
    (hj : j < 8) : readable m a (BitVec.ofNat 64 a.depositCount+BitVec.ofNat 64 j) := by
  left
  have hf := he.2.1
  unfold Within Fits at *
  rw [← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

theorem countsCongr {m n : Memory} {a : Args} (he : entry m a)
    (h : ∀ q, readable m a q → m q = n q) : Counts.fromMemory m a = Counts.fromMemory n a := by
  have hd : u64At m a.depositCount = u64At n a.depositCount := by
    apply SaturatingSub.u64At_of_sameBytes
    intro j hj
    unfold addr
    rw [BitVec.ofNat_add]
    exact h _ (depositByte he hj)
  have hr (off : Nat) (hb : off+8 ≤ 80) : u64At m (a.room+off) = u64At n (a.room+off) := by
    apply SaturatingSub.u64At_of_sameBytes
    intro j hj
    unfold addr
    rw [BitVec.ofNat_add]
    exact h _ (fieldByte he hb hj)
  have h0 := hr 0 (by decide)
  rw [Nat.add_zero] at h0
  simp only [Counts.fromMemory, hd, h0, hr 8 (by decide), hr 48 (by decide), hr 56 (by decide)]

end Lantern.Proofs.GenesisSize
