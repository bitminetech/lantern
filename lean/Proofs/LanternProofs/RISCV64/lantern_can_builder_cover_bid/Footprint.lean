import LanternProofs.RISCV64.lantern_can_builder_cover_bid.Pending
import LanternProofs.RISCV64.lantern_can_builder_cover_bid.Blocks

/-! Address ranges used to connect the strict ABI footprints to the scalar
caller and its pending-balance leaf. -/

namespace Lantern.Proofs.RISCV64.lantern_can_builder_cover_bid

set_option maxRecDepth 32768

open Lantern.Models Lantern.Models.RISCV64
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem
open Lantern.Reference
open Lantern.Reference.CanBuilderCoverBid
open Lantern.Reference.CanBuilderCoverBid (Args spec)

abbrev mainArgs (a : Args) : List Nat := [a.state, a.builderIndex, a.bidAmount, a.out]

theorem wordByte {base : Nat} (fit : Fits base 8) {j : Nat} (hj : j < 8) :
    Within base 8 (addr (base + j)) := by
  have h : base + j < 2 ^ 64 := by unfold Fits at fit; omega
  unfold Within
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
  omega

theorem addrToNat (x : Nat) (h : x < 2 ^ 64) : (addr x).toNat = x :=
  Nat.mod_eq_of_lt h

theorem alignedRAM {base : Nat} (fit : Fits base 8) (al : base % 8 = 0)
    (perm : ∀ q, Within base 8 q → RAMWindow q 1) : alignRAM (addr base) := by
  unfold Fits at fit
  have hb := perm (addr base) (wordByte fit (j := 0) (by decide))
  have he := perm (addr (base + 7)) (wordByte fit (by decide))
  have hb' : (addr base).toNat = base := addrToNat _ (by omega)
  have he' : (addr (base + 7)).toNat = base + 7 := addrToNat _ (by omega)
  unfold alignRAM RAMWindow at *
  omega

theorem stateIndexWord {m : Memory} {a : Args} (hentry : spec.entry m a) :
    Fits a.builderIndex 8 ∧ a.builderIndex % 8 = 0 ∧
      ∀ q, Within a.builderIndex 8 q → spec.readable m a q := by
  obtain ⟨_, _, _, _, _, _, _, _, hal, hf, _⟩ := hentry
  exact ⟨hf, hal, fun q hq => Or.inr (Or.inr (Or.inr (Or.inl hq)))⟩

theorem bidWord {m : Memory} {a : Args} (hentry : spec.entry m a) :
    Fits a.bidAmount 8 ∧ a.bidAmount % 8 = 0 ∧
      ∀ q, Within a.bidAmount 8 q → spec.readable m a q := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hal, hf, _⟩ := hentry
  exact ⟨hf, hal, fun q hq => Or.inr (Or.inr (Or.inr (Or.inr hq)))⟩

theorem outputWord {m : Memory} {a : Args} (hentry : spec.entry m a) :
    Fits a.out 8 ∧ a.out % 8 = 0 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hal, hf, _⟩ := hentry
  exact ⟨hf, hal⟩

theorem stateWord {m : Memory} {a : Args} (hentry : spec.entry m a) {off : Nat}
    (hf : off + 8 ≤ beaconStateMinBytes a.preset) (hal : off % 8 = 0) :
    Fits (a.state + off) 8 ∧ (a.state + off) % 8 = 0 ∧
      ∀ q, Within (a.state + off) 8 q → spec.readable m a q := by
  have hs : Fits a.state (beaconStateMinBytes a.preset) := hentry.2.1
  have hsa : a.state % 8 = 0 := hentry.1
  unfold Fits at hs ⊢
  refine ⟨by omega, by omega, fun q hq => Or.inl ?_⟩
  unfold Within at hq ⊢
  omega

theorem countWord {m : Memory} {a : Args} (hentry : spec.entry m a) :
    Fits (a.state + buildersCountOffset a.preset) 8 ∧ (a.state + buildersCountOffset a.preset) % 8 = 0 ∧
      ∀ q, Within (a.state + buildersCountOffset a.preset) 8 q → spec.readable m a q :=
  stateWord hentry (by cases a.preset <;> decide) (by cases a.preset <;> decide)

theorem partWord {m : Memory} {a : Args} (hentry : spec.entry m a) :
    Fits (a.state + buildersOffset a.preset) 8 ∧ (a.state + buildersOffset a.preset) % 8 = 0 ∧
      ∀ q, Within (a.state + buildersOffset a.preset) 8 q → spec.readable m a q :=
  stateWord hentry (by cases a.preset <;> decide) (by cases a.preset <;> decide)

theorem balanceWord {m : Memory} {a : Args} (hentry : spec.entry m a)
    (hindex : builderIndexVal m a < buildersCount m a) :
    let base := builderAddr m a (builderIndexVal m a) + builderBalanceOffset
    Fits base 8 ∧ base % 8 = 0 ∧ (∀ q, Within base 8 q → spec.readable m a q) := by
  rcases hentry with ⟨hsa, _, hpa, _, haf, _⟩
  unfold Fits at haf ⊢
  simp only [builderAddr, builderBalanceOffset, builderMemBytes] at haf ⊢
  refine ⟨by omega, by omega, fun q hq => Or.inr (Or.inl ?_)⟩
  unfold Within at hq ⊢
  unfold builderMemBytes
  omega

theorem leafReadable (m : Memory) (a : Args) (tmp : Nat) {q : Addr} :
    pendingSpec.readable m (toCalleeArgs a tmp) q → spec.readable m a q := by
  rintro (h | h | h)
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))

private theorem alignedApart {a b n : Nat} (ha : Fits a 8) (_hb : Fits b n)
    (haa : a % 8 = 0) (hba : b % 8 = 0)
    (h : ∀ q, Within a 8 q → Within b n q → False) : Apart a 8 b n := by
  unfold Fits at ha _hb
  unfold Apart
  by_cases hle : a + 8 ≤ b
  · exact Or.inl hle
  · right
    by_contra! hgt
    have hab : b ≤ a := by omega
    have haddr := addrToNat a (by omega)
    exact h (addr a) (by unfold Within; rw [haddr]; omega) (by unfold Within; rw [haddr]; omega)

theorem leafEntry {m : Memory} {a : Args} (hentry : spec.entry m a) (tmp : Nat)
    (hfit : Fits tmp 8) (hal : tmp % 8 = 0)
    (hsep : ∀ q, Within tmp 8 q → ¬spec.readable m a q) :
    pendingSpec.entry m (toCalleeArgs a tmp) := by
  rcases hentry with ⟨hsa, hsfit, _, _, _, hwa, hwge, hwfit, hia, hif, _⟩
  have hww : (a.state + withdrawalsPartOffset m a) % 8 = 0 := by omega
  exact ⟨hsa, hsfit, hwa, hwge, hwfit, hia, hif, hal, hfit,
    alignedApart hfit hsfit hal hsa (fun q hq hs => hsep q hq (Or.inl hs)),
    alignedApart hfit hwfit hal hww (fun q hq hw => hsep q hq (Or.inr (Or.inr (Or.inl hw)))),
    alignedApart hfit hif hal hia (fun q hq hi => hsep q hq (Or.inr (Or.inr (Or.inr (Or.inl hi)))))⟩

theorem readWordAgree {m n : Memory} {base : Nat} (fit : Fits base 8)
    (h : ∀ q, Within base 8 q → n q = m q) :
    Lantern.Reference.u64At n base = Lantern.Reference.u64At m base := by
  rw [← read64Mem_eq_u64At _ _ fit, ← read64Mem_eq_u64At _ _ fit]
  congr 1
  have heq (j : Nat) (hj : j < 8) :
      n (addr base + BitVec.ofNat 64 j) = m (addr base + BitVec.ofNat 64 j) := by
    rw [← BitVec.ofNat_add]
    exact h _ (wordByte fit hj)
  have h0 := heq 0 (by decide)
  rw [BitVec.add_zero] at h0
  simp only [read64Mem, h0, heq 1 (by decide), heq 2 (by decide), heq 3 (by decide),
    heq 4 (by decide), heq 5 (by decide), heq 6 (by decide), heq 7 (by decide)]

end Lantern.Proofs.RISCV64.lantern_can_builder_cover_bid
