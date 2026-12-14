import LanternReference.NodePending
import LanternReference.NodeBuildersWitness

namespace Lantern.Reference.NodePending

open Lantern.Models EthLib.Serialization.Ssz

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

abbrev addr_exact := @NodeBuilders.addr_exact

def sampleArgs (p : Preset) (f : Fork) : Args :=
  ⟨f, p, 0x81000000, 0x300000, 0x81400020, 0x81400000⟩

def sampleFields (p : Preset) (f : Fork) : List Nat :=
  [2, field p f .deposits + 2, field p f .partialWithdrawals + 2,
    field p f .consolidations + 2, field p f .builderWithdrawals + 2]

def sampleMemory (a : Args) : Memory :=
  fun q => if (sampleFields a.preset a.fork).any (fun i => q == addr (a.state + i)) then 0x30 else 0

theorem sampleHeader (p : Preset) (f : Fork) :
    u64At (sampleMemory (sampleArgs p f)) 0x81000000 = 0x300000 := by
  cases p <;> cases f <;> decide

theorem sampleValues (p : Preset) (f : Fork) (k : Kind) (ha : available f k = true)
    (hn : k ≠ .builderPayments) :
    viewOffset (sampleMemory (sampleArgs p f)) (sampleArgs p f) k = 0x300000 ∧
      viewCount (sampleMemory (sampleArgs p f)) (sampleArgs p f) k = 0 ∧
      withinBound (queueLimit p f k) 0 := by
  cases p <;> cases f <;> cases k <;> (first | contradiction | decide)

theorem sizeSample (p : Preset) (f : Fork) : fixedBytes p f ≤ 0x300000 :=
  NodeBuilders.sampleFixedFits p f

theorem sampleEntryFrom {m : Memory} (p : Preset) (f : Fork)
    (same : SameBytes (sampleMemory (sampleArgs p f)) m
      (sampleArgs p f).state (sampleArgs p f).stateBytes) : Entry m (sampleArgs p f) := by
  have transfer (off : Nat) (hfit : off + 8 ≤ 0x300000) :
      u64At (sampleMemory (sampleArgs p f)) (0x81000000 + off) = u64At m (0x81000000 + off) := by
    apply Lantern.Reference.SaturatingSub.u64At_of_sameBytes
    intro j hj
    rw [Nat.add_assoc]
    exact (same (off + j) (by change off + j < 0x300000; omega)).symm
  have h := transfer 0 (by decide)
  rw [Nat.add_zero] at h
  have head := h.symm.trans (sampleHeader p f)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change 0x81000000 % 8 = 0; decide
  · change 0x81400020 % 8 = 0; decide
  · change 0x81400000 % 8 = 0; decide
  · change 0x81000000 + 0x300000 ≤ 2 ^ 64; decide
  · change 0x81400020 + 8 ≤ 2 ^ 64; decide
  · change 0x81400000 + 24 ≤ 2 ^ 64; decide
  · change 0x81400000 + 24 ≤ 0x81000000 ∨ 0x81000000 + 0x300000 ≤ 0x81400000; decide
  · change 0x81400000 + 24 ≤ 0x81400020 ∨ 0x81400020 + 8 ≤ 0x81400000; decide
  · change u64At m 0x81000000 ≤ 0x300000
    simp [head]
  · change fixedBytes p f ≤ u64At m 0x81000000
    rw [head]
    exact sizeSample p f
  · intro k ak hn
    have hb := descriptor_fits p f k ak hn
    have hs := sizeSample p f
    obtain ⟨off, count, limit⟩ := sampleValues p f k ak hn
    have o : viewOffset m (sampleArgs p f) k = 0x300000 := by
      simp only [viewOffset, hn, ite_false, sampleArgs] at off ⊢
      rw [← transfer (field p f k) (by omega)]; exact off
    have c : viewCount m (sampleArgs p f) k = 0 := by
      have hc := transfer (field p f k + 8) (by omega)
      rw [← Nat.add_assoc] at hc
      simp only [viewCount, hn, ite_false, sampleArgs] at count ⊢
      exact hc.symm.trans count
    refine ⟨by simp [o], by rw [o]; exact hs, ?_, ?_⟩
    · change viewOffset m (sampleArgs p f) k + stride k * viewCount m (sampleArgs p f) k ≤ u64At m 0x81000000
      simp [o, c, head]
    · rw [c]
      exact limit

end Lantern.Reference.NodePending
