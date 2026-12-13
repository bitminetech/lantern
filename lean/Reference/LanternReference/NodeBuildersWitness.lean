import LanternReference.NodeBuilders
import LanternReference.SaturatingSub

namespace Lantern.Reference.NodeBuilders

open Lantern.Models EthLib.Consensus

theorem addr_exact {n : Nat} (h : n < 2^64) : (addr n).toNat = n :=
  Nat.mod_eq_of_lt h

def sampleArgs (p : Lantern.Models.Preset) (f : Lantern.Models.Fork) : Args :=
  ⟨f, p, 0x81000000, 0x300000, 0x81400000⟩

def sampleMemory (a : Args) : Memory := fun q =>
  if q = addr (a.state + 2) ∨ q = addr (a.state + buildersRef a.preset + 2) ∨
      q = addr (a.state + nextRef a.preset + 2) then 0x30 else 0

theorem sampleHeader (p : Lantern.Models.Preset) (f : Lantern.Models.Fork) :
    HoldsU64 (sampleMemory (sampleArgs p f)) (sampleArgs p f).state (sampleArgs p f).stateBytes := by
  unfold HoldsU64
  cases p <;> cases f <;> decide

theorem sampleGeometry (p : Lantern.Models.Preset) (f : Lantern.Models.Fork) :
    (sampleArgs p f).stateBytes < 0x400000 ∧ 8 ≤ (sampleArgs p f).stateBytes := by
  change 0x300000 < 0x400000 ∧ 8 ≤ 0x300000
  decide

theorem sampleParts (p : Lantern.Models.Preset) :
    let a := sampleArgs p .gloas
    partOffset (sampleMemory a) a = a.stateBytes ∧
    partCount (sampleMemory a) a = 0 ∧ partEnd (sampleMemory a) a = a.stateBytes ∧ a.stateBytes % 8 = 0 := by
  cases p <;> decide

theorem sampleFixedFits (p : Lantern.Models.Preset) (f : Lantern.Models.Fork) :
    fixedBytes p f ≤ 0x300000 := by
  cases p <;> cases f <;> decide

theorem sampleEntryWords (m : Memory) (p : Lantern.Models.Preset) (f : Lantern.Models.Fork)
    (head : u64At m 0x81000000 = 0x300000)
    (parts : f = .gloas → partOffset m (sampleArgs p f) = 0x300000 ∧
       partCount m (sampleArgs p f) = 0 ∧ partEnd m (sampleArgs p f) = 0x300000) :
    Entry m (sampleArgs p f) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ⟨by change 0x300000 < 2^64; decide, head⟩, sampleFixedFits p f, ?_⟩
  · change 0x81000000 % 8 = 0; decide
  · change 0x81400000 % 8 = 0; decide
  · change 0x81000000 + 0x300000 ≤ 2^64; decide
  · change 0x81400000 + 24 ≤ 2^64; decide
  · change (0x81400000 + 24 ≤ 0x81000000 ∨ 0x81000000 + 0x300000 ≤ 0x81400000); decide
  · intro active
    have ff : f = .gloas := by
      change hasBuilders f = true at active
      simpa only [hasBuilders_eq, beq_iff_eq] using active
    obtain ⟨fo, fc, fe⟩ := parts ff
    refine ⟨fo.symm ▸ (by decide : 0x300000 % 8 = 0), fe.symm ▸ (by decide : 0x300000 % 8 = 0),
      ?_, ?_, ?_, ?_⟩
    · rw [fo]; exact sampleFixedFits p f
    · rw [fo, fc, fe, Nat.mul_zero, Nat.add_zero]; decide
    · exact Nat.le_of_eq fe
    · let empty : Builders := ⟨#[]⟩
      exact ⟨empty, fc, fun i => Fin.elim0 i⟩

theorem sampleEntryFrom {m : Memory} (p : Lantern.Models.Preset) (f : Lantern.Models.Fork)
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
  apply sampleEntryWords m p f (h.symm.trans (sampleHeader p f).2)
  intro hf
  subst f
  obtain ⟨off, cnt, finish, _⟩ := sampleParts p
  have ho := transfer (buildersRef p) (by cases p <;> decide)
  have hc := transfer (buildersRef p + 8) (by cases p <;> decide)
  have hend := transfer (nextRef p) (by cases p <;> decide)
  have counts : u64At m (0x81000000 + (buildersRef p + 8)) = 0 :=
    hc.symm.trans (by simpa only [partCount, sampleArgs, Nat.add_assoc] using cnt)
  exact ⟨ho.symm.trans off, by simpa only [partCount, sampleArgs, Nat.add_assoc] using counts, hend.symm.trans finish⟩

end Lantern.Reference.NodeBuilders
