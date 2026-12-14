import LanternReference.NodeEth1Check
import LanternReference.SaturatingSub

namespace Lantern.Reference.NodeEth1Check

open Lantern.Models

theorem addr_exact {n : Nat} (h : n < 2^64) : (addr n).toNat = n :=
  Nat.mod_eq_of_lt h

def sampleArgs (p : Lantern.Models.Preset) (f : Lantern.Models.Fork) : Args :=
  ⟨f, p, 0x81000000, 0x300000, 0x81400000⟩

def sampleMemory (a : Args) : Memory := fun q =>
  if q = addr (a.state + 2) then 0x30 else 0

theorem sampleHeader (p : Lantern.Models.Preset) (f : Lantern.Models.Fork) :
    HoldsU64 (sampleMemory (sampleArgs p f)) (sampleArgs p f).state (sampleArgs p f).stateBytes := by
  unfold HoldsU64
  cases p <;> cases f <;> decide

theorem sampleGeometry (p : Lantern.Models.Preset) (f : Lantern.Models.Fork) :
    (sampleArgs p f).stateBytes < 0x400000 ∧ 8 ≤ (sampleArgs p f).stateBytes := by
  change 0x300000 < 0x400000 ∧ 8 ≤ 0x300000
  decide


theorem sampleFixedFits (p : Lantern.Models.Preset) (f : Lantern.Models.Fork) :
    fixedBytes p f ≤ 0x300000 := by
  cases p <;> cases f <;> decide

theorem sampleEntryFrom {m : Memory} (p : Lantern.Models.Preset) (f : Lantern.Models.Fork)
    (same : SameBytes (sampleMemory (sampleArgs p f)) m
      (sampleArgs p f).state (sampleArgs p f).stateBytes) : Entry m (sampleArgs p f) := by
  have head : u64At m 0x81000000 = 0x300000 := by
    have hh := (sampleHeader p f).2
    change u64At (sampleMemory (sampleArgs p f)) 0x81000000 = 0x300000 at hh
    rw [← hh]
    apply Lantern.Reference.SaturatingSub.u64At_of_sameBytes
    intro j hj
    exact same j (by change j < 0x300000; omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ⟨?_, head⟩, sampleFixedFits p f⟩
  · change 0x81000000 % 8 = 0; decide
  · change 0x81400000 % 8 = 0; decide
  · change 0x81000000 + 0x300000 ≤ 2^64; decide
  · change 0x81400000 + 16 ≤ 2^64; decide
  · change 0x81400000 + 16 ≤ 0x81000000 ∨ 0x81000000 + 0x300000 ≤ 0x81400000; decide
  · change 0x300000 < 2^64; decide

end Lantern.Reference.NodeEth1Check
