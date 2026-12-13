import LanternProofs.ARM64.lantern_merkle_add.Replay
import LanternReference.MerkleAddEthLib

/-! The registered execution model uses the relocated physical caller. -/
noncomputable section
namespace Lantern.Proofs.ARM64.lantern_merkle_add

open Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.MerkleAdd
open Lantern.Contract
open Lantern.Proofs.ARM64.Contract
open Lantern.Proofs.ARM64.Helpers

def linkedStepBound : Lantern.Reference.Memory → Args → Nat := fun _ _ => 400000

def linkedMachine : Lantern.Contract.Machine Args :=
  Lantern.Proofs.ARM64.Contract.machine spec argsList HasLinkedCode

theorem linkedEqual : spec.Equal .arm64 linkedStepBound linkedMachine := by
  intro e m a hent ⟨layout, hadm⟩
  obtain ⟨f, evs, walked, length, safe, returned, status, count, branch, outside⟩ :=
    runTreeEffect e m a layout hent hadm
  refine ⟨⟨f, project e f evs, evs, walked, rfl⟩, ?_⟩
  intro f' run ⟨evs', walked', hproject⟩
  obtain ⟨rfl, rfl⟩ := DWalk.unique walked walked'
  rw [hproject]
  have zero : (project e f evs).status = 0 := by
    change (f.readReg64 (.gpr 0#5)).toNat = 0
    rw [status]; rfl
  refine ⟨{
    result := ⟨zero, count, branch⟩
    writes := fun p h => .inl (safe.writes p h)
    reads := fun p h => (safe.reads p h).elim Or.inl (fun h => .inr (.inl h))
    unchanged := fun p hw _ hs => outside p hw hs
    rollback := fun h => (h zero).elim
    noFailedEffects := fun _ => rfl
    calls := safe.calls
    stack := stackUse_le_of_all e evs 768 safe.stack
    steps := by exact length.trans (show 9023 * 40 + 27 ≤ 400000 by decide)
    effects := rfl }, returned⟩

end Lantern.Proofs.ARM64.lantern_merkle_add
