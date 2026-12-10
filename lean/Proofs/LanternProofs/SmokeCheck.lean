import EthLib.Base.Uint64
import EthLib.Consensus.Time
import EthLib.Consensus.Accessors
import LanternModels
import LanternReference
import LanternProofs.Baseline
import LanternProofs.X86_64.Contract
import LanternProofs.ARM64.Contract
import LanternProofs.RISCV64.Contract

/-!
Smoke check verifying that `ImportedEthLib` (including Consensus specs), `LanternModels`,
`LanternReference`, and `LanternProofs` baseline/contract modules elaborate cleanly with
only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/
namespace Lantern.Proofs.SmokeCheck

open Lantern.Reference
open Lantern.Contract
open Lantern.Baseline

theorem smoke_fork_roundtrip (f : Lantern.Models.Fork) :
    (forkToEthLib f).consensusVersion? = some (forkToConsensusVersion f) :=
  forkToEthLib_consensusVersion f

theorem smoke_race_free (scope : BorrowScope) (call env : AccessEvent)
    (h1 : CallAccess scope call) (h2 : EnvironmentAccess scope env) :
    ¬DataRace call env :=
  borrow_accesses_race_free scope call env h1 h2

theorem smoke_capacity_trivial :
    ∀ (spec : Spec Unit), spec.sufficient = (fun _ _ => False) → spec.CapacityRulesOutTooSmall := by
  intro spec h m a s m' _ hs _
  rw [h] at hs
  cases hs

theorem smoke_ethlib_epoch (preset : EthLib.Consensus.Preset) (slot : EthLib.Consensus.Slot) :
    EthLib.Consensus.computeEpochAtSlot preset slot =
      slot / preset.SLOTS_PER_EPOCH := by
  rfl

end Lantern.Proofs.SmokeCheck
