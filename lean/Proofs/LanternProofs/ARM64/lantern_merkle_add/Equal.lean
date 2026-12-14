import LanternProofs.ARM64.lantern_merkle_add.PublicTrace
import LanternProofs.ARM64.lantern_merkle_add.Witness
import LanternReference.MerkleAddEthLib

/-! Formal contract for the linked ARM64 baseline Merkle append. -/
namespace Lantern.ARM64.lantern_merkle_add

open Lantern.Proofs.ARM64.lantern_merkle_add
open Lantern.Reference.MerkleAdd

abbrev stepBound := linkedStepBound

abbrev machine := linkedMachine

theorem equal : spec.Equal .arm64 stepBound machine := linkedEqual

theorem publicTrace : spec.PublicTrace machine := linkedPublicTrace

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := linkedNonVacuity

end Lantern.ARM64.lantern_merkle_add
