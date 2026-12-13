import LanternProofs.X86_64.lantern_merkle_add.PublicTrace
import LanternProofs.X86_64.lantern_merkle_add.Witness
import LanternReference.MerkleAddEthLib

/-! Formal contract for the linked x86-64 baseline Merkle append. -/
namespace Lantern.X86_64.lantern_merkle_add

open Lantern.Proofs.X86_64.lantern_merkle_add
open Lantern.Reference.MerkleAdd

abbrev stepBound := linkedStepBound

abbrev machine := linkedMachine

theorem equal : spec.Equal .x86_64 stepBound machine := linkedEqual

theorem publicTrace : spec.PublicTrace machine := linkedPublicTrace

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := linkedNonVacuity

end Lantern.X86_64.lantern_merkle_add
