import LanternReference.GetUnslashedParticipatingIndices
import LanternProofs.RISCV64.GetUnslashedParticipatingIndices.Public
import LanternProofs.RISCV64.GetUnslashedParticipatingIndices.Witness

noncomputable section

namespace Lantern.RISCV64.lantern_get_unslashed_participating_indices

abbrev machine := Lantern.Proofs.RISCV64.GetUnslashedParticipatingIndices.machine
abbrev stepBound := Lantern.Proofs.RISCV64.GetUnslashedParticipatingIndices.stepBound

theorem equal : Lantern.Reference.GetUnslashedParticipatingIndices.spec.Equal .riscv64 stepBound machine :=
  Lantern.Proofs.RISCV64.GetUnslashedParticipatingIndices.equal

theorem publicTrace : Lantern.Reference.GetUnslashedParticipatingIndices.spec.PublicTrace machine :=
  Lantern.Proofs.RISCV64.GetUnslashedParticipatingIndices.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.GetUnslashedParticipatingIndices.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.RISCV64.GetUnslashedParticipatingIndices.nonVacuity

theorem controlTrace :
    ∀ (e d : machine.Env) (m n : Lantern.Reference.Memory) (a : Lantern.Reference.GetUnslashedParticipatingIndices.Args)
      (f g : machine.Final) (xs ys : List Lantern.Reference.Address),
      Lantern.Reference.GetUnslashedParticipatingIndices.spec.entry m a → Lantern.Reference.GetUnslashedParticipatingIndices.spec.entry n a →
      machine.admissible e m a → machine.admissible d n a → machine.samePublic e d →
      (∀ p, Lantern.Reference.GetUnslashedParticipatingIndices.spec.readable m a p → ¬Lantern.Reference.GetUnslashedParticipatingIndices.spec.secret m a p → m p = n p) →
      Lantern.Proofs.RISCV64.GetUnslashedParticipatingIndices.controlExecution e f xs → Lantern.Proofs.RISCV64.GetUnslashedParticipatingIndices.controlExecution d g ys → xs = ys :=
  Lantern.Proofs.RISCV64.GetUnslashedParticipatingIndices.controlTrace

end Lantern.RISCV64.lantern_get_unslashed_participating_indices
