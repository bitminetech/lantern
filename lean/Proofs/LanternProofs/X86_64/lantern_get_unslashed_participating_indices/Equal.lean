import LanternReference.GetUnslashedParticipatingIndices
import LanternProofs.X86_64.GetUnslashedParticipatingIndices.Public
import LanternProofs.X86_64.GetUnslashedParticipatingIndices.Witness

noncomputable section

namespace Lantern.X86_64.lantern_get_unslashed_participating_indices

abbrev machine := Lantern.Proofs.X86_64.GetUnslashedParticipatingIndices.machine
abbrev stepBound := Lantern.Proofs.X86_64.GetUnslashedParticipatingIndices.stepBound

theorem equal : Lantern.Reference.GetUnslashedParticipatingIndices.spec.Equal .x86_64 stepBound machine :=
  Lantern.Proofs.X86_64.GetUnslashedParticipatingIndices.equal

theorem publicTrace : Lantern.Reference.GetUnslashedParticipatingIndices.spec.PublicTrace machine :=
  Lantern.Proofs.X86_64.GetUnslashedParticipatingIndices.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.GetUnslashedParticipatingIndices.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.X86_64.GetUnslashedParticipatingIndices.nonVacuity

theorem controlTrace :
    ∀ (e d : machine.Env) (m n : Lantern.Reference.Memory) (a : Lantern.Reference.GetUnslashedParticipatingIndices.Args)
      (f g : machine.Final) (xs ys : List Lantern.Reference.Address),
      Lantern.Reference.GetUnslashedParticipatingIndices.spec.entry m a → Lantern.Reference.GetUnslashedParticipatingIndices.spec.entry n a →
      machine.admissible e m a → machine.admissible d n a → machine.samePublic e d →
      (∀ p, Lantern.Reference.GetUnslashedParticipatingIndices.spec.readable m a p → ¬Lantern.Reference.GetUnslashedParticipatingIndices.spec.secret m a p → m p = n p) →
      Lantern.Proofs.X86_64.GetUnslashedParticipatingIndices.controlExecution e f xs → Lantern.Proofs.X86_64.GetUnslashedParticipatingIndices.controlExecution d g ys → xs = ys :=
  Lantern.Proofs.X86_64.GetUnslashedParticipatingIndices.controlTrace

end Lantern.X86_64.lantern_get_unslashed_participating_indices
