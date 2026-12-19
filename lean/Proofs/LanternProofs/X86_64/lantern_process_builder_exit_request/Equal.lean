import LanternReference.ProcessBuilderExitRequest
import LanternProofs.X86_64.ProcessBuilderExitRequest.Public
import LanternProofs.X86_64.ProcessBuilderExitRequest.Witness

noncomputable section

namespace Lantern.X86_64.lantern_process_builder_exit_request

abbrev machine := Lantern.Proofs.X86_64.ProcessBuilderExitRequest.machine
abbrev stepBound := Lantern.Proofs.X86_64.ProcessBuilderExitRequest.stepBound

theorem equal : Lantern.Reference.ProcessBuilderExitRequest.spec.Equal .x86_64 stepBound machine :=
  Lantern.Proofs.X86_64.ProcessBuilderExitRequest.equal

theorem publicTrace : Lantern.Reference.ProcessBuilderExitRequest.spec.PublicTrace machine :=
  Lantern.Proofs.X86_64.ProcessBuilderExitRequest.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.ProcessBuilderExitRequest.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.X86_64.ProcessBuilderExitRequest.nonVacuity

theorem controlTrace :
    ∀ (e d : machine.Env) (m n : Lantern.Reference.Memory) (a : Lantern.Reference.ProcessBuilderExitRequest.Args)
      (f g : machine.Final) (xs ys : List Lantern.Reference.Address),
      Lantern.Reference.ProcessBuilderExitRequest.spec.entry m a → Lantern.Reference.ProcessBuilderExitRequest.spec.entry n a →
      machine.admissible e m a → machine.admissible d n a → machine.samePublic e d →
      (∀ p, Lantern.Reference.ProcessBuilderExitRequest.spec.readable m a p → ¬Lantern.Reference.ProcessBuilderExitRequest.spec.secret m a p → m p = n p) →
      Lantern.Proofs.X86_64.ProcessBuilderExitRequest.controlExecution e f xs → Lantern.Proofs.X86_64.ProcessBuilderExitRequest.controlExecution d g ys → xs = ys :=
  Lantern.Proofs.X86_64.ProcessBuilderExitRequest.controlTrace

end Lantern.X86_64.lantern_process_builder_exit_request
