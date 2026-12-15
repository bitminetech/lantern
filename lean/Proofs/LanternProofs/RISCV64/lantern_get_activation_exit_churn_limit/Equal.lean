import LanternReference.GetActivationExitChurnLimit
import LanternProofs.RISCV64.ActivationChurn.Witness

noncomputable section

namespace Lantern.RISCV64.lantern_get_activation_exit_churn_limit

abbrev machine := Lantern.Proofs.RISCV64.ActivationChurn.machine .balance
abbrev stepBound := Lantern.Proofs.RISCV64.ActivationChurn.stepBound

theorem equal : Lantern.Reference.GetActivationExitChurnLimit.spec.Equal .riscv64 stepBound machine :=
  Lantern.Proofs.RISCV64.ActivationChurn.equal .balance

theorem publicTrace : Lantern.Reference.GetActivationExitChurnLimit.spec.PublicTrace machine :=
  Lantern.Proofs.RISCV64.ActivationChurn.publicTrace .balance

theorem nonVacuity : ∃ e m a, Lantern.Reference.GetActivationExitChurnLimit.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.RISCV64.ActivationChurn.nonVacuity .balance

theorem controlTrace :
    ∀ (e d : machine.Env) (m n : Lantern.Reference.Memory) (a : Lantern.Reference.GetActivationExitChurnLimit.Args)
      (f g : machine.Final) (xs ys : List Lantern.Reference.Address),
      Lantern.Reference.GetActivationExitChurnLimit.spec.entry m a → Lantern.Reference.GetActivationExitChurnLimit.spec.entry n a →
      machine.admissible e m a → machine.admissible d n a → machine.samePublic e d →
      (∀ p, Lantern.Reference.GetActivationExitChurnLimit.spec.readable m a p → ¬Lantern.Reference.GetActivationExitChurnLimit.spec.secret m a p → m p = n p) →
      Lantern.Proofs.RISCV64.ActivationChurn.controlExecution e f xs → Lantern.Proofs.RISCV64.ActivationChurn.controlExecution d g ys → xs = ys :=
  Lantern.Proofs.RISCV64.ActivationChurn.controlTrace .balance

end Lantern.RISCV64.lantern_get_activation_exit_churn_limit
