import LanternReference.GetActivationChurnLimit
import LanternProofs.RISCV64.ActivationChurn.Witness

noncomputable section

namespace Lantern.RISCV64.lantern_get_activation_churn_limit

abbrev machine := Lantern.Proofs.RISCV64.ActivationChurn.machine .exit
abbrev stepBound := Lantern.Proofs.RISCV64.ActivationChurn.stepBound

theorem equal : Lantern.Reference.GetActivationChurnLimit.spec.Equal .riscv64 stepBound machine :=
  Lantern.Proofs.RISCV64.ActivationChurn.equal .exit

theorem publicTrace : Lantern.Reference.GetActivationChurnLimit.spec.PublicTrace machine :=
  Lantern.Proofs.RISCV64.ActivationChurn.publicTrace .exit

theorem nonVacuity : ∃ e m a, Lantern.Reference.GetActivationChurnLimit.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.RISCV64.ActivationChurn.nonVacuity .exit

theorem controlTrace :
    ∀ (e d : machine.Env) (m n : Lantern.Reference.Memory) (a : Lantern.Reference.GetActivationChurnLimit.Args)
      (f g : machine.Final) (xs ys : List Lantern.Reference.Address),
      Lantern.Reference.GetActivationChurnLimit.spec.entry m a → Lantern.Reference.GetActivationChurnLimit.spec.entry n a →
      machine.admissible e m a → machine.admissible d n a → machine.samePublic e d →
      (∀ p, Lantern.Reference.GetActivationChurnLimit.spec.readable m a p → ¬Lantern.Reference.GetActivationChurnLimit.spec.secret m a p → m p = n p) →
      Lantern.Proofs.RISCV64.ActivationChurn.controlExecution e f xs → Lantern.Proofs.RISCV64.ActivationChurn.controlExecution d g ys → xs = ys :=
  Lantern.Proofs.RISCV64.ActivationChurn.controlTrace .exit

end Lantern.RISCV64.lantern_get_activation_churn_limit
