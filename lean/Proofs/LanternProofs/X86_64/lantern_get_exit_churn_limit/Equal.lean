import LanternReference.GetExitChurnLimit
import LanternProofs.X86_64.BalanceChurn.Witness

noncomputable section

namespace Lantern.X86_64.lantern_get_exit_churn_limit

abbrev machine := Lantern.Proofs.X86_64.BalanceChurn.machine .exit
abbrev stepBound := Lantern.Proofs.X86_64.BalanceChurn.stepBound

theorem equal : Lantern.Reference.GetExitChurnLimit.spec.Equal .x86_64 stepBound machine :=
  Lantern.Proofs.X86_64.BalanceChurn.equal .exit

theorem publicTrace : Lantern.Reference.GetExitChurnLimit.spec.PublicTrace machine :=
  Lantern.Proofs.X86_64.BalanceChurn.publicTrace .exit

theorem nonVacuity : ∃ e m a, Lantern.Reference.GetExitChurnLimit.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.X86_64.BalanceChurn.nonVacuity .exit

theorem controlTrace :
    ∀ (e d : machine.Env) (m n : Lantern.Reference.Memory) (a : Lantern.Reference.GetExitChurnLimit.Args)
      (f g : machine.Final) (xs ys : List Lantern.Reference.Address),
      Lantern.Reference.GetExitChurnLimit.spec.entry m a → Lantern.Reference.GetExitChurnLimit.spec.entry n a →
      machine.admissible e m a → machine.admissible d n a → machine.samePublic e d →
      (∀ p, Lantern.Reference.GetExitChurnLimit.spec.readable m a p → ¬Lantern.Reference.GetExitChurnLimit.spec.secret m a p → m p = n p) →
      Lantern.Proofs.X86_64.BalanceChurn.controlExecution e f xs → Lantern.Proofs.X86_64.BalanceChurn.controlExecution d g ys → xs = ys :=
  Lantern.Proofs.X86_64.BalanceChurn.controlTrace .exit

end Lantern.X86_64.lantern_get_exit_churn_limit
