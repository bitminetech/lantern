import LanternReference.GetBalanceChurnLimit
import LanternProofs.RISCV64.BalanceChurn.Witness

noncomputable section

namespace Lantern.RISCV64.lantern_get_balance_churn_limit

abbrev machine := Lantern.Proofs.RISCV64.BalanceChurn.machine .balance
abbrev stepBound := Lantern.Proofs.RISCV64.BalanceChurn.stepBound

theorem equal : Lantern.Reference.GetBalanceChurnLimit.spec.Equal .riscv64 stepBound machine :=
  Lantern.Proofs.RISCV64.BalanceChurn.equal .balance

theorem publicTrace : Lantern.Reference.GetBalanceChurnLimit.spec.PublicTrace machine :=
  Lantern.Proofs.RISCV64.BalanceChurn.publicTrace .balance

theorem nonVacuity : ∃ e m a, Lantern.Reference.GetBalanceChurnLimit.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.RISCV64.BalanceChurn.nonVacuity .balance

theorem controlTrace :
    ∀ (e d : machine.Env) (m n : Lantern.Reference.Memory) (a : Lantern.Reference.GetBalanceChurnLimit.Args)
      (f g : machine.Final) (xs ys : List Lantern.Reference.Address),
      Lantern.Reference.GetBalanceChurnLimit.spec.entry m a → Lantern.Reference.GetBalanceChurnLimit.spec.entry n a →
      machine.admissible e m a → machine.admissible d n a → machine.samePublic e d →
      (∀ p, Lantern.Reference.GetBalanceChurnLimit.spec.readable m a p → ¬Lantern.Reference.GetBalanceChurnLimit.spec.secret m a p → m p = n p) →
      Lantern.Proofs.RISCV64.BalanceChurn.controlExecution e f xs → Lantern.Proofs.RISCV64.BalanceChurn.controlExecution d g ys → xs = ys :=
  Lantern.Proofs.RISCV64.BalanceChurn.controlTrace .balance

end Lantern.RISCV64.lantern_get_balance_churn_limit
