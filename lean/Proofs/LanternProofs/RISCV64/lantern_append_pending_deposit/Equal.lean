import LanternReference.AppendPendingDeposit
import LanternProofs.RISCV64.AppendPendingDeposit.Equal

noncomputable section

namespace Lantern.RISCV64.lantern_append_pending_deposit

abbrev machine := Lantern.Proofs.RISCV64.AppendPendingDeposit.machine
abbrev stepBound := Lantern.Proofs.RISCV64.AppendPendingDeposit.stepBound

theorem equal : Lantern.Reference.AppendPendingDeposit.spec.Equal .riscv64 stepBound machine :=
  Lantern.Proofs.RISCV64.AppendPendingDeposit.equal

theorem publicTrace : Lantern.Reference.AppendPendingDeposit.spec.PublicTrace machine :=
  Lantern.Proofs.RISCV64.AppendPendingDeposit.publicTrace

theorem controlTrace : Lantern.Reference.AppendPendingDeposit.ControlTrace machine
    Lantern.Proofs.RISCV64.AppendPendingDeposit.controlExecution :=
  Lantern.Proofs.RISCV64.AppendPendingDeposit.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.AppendPendingDeposit.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.RISCV64.AppendPendingDeposit.nonVacuity

end Lantern.RISCV64.lantern_append_pending_deposit
