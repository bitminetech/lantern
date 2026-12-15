import LanternReference.ConcatWithdrawals
import LanternProofs.RISCV64.ConcatWithdrawals

noncomputable section

namespace Lantern.RISCV64.lantern_concat_withdrawals

abbrev machine := Lantern.RISCV64.ConcatWithdrawals.machine
abbrev stepBound := Lantern.RISCV64.ConcatWithdrawals.stepBound

theorem equal : Lantern.Reference.ConcatWithdrawals.spec.Equal .riscv64 stepBound machine :=
  Lantern.RISCV64.ConcatWithdrawals.equal

theorem publicTrace : Lantern.Reference.ConcatWithdrawals.spec.PublicTrace machine :=
  Lantern.RISCV64.ConcatWithdrawals.publicTrace

theorem controlTrace : Lantern.Reference.ConcatWithdrawals.ControlTrace machine
    Lantern.RISCV64.ConcatWithdrawals.controlExecution :=
  Lantern.RISCV64.ConcatWithdrawals.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.ConcatWithdrawals.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.RISCV64.ConcatWithdrawals.nonVacuity

end Lantern.RISCV64.lantern_concat_withdrawals
