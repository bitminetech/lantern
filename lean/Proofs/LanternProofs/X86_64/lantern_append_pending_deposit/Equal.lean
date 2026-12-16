import LanternReference.AppendPendingDeposit
import LanternProofs.X86_64.AppendPendingDeposit.Equal

namespace Lantern.X86_64.lantern_append_pending_deposit

abbrev machine := Lantern.X86_64.AppendPendingDeposit.machine
abbrev stepBound := Lantern.X86_64.AppendPendingDeposit.stepBound

theorem equal : Lantern.Reference.AppendPendingDeposit.spec.Equal .x86_64 stepBound machine :=
  Lantern.X86_64.AppendPendingDeposit.equal

theorem publicTrace : Lantern.Reference.AppendPendingDeposit.spec.PublicTrace machine :=
  Lantern.X86_64.AppendPendingDeposit.publicTrace

theorem controlTrace : Lantern.Reference.AppendPendingDeposit.ControlTrace machine
    Lantern.X86_64.AppendPendingDeposit.controlExecution :=
  Lantern.X86_64.AppendPendingDeposit.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.AppendPendingDeposit.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.X86_64.AppendPendingDeposit.nonVacuity

end Lantern.X86_64.lantern_append_pending_deposit
