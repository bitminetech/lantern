import LanternReference.AppendPendingDeposit
import LanternProofs.ARM64.AppendPendingDeposit.Equal

namespace Lantern.ARM64.lantern_append_pending_deposit

abbrev machine := Lantern.ARM64.AppendPendingDeposit.machine
abbrev stepBound := Lantern.ARM64.AppendPendingDeposit.stepBound

theorem equal : Lantern.Reference.AppendPendingDeposit.spec.Equal .arm64 stepBound machine :=
  Lantern.ARM64.AppendPendingDeposit.equal

theorem publicTrace : Lantern.Reference.AppendPendingDeposit.spec.PublicTrace machine :=
  Lantern.ARM64.AppendPendingDeposit.publicTrace

theorem controlTrace : Lantern.Reference.AppendPendingDeposit.ControlTrace machine
    Lantern.ARM64.AppendPendingDeposit.controlExecution :=
  Lantern.ARM64.AppendPendingDeposit.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.AppendPendingDeposit.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.ARM64.AppendPendingDeposit.nonVacuity

end Lantern.ARM64.lantern_append_pending_deposit
