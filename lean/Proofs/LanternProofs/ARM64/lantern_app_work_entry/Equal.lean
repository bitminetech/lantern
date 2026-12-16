import LanternReference.AppWorkEntry
import LanternProofs.ARM64.AppWorkEntry

namespace Lantern.ARM64.lantern_app_work_entry

abbrev machine := Lantern.ARM64.AppWorkEntry.machine
abbrev stepBound := Lantern.ARM64.AppWorkEntry.stepBound

theorem equal : Lantern.Reference.AppWorkEntry.spec.Equal .arm64 stepBound machine :=
  Lantern.ARM64.AppWorkEntry.equal

theorem publicTrace : Lantern.Reference.AppWorkEntry.spec.PublicTrace machine :=
  Lantern.ARM64.AppWorkEntry.publicTrace

theorem controlTrace : Lantern.Reference.AppWorkEntry.ControlTrace machine
    Lantern.ARM64.AppWorkEntry.controlExecution :=
  Lantern.ARM64.AppWorkEntry.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.AppWorkEntry.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.ARM64.AppWorkEntry.nonVacuity

end Lantern.ARM64.lantern_app_work_entry
