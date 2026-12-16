import LanternReference.AppWorkEntry
import LanternProofs.X86_64.AppWorkEntry

namespace Lantern.X86_64.lantern_app_work_entry

abbrev machine := Lantern.X86_64.AppWorkEntry.machine
abbrev stepBound := Lantern.X86_64.AppWorkEntry.stepBound

theorem equal : Lantern.Reference.AppWorkEntry.spec.Equal .x86_64 stepBound machine :=
  Lantern.X86_64.AppWorkEntry.equal

theorem publicTrace : Lantern.Reference.AppWorkEntry.spec.PublicTrace machine :=
  Lantern.X86_64.AppWorkEntry.publicTrace

theorem controlTrace : Lantern.Reference.AppWorkEntry.ControlTrace machine
    Lantern.X86_64.AppWorkEntry.controlExecution :=
  Lantern.X86_64.AppWorkEntry.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.AppWorkEntry.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.X86_64.AppWorkEntry.nonVacuity

end Lantern.X86_64.lantern_app_work_entry
