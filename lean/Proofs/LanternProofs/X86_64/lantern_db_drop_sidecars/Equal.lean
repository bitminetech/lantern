import LanternReference.DbDropSidecars
import LanternProofs.X86_64.DbDropSidecars

namespace Lantern.X86_64.lantern_db_drop_sidecars

abbrev machine := Lantern.X86_64.DbDropSidecars.machine
abbrev stepBound := Lantern.X86_64.DbDropSidecars.stepBound

theorem equal : Lantern.Reference.DbDropSidecars.spec.Equal .x86_64 stepBound machine :=
  Lantern.X86_64.DbDropSidecars.equal

theorem publicTrace : Lantern.Reference.DbDropSidecars.spec.PublicTrace machine :=
  Lantern.X86_64.DbDropSidecars.publicTrace

theorem controlTrace : Lantern.Reference.DbDropSidecars.ControlTrace machine
    Lantern.X86_64.DbDropSidecars.controlExecution :=
  Lantern.X86_64.DbDropSidecars.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.DbDropSidecars.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.X86_64.DbDropSidecars.nonVacuity

end Lantern.X86_64.lantern_db_drop_sidecars
