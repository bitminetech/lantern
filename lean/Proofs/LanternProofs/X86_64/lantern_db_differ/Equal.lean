import LanternReference.DbDiffer
import LanternProofs.X86_64.DbDiffer.Equal

namespace Lantern.X86_64.lantern_db_differ

abbrev machine := Lantern.X86_64.DbDiffer.machine
abbrev stepBound := Lantern.X86_64.DbDiffer.stepBound

theorem equal : Lantern.Reference.DbDiffer.spec.Equal .x86_64 stepBound machine :=
  Lantern.X86_64.DbDiffer.equal

theorem publicTrace : Lantern.Reference.DbDiffer.spec.PublicTrace machine :=
  Lantern.X86_64.DbDiffer.publicTrace

theorem controlTrace : Lantern.Reference.DbDiffer.ControlTrace machine
    Lantern.X86_64.DbDiffer.controlExecution :=
  Lantern.X86_64.DbDiffer.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.DbDiffer.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.X86_64.DbDiffer.nonVacuity

end Lantern.X86_64.lantern_db_differ
