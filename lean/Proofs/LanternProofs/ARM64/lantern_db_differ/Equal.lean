import LanternReference.DbDiffer
import LanternProofs.ARM64.DbDiffer.Equal

namespace Lantern.ARM64.lantern_db_differ

abbrev machine := Lantern.ARM64.DbDiffer.machine
abbrev stepBound := Lantern.ARM64.DbDiffer.stepBound

theorem equal : Lantern.Reference.DbDiffer.spec.Equal .arm64 stepBound machine :=
  Lantern.ARM64.DbDiffer.equal

theorem publicTrace : Lantern.Reference.DbDiffer.spec.PublicTrace machine :=
  Lantern.ARM64.DbDiffer.publicTrace

theorem controlTrace : Lantern.Reference.DbDiffer.ControlTrace machine
    Lantern.ARM64.DbDiffer.controlExecution :=
  Lantern.ARM64.DbDiffer.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.DbDiffer.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.ARM64.DbDiffer.nonVacuity

end Lantern.ARM64.lantern_db_differ
