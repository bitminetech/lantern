import LanternReference.DbWord
import LanternProofs.ARM64.DbWord

namespace Lantern.ARM64.lantern_db_word

abbrev machine := Lantern.ARM64.DbWord.machine
abbrev stepBound := Lantern.ARM64.DbWord.stepBound

theorem equal : Lantern.Reference.DbWord.spec.Equal .arm64 stepBound machine :=
  Lantern.ARM64.DbWord.equal

theorem publicTrace : Lantern.Reference.DbWord.spec.PublicTrace machine :=
  Lantern.ARM64.DbWord.publicTrace

theorem controlTrace : Lantern.Reference.DbWord.ControlTrace machine
    Lantern.ARM64.DbWord.controlExecution :=
  Lantern.ARM64.DbWord.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.DbWord.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.ARM64.DbWord.nonVacuity

end Lantern.ARM64.lantern_db_word
