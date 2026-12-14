import LanternReference.DbWord
import LanternProofs.X86_64.DbWord

namespace Lantern.X86_64.lantern_db_word

abbrev machine := Lantern.X86_64.DbWord.machine
abbrev stepBound := Lantern.X86_64.DbWord.stepBound

theorem equal : Lantern.Reference.DbWord.spec.Equal .x86_64 stepBound machine :=
  Lantern.X86_64.DbWord.equal

theorem publicTrace : Lantern.Reference.DbWord.spec.PublicTrace machine :=
  Lantern.X86_64.DbWord.publicTrace

theorem controlTrace : Lantern.Reference.DbWord.ControlTrace machine
    Lantern.X86_64.DbWord.controlExecution :=
  Lantern.X86_64.DbWord.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.DbWord.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.X86_64.DbWord.nonVacuity

end Lantern.X86_64.lantern_db_word
