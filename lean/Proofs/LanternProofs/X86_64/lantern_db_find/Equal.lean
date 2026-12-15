import LanternReference.DbFind
import LanternProofs.X86_64.DbFind

namespace Lantern.X86_64.lantern_db_find

abbrev machine := Lantern.X86_64.DbFind.machine
abbrev stepBound := Lantern.X86_64.DbFind.stepBound

theorem equal : Lantern.Reference.DbFind.spec.Equal .x86_64 stepBound machine :=
  Lantern.X86_64.DbFind.equal

theorem publicTrace : Lantern.Reference.DbFind.spec.PublicTrace machine :=
  Lantern.X86_64.DbFind.publicTrace

theorem controlTrace : Lantern.Reference.DbFind.ControlTrace machine
    Lantern.X86_64.DbFind.controlExecution :=
  Lantern.X86_64.DbFind.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.DbFind.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.X86_64.DbFind.nonVacuity

end Lantern.X86_64.lantern_db_find
