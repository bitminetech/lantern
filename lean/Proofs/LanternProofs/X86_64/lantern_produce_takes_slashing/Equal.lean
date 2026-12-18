import LanternReference.ProduceTakesSlashing
import LanternProofs.X86_64.ProduceTakesSlashing

namespace Lantern.X86_64.lantern_produce_takes_slashing

abbrev machine := Lantern.X86_64.ProduceTakesSlashing.machine
abbrev stepBound := Lantern.X86_64.ProduceTakesSlashing.stepBound

theorem equal : Lantern.Reference.ProduceTakesSlashing.spec.Equal .x86_64 stepBound machine :=
  Lantern.X86_64.ProduceTakesSlashing.equal

theorem publicTrace : Lantern.Reference.ProduceTakesSlashing.spec.PublicTrace machine :=
  Lantern.X86_64.ProduceTakesSlashing.publicTrace

theorem controlTrace : Lantern.Reference.ProduceTakesSlashing.ControlTrace machine
    Lantern.X86_64.ProduceTakesSlashing.controlExecution :=
  Lantern.X86_64.ProduceTakesSlashing.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.ProduceTakesSlashing.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.X86_64.ProduceTakesSlashing.nonVacuity

end Lantern.X86_64.lantern_produce_takes_slashing
