import LanternReference.ProduceTakesSlashing
import LanternProofs.ARM64.ProduceTakesSlashing

namespace Lantern.ARM64.lantern_produce_takes_slashing

abbrev machine := Lantern.ARM64.ProduceTakesSlashing.machine
abbrev stepBound := Lantern.ARM64.ProduceTakesSlashing.stepBound

theorem equal : Lantern.Reference.ProduceTakesSlashing.spec.Equal .arm64 stepBound machine :=
  Lantern.ARM64.ProduceTakesSlashing.equal

theorem publicTrace : Lantern.Reference.ProduceTakesSlashing.spec.PublicTrace machine :=
  Lantern.ARM64.ProduceTakesSlashing.publicTrace

theorem controlTrace : Lantern.Reference.ProduceTakesSlashing.ControlTrace machine
    Lantern.ARM64.ProduceTakesSlashing.controlExecution :=
  Lantern.ARM64.ProduceTakesSlashing.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.ProduceTakesSlashing.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.ARM64.ProduceTakesSlashing.nonVacuity

end Lantern.ARM64.lantern_produce_takes_slashing
