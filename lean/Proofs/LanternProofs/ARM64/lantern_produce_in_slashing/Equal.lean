import LanternReference.ProduceInSlashing
import LanternProofs.ARM64.ProduceInSlashing

namespace Lantern.ARM64.lantern_produce_in_slashing

abbrev machine := Lantern.ARM64.ProduceInSlashing.machine
abbrev stepBound := Lantern.ARM64.ProduceInSlashing.stepBound

theorem equal : Lantern.Reference.ProduceInSlashing.spec.Equal .arm64 stepBound machine :=
  Lantern.ARM64.ProduceInSlashing.equal

theorem publicTrace : Lantern.Reference.ProduceInSlashing.spec.PublicTrace machine :=
  Lantern.ARM64.ProduceInSlashing.publicTrace

theorem controlTrace : Lantern.Reference.ProduceInSlashing.ControlTrace machine
    Lantern.ARM64.ProduceInSlashing.controlExecution :=
  Lantern.ARM64.ProduceInSlashing.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.ProduceInSlashing.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.ARM64.ProduceInSlashing.nonVacuity

end Lantern.ARM64.lantern_produce_in_slashing
