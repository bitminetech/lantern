import LanternReference.ProduceInSlashing
import LanternProofs.X86_64.ProduceInSlashing

namespace Lantern.X86_64.lantern_produce_in_slashing

abbrev machine := Lantern.X86_64.ProduceInSlashing.machine
abbrev stepBound := Lantern.X86_64.ProduceInSlashing.stepBound

theorem equal : Lantern.Reference.ProduceInSlashing.spec.Equal .x86_64 stepBound machine :=
  Lantern.X86_64.ProduceInSlashing.equal

theorem publicTrace : Lantern.Reference.ProduceInSlashing.spec.PublicTrace machine :=
  Lantern.X86_64.ProduceInSlashing.publicTrace

theorem controlTrace : Lantern.Reference.ProduceInSlashing.ControlTrace machine
    Lantern.X86_64.ProduceInSlashing.controlExecution :=
  Lantern.X86_64.ProduceInSlashing.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.ProduceInSlashing.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.X86_64.ProduceInSlashing.nonVacuity

end Lantern.X86_64.lantern_produce_in_slashing
