import LanternReference.E1Close
import LanternProofs.ARM64.E1Close

namespace Lantern.ARM64.lantern_e1_close

abbrev machine := Lantern.ARM64.E1Close.machine
abbrev stepBound := Lantern.ARM64.E1Close.stepBound

theorem equal : Lantern.Reference.E1Close.spec.Equal .arm64 stepBound machine :=
  Lantern.ARM64.E1Close.equal

theorem publicTrace : Lantern.Reference.E1Close.spec.PublicTrace machine :=
  Lantern.ARM64.E1Close.publicTrace

theorem controlTrace : Lantern.Reference.E1Close.ControlTrace machine
    Lantern.ARM64.E1Close.controlExecution :=
  Lantern.ARM64.E1Close.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.E1Close.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.ARM64.E1Close.nonVacuity

end Lantern.ARM64.lantern_e1_close
