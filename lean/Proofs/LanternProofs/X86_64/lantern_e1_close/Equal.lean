import LanternReference.E1Close
import LanternProofs.X86_64.E1Close

namespace Lantern.X86_64.lantern_e1_close

abbrev machine := Lantern.X86_64.E1Close.machine
abbrev stepBound := Lantern.X86_64.E1Close.stepBound

theorem equal : Lantern.Reference.E1Close.spec.Equal .x86_64 stepBound machine :=
  Lantern.X86_64.E1Close.equal

theorem publicTrace : Lantern.Reference.E1Close.spec.PublicTrace machine :=
  Lantern.X86_64.E1Close.publicTrace

theorem controlTrace : Lantern.Reference.E1Close.ControlTrace machine
    Lantern.X86_64.E1Close.controlExecution :=
  Lantern.X86_64.E1Close.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.E1Close.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.X86_64.E1Close.nonVacuity

end Lantern.X86_64.lantern_e1_close
