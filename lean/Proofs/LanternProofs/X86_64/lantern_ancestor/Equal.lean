import LanternReference.Ancestor
import LanternProofs.X86_64.Ancestor

namespace Lantern.X86_64.lantern_ancestor

abbrev machine := Lantern.X86_64.Ancestor.machine
abbrev stepBound := Lantern.X86_64.Ancestor.stepBound

theorem equal : Lantern.Reference.Ancestor.spec.Equal .x86_64 stepBound machine :=
  Lantern.X86_64.Ancestor.equal

theorem publicTrace : Lantern.Reference.Ancestor.spec.PublicTrace machine :=
  Lantern.X86_64.Ancestor.publicTrace

theorem controlTrace : Lantern.Reference.Ancestor.ControlTrace machine
    Lantern.X86_64.Ancestor.controlExecution :=
  Lantern.X86_64.Ancestor.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.Ancestor.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.X86_64.Ancestor.nonVacuity

end Lantern.X86_64.lantern_ancestor
