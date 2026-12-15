import LanternReference.Ancestor
import LanternProofs.ARM64.Ancestor

namespace Lantern.ARM64.lantern_ancestor

abbrev machine := Lantern.ARM64.Ancestor.machine
abbrev stepBound := Lantern.ARM64.Ancestor.stepBound

theorem equal : Lantern.Reference.Ancestor.spec.Equal .arm64 stepBound machine :=
  Lantern.ARM64.Ancestor.equal

theorem publicTrace : Lantern.Reference.Ancestor.spec.PublicTrace machine :=
  Lantern.ARM64.Ancestor.publicTrace

theorem controlTrace : Lantern.Reference.Ancestor.ControlTrace machine
    Lantern.ARM64.Ancestor.controlExecution :=
  Lantern.ARM64.Ancestor.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.Ancestor.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.ARM64.Ancestor.nonVacuity

end Lantern.ARM64.lantern_ancestor
