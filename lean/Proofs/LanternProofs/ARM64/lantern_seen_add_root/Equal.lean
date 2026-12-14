import LanternReference.SeenAddRoot
import LanternProofs.ARM64.SeenAddRoot

namespace Lantern.ARM64.lantern_seen_add_root

abbrev machine := Lantern.ARM64.SeenAddRoot.machine
abbrev stepBound := Lantern.ARM64.SeenAddRoot.stepBound

theorem equal : Lantern.Reference.SeenAddRoot.spec.Equal .arm64 stepBound machine :=
  Lantern.ARM64.SeenAddRoot.equal

theorem publicTrace : Lantern.Reference.SeenAddRoot.spec.PublicTrace machine :=
  Lantern.ARM64.SeenAddRoot.publicTrace

theorem controlTrace : Lantern.Reference.SeenAddRoot.ControlTrace machine
    Lantern.ARM64.SeenAddRoot.controlExecution :=
  Lantern.ARM64.SeenAddRoot.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.SeenAddRoot.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.ARM64.SeenAddRoot.nonVacuity

end Lantern.ARM64.lantern_seen_add_root
