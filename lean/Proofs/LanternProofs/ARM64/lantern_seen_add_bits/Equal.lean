import LanternReference.SeenAddBits
import LanternProofs.ARM64.SeenAddBits

namespace Lantern.ARM64.lantern_seen_add_bits

abbrev machine := Lantern.ARM64.SeenAddBits.machine
abbrev stepBound := Lantern.ARM64.SeenAddBits.stepBound

theorem equal : Lantern.Reference.SeenAddBits.spec.Equal .arm64 stepBound machine :=
  Lantern.ARM64.SeenAddBits.equal

theorem publicTrace : Lantern.Reference.SeenAddBits.spec.PublicTrace machine :=
  Lantern.ARM64.SeenAddBits.publicTrace

theorem controlTrace : Lantern.Reference.SeenAddBits.ControlTrace machine
    Lantern.ARM64.SeenAddBits.controlExecution :=
  Lantern.ARM64.SeenAddBits.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.SeenAddBits.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.ARM64.SeenAddBits.nonVacuity

end Lantern.ARM64.lantern_seen_add_bits
