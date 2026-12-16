import LanternReference.SeenAddKey
import LanternProofs.ARM64.SeenAddKey

namespace Lantern.ARM64.lantern_seen_add_key

abbrev machine := Lantern.ARM64.SeenAddKey.machine
abbrev stepBound := Lantern.ARM64.SeenAddKey.stepBound

theorem equal : Lantern.Reference.SeenAddKey.spec.Equal .arm64 stepBound machine :=
  Lantern.ARM64.SeenAddKey.equal

theorem publicTrace : Lantern.Reference.SeenAddKey.spec.PublicTrace machine :=
  Lantern.ARM64.SeenAddKey.publicTrace

theorem controlTrace : Lantern.Reference.SeenAddKey.ControlTrace machine
    Lantern.ARM64.SeenAddKey.controlExecution :=
  Lantern.ARM64.SeenAddKey.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.SeenAddKey.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.ARM64.SeenAddKey.nonVacuity

end Lantern.ARM64.lantern_seen_add_key
