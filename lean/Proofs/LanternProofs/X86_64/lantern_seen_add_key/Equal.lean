import LanternReference.SeenAddKey
import LanternProofs.X86_64.SeenAddKey

namespace Lantern.X86_64.lantern_seen_add_key

abbrev machine := Lantern.X86_64.SeenAddKey.machine
abbrev stepBound := Lantern.X86_64.SeenAddKey.stepBound

theorem equal : Lantern.Reference.SeenAddKey.spec.Equal .x86_64 stepBound machine :=
  Lantern.X86_64.SeenAddKey.equal

theorem publicTrace : Lantern.Reference.SeenAddKey.spec.PublicTrace machine :=
  Lantern.X86_64.SeenAddKey.publicTrace

theorem controlTrace : Lantern.Reference.SeenAddKey.ControlTrace machine
    Lantern.X86_64.SeenAddKey.controlExecution :=
  Lantern.X86_64.SeenAddKey.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.SeenAddKey.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.X86_64.SeenAddKey.nonVacuity

end Lantern.X86_64.lantern_seen_add_key
