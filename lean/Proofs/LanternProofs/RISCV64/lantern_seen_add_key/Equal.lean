import LanternReference.SeenAddKey
import LanternProofs.RISCV64.SeenAddKey

noncomputable section

namespace Lantern.RISCV64.lantern_seen_add_key

abbrev machine := Lantern.RISCV64.SeenAddKey.machine
abbrev stepBound := Lantern.RISCV64.SeenAddKey.stepBound

theorem equal : Lantern.Reference.SeenAddKey.spec.Equal .riscv64 stepBound machine :=
  Lantern.RISCV64.SeenAddKey.equal

theorem publicTrace : Lantern.Reference.SeenAddKey.spec.PublicTrace machine :=
  Lantern.RISCV64.SeenAddKey.publicTrace

theorem controlTrace : Lantern.Reference.SeenAddKey.ControlTrace machine
    Lantern.RISCV64.SeenAddKey.controlExecution :=
  Lantern.RISCV64.SeenAddKey.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.SeenAddKey.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.RISCV64.SeenAddKey.nonVacuity

end Lantern.RISCV64.lantern_seen_add_key
