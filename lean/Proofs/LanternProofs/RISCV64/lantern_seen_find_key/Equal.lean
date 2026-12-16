import LanternReference.SeenFindKey
import LanternProofs.RISCV64.SeenFindKey

noncomputable section

namespace Lantern.RISCV64.lantern_seen_find_key

abbrev machine := Lantern.RISCV64.SeenFindKey.machine
abbrev stepBound := Lantern.RISCV64.SeenFindKey.stepBound

theorem equal : Lantern.Reference.SeenFindKey.spec.Equal .riscv64 stepBound machine :=
  Lantern.RISCV64.SeenFindKey.equal

theorem publicTrace : Lantern.Reference.SeenFindKey.spec.PublicTrace machine :=
  Lantern.RISCV64.SeenFindKey.publicTrace

theorem controlTrace : Lantern.Reference.SeenFindKey.ControlTrace machine
    Lantern.RISCV64.SeenFindKey.controlExecution :=
  Lantern.RISCV64.SeenFindKey.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.SeenFindKey.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.RISCV64.SeenFindKey.nonVacuity

end Lantern.RISCV64.lantern_seen_find_key
