import LanternReference.SeenFindRoot
import LanternProofs.RISCV64.SeenFindRoot

noncomputable section

namespace Lantern.RISCV64.lantern_seen_find_root

abbrev machine := Lantern.RISCV64.SeenFindRoot.machine
abbrev stepBound := Lantern.RISCV64.SeenFindRoot.stepBound

theorem equal : Lantern.Reference.SeenFindRoot.spec.Equal .riscv64 stepBound machine :=
  Lantern.RISCV64.SeenFindRoot.equal

theorem publicTrace : Lantern.Reference.SeenFindRoot.spec.PublicTrace machine :=
  Lantern.RISCV64.SeenFindRoot.publicTrace

theorem controlTrace : Lantern.Reference.SeenFindRoot.ControlTrace machine
    Lantern.RISCV64.SeenFindRoot.controlExecution :=
  Lantern.RISCV64.SeenFindRoot.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.SeenFindRoot.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.RISCV64.SeenFindRoot.nonVacuity

end Lantern.RISCV64.lantern_seen_find_root
