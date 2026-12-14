import LanternProofs.RISCV64.SeenFindHeader

noncomputable section

namespace Lantern.RISCV64.lantern_seen_find_header

abbrev machine := Lantern.RISCV64.SeenFindHeader.machine
abbrev stepBound := Lantern.RISCV64.SeenFindHeader.stepBound

theorem equal : Lantern.Reference.SeenFindHeader.spec.Equal .riscv64 stepBound machine :=
  Lantern.RISCV64.SeenFindHeader.equal

theorem publicTrace : Lantern.Reference.SeenFindHeader.spec.PublicTrace machine :=
  Lantern.RISCV64.SeenFindHeader.publicTrace

theorem controlTrace : Lantern.Reference.SeenFindHeader.ControlTrace machine
    Lantern.RISCV64.SeenFindHeader.controlExecution :=
  Lantern.RISCV64.SeenFindHeader.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.SeenFindHeader.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.RISCV64.SeenFindHeader.nonVacuity

end Lantern.RISCV64.lantern_seen_find_header
