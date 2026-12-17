import LanternReference.NodeEarly
import LanternProofs.RISCV64.NodeEarly

noncomputable section

namespace Lantern.RISCV64.lantern_node_early

abbrev machine := Lantern.RISCV64.NodeEarly.machine
abbrev stepBound := Lantern.RISCV64.NodeEarly.stepBound

theorem equal : Lantern.Reference.NodeEarly.spec.Equal .riscv64 stepBound machine :=
  Lantern.RISCV64.NodeEarly.equal

theorem publicTrace : Lantern.Reference.NodeEarly.spec.PublicTrace machine :=
  Lantern.RISCV64.NodeEarly.publicTrace

theorem controlTrace : Lantern.Reference.NodeEarly.ControlTrace machine
    Lantern.RISCV64.NodeEarly.controlExecution :=
  Lantern.RISCV64.NodeEarly.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.NodeEarly.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.RISCV64.NodeEarly.nonVacuity

end Lantern.RISCV64.lantern_node_early
