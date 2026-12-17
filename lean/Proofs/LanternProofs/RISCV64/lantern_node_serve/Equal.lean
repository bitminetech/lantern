import LanternReference.NodeServe
import LanternProofs.RISCV64.NodeServe

noncomputable section

namespace Lantern.RISCV64.lantern_node_serve

abbrev machine := Lantern.RISCV64.NodeServe.machine
abbrev stepBound := Lantern.RISCV64.NodeServe.stepBound

theorem equal : Lantern.Reference.NodeServe.spec.Equal .riscv64 stepBound machine :=
  Lantern.RISCV64.NodeServe.equal

theorem publicTrace : Lantern.Reference.NodeServe.spec.PublicTrace machine :=
  Lantern.RISCV64.NodeServe.publicTrace

theorem controlTrace : Lantern.Reference.NodeServe.ControlTrace machine
    Lantern.RISCV64.NodeServe.controlExecution :=
  Lantern.RISCV64.NodeServe.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.NodeServe.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.RISCV64.NodeServe.nonVacuity

end Lantern.RISCV64.lantern_node_serve
