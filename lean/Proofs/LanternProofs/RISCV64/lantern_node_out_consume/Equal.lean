import LanternReference.NodeOutConsume
import LanternProofs.RISCV64.NodeOutConsume

noncomputable section

namespace Lantern.RISCV64.lantern_node_out_consume

abbrev machine := Lantern.RISCV64.NodeOutConsume.machine
abbrev stepBound := Lantern.RISCV64.NodeOutConsume.stepBound

theorem equal : Lantern.Reference.NodeOutConsume.spec.Equal .riscv64 stepBound machine :=
  Lantern.RISCV64.NodeOutConsume.equal

theorem publicTrace : Lantern.Reference.NodeOutConsume.spec.PublicTrace machine :=
  Lantern.RISCV64.NodeOutConsume.publicTrace

theorem controlTrace : Lantern.Reference.NodeOutConsume.ControlTrace machine
    Lantern.RISCV64.NodeOutConsume.controlExecution :=
  Lantern.RISCV64.NodeOutConsume.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.NodeOutConsume.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.RISCV64.NodeOutConsume.nonVacuity

end Lantern.RISCV64.lantern_node_out_consume
