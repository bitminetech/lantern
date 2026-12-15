import LanternReference.NodeNewBlock
import LanternProofs.RISCV64.NodeNewBlock

noncomputable section

namespace Lantern.RISCV64.lantern_node_new_block

abbrev machine := Lantern.RISCV64.NodeNewBlock.machine
abbrev stepBound := Lantern.RISCV64.NodeNewBlock.stepBound

theorem equal : Lantern.Reference.NodeNewBlock.spec.Equal .riscv64 stepBound machine :=
  Lantern.RISCV64.NodeNewBlock.equal

theorem publicTrace : Lantern.Reference.NodeNewBlock.spec.PublicTrace machine :=
  Lantern.RISCV64.NodeNewBlock.publicTrace

theorem controlTrace : Lantern.Reference.NodeNewBlock.ControlTrace machine
    Lantern.RISCV64.NodeNewBlock.controlExecution :=
  Lantern.RISCV64.NodeNewBlock.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.NodeNewBlock.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.RISCV64.NodeNewBlock.nonVacuity

end Lantern.RISCV64.lantern_node_new_block
