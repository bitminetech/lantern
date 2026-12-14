import LanternReference.NodeOutCount
import LanternProofs.RISCV64.NodeOutCount

noncomputable section

namespace Lantern.RISCV64.lantern_node_out_count

abbrev machine := Lantern.RISCV64.NodeOutCount.machine
abbrev stepBound := Lantern.RISCV64.NodeOutCount.stepBound

theorem equal : Lantern.Reference.NodeOutCount.spec.Equal .riscv64 stepBound machine :=
  Lantern.RISCV64.NodeOutCount.equal

theorem publicTrace : Lantern.Reference.NodeOutCount.spec.PublicTrace machine :=
  Lantern.RISCV64.NodeOutCount.publicTrace

theorem controlTrace : Lantern.Reference.NodeOutCount.ControlTrace machine
    Lantern.RISCV64.NodeOutCount.controlExecution :=
  Lantern.RISCV64.NodeOutCount.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.NodeOutCount.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.RISCV64.NodeOutCount.nonVacuity

end Lantern.RISCV64.lantern_node_out_count
