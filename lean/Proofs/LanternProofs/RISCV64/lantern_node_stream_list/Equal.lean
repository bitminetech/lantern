import LanternReference.NodeStreamList
import LanternProofs.RISCV64.NodeStreamList

noncomputable section

namespace Lantern.RISCV64.lantern_node_stream_list

abbrev machine := Lantern.RISCV64.NodeStreamList.machine
abbrev stepBound := Lantern.RISCV64.NodeStreamList.stepBound

theorem equal : Lantern.Reference.NodeStreamList.spec.Equal .riscv64 stepBound machine :=
  Lantern.RISCV64.NodeStreamList.equal

theorem publicTrace : Lantern.Reference.NodeStreamList.spec.PublicTrace machine :=
  Lantern.RISCV64.NodeStreamList.publicTrace

theorem controlTrace : Lantern.Reference.NodeStreamList.ControlTrace machine
    Lantern.RISCV64.NodeStreamList.controlExecution :=
  Lantern.RISCV64.NodeStreamList.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.NodeStreamList.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.RISCV64.NodeStreamList.nonVacuity

end Lantern.RISCV64.lantern_node_stream_list
