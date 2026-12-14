import LanternReference.NodeFindStream
import LanternProofs.RISCV64.NodeFindHandle

noncomputable section

namespace Lantern.RISCV64.lantern_node_find_stream

abbrev machine := Lantern.RISCV64.NodeFindHandle.machine
abbrev stepBound := Lantern.RISCV64.NodeFindHandle.stepBound

theorem equal : Lantern.Reference.NodeFindStream.spec.Equal .riscv64 stepBound machine :=
  Lantern.RISCV64.NodeFindHandle.equal .stream

theorem publicTrace : Lantern.Reference.NodeFindStream.spec.PublicTrace machine :=
  Lantern.RISCV64.NodeFindHandle.publicTrace

theorem controlTrace : Lantern.Reference.NodeFindHandle.ControlTrace .stream machine
    Lantern.RISCV64.NodeFindHandle.controlExecution :=
  Lantern.RISCV64.NodeFindHandle.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.NodeFindStream.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.RISCV64.NodeFindHandle.nonVacuity

end Lantern.RISCV64.lantern_node_find_stream
