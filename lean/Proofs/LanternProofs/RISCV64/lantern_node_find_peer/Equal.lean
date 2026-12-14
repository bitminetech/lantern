import LanternReference.NodeFindPeer
import LanternProofs.RISCV64.NodeFindHandle

noncomputable section

namespace Lantern.RISCV64.lantern_node_find_peer

abbrev machine := Lantern.RISCV64.NodeFindHandle.machine
abbrev stepBound := Lantern.RISCV64.NodeFindHandle.stepBound

theorem equal : Lantern.Reference.NodeFindPeer.spec.Equal .riscv64 stepBound machine :=
  Lantern.RISCV64.NodeFindHandle.equal .peer

theorem publicTrace : Lantern.Reference.NodeFindPeer.spec.PublicTrace machine :=
  Lantern.RISCV64.NodeFindHandle.publicTrace

theorem controlTrace : Lantern.Reference.NodeFindHandle.ControlTrace .peer machine
    Lantern.RISCV64.NodeFindHandle.controlExecution :=
  Lantern.RISCV64.NodeFindHandle.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.NodeFindPeer.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.RISCV64.NodeFindHandle.nonVacuity

end Lantern.RISCV64.lantern_node_find_peer
