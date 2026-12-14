import LanternReference.NodeP2pLeft
import LanternProofs.RISCV64.NodeP2pLeft

noncomputable section

namespace Lantern.RISCV64.lantern_node_p2p_left

abbrev machine := Lantern.RISCV64.NodeP2pLeft.machine
abbrev stepBound := Lantern.RISCV64.NodeP2pLeft.stepBound

theorem equal : Lantern.Reference.NodeP2pLeft.spec.Equal .riscv64 stepBound machine :=
  Lantern.RISCV64.NodeP2pLeft.equal

theorem publicTrace : Lantern.Reference.NodeP2pLeft.spec.PublicTrace machine :=
  Lantern.RISCV64.NodeP2pLeft.publicTrace

theorem controlTrace : Lantern.Reference.NodeP2pLeft.ControlTrace machine
    Lantern.RISCV64.NodeP2pLeft.controlExecution :=
  Lantern.RISCV64.NodeP2pLeft.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.NodeP2pLeft.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.RISCV64.NodeP2pLeft.nonVacuity

end Lantern.RISCV64.lantern_node_p2p_left
