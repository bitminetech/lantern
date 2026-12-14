import LanternReference.NodeP2pLeft
import LanternProofs.ARM64.NodeP2pLeft

namespace Lantern.ARM64.lantern_node_p2p_left

abbrev machine := Lantern.ARM64.NodeP2pLeft.machine
abbrev stepBound := Lantern.ARM64.NodeP2pLeft.stepBound

theorem equal : Lantern.Reference.NodeP2pLeft.spec.Equal .arm64 stepBound machine :=
  Lantern.ARM64.NodeP2pLeft.equal

theorem publicTrace : Lantern.Reference.NodeP2pLeft.spec.PublicTrace machine :=
  Lantern.ARM64.NodeP2pLeft.publicTrace

theorem controlTrace : Lantern.Reference.NodeP2pLeft.ControlTrace machine
    Lantern.ARM64.NodeP2pLeft.controlExecution :=
  Lantern.ARM64.NodeP2pLeft.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.NodeP2pLeft.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.ARM64.NodeP2pLeft.nonVacuity

end Lantern.ARM64.lantern_node_p2p_left
