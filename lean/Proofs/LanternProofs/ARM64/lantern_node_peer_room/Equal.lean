import LanternReference.NodePeerRoom
import LanternProofs.ARM64.NodePeerRoom

namespace Lantern.ARM64.lantern_node_peer_room

abbrev machine := Lantern.ARM64.NodePeerRoom.machine
abbrev stepBound := Lantern.ARM64.NodePeerRoom.stepBound

theorem equal : Lantern.Reference.NodePeerRoom.spec.Equal .arm64 stepBound machine :=
  Lantern.ARM64.NodePeerRoom.equal

theorem publicTrace : Lantern.Reference.NodePeerRoom.spec.PublicTrace machine :=
  Lantern.ARM64.NodePeerRoom.publicTrace

theorem controlTrace : Lantern.Reference.NodePeerRoom.ControlTrace machine
    Lantern.ARM64.NodePeerRoom.controlExecution :=
  Lantern.ARM64.NodePeerRoom.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.NodePeerRoom.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.ARM64.NodePeerRoom.nonVacuity

end Lantern.ARM64.lantern_node_peer_room
