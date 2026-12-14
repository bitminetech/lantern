import LanternReference.NodePeerRoom
import LanternProofs.X86_64.NodePeerRoom

namespace Lantern.X86_64.lantern_node_peer_room

abbrev machine := Lantern.X86_64.NodePeerRoom.machine
abbrev stepBound := Lantern.X86_64.NodePeerRoom.stepBound

theorem equal : Lantern.Reference.NodePeerRoom.spec.Equal .x86_64 stepBound machine :=
  Lantern.X86_64.NodePeerRoom.equal

theorem publicTrace : Lantern.Reference.NodePeerRoom.spec.PublicTrace machine :=
  Lantern.X86_64.NodePeerRoom.publicTrace

theorem controlTrace : Lantern.Reference.NodePeerRoom.ControlTrace machine
    Lantern.X86_64.NodePeerRoom.controlExecution :=
  Lantern.X86_64.NodePeerRoom.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.NodePeerRoom.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.X86_64.NodePeerRoom.nonVacuity

end Lantern.X86_64.lantern_node_peer_room
