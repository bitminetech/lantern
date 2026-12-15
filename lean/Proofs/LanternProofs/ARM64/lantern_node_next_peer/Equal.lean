import LanternReference.NodeNextPeer
import LanternProofs.ARM64.NodeNextPeer

namespace Lantern.ARM64.lantern_node_next_peer

abbrev machine := Lantern.ARM64.NodeNextPeer.machine
abbrev stepBound := Lantern.ARM64.NodeNextPeer.stepBound

theorem equal : Lantern.Reference.NodeNextPeer.spec.Equal .arm64 stepBound machine :=
  Lantern.ARM64.NodeNextPeer.equal

theorem publicTrace : Lantern.Reference.NodeNextPeer.spec.PublicTrace machine :=
  Lantern.ARM64.NodeNextPeer.publicTrace

theorem controlTrace : Lantern.Reference.NodeNextPeer.ControlTrace machine
    Lantern.ARM64.NodeNextPeer.controlExecution :=
  Lantern.ARM64.NodeNextPeer.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.NodeNextPeer.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.ARM64.NodeNextPeer.nonVacuity

end Lantern.ARM64.lantern_node_next_peer
