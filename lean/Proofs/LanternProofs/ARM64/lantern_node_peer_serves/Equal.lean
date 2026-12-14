import LanternReference.NodePeerServes
import LanternProofs.ARM64.NodePeerServes

namespace Lantern.ARM64.lantern_node_peer_serves

abbrev machine := Lantern.ARM64.NodePeerServes.machine
abbrev stepBound := Lantern.ARM64.NodePeerServes.stepBound

theorem equal : Lantern.Reference.NodePeerServes.spec.Equal .arm64 stepBound machine :=
  Lantern.ARM64.NodePeerServes.equal

theorem publicTrace : Lantern.Reference.NodePeerServes.spec.PublicTrace machine :=
  Lantern.ARM64.NodePeerServes.publicTrace

theorem controlTrace : Lantern.Reference.NodePeerServes.ControlTrace machine
    Lantern.ARM64.NodePeerServes.controlExecution :=
  Lantern.ARM64.NodePeerServes.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.NodePeerServes.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.ARM64.NodePeerServes.nonVacuity

end Lantern.ARM64.lantern_node_peer_serves
