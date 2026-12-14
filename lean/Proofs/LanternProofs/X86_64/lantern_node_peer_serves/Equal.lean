import LanternReference.NodePeerServes
import LanternProofs.X86_64.NodePeerServes

namespace Lantern.X86_64.lantern_node_peer_serves

abbrev machine := Lantern.X86_64.NodePeerServes.machine
abbrev stepBound := Lantern.X86_64.NodePeerServes.stepBound

theorem equal : Lantern.Reference.NodePeerServes.spec.Equal .x86_64 stepBound machine :=
  Lantern.X86_64.NodePeerServes.equal

theorem publicTrace : Lantern.Reference.NodePeerServes.spec.PublicTrace machine :=
  Lantern.X86_64.NodePeerServes.publicTrace

theorem controlTrace : Lantern.Reference.NodePeerServes.ControlTrace machine
    Lantern.X86_64.NodePeerServes.controlExecution :=
  Lantern.X86_64.NodePeerServes.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.NodePeerServes.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.X86_64.NodePeerServes.nonVacuity

end Lantern.X86_64.lantern_node_peer_serves
