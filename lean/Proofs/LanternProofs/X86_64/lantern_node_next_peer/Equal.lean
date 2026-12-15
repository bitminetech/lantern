import LanternReference.NodeNextPeer
import LanternProofs.X86_64.NodeNextPeer

namespace Lantern.X86_64.lantern_node_next_peer

abbrev machine := Lantern.X86_64.NodeNextPeer.machine
abbrev stepBound := Lantern.X86_64.NodeNextPeer.stepBound

theorem equal : Lantern.Reference.NodeNextPeer.spec.Equal .x86_64 stepBound machine :=
  Lantern.X86_64.NodeNextPeer.equal

theorem publicTrace : Lantern.Reference.NodeNextPeer.spec.PublicTrace machine :=
  Lantern.X86_64.NodeNextPeer.publicTrace

theorem controlTrace : Lantern.Reference.NodeNextPeer.ControlTrace machine
    Lantern.X86_64.NodeNextPeer.controlExecution :=
  Lantern.X86_64.NodeNextPeer.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.NodeNextPeer.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.X86_64.NodeNextPeer.nonVacuity

end Lantern.X86_64.lantern_node_next_peer
