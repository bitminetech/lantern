import LanternReference.NodeP2pLeft
import LanternProofs.X86_64.NodeP2pLeft

namespace Lantern.X86_64.lantern_node_p2p_left

abbrev machine := Lantern.X86_64.NodeP2pLeft.machine
abbrev stepBound := Lantern.X86_64.NodeP2pLeft.stepBound

theorem equal : Lantern.Reference.NodeP2pLeft.spec.Equal .x86_64 stepBound machine :=
  Lantern.X86_64.NodeP2pLeft.equal

theorem publicTrace : Lantern.Reference.NodeP2pLeft.spec.PublicTrace machine :=
  Lantern.X86_64.NodeP2pLeft.publicTrace

theorem controlTrace : Lantern.Reference.NodeP2pLeft.ControlTrace machine
    Lantern.X86_64.NodeP2pLeft.controlExecution :=
  Lantern.X86_64.NodeP2pLeft.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.NodeP2pLeft.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.X86_64.NodeP2pLeft.nonVacuity

end Lantern.X86_64.lantern_node_p2p_left
