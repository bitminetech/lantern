import LanternReference.NodeVoteDue
import LanternProofs.X86_64.NodeVoteDue

namespace Lantern.X86_64.lantern_node_vote_due

abbrev machine := Lantern.X86_64.NodeVoteDue.machine
abbrev stepBound := Lantern.X86_64.NodeVoteDue.stepBound

theorem equal : Lantern.Reference.NodeVoteDue.spec.Equal .x86_64 stepBound machine :=
  Lantern.X86_64.NodeVoteDue.equal

theorem publicTrace : Lantern.Reference.NodeVoteDue.spec.PublicTrace machine :=
  Lantern.X86_64.NodeVoteDue.publicTrace

theorem controlTrace : Lantern.Reference.NodeVoteDue.ControlTrace machine
    Lantern.X86_64.NodeVoteDue.controlExecution :=
  Lantern.X86_64.NodeVoteDue.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.NodeVoteDue.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.X86_64.NodeVoteDue.nonVacuity

end Lantern.X86_64.lantern_node_vote_due
