import LanternReference.NodeVoteDue
import LanternProofs.ARM64.NodeVoteDue

namespace Lantern.ARM64.lantern_node_vote_due

abbrev machine := Lantern.ARM64.NodeVoteDue.machine
abbrev stepBound := Lantern.ARM64.NodeVoteDue.stepBound

theorem equal : Lantern.Reference.NodeVoteDue.spec.Equal .arm64 stepBound machine :=
  Lantern.ARM64.NodeVoteDue.equal

theorem publicTrace : Lantern.Reference.NodeVoteDue.spec.PublicTrace machine :=
  Lantern.ARM64.NodeVoteDue.publicTrace

theorem controlTrace : Lantern.Reference.NodeVoteDue.ControlTrace machine
    Lantern.ARM64.NodeVoteDue.controlExecution :=
  Lantern.ARM64.NodeVoteDue.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.NodeVoteDue.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.ARM64.NodeVoteDue.nonVacuity

end Lantern.ARM64.lantern_node_vote_due
