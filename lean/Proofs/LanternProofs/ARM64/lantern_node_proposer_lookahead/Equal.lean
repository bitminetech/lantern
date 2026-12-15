import LanternReference.NodeProposerLookahead
import LanternProofs.ARM64.NodeProposerLookahead

namespace Lantern.ARM64.lantern_node_proposer_lookahead

abbrev machine := Lantern.ARM64.NodeProposerLookahead.machine
abbrev stepBound := Lantern.ARM64.NodeProposerLookahead.stepBound

theorem equal : Lantern.Reference.NodeProposerLookahead.spec.Equal .arm64 stepBound machine :=
  Lantern.ARM64.NodeProposerLookahead.equal

theorem publicTrace : Lantern.Reference.NodeProposerLookahead.spec.PublicTrace machine :=
  Lantern.ARM64.NodeProposerLookahead.publicTrace

theorem controlTrace : Lantern.Reference.NodeProposerLookahead.ControlTrace machine
    Lantern.ARM64.NodeProposerLookahead.controlExecution :=
  Lantern.ARM64.NodeProposerLookahead.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.NodeProposerLookahead.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.ARM64.NodeProposerLookahead.nonVacuity

end Lantern.ARM64.lantern_node_proposer_lookahead
