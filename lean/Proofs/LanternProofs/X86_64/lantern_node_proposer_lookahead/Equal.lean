import LanternReference.NodeProposerLookahead
import LanternProofs.X86_64.NodeProposerLookahead

namespace Lantern.X86_64.lantern_node_proposer_lookahead

abbrev machine := Lantern.X86_64.NodeProposerLookahead.machine
abbrev stepBound := Lantern.X86_64.NodeProposerLookahead.stepBound

theorem equal : Lantern.Reference.NodeProposerLookahead.spec.Equal .x86_64 stepBound machine :=
  Lantern.X86_64.NodeProposerLookahead.equal

theorem publicTrace : Lantern.Reference.NodeProposerLookahead.spec.PublicTrace machine :=
  Lantern.X86_64.NodeProposerLookahead.publicTrace

theorem controlTrace : Lantern.Reference.NodeProposerLookahead.ControlTrace machine
    Lantern.X86_64.NodeProposerLookahead.controlExecution :=
  Lantern.X86_64.NodeProposerLookahead.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.NodeProposerLookahead.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.X86_64.NodeProposerLookahead.nonVacuity

end Lantern.X86_64.lantern_node_proposer_lookahead
