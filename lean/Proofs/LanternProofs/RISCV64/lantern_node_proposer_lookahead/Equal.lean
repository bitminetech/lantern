import LanternReference.NodeProposerLookahead
import LanternProofs.RISCV64.NodeProposerLookahead

noncomputable section

namespace Lantern.RISCV64.lantern_node_proposer_lookahead

abbrev machine := Lantern.RISCV64.NodeProposerLookahead.machine
abbrev stepBound := Lantern.RISCV64.NodeProposerLookahead.stepBound

theorem equal : Lantern.Reference.NodeProposerLookahead.spec.Equal .riscv64 stepBound machine :=
  Lantern.RISCV64.NodeProposerLookahead.equal

theorem publicTrace : Lantern.Reference.NodeProposerLookahead.spec.PublicTrace machine :=
  Lantern.RISCV64.NodeProposerLookahead.publicTrace

theorem controlTrace : Lantern.Reference.NodeProposerLookahead.ControlTrace machine
    Lantern.RISCV64.NodeProposerLookahead.controlExecution :=
  Lantern.RISCV64.NodeProposerLookahead.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.NodeProposerLookahead.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.RISCV64.NodeProposerLookahead.nonVacuity

end Lantern.RISCV64.lantern_node_proposer_lookahead
