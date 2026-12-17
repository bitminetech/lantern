import LanternReference.NodeVoteDue
import LanternProofs.RISCV64.NodeVoteDue

noncomputable section

namespace Lantern.RISCV64.lantern_node_vote_due

abbrev machine := Lantern.RISCV64.NodeVoteDue.machine
abbrev stepBound := Lantern.RISCV64.NodeVoteDue.stepBound

theorem equal : Lantern.Reference.NodeVoteDue.spec.Equal .riscv64 stepBound machine :=
  Lantern.RISCV64.NodeVoteDue.equal

theorem publicTrace : Lantern.Reference.NodeVoteDue.spec.PublicTrace machine :=
  Lantern.RISCV64.NodeVoteDue.publicTrace

theorem controlTrace : Lantern.Reference.NodeVoteDue.ControlTrace machine
    Lantern.RISCV64.NodeVoteDue.controlExecution :=
  Lantern.RISCV64.NodeVoteDue.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.NodeVoteDue.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.RISCV64.NodeVoteDue.nonVacuity

end Lantern.RISCV64.lantern_node_vote_due
