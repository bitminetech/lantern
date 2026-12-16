import LanternReference.PtcVote
import LanternProofs.RISCV64.PtcVote

noncomputable section

namespace Lantern.RISCV64.lantern_ptc_vote

abbrev machine := Lantern.RISCV64.PtcVote.machine
abbrev stepBound := Lantern.RISCV64.PtcVote.stepBound

theorem equal : Lantern.Reference.PtcVote.spec.Equal .riscv64 stepBound machine :=
  Lantern.RISCV64.PtcVote.equal

theorem publicTrace : Lantern.Reference.PtcVote.spec.PublicTrace machine :=
  Lantern.RISCV64.PtcVote.publicTrace

theorem controlTrace : Lantern.Reference.PtcVote.ControlTrace machine
    Lantern.RISCV64.PtcVote.controlExecution :=
  Lantern.RISCV64.PtcVote.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.PtcVote.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.RISCV64.PtcVote.nonVacuity

end Lantern.RISCV64.lantern_ptc_vote
