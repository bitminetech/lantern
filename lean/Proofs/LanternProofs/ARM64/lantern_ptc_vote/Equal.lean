import LanternReference.PtcVote
import LanternProofs.ARM64.PtcVote

namespace Lantern.ARM64.lantern_ptc_vote

abbrev machine := Lantern.ARM64.PtcVote.machine
abbrev stepBound := Lantern.ARM64.PtcVote.stepBound

theorem equal : Lantern.Reference.PtcVote.spec.Equal .arm64 stepBound machine :=
  Lantern.ARM64.PtcVote.equal

theorem publicTrace : Lantern.Reference.PtcVote.spec.PublicTrace machine :=
  Lantern.ARM64.PtcVote.publicTrace

theorem controlTrace : Lantern.Reference.PtcVote.ControlTrace machine
    Lantern.ARM64.PtcVote.controlExecution :=
  Lantern.ARM64.PtcVote.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.PtcVote.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.ARM64.PtcVote.nonVacuity

end Lantern.ARM64.lantern_ptc_vote
