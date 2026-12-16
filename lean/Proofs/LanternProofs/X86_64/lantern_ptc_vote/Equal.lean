import LanternReference.PtcVote
import LanternProofs.X86_64.PtcVote

namespace Lantern.X86_64.lantern_ptc_vote

abbrev machine := Lantern.X86_64.PtcVote.machine
abbrev stepBound := Lantern.X86_64.PtcVote.stepBound

theorem equal : Lantern.Reference.PtcVote.spec.Equal .x86_64 stepBound machine :=
  Lantern.X86_64.PtcVote.equal

theorem publicTrace : Lantern.Reference.PtcVote.spec.PublicTrace machine :=
  Lantern.X86_64.PtcVote.publicTrace

theorem controlTrace : Lantern.Reference.PtcVote.ControlTrace machine
    Lantern.X86_64.PtcVote.controlExecution :=
  Lantern.X86_64.PtcVote.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.PtcVote.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.X86_64.PtcVote.nonVacuity

end Lantern.X86_64.lantern_ptc_vote
