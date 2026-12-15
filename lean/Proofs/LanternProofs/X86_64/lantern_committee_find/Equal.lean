import LanternReference.CommitteeFind
import LanternProofs.X86_64.CommitteeFind

namespace Lantern.X86_64.lantern_committee_find

abbrev machine := Lantern.X86_64.CommitteeFind.machine
abbrev stepBound := Lantern.X86_64.CommitteeFind.stepBound

theorem equal : Lantern.Reference.CommitteeFind.spec.Equal .x86_64 stepBound machine :=
  Lantern.X86_64.CommitteeFind.equal

theorem publicTrace : Lantern.Reference.CommitteeFind.spec.PublicTrace machine :=
  Lantern.X86_64.CommitteeFind.publicTrace

theorem controlTrace : Lantern.Reference.CommitteeFind.ControlTrace machine
    Lantern.X86_64.CommitteeFind.controlExecution :=
  Lantern.X86_64.CommitteeFind.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.CommitteeFind.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.X86_64.CommitteeFind.nonVacuity

end Lantern.X86_64.lantern_committee_find
