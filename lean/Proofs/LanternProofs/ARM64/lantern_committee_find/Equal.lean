import LanternReference.CommitteeFind
import LanternProofs.ARM64.CommitteeFind

namespace Lantern.ARM64.lantern_committee_find

abbrev machine := Lantern.ARM64.CommitteeFind.machine
abbrev stepBound := Lantern.ARM64.CommitteeFind.stepBound

theorem equal : Lantern.Reference.CommitteeFind.spec.Equal .arm64 stepBound machine :=
  Lantern.ARM64.CommitteeFind.equal

theorem publicTrace : Lantern.Reference.CommitteeFind.spec.PublicTrace machine :=
  Lantern.ARM64.CommitteeFind.publicTrace

theorem controlTrace : Lantern.Reference.CommitteeFind.ControlTrace machine
    Lantern.ARM64.CommitteeFind.controlExecution :=
  Lantern.ARM64.CommitteeFind.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.CommitteeFind.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.ARM64.CommitteeFind.nonVacuity

end Lantern.ARM64.lantern_committee_find
