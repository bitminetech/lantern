import LanternReference.CommitteeFind
import LanternProofs.RISCV64.CommitteeFind

noncomputable section

namespace Lantern.RISCV64.lantern_committee_find

abbrev machine := Lantern.RISCV64.CommitteeFind.machine
abbrev stepBound := Lantern.RISCV64.CommitteeFind.stepBound

theorem equal : Lantern.Reference.CommitteeFind.spec.Equal .riscv64 stepBound machine :=
  Lantern.RISCV64.CommitteeFind.equal

theorem publicTrace : Lantern.Reference.CommitteeFind.spec.PublicTrace machine :=
  Lantern.RISCV64.CommitteeFind.publicTrace

theorem controlTrace : Lantern.Reference.CommitteeFind.ControlTrace machine
    Lantern.RISCV64.CommitteeFind.controlExecution :=
  Lantern.RISCV64.CommitteeFind.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.CommitteeFind.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.RISCV64.CommitteeFind.nonVacuity

end Lantern.RISCV64.lantern_committee_find
