import LanternReference.SrClean
import LanternProofs.RISCV64.SrClean

noncomputable section

namespace Lantern.RISCV64.lantern_sr_clean

abbrev machine := Lantern.RISCV64.SrClean.machine
abbrev stepBound := Lantern.RISCV64.SrClean.stepBound

theorem equal : Lantern.Reference.SrClean.spec.Equal .riscv64 stepBound machine :=
  Lantern.RISCV64.SrClean.equal

theorem publicTrace : Lantern.Reference.SrClean.spec.PublicTrace machine :=
  Lantern.RISCV64.SrClean.publicTrace

theorem controlTrace : Lantern.Reference.SrClean.ControlTrace machine
    Lantern.RISCV64.SrClean.controlExecution :=
  Lantern.RISCV64.SrClean.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.SrClean.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.RISCV64.SrClean.nonVacuity

end Lantern.RISCV64.lantern_sr_clean
