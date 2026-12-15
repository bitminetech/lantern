import LanternReference.ProcessSlashingsReset
import LanternProofs.RISCV64.ProcessSlashingsReset

noncomputable section

namespace Lantern.RISCV64.lantern_process_slashings_reset

abbrev machine := Lantern.RISCV64.ProcessSlashingsReset.machine
abbrev stepBound := Lantern.RISCV64.ProcessSlashingsReset.stepBound

theorem equal : Lantern.Reference.ProcessSlashingsReset.spec.Equal .riscv64 stepBound machine :=
  Lantern.RISCV64.ProcessSlashingsReset.equal

theorem publicTrace : Lantern.Reference.ProcessSlashingsReset.spec.PublicTrace machine :=
  Lantern.RISCV64.ProcessSlashingsReset.publicTrace

theorem controlTrace : Lantern.Reference.ProcessSlashingsReset.ControlTrace machine
    Lantern.RISCV64.ProcessSlashingsReset.controlExecution :=
  Lantern.RISCV64.ProcessSlashingsReset.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.ProcessSlashingsReset.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.RISCV64.ProcessSlashingsReset.nonVacuity

end Lantern.RISCV64.lantern_process_slashings_reset
