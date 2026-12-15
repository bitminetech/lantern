import LanternReference.ProcessSlashingsReset
import LanternProofs.ARM64.ProcessSlashingsReset

namespace Lantern.ARM64.lantern_process_slashings_reset

abbrev machine := Lantern.ARM64.ProcessSlashingsReset.machine
abbrev stepBound := Lantern.ARM64.ProcessSlashingsReset.stepBound

theorem equal : Lantern.Reference.ProcessSlashingsReset.spec.Equal .arm64 stepBound machine :=
  Lantern.ARM64.ProcessSlashingsReset.equal

theorem publicTrace : Lantern.Reference.ProcessSlashingsReset.spec.PublicTrace machine :=
  Lantern.ARM64.ProcessSlashingsReset.publicTrace

theorem controlTrace : Lantern.Reference.ProcessSlashingsReset.ControlTrace machine
    Lantern.ARM64.ProcessSlashingsReset.controlExecution :=
  Lantern.ARM64.ProcessSlashingsReset.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.ProcessSlashingsReset.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.ARM64.ProcessSlashingsReset.nonVacuity

end Lantern.ARM64.lantern_process_slashings_reset
