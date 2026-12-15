import LanternReference.ProcessSlashingsReset
import LanternProofs.X86_64.ProcessSlashingsReset

namespace Lantern.X86_64.lantern_process_slashings_reset

abbrev machine := Lantern.X86_64.ProcessSlashingsReset.machine
abbrev stepBound := Lantern.X86_64.ProcessSlashingsReset.stepBound

theorem equal : Lantern.Reference.ProcessSlashingsReset.spec.Equal .x86_64 stepBound machine :=
  Lantern.X86_64.ProcessSlashingsReset.equal

theorem publicTrace : Lantern.Reference.ProcessSlashingsReset.spec.PublicTrace machine :=
  Lantern.X86_64.ProcessSlashingsReset.publicTrace

theorem controlTrace : Lantern.Reference.ProcessSlashingsReset.ControlTrace machine
    Lantern.X86_64.ProcessSlashingsReset.controlExecution :=
  Lantern.X86_64.ProcessSlashingsReset.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.ProcessSlashingsReset.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.X86_64.ProcessSlashingsReset.nonVacuity

end Lantern.X86_64.lantern_process_slashings_reset
