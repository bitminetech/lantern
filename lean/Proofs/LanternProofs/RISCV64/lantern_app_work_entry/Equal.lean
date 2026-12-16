import LanternReference.AppWorkEntry
import LanternProofs.RISCV64.AppWorkEntry

noncomputable section

namespace Lantern.RISCV64.lantern_app_work_entry

abbrev machine := Lantern.RISCV64.AppWorkEntry.machine
abbrev stepBound := Lantern.RISCV64.AppWorkEntry.stepBound

theorem equal : Lantern.Reference.AppWorkEntry.spec.Equal .riscv64 stepBound machine :=
  Lantern.RISCV64.AppWorkEntry.equal

theorem publicTrace : Lantern.Reference.AppWorkEntry.spec.PublicTrace machine :=
  Lantern.RISCV64.AppWorkEntry.publicTrace

theorem controlTrace : Lantern.Reference.AppWorkEntry.ControlTrace machine
    Lantern.RISCV64.AppWorkEntry.controlExecution :=
  Lantern.RISCV64.AppWorkEntry.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.AppWorkEntry.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.RISCV64.AppWorkEntry.nonVacuity

end Lantern.RISCV64.lantern_app_work_entry
