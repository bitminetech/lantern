import LanternReference.SrClean
import LanternProofs.X86_64.SrClean

namespace Lantern.X86_64.lantern_sr_clean

abbrev machine := Lantern.X86_64.SrClean.machine
abbrev stepBound := Lantern.X86_64.SrClean.stepBound

theorem equal : Lantern.Reference.SrClean.spec.Equal .x86_64 stepBound machine :=
  Lantern.X86_64.SrClean.equal

theorem publicTrace : Lantern.Reference.SrClean.spec.PublicTrace machine :=
  Lantern.X86_64.SrClean.publicTrace

theorem controlTrace : Lantern.Reference.SrClean.ControlTrace machine
    Lantern.X86_64.SrClean.controlExecution :=
  Lantern.X86_64.SrClean.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.SrClean.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.X86_64.SrClean.nonVacuity

end Lantern.X86_64.lantern_sr_clean
