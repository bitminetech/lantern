import LanternReference.SrLayout
import LanternProofs.X86_64.SrLayout

namespace Lantern.X86_64.lantern_sr_layout

abbrev machine := Lantern.X86_64.SrLayout.machine
abbrev stepBound := Lantern.X86_64.SrLayout.stepBound

theorem equal : Lantern.Reference.SrLayout.spec.Equal .x86_64 stepBound machine :=
  Lantern.X86_64.SrLayout.equal

theorem publicTrace : Lantern.Reference.SrLayout.spec.PublicTrace machine :=
  Lantern.X86_64.SrLayout.publicTrace

theorem controlTrace : Lantern.Reference.SrLayout.ControlTrace machine
    Lantern.X86_64.SrLayout.controlExecution :=
  Lantern.X86_64.SrLayout.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.SrLayout.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.X86_64.SrLayout.nonVacuity

end Lantern.X86_64.lantern_sr_layout
