import LanternReference.AppMetSlot
import LanternProofs.X86_64.AppConnectionSlot

namespace Lantern.X86_64.lantern_app_met_slot

abbrev machine := Lantern.X86_64.AppConnectionSlot.machine
abbrev stepBound := Lantern.X86_64.AppConnectionSlot.stepBound

theorem equal : Lantern.Reference.AppMetSlot.spec.Equal .x86_64 stepBound machine :=
  Lantern.X86_64.AppConnectionSlot.equal .met

theorem publicTrace : Lantern.Reference.AppMetSlot.spec.PublicTrace machine :=
  Lantern.X86_64.AppConnectionSlot.publicTrace

theorem controlTrace : Lantern.Reference.AppConnectionSlot.ControlTrace .met machine
    Lantern.X86_64.AppConnectionSlot.controlExecution :=
  Lantern.X86_64.AppConnectionSlot.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.AppMetSlot.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.X86_64.AppConnectionSlot.nonVacuity

end Lantern.X86_64.lantern_app_met_slot
