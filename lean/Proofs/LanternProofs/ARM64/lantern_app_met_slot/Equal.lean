import LanternReference.AppMetSlot
import LanternProofs.ARM64.AppConnectionSlot

namespace Lantern.ARM64.lantern_app_met_slot

abbrev machine := Lantern.ARM64.AppConnectionSlot.machine
abbrev stepBound := Lantern.ARM64.AppConnectionSlot.stepBound

theorem equal : Lantern.Reference.AppMetSlot.spec.Equal .arm64 stepBound machine :=
  Lantern.ARM64.AppConnectionSlot.equal .met

theorem publicTrace : Lantern.Reference.AppMetSlot.spec.PublicTrace machine :=
  Lantern.ARM64.AppConnectionSlot.publicTrace

theorem controlTrace : Lantern.Reference.AppConnectionSlot.ControlTrace .met machine
    Lantern.ARM64.AppConnectionSlot.controlExecution :=
  Lantern.ARM64.AppConnectionSlot.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.AppMetSlot.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.ARM64.AppConnectionSlot.nonVacuity

end Lantern.ARM64.lantern_app_met_slot
