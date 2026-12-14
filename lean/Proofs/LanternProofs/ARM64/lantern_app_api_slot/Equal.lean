import LanternReference.AppApiSlot
import LanternProofs.ARM64.AppConnectionSlot

namespace Lantern.ARM64.lantern_app_api_slot

abbrev machine := Lantern.ARM64.AppConnectionSlot.machine
abbrev stepBound := Lantern.ARM64.AppConnectionSlot.stepBound

theorem equal : Lantern.Reference.AppApiSlot.spec.Equal .arm64 stepBound machine :=
  Lantern.ARM64.AppConnectionSlot.equal .api

theorem publicTrace : Lantern.Reference.AppApiSlot.spec.PublicTrace machine :=
  Lantern.ARM64.AppConnectionSlot.publicTrace

theorem controlTrace : Lantern.Reference.AppConnectionSlot.ControlTrace .api machine
    Lantern.ARM64.AppConnectionSlot.controlExecution :=
  Lantern.ARM64.AppConnectionSlot.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.AppApiSlot.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.ARM64.AppConnectionSlot.nonVacuity

end Lantern.ARM64.lantern_app_api_slot
