import LanternReference.SlotsRoom
import LanternProofs.ARM64.SlotsRoom

namespace Lantern.ARM64.lantern_slots_room

abbrev machine := Lantern.ARM64.SlotsRoom.machine
abbrev stepBound := Lantern.ARM64.SlotsRoom.stepBound

theorem equal : Lantern.Reference.SlotsRoom.spec.Equal .arm64 stepBound machine :=
  Lantern.ARM64.SlotsRoom.equal

theorem publicTrace : Lantern.Reference.SlotsRoom.spec.PublicTrace machine :=
  Lantern.ARM64.SlotsRoom.publicTrace

theorem controlTrace : Lantern.Reference.SlotsRoom.ControlTrace machine
    Lantern.ARM64.SlotsRoom.controlExecution :=
  Lantern.ARM64.SlotsRoom.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.SlotsRoom.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.ARM64.SlotsRoom.nonVacuity

end Lantern.ARM64.lantern_slots_room
