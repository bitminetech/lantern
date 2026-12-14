import LanternReference.ProduceRoom
import LanternProofs.ARM64.ProduceRoom

namespace Lantern.ARM64.lantern_produce_room

abbrev machine := Lantern.ARM64.ProduceRoom.machine
abbrev stepBound := Lantern.ARM64.ProduceRoom.stepBound

theorem equal : Lantern.Reference.ProduceRoom.spec.Equal .arm64 stepBound machine :=
  Lantern.ARM64.ProduceRoom.equal

theorem publicTrace : Lantern.Reference.ProduceRoom.spec.PublicTrace machine :=
  Lantern.ARM64.ProduceRoom.publicTrace

theorem controlTrace : Lantern.Reference.ProduceRoom.ControlTrace machine
    Lantern.ARM64.ProduceRoom.controlExecution :=
  Lantern.ARM64.ProduceRoom.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.ProduceRoom.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.ARM64.ProduceRoom.nonVacuity

end Lantern.ARM64.lantern_produce_room
