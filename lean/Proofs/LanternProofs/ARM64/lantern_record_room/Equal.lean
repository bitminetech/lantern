import LanternReference.RecordRoom
import LanternProofs.ARM64.RecordRoom

namespace Lantern.ARM64.lantern_record_room

abbrev machine := Lantern.ARM64.RecordRoom.machine
abbrev stepBound := Lantern.ARM64.RecordRoom.stepBound

theorem equal : Lantern.Reference.RecordRoom.spec.Equal .arm64 stepBound machine :=
  Lantern.ARM64.RecordRoom.equal

theorem publicTrace : Lantern.Reference.RecordRoom.spec.PublicTrace machine :=
  Lantern.ARM64.RecordRoom.publicTrace

theorem controlTrace : Lantern.Reference.RecordRoom.ControlTrace machine
    Lantern.ARM64.RecordRoom.controlExecution :=
  Lantern.ARM64.RecordRoom.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.RecordRoom.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.ARM64.RecordRoom.nonVacuity

end Lantern.ARM64.lantern_record_room
