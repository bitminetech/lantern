import LanternReference.RecordRoom
import LanternProofs.X86_64.RecordRoom

namespace Lantern.X86_64.lantern_record_room

abbrev machine := Lantern.X86_64.RecordRoom.machine
abbrev stepBound := Lantern.X86_64.RecordRoom.stepBound

theorem equal : Lantern.Reference.RecordRoom.spec.Equal .x86_64 stepBound machine :=
  Lantern.X86_64.RecordRoom.equal

theorem publicTrace : Lantern.Reference.RecordRoom.spec.PublicTrace machine :=
  Lantern.X86_64.RecordRoom.publicTrace

theorem controlTrace : Lantern.Reference.RecordRoom.ControlTrace machine
    Lantern.X86_64.RecordRoom.controlExecution :=
  Lantern.X86_64.RecordRoom.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.RecordRoom.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.X86_64.RecordRoom.nonVacuity

end Lantern.X86_64.lantern_record_room
