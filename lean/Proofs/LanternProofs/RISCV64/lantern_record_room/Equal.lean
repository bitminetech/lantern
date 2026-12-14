import LanternReference.RecordRoom
import LanternProofs.RISCV64.RecordRoom

noncomputable section

namespace Lantern.RISCV64.lantern_record_room

abbrev machine := Lantern.RISCV64.RecordRoom.machine
abbrev stepBound := Lantern.RISCV64.RecordRoom.stepBound

theorem equal : Lantern.Reference.RecordRoom.spec.Equal .riscv64 stepBound machine :=
  Lantern.RISCV64.RecordRoom.equal

theorem publicTrace : Lantern.Reference.RecordRoom.spec.PublicTrace machine :=
  Lantern.RISCV64.RecordRoom.publicTrace

theorem controlTrace : Lantern.Reference.RecordRoom.ControlTrace machine
    Lantern.RISCV64.RecordRoom.controlExecution :=
  Lantern.RISCV64.RecordRoom.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.RecordRoom.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.RISCV64.RecordRoom.nonVacuity

end Lantern.RISCV64.lantern_record_room
