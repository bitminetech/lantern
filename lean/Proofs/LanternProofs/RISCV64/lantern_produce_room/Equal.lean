import LanternReference.ProduceRoom
import LanternProofs.RISCV64.ProduceRoom

noncomputable section

namespace Lantern.RISCV64.lantern_produce_room

abbrev machine := Lantern.RISCV64.ProduceRoom.machine
abbrev stepBound := Lantern.RISCV64.ProduceRoom.stepBound

theorem equal : Lantern.Reference.ProduceRoom.spec.Equal .riscv64 stepBound machine :=
  Lantern.RISCV64.ProduceRoom.equal

theorem publicTrace : Lantern.Reference.ProduceRoom.spec.PublicTrace machine :=
  Lantern.RISCV64.ProduceRoom.publicTrace

theorem controlTrace : Lantern.Reference.ProduceRoom.ControlTrace machine
    Lantern.RISCV64.ProduceRoom.controlExecution :=
  Lantern.RISCV64.ProduceRoom.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.ProduceRoom.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.RISCV64.ProduceRoom.nonVacuity

end Lantern.RISCV64.lantern_produce_room
