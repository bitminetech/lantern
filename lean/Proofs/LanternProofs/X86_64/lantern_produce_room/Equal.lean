import LanternReference.ProduceRoom
import LanternProofs.X86_64.ProduceRoom

namespace Lantern.X86_64.lantern_produce_room

abbrev machine := Lantern.X86_64.ProduceRoom.machine
abbrev stepBound := Lantern.X86_64.ProduceRoom.stepBound

theorem equal : Lantern.Reference.ProduceRoom.spec.Equal .x86_64 stepBound machine :=
  Lantern.X86_64.ProduceRoom.equal

theorem publicTrace : Lantern.Reference.ProduceRoom.spec.PublicTrace machine :=
  Lantern.X86_64.ProduceRoom.publicTrace

theorem controlTrace : Lantern.Reference.ProduceRoom.ControlTrace machine
    Lantern.X86_64.ProduceRoom.controlExecution :=
  Lantern.X86_64.ProduceRoom.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.ProduceRoom.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.X86_64.ProduceRoom.nonVacuity

end Lantern.X86_64.lantern_produce_room
