import LanternReference.SlotsRoom
import LanternProofs.X86_64.SlotsRoom

namespace Lantern.X86_64.lantern_slots_room

abbrev machine := Lantern.X86_64.SlotsRoom.machine
abbrev stepBound := Lantern.X86_64.SlotsRoom.stepBound

theorem equal : Lantern.Reference.SlotsRoom.spec.Equal .x86_64 stepBound machine :=
  Lantern.X86_64.SlotsRoom.equal

theorem publicTrace : Lantern.Reference.SlotsRoom.spec.PublicTrace machine :=
  Lantern.X86_64.SlotsRoom.publicTrace

theorem controlTrace : Lantern.Reference.SlotsRoom.ControlTrace machine
    Lantern.X86_64.SlotsRoom.controlExecution :=
  Lantern.X86_64.SlotsRoom.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.SlotsRoom.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.X86_64.SlotsRoom.nonVacuity

end Lantern.X86_64.lantern_slots_room
