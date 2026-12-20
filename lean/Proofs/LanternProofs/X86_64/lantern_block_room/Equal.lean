import LanternReference.BlockRoom
import LanternProofs.X86_64.BlockRoom

namespace Lantern.X86_64.lantern_block_room

abbrev machine := Lantern.X86_64.BlockRoom.machine
abbrev stepBound := Lantern.X86_64.BlockRoom.stepBound

theorem equal : Lantern.Reference.BlockRoom.spec.Equal .x86_64 stepBound machine :=
  Lantern.X86_64.BlockRoom.equal

theorem publicTrace : Lantern.Reference.BlockRoom.spec.PublicTrace machine :=
  Lantern.X86_64.BlockRoom.publicTrace

theorem controlTrace : Lantern.Reference.BlockRoom.ControlTrace machine
    Lantern.X86_64.BlockRoom.controlExecution :=
  Lantern.X86_64.BlockRoom.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.BlockRoom.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.X86_64.BlockRoom.nonVacuity

end Lantern.X86_64.lantern_block_room
