import LanternReference.BlockRoom
import LanternProofs.ARM64.BlockRoom

namespace Lantern.ARM64.lantern_block_room

abbrev machine := Lantern.ARM64.BlockRoom.machine
abbrev stepBound := Lantern.ARM64.BlockRoom.stepBound

theorem equal : Lantern.Reference.BlockRoom.spec.Equal .arm64 stepBound machine :=
  Lantern.ARM64.BlockRoom.equal

theorem publicTrace : Lantern.Reference.BlockRoom.spec.PublicTrace machine :=
  Lantern.ARM64.BlockRoom.publicTrace

theorem controlTrace : Lantern.Reference.BlockRoom.ControlTrace machine
    Lantern.ARM64.BlockRoom.controlExecution :=
  Lantern.ARM64.BlockRoom.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.BlockRoom.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.ARM64.BlockRoom.nonVacuity

end Lantern.ARM64.lantern_block_room
