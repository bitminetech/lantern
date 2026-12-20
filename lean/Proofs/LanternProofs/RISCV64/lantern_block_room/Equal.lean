import LanternReference.BlockRoom
import LanternProofs.RISCV64.BlockRoom

noncomputable section

namespace Lantern.RISCV64.lantern_block_room

abbrev machine := Lantern.Proofs.RISCV64.BlockRoom.machine
abbrev stepBound := Lantern.Proofs.RISCV64.BlockRoom.stepBound

theorem equal : Lantern.Reference.BlockRoom.spec.Equal .riscv64 stepBound machine :=
  Lantern.Proofs.RISCV64.BlockRoom.equal

theorem publicTrace : Lantern.Reference.BlockRoom.spec.PublicTrace machine :=
  Lantern.Proofs.RISCV64.BlockRoom.publicTrace

theorem controlTrace : Lantern.Reference.BlockRoom.ControlTrace machine
    Lantern.Proofs.RISCV64.BlockRoom.controlExecution :=
  Lantern.Proofs.RISCV64.BlockRoom.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.BlockRoom.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.RISCV64.BlockRoom.nonVacuity

end Lantern.RISCV64.lantern_block_room
