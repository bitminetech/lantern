import LanternReference.SlotsRoom
import LanternProofs.RISCV64.SlotsRoom

noncomputable section

namespace Lantern.RISCV64.lantern_slots_room

abbrev machine := Lantern.Proofs.RISCV64.SlotsRoom.machine
abbrev stepBound := Lantern.Proofs.RISCV64.SlotsRoom.stepBound

theorem equal : Lantern.Reference.SlotsRoom.spec.Equal .riscv64 stepBound machine :=
  Lantern.Proofs.RISCV64.SlotsRoom.equal

theorem publicTrace : Lantern.Reference.SlotsRoom.spec.PublicTrace machine :=
  Lantern.Proofs.RISCV64.SlotsRoom.publicTrace

theorem controlTrace : Lantern.Reference.SlotsRoom.ControlTrace machine
    Lantern.Proofs.RISCV64.SlotsRoom.controlExecution :=
  Lantern.Proofs.RISCV64.SlotsRoom.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.SlotsRoom.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.RISCV64.SlotsRoom.nonVacuity

end Lantern.RISCV64.lantern_slots_room
