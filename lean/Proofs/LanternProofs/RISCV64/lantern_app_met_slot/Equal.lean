import LanternReference.AppMetSlot
import LanternProofs.RISCV64.AppConnectionSlot

noncomputable section

namespace Lantern.RISCV64.lantern_app_met_slot

abbrev machine := Lantern.RISCV64.AppConnectionSlot.machine
abbrev stepBound := Lantern.RISCV64.AppConnectionSlot.stepBound

theorem equal : Lantern.Reference.AppMetSlot.spec.Equal .riscv64 stepBound machine :=
  Lantern.RISCV64.AppConnectionSlot.equal .met

theorem publicTrace : Lantern.Reference.AppMetSlot.spec.PublicTrace machine :=
  Lantern.RISCV64.AppConnectionSlot.publicTrace

theorem controlTrace : Lantern.Reference.AppConnectionSlot.ControlTrace .met machine
    Lantern.RISCV64.AppConnectionSlot.controlExecution :=
  Lantern.RISCV64.AppConnectionSlot.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.AppMetSlot.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.RISCV64.AppConnectionSlot.nonVacuity

end Lantern.RISCV64.lantern_app_met_slot
