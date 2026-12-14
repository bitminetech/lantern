import LanternReference.AppApiSlot
import LanternProofs.RISCV64.AppConnectionSlot

noncomputable section

namespace Lantern.RISCV64.lantern_app_api_slot

abbrev machine := Lantern.RISCV64.AppConnectionSlot.machine
abbrev stepBound := Lantern.RISCV64.AppConnectionSlot.stepBound

theorem equal : Lantern.Reference.AppApiSlot.spec.Equal .riscv64 stepBound machine :=
  Lantern.RISCV64.AppConnectionSlot.equal .api

theorem publicTrace : Lantern.Reference.AppApiSlot.spec.PublicTrace machine :=
  Lantern.RISCV64.AppConnectionSlot.publicTrace

theorem controlTrace : Lantern.Reference.AppConnectionSlot.ControlTrace .api machine
    Lantern.RISCV64.AppConnectionSlot.controlExecution :=
  Lantern.RISCV64.AppConnectionSlot.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.AppApiSlot.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.RISCV64.AppConnectionSlot.nonVacuity

end Lantern.RISCV64.lantern_app_api_slot
