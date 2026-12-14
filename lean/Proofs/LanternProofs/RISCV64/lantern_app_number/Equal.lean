import LanternReference.AppNumber
import LanternModels.RISCV64.lantern_app_numberImage
import LanternProofs.RISCV64.lantern_app_decimal.Equal

namespace Lantern.RISCV64.lantern_app_number

open Lantern.Reference.AppNumber

/-- The two leaf symbols share the exact instruction stream and relocations.
    The linked checker compares the resolved bytes again for each profile. -/
theorem image_eq :
    Lantern.Models.RISCV64.lantern_app_number.bytes =
      Lantern.Models.RISCV64.lantern_app_decimal.bytes ∧
    Lantern.Models.RISCV64.lantern_app_number.relocations =
      Lantern.Models.RISCV64.lantern_app_decimal.relocations := ⟨rfl, rfl⟩

abbrev machine := lantern_app_decimal.machine
abbrev stepBound := lantern_app_decimal.stepBound
abbrev controlExecution := Lantern.RISCV64.AppDecimal.controlExecution

theorem equal : spec.Equal .riscv64 stepBound machine :=
  equal_of_decimal lantern_app_decimal.equal

theorem publicTrace : spec.PublicTrace machine := lantern_app_decimal.publicTrace

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a :=
  lantern_app_decimal.nonVacuity

theorem controlTrace : ControlTrace machine controlExecution :=
  lantern_app_decimal.controlTrace

end Lantern.RISCV64.lantern_app_number
