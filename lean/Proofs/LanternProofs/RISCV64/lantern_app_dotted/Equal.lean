import LanternReference.AppDotted
import LanternModels.RISCV64.lantern_app_dottedImage
import LanternProofs.RISCV64.lantern_app_ipv4.Equal

namespace Lantern.RISCV64.lantern_app_dotted

open Lantern.Reference.AppDotted

/-- The two leaf symbols share the exact instruction stream and relocations.
    The linked checker compares the resolved bytes again for each profile. -/
theorem image_eq :
    Lantern.Models.RISCV64.lantern_app_dotted.bytes =
      Lantern.Models.RISCV64.lantern_app_ipv4.bytes ∧
    Lantern.Models.RISCV64.lantern_app_dotted.relocations =
      Lantern.Models.RISCV64.lantern_app_ipv4.relocations := ⟨rfl, rfl⟩

abbrev machine := lantern_app_ipv4.machine
abbrev stepBound := lantern_app_ipv4.stepBound
abbrev controlExecution := Lantern.RISCV64.AppIpv4.controlExecution

theorem equal : spec.Equal .riscv64 stepBound machine :=
  equal_of_ipv4 lantern_app_ipv4.equal

theorem publicTrace : spec.PublicTrace machine := lantern_app_ipv4.publicTrace

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a :=
  lantern_app_ipv4.nonVacuity

theorem controlTrace : ControlTrace machine controlExecution :=
  lantern_app_ipv4.controlTrace

end Lantern.RISCV64.lantern_app_dotted
