import LanternReference.E1vMatch
import LanternModels.X86_64.lantern_e1v_matchImage
import LanternProofs.X86_64.lantern_e1v_same.Equal

namespace Lantern.X86_64.lantern_e1v_match

open Lantern.Reference.E1vMatch

/-- The two leaf symbols share the exact instruction stream and relocations.
    The linked checker compares the resolved bytes again for each profile. -/
theorem image_eq :
    Lantern.Models.X86_64.lantern_e1v_match.bytes =
      Lantern.Models.X86_64.lantern_e1v_same.bytes ∧
    Lantern.Models.X86_64.lantern_e1v_match.relocations =
      Lantern.Models.X86_64.lantern_e1v_same.relocations := ⟨rfl, rfl⟩

abbrev machine := lantern_e1v_same.machine
abbrev stepBound := lantern_e1v_same.stepBound
abbrev controlExecution := lantern_e1v_same.controlExecution

theorem equal : spec.Equal .x86_64 stepBound machine :=
  equal_of_comparison lantern_e1v_same.equal

theorem publicTrace : spec.PublicTrace machine := lantern_e1v_same.publicTrace

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a :=
  lantern_e1v_same.nonVacuity

theorem controlTrace : ControlTrace machine controlExecution :=
  lantern_e1v_same.controlTrace

end Lantern.X86_64.lantern_e1v_match
