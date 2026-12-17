import LanternReference.AppMetRoom
import LanternModels.RISCV64.lantern_app_met_roomImage
import LanternProofs.RISCV64.lantern_app_api_room.Equal

namespace Lantern.RISCV64.lantern_app_met_room

open Lantern.Reference Lantern.Reference.AppMetRoom

/-- The extracted reservation bodies have no relocations. The two callers
supply distinct action lists, but the leaf executes the very same bytes. -/
theorem sameImage :
    Lantern.Models.RISCV64.lantern_app_met_room.bytes0 = Lantern.Models.RISCV64.lantern_app_api_room.bytes0 ∧
    Lantern.Models.RISCV64.lantern_app_met_room.relocations0 = [] ∧
    Lantern.Models.RISCV64.lantern_app_api_room.relocations0 = [] := by
  exact ⟨rfl, rfl, rfl⟩

abbrev stepBound := Lantern.RISCV64.lantern_app_api_room.stepBound

def machine : Lantern.Contract.Machine Args :=
  { Lantern.RISCV64.lantern_app_api_room.machine with
    admissible := fun e m a =>
      Lantern.Models.RISCV64.lantern_app_met_room.bytes0 = Lantern.Models.RISCV64.lantern_app_api_room.bytes0 ∧
      Lantern.RISCV64.lantern_app_api_room.machine.admissible e m a }

theorem equal : spec.Equal .riscv64 stepBound machine := by
  intro e m a he ha
  obtain ⟨run, allRuns⟩ := Lantern.RISCV64.lantern_app_api_room.equal e m a he ha.2
  refine ⟨run, ?_⟩
  intro f r exec
  obtain ⟨ok, ret⟩ := allRuns f r exec
  exact ⟨⟨ok.result, ok.writes, ok.reads, ok.unchanged, ok.rollback, ok.noFailedEffects,
    ok.calls, ok.stack, ok.steps, ok.effects⟩, ret⟩

theorem publicTrace : spec.PublicTrace machine := by
  intro e e' m m' a f f' r r' he he' ha ha'
  exact Lantern.RISCV64.lantern_app_api_room.publicTrace e e' m m' a f f' r r' he he' ha.2 ha'.2

theorem controlTrace : AppApiRoom.ControlTrace machine
    Lantern.Proofs.RISCV64.lantern_app_api_room.controlExecution := by
  intro e e' m m' a f f' r r' he he' ha ha'
  exact Lantern.RISCV64.lantern_app_api_room.controlTrace e e' m m' a f f' r r' he he' ha.2 ha'.2

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  obtain ⟨e, m, a, he, ha⟩ := Lantern.RISCV64.lantern_app_api_room.nonVacuity
  exact ⟨e, m, a, he, sameImage.1, ha⟩

end Lantern.RISCV64.lantern_app_met_room
