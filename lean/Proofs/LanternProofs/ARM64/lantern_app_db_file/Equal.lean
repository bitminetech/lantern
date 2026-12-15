import LanternReference.AppDbFile
import LanternModels.ARM64.lantern_app_db_fileImage
import LanternReference.AppPath
import LanternProofs.ARM64.AppPath

namespace Lantern.ARM64.lantern_app_db_file


/-- Both symbols have the same instructions and relocation records in every profile. -/
theorem shared_bytes0 : Lantern.Models.ARM64.lantern_app_db_file.bytes0 =
    Lantern.Models.ARM64.lantern_app_path.bytes0 := rfl

theorem shared_relocations0 : Lantern.Models.ARM64.lantern_app_db_file.relocations0 =
    Lantern.Models.ARM64.lantern_app_path.relocations0 := rfl

theorem shared_words0 : Lantern.Models.ARM64.lantern_app_db_file.words0 =
    Lantern.Models.ARM64.lantern_app_path.words0 := rfl

theorem shared_variants :
    Lantern.Models.ARM64.lantern_app_db_file.variants.map (fun v => (v.os,v.preset,v.fork,v.imageIdx)) =
    Lantern.Models.ARM64.lantern_app_path.variants.map (fun v => (v.os,v.preset,v.fork,v.imageIdx)) := rfl

abbrev machine := Lantern.ARM64.AppPath.machine
abbrev stepBound := Lantern.ARM64.AppPath.stepBound

theorem equal : Lantern.Reference.AppDbFile.spec.Equal .arm64 stepBound machine := by
  intro e m a he ha
  obtain ⟨existsRun,allRuns⟩ := Lantern.ARM64.AppPath.equal e m a he ha
  refine ⟨existsRun,?_⟩
  intro f run hx
  obtain ⟨⟨result,writes,reads,frame,rollback,effects,calls,stack,steps,exitOK⟩,ret⟩ := allRuns f run hx
  exact ⟨⟨result,writes,reads,frame,rollback,effects,calls,stack,steps,exitOK⟩,ret⟩

theorem publicTrace : Lantern.Reference.AppDbFile.spec.PublicTrace machine :=
  Lantern.ARM64.AppPath.publicTrace

theorem controlTrace : Lantern.Reference.AppDbFile.ControlTrace machine
    Lantern.ARM64.AppPath.controlExecution :=
  Lantern.ARM64.AppPath.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.AppDbFile.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.ARM64.AppPath.nonVacuity

end Lantern.ARM64.lantern_app_db_file
