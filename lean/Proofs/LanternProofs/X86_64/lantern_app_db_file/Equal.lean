import LanternReference.AppDbFile
import LanternModels.X86_64.lantern_app_db_fileImage
import LanternReference.AppPath
import LanternProofs.X86_64.AppPath

namespace Lantern.X86_64.lantern_app_db_file


/-- Both symbols have the same instructions and relocation records in every profile. -/
theorem shared_bytes0 : Lantern.Models.X86_64.lantern_app_db_file.bytes0 =
    Lantern.Models.X86_64.lantern_app_path.bytes0 := rfl

theorem shared_relocations0 : Lantern.Models.X86_64.lantern_app_db_file.relocations0 =
    Lantern.Models.X86_64.lantern_app_path.relocations0 := rfl

theorem shared_variants :
    Lantern.Models.X86_64.lantern_app_db_file.variants.map (fun v => (v.os,v.preset,v.fork,v.imageIdx)) =
    Lantern.Models.X86_64.lantern_app_path.variants.map (fun v => (v.os,v.preset,v.fork,v.imageIdx)) := rfl

abbrev machine := Lantern.X86_64.AppPath.machine
abbrev stepBound := Lantern.X86_64.AppPath.stepBound

theorem equal : Lantern.Reference.AppDbFile.spec.Equal .x86_64 stepBound machine := by
  intro e m a he ha
  obtain ⟨existsRun,allRuns⟩ := Lantern.X86_64.AppPath.equal e m a he ha
  refine ⟨existsRun,?_⟩
  intro f run hx
  obtain ⟨⟨result,writes,reads,frame,rollback,effects,calls,stack,steps,exitOK⟩,ret⟩ := allRuns f run hx
  exact ⟨⟨result,writes,reads,frame,rollback,effects,calls,stack,steps,exitOK⟩,ret⟩

theorem publicTrace : Lantern.Reference.AppDbFile.spec.PublicTrace machine :=
  Lantern.X86_64.AppPath.publicTrace

theorem controlTrace : Lantern.Reference.AppDbFile.ControlTrace machine
    Lantern.X86_64.AppPath.controlExecution :=
  Lantern.X86_64.AppPath.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.AppDbFile.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.X86_64.AppPath.nonVacuity

end Lantern.X86_64.lantern_app_db_file
