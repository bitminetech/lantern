import LanternReference.AppDbFile
import LanternModels.RISCV64.lantern_app_db_fileImage
import LanternReference.AppPath
import LanternProofs.RISCV64.AppPath

noncomputable section

namespace Lantern.RISCV64.lantern_app_db_file


/-- Both symbols have the same instructions and relocation records in every profile. -/
theorem shared_bytes0 : Lantern.Models.RISCV64.lantern_app_db_file.bytes0 =
    Lantern.Models.RISCV64.lantern_app_path.bytes0 := rfl

theorem shared_relocations0 : Lantern.Models.RISCV64.lantern_app_db_file.relocations0 =
    Lantern.Models.RISCV64.lantern_app_path.relocations0 := rfl

theorem shared_variants :
    Lantern.Models.RISCV64.lantern_app_db_file.variants.map (fun v => (v.os,v.preset,v.fork,v.imageIdx)) =
    Lantern.Models.RISCV64.lantern_app_path.variants.map (fun v => (v.os,v.preset,v.fork,v.imageIdx)) := rfl

abbrev machine := Lantern.RISCV64.AppPath.machine
abbrev stepBound := Lantern.RISCV64.AppPath.stepBound

theorem equal : Lantern.Reference.AppDbFile.spec.Equal .riscv64 stepBound machine := by
  intro e m a he ha
  obtain ⟨existsRun,allRuns⟩ := Lantern.RISCV64.AppPath.equal e m a he ha
  refine ⟨existsRun,?_⟩
  intro f run hx
  obtain ⟨⟨result,writes,reads,frame,rollback,effects,calls,stack,steps,exitOK⟩,ret⟩ := allRuns f run hx
  exact ⟨⟨result,writes,reads,frame,rollback,effects,calls,stack,steps,exitOK⟩,ret⟩

theorem publicTrace : Lantern.Reference.AppDbFile.spec.PublicTrace machine :=
  Lantern.RISCV64.AppPath.publicTrace

theorem controlTrace : Lantern.Reference.AppDbFile.ControlTrace machine
    Lantern.RISCV64.AppPath.controlExecution :=
  Lantern.RISCV64.AppPath.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.AppDbFile.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.RISCV64.AppPath.nonVacuity

end Lantern.RISCV64.lantern_app_db_file
