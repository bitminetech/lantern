import LanternModels.ARM64.lantern_app_buf_findImage
import LanternReference.AppBufFind
import LanternProofs.ARM64.NodeFindHandle

namespace Lantern.ARM64.lantern_app_buf_find

open Lantern.Models.ARM64

theorem bytes0Agreement : lantern_app_buf_find.bytes0.data = lantern_node_find_peer.bytes0.data := by decide
theorem words0Agreement : lantern_app_buf_find.words0 = lantern_node_find_peer.words0 := by decide

abbrev machine := Lantern.ARM64.NodeFindHandle.machine
abbrev stepBound := Lantern.ARM64.NodeFindHandle.stepBound

theorem equal : Lantern.Reference.AppBufFind.spec.Equal .arm64 stepBound machine :=
  Lantern.ARM64.NodeFindHandle.equal .buffer

theorem publicTrace : Lantern.Reference.AppBufFind.spec.PublicTrace machine :=
  Lantern.ARM64.NodeFindHandle.publicTrace

theorem controlTrace : Lantern.Reference.NodeFindHandle.ControlTrace .buffer machine
    Lantern.ARM64.NodeFindHandle.controlExecution :=
  Lantern.ARM64.NodeFindHandle.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.AppBufFind.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.ARM64.NodeFindHandle.nonVacuity

end Lantern.ARM64.lantern_app_buf_find
