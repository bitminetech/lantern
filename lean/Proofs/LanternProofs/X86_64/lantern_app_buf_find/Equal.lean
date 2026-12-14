import LanternModels.X86_64.lantern_app_buf_findImage
import LanternReference.AppBufFind
import LanternProofs.X86_64.NodeFindHandle

namespace Lantern.X86_64.lantern_app_buf_find

open Lantern.Models.X86_64

theorem bytes0Agreement : lantern_app_buf_find.bytes0.data = lantern_node_find_peer.bytes0.data := by decide

abbrev machine := Lantern.X86_64.NodeFindHandle.machine
abbrev stepBound := Lantern.X86_64.NodeFindHandle.stepBound

theorem equal : Lantern.Reference.AppBufFind.spec.Equal .x86_64 stepBound machine :=
  Lantern.X86_64.NodeFindHandle.equal .buffer

theorem publicTrace : Lantern.Reference.AppBufFind.spec.PublicTrace machine :=
  Lantern.X86_64.NodeFindHandle.publicTrace

theorem controlTrace : Lantern.Reference.NodeFindHandle.ControlTrace .buffer machine
    Lantern.X86_64.NodeFindHandle.controlExecution :=
  Lantern.X86_64.NodeFindHandle.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.AppBufFind.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.X86_64.NodeFindHandle.nonVacuity

end Lantern.X86_64.lantern_app_buf_find
