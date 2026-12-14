import LanternModels.RISCV64.lantern_app_buf_findImage
import LanternReference.AppBufFind
import LanternProofs.RISCV64.NodeFindHandle

noncomputable section

namespace Lantern.RISCV64.lantern_app_buf_find

open Lantern.Models.RISCV64

theorem bytes0Agreement : lantern_app_buf_find.bytes0.data = lantern_node_find_peer.bytes0.data := by decide
theorem relocations0Agreement : lantern_app_buf_find.relocations0 = lantern_node_find_peer.relocations0 := by decide

abbrev machine := Lantern.RISCV64.NodeFindHandle.machine
abbrev stepBound := Lantern.RISCV64.NodeFindHandle.stepBound

theorem equal : Lantern.Reference.AppBufFind.spec.Equal .riscv64 stepBound machine :=
  Lantern.RISCV64.NodeFindHandle.equal .buffer

theorem publicTrace : Lantern.Reference.AppBufFind.spec.PublicTrace machine :=
  Lantern.RISCV64.NodeFindHandle.publicTrace

theorem controlTrace : Lantern.Reference.NodeFindHandle.ControlTrace .buffer machine
    Lantern.RISCV64.NodeFindHandle.controlExecution :=
  Lantern.RISCV64.NodeFindHandle.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.AppBufFind.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.RISCV64.NodeFindHandle.nonVacuity

end Lantern.RISCV64.lantern_app_buf_find
