import LanternReference.NodeSegEnd
import LanternProofs.RISCV64.NodeSegmentEnd

noncomputable section

namespace Lantern.RISCV64.lantern_node_seg_end

abbrev machine := Lantern.RISCV64.NodeSegmentEnd.machine
abbrev stepBound := Lantern.RISCV64.NodeSegmentEnd.stepBound

theorem equal : Lantern.Reference.NodeSegEnd.spec.Equal .riscv64 stepBound machine :=
  Lantern.RISCV64.NodeSegmentEnd.equal .blocks

theorem publicTrace : Lantern.Reference.NodeSegEnd.spec.PublicTrace machine :=
  Lantern.RISCV64.NodeSegmentEnd.publicTrace

theorem controlTrace : Lantern.Reference.NodeSegmentEnd.ControlTrace .blocks machine
    Lantern.RISCV64.NodeSegmentEnd.controlExecution :=
  Lantern.RISCV64.NodeSegmentEnd.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.NodeSegEnd.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.RISCV64.NodeSegmentEnd.nonVacuity

end Lantern.RISCV64.lantern_node_seg_end
