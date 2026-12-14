import LanternReference.NodeSegEnd
import LanternProofs.ARM64.NodeSegmentEnd

namespace Lantern.ARM64.lantern_node_seg_end

abbrev machine := Lantern.ARM64.NodeSegmentEnd.machine
abbrev stepBound := Lantern.ARM64.NodeSegmentEnd.stepBound

theorem equal : Lantern.Reference.NodeSegEnd.spec.Equal .arm64 stepBound machine :=
  Lantern.ARM64.NodeSegmentEnd.equal .blocks

theorem publicTrace : Lantern.Reference.NodeSegEnd.spec.PublicTrace machine :=
  Lantern.ARM64.NodeSegmentEnd.publicTrace

theorem controlTrace : Lantern.Reference.NodeSegmentEnd.ControlTrace .blocks machine
    Lantern.ARM64.NodeSegmentEnd.controlExecution :=
  Lantern.ARM64.NodeSegmentEnd.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.NodeSegEnd.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.ARM64.NodeSegmentEnd.nonVacuity

end Lantern.ARM64.lantern_node_seg_end
