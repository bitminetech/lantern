import LanternReference.NodeSideEnd
import LanternProofs.ARM64.NodeSegmentEnd

namespace Lantern.ARM64.lantern_node_side_end

abbrev machine := Lantern.ARM64.NodeSegmentEnd.machine
abbrev stepBound := Lantern.ARM64.NodeSegmentEnd.stepBound

theorem equal : Lantern.Reference.NodeSideEnd.spec.Equal .arm64 stepBound machine :=
  Lantern.ARM64.NodeSegmentEnd.equal .sidecars

theorem publicTrace : Lantern.Reference.NodeSideEnd.spec.PublicTrace machine :=
  Lantern.ARM64.NodeSegmentEnd.publicTrace

theorem controlTrace : Lantern.Reference.NodeSegmentEnd.ControlTrace .sidecars machine
    Lantern.ARM64.NodeSegmentEnd.controlExecution :=
  Lantern.ARM64.NodeSegmentEnd.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.NodeSideEnd.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.ARM64.NodeSegmentEnd.nonVacuity

end Lantern.ARM64.lantern_node_side_end
