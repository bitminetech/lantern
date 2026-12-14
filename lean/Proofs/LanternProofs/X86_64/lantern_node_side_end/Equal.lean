import LanternReference.NodeSideEnd
import LanternProofs.X86_64.NodeSegmentEnd

namespace Lantern.X86_64.lantern_node_side_end

abbrev machine := Lantern.X86_64.NodeSegmentEnd.machine
abbrev stepBound := Lantern.X86_64.NodeSegmentEnd.stepBound

theorem equal : Lantern.Reference.NodeSideEnd.spec.Equal .x86_64 stepBound machine :=
  Lantern.X86_64.NodeSegmentEnd.equal .sidecars

theorem publicTrace : Lantern.Reference.NodeSideEnd.spec.PublicTrace machine :=
  Lantern.X86_64.NodeSegmentEnd.publicTrace

theorem controlTrace : Lantern.Reference.NodeSegmentEnd.ControlTrace .sidecars machine
    Lantern.X86_64.NodeSegmentEnd.controlExecution :=
  Lantern.X86_64.NodeSegmentEnd.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.NodeSideEnd.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.X86_64.NodeSegmentEnd.nonVacuity

end Lantern.X86_64.lantern_node_side_end
