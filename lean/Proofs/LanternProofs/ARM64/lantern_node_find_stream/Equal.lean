import LanternReference.NodeFindStream
import LanternProofs.ARM64.NodeFindHandle

namespace Lantern.ARM64.lantern_node_find_stream

abbrev machine := Lantern.ARM64.NodeFindHandle.machine
abbrev stepBound := Lantern.ARM64.NodeFindHandle.stepBound

theorem equal : Lantern.Reference.NodeFindStream.spec.Equal .arm64 stepBound machine :=
  Lantern.ARM64.NodeFindHandle.equal .stream

theorem publicTrace : Lantern.Reference.NodeFindStream.spec.PublicTrace machine :=
  Lantern.ARM64.NodeFindHandle.publicTrace

theorem controlTrace : Lantern.Reference.NodeFindHandle.ControlTrace .stream machine
    Lantern.ARM64.NodeFindHandle.controlExecution :=
  Lantern.ARM64.NodeFindHandle.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.NodeFindStream.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.ARM64.NodeFindHandle.nonVacuity

end Lantern.ARM64.lantern_node_find_stream
