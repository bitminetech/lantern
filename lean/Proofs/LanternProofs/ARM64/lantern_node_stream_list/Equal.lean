import LanternReference.NodeStreamList
import LanternProofs.ARM64.NodeStreamList

namespace Lantern.ARM64.lantern_node_stream_list

abbrev machine := Lantern.ARM64.NodeStreamList.machine
abbrev stepBound := Lantern.ARM64.NodeStreamList.stepBound

theorem equal : Lantern.Reference.NodeStreamList.spec.Equal .arm64 stepBound machine :=
  Lantern.ARM64.NodeStreamList.equal

theorem publicTrace : Lantern.Reference.NodeStreamList.spec.PublicTrace machine :=
  Lantern.ARM64.NodeStreamList.publicTrace

theorem controlTrace : Lantern.Reference.NodeStreamList.ControlTrace machine
    Lantern.ARM64.NodeStreamList.controlExecution :=
  Lantern.ARM64.NodeStreamList.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.NodeStreamList.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.ARM64.NodeStreamList.nonVacuity

end Lantern.ARM64.lantern_node_stream_list
