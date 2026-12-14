import LanternReference.NodeStreamList
import LanternProofs.X86_64.NodeStreamList

namespace Lantern.X86_64.lantern_node_stream_list

abbrev machine := Lantern.X86_64.NodeStreamList.machine
abbrev stepBound := Lantern.X86_64.NodeStreamList.stepBound

theorem equal : Lantern.Reference.NodeStreamList.spec.Equal .x86_64 stepBound machine :=
  Lantern.X86_64.NodeStreamList.equal

theorem publicTrace : Lantern.Reference.NodeStreamList.spec.PublicTrace machine :=
  Lantern.X86_64.NodeStreamList.publicTrace

theorem controlTrace : Lantern.Reference.NodeStreamList.ControlTrace machine
    Lantern.X86_64.NodeStreamList.controlExecution :=
  Lantern.X86_64.NodeStreamList.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.NodeStreamList.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.X86_64.NodeStreamList.nonVacuity

end Lantern.X86_64.lantern_node_stream_list
