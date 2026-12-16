import LanternReference.NodeDbAppend
import LanternProofs.X86_64.NodeDbAppend

namespace Lantern.X86_64.lantern_node_db_append

abbrev machine := Lantern.X86_64.NodeDbAppend.machine
abbrev stepBound := Lantern.X86_64.NodeDbAppend.stepBound

theorem equal : Lantern.Reference.NodeDbAppend.spec.Equal .x86_64 stepBound machine :=
  Lantern.X86_64.NodeDbAppend.equal

theorem publicTrace : Lantern.Reference.NodeDbAppend.spec.PublicTrace machine :=
  Lantern.X86_64.NodeDbAppend.publicTrace

theorem controlTrace : Lantern.Reference.NodeDbAppend.ControlTrace machine
    Lantern.X86_64.NodeDbAppend.controlExecution :=
  Lantern.X86_64.NodeDbAppend.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.NodeDbAppend.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.X86_64.NodeDbAppend.nonVacuity

end Lantern.X86_64.lantern_node_db_append
