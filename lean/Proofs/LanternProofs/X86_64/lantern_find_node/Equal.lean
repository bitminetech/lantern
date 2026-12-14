import LanternProofs.X86_64.FindNode

namespace Lantern.X86_64.lantern_find_node

abbrev machine := Lantern.X86_64.FindNode.machine
abbrev stepBound := Lantern.X86_64.FindNode.stepBound

theorem equal : Lantern.Reference.FindNode.spec.Equal .x86_64 stepBound machine :=
  Lantern.X86_64.FindNode.equal

theorem publicTrace : Lantern.Reference.FindNode.spec.PublicTrace machine :=
  Lantern.X86_64.FindNode.publicTrace

theorem controlTrace : Lantern.Reference.FindNode.ControlTrace machine
    Lantern.X86_64.FindNode.controlExecution :=
  Lantern.X86_64.FindNode.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.FindNode.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.X86_64.FindNode.nonVacuity

end Lantern.X86_64.lantern_find_node
