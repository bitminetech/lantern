import LanternReference.NodeServeSlot
import LanternProofs.X86_64.NodeServeSlot

namespace Lantern.X86_64.lantern_node_serve_slot

abbrev machine := Lantern.X86_64.NodeServeSlot.machine
abbrev stepBound := Lantern.X86_64.NodeServeSlot.stepBound

theorem equal : Lantern.Reference.NodeServeSlot.spec.Equal .x86_64 stepBound machine :=
  Lantern.X86_64.NodeServeSlot.equal

theorem publicTrace : Lantern.Reference.NodeServeSlot.spec.PublicTrace machine :=
  Lantern.X86_64.NodeServeSlot.publicTrace

theorem controlTrace : Lantern.Reference.NodeServeSlot.ControlTrace machine
    Lantern.X86_64.NodeServeSlot.controlExecution :=
  Lantern.X86_64.NodeServeSlot.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.NodeServeSlot.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.X86_64.NodeServeSlot.nonVacuity

end Lantern.X86_64.lantern_node_serve_slot
