import LanternReference.NodeServeSlot
import LanternProofs.ARM64.NodeServeSlot

namespace Lantern.ARM64.lantern_node_serve_slot

abbrev machine := Lantern.ARM64.NodeServeSlot.machine
abbrev stepBound := Lantern.ARM64.NodeServeSlot.stepBound

theorem equal : Lantern.Reference.NodeServeSlot.spec.Equal .arm64 stepBound machine :=
  Lantern.ARM64.NodeServeSlot.equal

theorem publicTrace : Lantern.Reference.NodeServeSlot.spec.PublicTrace machine :=
  Lantern.ARM64.NodeServeSlot.publicTrace

theorem controlTrace : Lantern.Reference.NodeServeSlot.ControlTrace machine
    Lantern.ARM64.NodeServeSlot.controlExecution :=
  Lantern.ARM64.NodeServeSlot.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.NodeServeSlot.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.ARM64.NodeServeSlot.nonVacuity

end Lantern.ARM64.lantern_node_serve_slot
