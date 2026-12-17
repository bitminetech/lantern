import LanternReference.NodeServeSlot
import LanternProofs.RISCV64.NodeServeSlot

noncomputable section

namespace Lantern.RISCV64.lantern_node_serve_slot

abbrev machine := Lantern.RISCV64.NodeServeSlot.machine
abbrev stepBound := Lantern.RISCV64.NodeServeSlot.stepBound

theorem equal : Lantern.Reference.NodeServeSlot.spec.Equal .riscv64 stepBound machine :=
  Lantern.RISCV64.NodeServeSlot.equal

theorem publicTrace : Lantern.Reference.NodeServeSlot.spec.PublicTrace machine :=
  Lantern.RISCV64.NodeServeSlot.publicTrace

theorem controlTrace : Lantern.Reference.NodeServeSlot.ControlTrace machine
    Lantern.RISCV64.NodeServeSlot.controlExecution :=
  Lantern.RISCV64.NodeServeSlot.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.NodeServeSlot.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.RISCV64.NodeServeSlot.nonVacuity

end Lantern.RISCV64.lantern_node_serve_slot
