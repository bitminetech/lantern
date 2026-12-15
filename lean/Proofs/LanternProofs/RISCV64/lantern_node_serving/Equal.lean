import LanternReference.NodeServing
import LanternProofs.RISCV64.NodeServing

noncomputable section

namespace Lantern.RISCV64.lantern_node_serving

abbrev machine := Lantern.RISCV64.NodeServing.machine
abbrev stepBound := Lantern.RISCV64.NodeServing.stepBound

theorem equal : Lantern.Reference.NodeServing.spec.Equal .riscv64 stepBound machine :=
  Lantern.RISCV64.NodeServing.equal

theorem publicTrace : Lantern.Reference.NodeServing.spec.PublicTrace machine :=
  Lantern.RISCV64.NodeServing.publicTrace

theorem controlTrace : Lantern.Reference.NodeServing.ControlTrace machine
    Lantern.RISCV64.NodeServing.controlExecution :=
  Lantern.RISCV64.NodeServing.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.NodeServing.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.RISCV64.NodeServing.nonVacuity

end Lantern.RISCV64.lantern_node_serving
