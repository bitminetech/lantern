import LanternReference.NodeEnrPair
import LanternProofs.RISCV64.NodeEnrPair

noncomputable section

namespace Lantern.RISCV64.lantern_node_enr_pair

abbrev machine := Lantern.RISCV64.NodeEnrPair.machine
abbrev stepBound := Lantern.RISCV64.NodeEnrPair.stepBound

theorem equal : Lantern.Reference.NodeEnrPair.spec.Equal .riscv64 stepBound machine :=
  Lantern.RISCV64.NodeEnrPair.equal

theorem publicTrace : Lantern.Reference.NodeEnrPair.spec.PublicTrace machine :=
  Lantern.RISCV64.NodeEnrPair.publicTrace

theorem controlTrace : Lantern.Reference.NodeEnrPair.ControlTrace machine
    Lantern.RISCV64.NodeEnrPair.controlExecution :=
  Lantern.RISCV64.NodeEnrPair.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.NodeEnrPair.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.RISCV64.NodeEnrPair.nonVacuity

end Lantern.RISCV64.lantern_node_enr_pair
