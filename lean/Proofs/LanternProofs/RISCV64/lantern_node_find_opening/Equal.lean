import LanternReference.NodeFindOpening
import LanternProofs.RISCV64.NodeFindOpening

noncomputable section

namespace Lantern.RISCV64.lantern_node_find_opening

abbrev machine := Lantern.RISCV64.NodeFindOpening.machine
abbrev stepBound := Lantern.RISCV64.NodeFindOpening.stepBound

theorem equal : Lantern.Reference.NodeFindOpening.spec.Equal .riscv64 stepBound machine :=
  Lantern.RISCV64.NodeFindOpening.equal

theorem publicTrace : Lantern.Reference.NodeFindOpening.spec.PublicTrace machine :=
  Lantern.RISCV64.NodeFindOpening.publicTrace

theorem controlTrace : Lantern.Reference.NodeFindOpening.ControlTrace machine
    Lantern.RISCV64.NodeFindOpening.controlExecution :=
  Lantern.RISCV64.NodeFindOpening.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.NodeFindOpening.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.RISCV64.NodeFindOpening.nonVacuity

end Lantern.RISCV64.lantern_node_find_opening
