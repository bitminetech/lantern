import LanternReference.NodeElHash
import LanternProofs.RISCV64.NodeElHash

noncomputable section

namespace Lantern.RISCV64.lantern_node_el_hash

abbrev machine := Lantern.RISCV64.NodeElHash.machine
abbrev stepBound := Lantern.RISCV64.NodeElHash.stepBound

theorem equal : Lantern.Reference.NodeElHash.spec.Equal .riscv64 stepBound machine :=
  Lantern.RISCV64.NodeElHash.equal

theorem publicTrace : Lantern.Reference.NodeElHash.spec.PublicTrace machine :=
  Lantern.RISCV64.NodeElHash.publicTrace

theorem controlTrace : Lantern.Reference.NodeElHash.ControlTrace machine
    Lantern.RISCV64.NodeElHash.controlExecution :=
  Lantern.RISCV64.NodeElHash.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.NodeElHash.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.RISCV64.NodeElHash.nonVacuity

end Lantern.RISCV64.lantern_node_el_hash
