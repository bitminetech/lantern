import LanternReference.NodeDbAppend
import LanternProofs.RISCV64.NodeDbAppend

noncomputable section

namespace Lantern.RISCV64.lantern_node_db_append

abbrev machine := Lantern.RISCV64.NodeDbAppend.machine
abbrev stepBound := Lantern.RISCV64.NodeDbAppend.stepBound

theorem equal : Lantern.Reference.NodeDbAppend.spec.Equal .riscv64 stepBound machine :=
  Lantern.RISCV64.NodeDbAppend.equal

theorem publicTrace : Lantern.Reference.NodeDbAppend.spec.PublicTrace machine :=
  Lantern.RISCV64.NodeDbAppend.publicTrace

theorem controlTrace : Lantern.Reference.NodeDbAppend.ControlTrace machine
    Lantern.RISCV64.NodeDbAppend.controlExecution :=
  Lantern.RISCV64.NodeDbAppend.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.NodeDbAppend.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.RISCV64.NodeDbAppend.nonVacuity

end Lantern.RISCV64.lantern_node_db_append
