import LanternProofs.RISCV64.NodeRequestLimit
import LanternReference.NodeMaxColumns

noncomputable section

namespace Lantern.RISCV64.lantern_node_max_columns

abbrev machine := NodeRequestLimit.machine .columns
abbrev stepBound := NodeRequestLimit.stepBound

theorem equal : Lantern.Reference.NodeMaxColumns.spec.Equal .riscv64 stepBound machine :=
  NodeRequestLimit.equal .columns

theorem publicTrace : Lantern.Reference.NodeMaxColumns.spec.PublicTrace machine :=
  NodeRequestLimit.publicTrace .columns

theorem controlTrace : NodeRequestLimit.ControlTrace .columns :=
  NodeRequestLimit.controlTrace .columns

theorem nonVacuity : ∃ e m a, Lantern.Reference.NodeMaxColumns.spec.entry m a ∧ machine.admissible e m a :=
  NodeRequestLimit.nonVacuity .columns

end Lantern.RISCV64.lantern_node_max_columns
