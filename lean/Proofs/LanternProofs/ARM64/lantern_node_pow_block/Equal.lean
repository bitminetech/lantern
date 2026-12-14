import LanternReference.NodePowBlock
import LanternProofs.ARM64.RootLookup

namespace Lantern.ARM64.lantern_node_pow_block

abbrev machine := Lantern.ARM64.RootLookup.machine
abbrev stepBound := Lantern.ARM64.RootLookup.stepBound

theorem equal : Lantern.Reference.NodePowBlock.spec.Equal .arm64 stepBound machine :=
  Lantern.ARM64.RootLookup.equal .pow

theorem publicTrace : Lantern.Reference.NodePowBlock.spec.PublicTrace machine :=
  Lantern.ARM64.RootLookup.publicTrace

theorem controlTrace : Lantern.Reference.RootLookup.ControlTrace .pow machine
    Lantern.ARM64.RootLookup.controlExecution :=
  Lantern.ARM64.RootLookup.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.NodePowBlock.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.ARM64.RootLookup.nonVacuity

end Lantern.ARM64.lantern_node_pow_block
