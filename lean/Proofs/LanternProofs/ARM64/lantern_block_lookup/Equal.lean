import LanternReference.BlockLookup
import LanternProofs.ARM64.BlockLookup

namespace Lantern.ARM64.lantern_block_lookup

abbrev machine := Lantern.ARM64.BlockLookup.machine
abbrev stepBound := Lantern.ARM64.BlockLookup.stepBound

theorem equal : Lantern.Reference.BlockLookup.spec.Equal .arm64 stepBound machine :=
  Lantern.ARM64.BlockLookup.equal

theorem publicTrace : Lantern.Reference.BlockLookup.spec.PublicTrace machine :=
  Lantern.ARM64.BlockLookup.publicTrace

theorem controlTrace : Lantern.Reference.BlockLookup.ControlTrace machine
    Lantern.ARM64.BlockLookup.controlExecution :=
  Lantern.ARM64.BlockLookup.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.BlockLookup.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.ARM64.BlockLookup.nonVacuity

end Lantern.ARM64.lantern_block_lookup
