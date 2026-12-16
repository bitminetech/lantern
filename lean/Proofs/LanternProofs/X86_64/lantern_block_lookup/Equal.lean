import LanternReference.BlockLookup
import LanternProofs.X86_64.BlockLookup

namespace Lantern.X86_64.lantern_block_lookup

abbrev machine := Lantern.X86_64.BlockLookup.machine
abbrev stepBound := Lantern.X86_64.BlockLookup.stepBound

theorem equal : Lantern.Reference.BlockLookup.spec.Equal .x86_64 stepBound machine :=
  Lantern.X86_64.BlockLookup.equal

theorem publicTrace : Lantern.Reference.BlockLookup.spec.PublicTrace machine :=
  Lantern.X86_64.BlockLookup.publicTrace

theorem controlTrace : Lantern.Reference.BlockLookup.ControlTrace machine
    Lantern.X86_64.BlockLookup.controlExecution :=
  Lantern.X86_64.BlockLookup.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.BlockLookup.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.X86_64.BlockLookup.nonVacuity

end Lantern.X86_64.lantern_block_lookup
