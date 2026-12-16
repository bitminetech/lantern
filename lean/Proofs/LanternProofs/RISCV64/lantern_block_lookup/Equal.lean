import LanternReference.BlockLookup
import LanternProofs.RISCV64.BlockLookup

noncomputable section

namespace Lantern.RISCV64.lantern_block_lookup

abbrev machine := Lantern.RISCV64.BlockLookup.machine
abbrev stepBound := Lantern.RISCV64.BlockLookup.stepBound

theorem equal : Lantern.Reference.BlockLookup.spec.Equal .riscv64 stepBound machine :=
  Lantern.RISCV64.BlockLookup.equal

theorem publicTrace : Lantern.Reference.BlockLookup.spec.PublicTrace machine :=
  Lantern.RISCV64.BlockLookup.publicTrace

theorem controlTrace : Lantern.Reference.BlockLookup.ControlTrace machine
    Lantern.RISCV64.BlockLookup.controlExecution :=
  Lantern.RISCV64.BlockLookup.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.BlockLookup.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.RISCV64.BlockLookup.nonVacuity

end Lantern.RISCV64.lantern_block_lookup
