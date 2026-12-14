import LanternReference.SeenFindBlock
import LanternProofs.RISCV64.RootLookup

noncomputable section

namespace Lantern.RISCV64.lantern_seen_find_block

abbrev machine := Lantern.RISCV64.RootLookup.machine
abbrev stepBound := Lantern.RISCV64.RootLookup.stepBound

theorem equal : Lantern.Reference.SeenFindBlock.spec.Equal .riscv64 stepBound machine :=
  Lantern.RISCV64.RootLookup.equal .seen

theorem publicTrace : Lantern.Reference.SeenFindBlock.spec.PublicTrace machine :=
  Lantern.RISCV64.RootLookup.publicTrace

theorem controlTrace : Lantern.Reference.RootLookup.ControlTrace .seen machine
    Lantern.RISCV64.RootLookup.controlExecution :=
  Lantern.RISCV64.RootLookup.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.SeenFindBlock.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.RISCV64.RootLookup.nonVacuity

end Lantern.RISCV64.lantern_seen_find_block
