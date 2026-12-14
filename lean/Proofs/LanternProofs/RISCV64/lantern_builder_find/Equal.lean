import LanternReference.BuilderFind
import LanternProofs.RISCV64.PubkeyLookup

noncomputable section

namespace Lantern.RISCV64.lantern_builder_find

abbrev machine := Lantern.RISCV64.PubkeyLookup.machine
abbrev stepBound := Lantern.RISCV64.PubkeyLookup.stepBound

theorem equal : Lantern.Reference.BuilderFind.spec.Equal .riscv64 stepBound machine :=
  Lantern.RISCV64.PubkeyLookup.equal .builder

theorem publicTrace : Lantern.Reference.BuilderFind.spec.PublicTrace machine :=
  Lantern.RISCV64.PubkeyLookup.publicTrace

theorem controlTrace : Lantern.Reference.PubkeyLookup.ControlTrace .builder machine
    Lantern.RISCV64.PubkeyLookup.controlExecution :=
  Lantern.RISCV64.PubkeyLookup.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.BuilderFind.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.RISCV64.PubkeyLookup.nonVacuity

end Lantern.RISCV64.lantern_builder_find
