import LanternReference.ProduceTakesSlashing
import LanternProofs.RISCV64.ProduceTakesSlashing

noncomputable section

namespace Lantern.RISCV64.lantern_produce_takes_slashing

abbrev machine := Lantern.RISCV64.ProduceTakesSlashing.machine
abbrev stepBound := Lantern.RISCV64.ProduceTakesSlashing.stepBound

theorem equal : Lantern.Reference.ProduceTakesSlashing.spec.Equal .riscv64 stepBound machine :=
  Lantern.RISCV64.ProduceTakesSlashing.equal

theorem publicTrace : Lantern.Reference.ProduceTakesSlashing.spec.PublicTrace machine :=
  Lantern.RISCV64.ProduceTakesSlashing.publicTrace

theorem controlTrace : Lantern.Reference.ProduceTakesSlashing.ControlTrace machine
    Lantern.RISCV64.ProduceTakesSlashing.controlExecution :=
  Lantern.RISCV64.ProduceTakesSlashing.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.ProduceTakesSlashing.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.RISCV64.ProduceTakesSlashing.nonVacuity

end Lantern.RISCV64.lantern_produce_takes_slashing
