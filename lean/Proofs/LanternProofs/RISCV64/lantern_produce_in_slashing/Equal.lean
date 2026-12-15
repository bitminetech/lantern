import LanternReference.ProduceInSlashing
import LanternProofs.RISCV64.ProduceInSlashing

noncomputable section

namespace Lantern.RISCV64.lantern_produce_in_slashing

abbrev machine := Lantern.RISCV64.ProduceInSlashing.machine
abbrev stepBound := Lantern.RISCV64.ProduceInSlashing.stepBound

theorem equal : Lantern.Reference.ProduceInSlashing.spec.Equal .riscv64 stepBound machine :=
  Lantern.RISCV64.ProduceInSlashing.equal

theorem publicTrace : Lantern.Reference.ProduceInSlashing.spec.PublicTrace machine :=
  Lantern.RISCV64.ProduceInSlashing.publicTrace

theorem controlTrace : Lantern.Reference.ProduceInSlashing.ControlTrace machine
    Lantern.RISCV64.ProduceInSlashing.controlExecution :=
  Lantern.RISCV64.ProduceInSlashing.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.ProduceInSlashing.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.RISCV64.ProduceInSlashing.nonVacuity

end Lantern.RISCV64.lantern_produce_in_slashing
