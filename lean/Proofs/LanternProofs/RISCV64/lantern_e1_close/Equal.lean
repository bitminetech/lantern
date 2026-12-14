import LanternReference.E1Close
import LanternProofs.RISCV64.E1Close

noncomputable section

namespace Lantern.RISCV64.lantern_e1_close

abbrev machine := Lantern.RISCV64.E1Close.machine
abbrev stepBound := Lantern.RISCV64.E1Close.stepBound

theorem equal : Lantern.Reference.E1Close.spec.Equal .riscv64 stepBound machine :=
  Lantern.RISCV64.E1Close.equal

theorem publicTrace : Lantern.Reference.E1Close.spec.PublicTrace machine :=
  Lantern.RISCV64.E1Close.publicTrace

theorem controlTrace : Lantern.Reference.E1Close.ControlTrace machine
    Lantern.RISCV64.E1Close.controlExecution :=
  Lantern.RISCV64.E1Close.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.E1Close.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.RISCV64.E1Close.nonVacuity

end Lantern.RISCV64.lantern_e1_close
