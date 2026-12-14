import LanternReference.AddDeltas
import LanternProofs.RISCV64.AddDeltas

noncomputable section

namespace Lantern.RISCV64.lantern_add_deltas

abbrev machine := Lantern.RISCV64.AddDeltas.machine
abbrev stepBound := Lantern.RISCV64.AddDeltas.stepBound

theorem equal : Lantern.Reference.AddDeltas.spec.Equal .riscv64 stepBound machine :=
  Lantern.RISCV64.AddDeltas.equal

theorem publicTrace : Lantern.Reference.AddDeltas.spec.PublicTrace machine :=
  Lantern.RISCV64.AddDeltas.publicTrace

theorem controlTrace : Lantern.Reference.AddDeltas.ControlTrace machine
    Lantern.RISCV64.AddDeltas.controlExecution :=
  Lantern.RISCV64.AddDeltas.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.AddDeltas.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.RISCV64.AddDeltas.nonVacuity

end Lantern.RISCV64.lantern_add_deltas
