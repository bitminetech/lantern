import LanternReference.SeenKnown
import LanternProofs.RISCV64.SeenKnown

noncomputable section

namespace Lantern.RISCV64.lantern_seen_known

abbrev machine := Lantern.RISCV64.SeenKnown.machine
abbrev stepBound := Lantern.RISCV64.SeenKnown.stepBound

theorem equal : Lantern.Reference.SeenKnown.spec.Equal .riscv64 stepBound machine :=
  Lantern.RISCV64.SeenKnown.equal

theorem publicTrace : Lantern.Reference.SeenKnown.spec.PublicTrace machine :=
  Lantern.RISCV64.SeenKnown.publicTrace

theorem controlTrace : Lantern.Reference.SeenKnown.ControlTrace machine
    Lantern.RISCV64.SeenKnown.controlExecution :=
  Lantern.RISCV64.SeenKnown.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.SeenKnown.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.RISCV64.SeenKnown.nonVacuity

end Lantern.RISCV64.lantern_seen_known
