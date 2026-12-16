import LanternReference.SeenAddBits
import LanternProofs.RISCV64.SeenAddBits

noncomputable section

namespace Lantern.RISCV64.lantern_seen_add_bits

abbrev machine := Lantern.RISCV64.SeenAddBits.machine
abbrev stepBound := Lantern.RISCV64.SeenAddBits.stepBound

theorem equal : Lantern.Reference.SeenAddBits.spec.Equal .riscv64 stepBound machine :=
  Lantern.RISCV64.SeenAddBits.equal

theorem publicTrace : Lantern.Reference.SeenAddBits.spec.PublicTrace machine :=
  Lantern.RISCV64.SeenAddBits.publicTrace

theorem controlTrace : Lantern.Reference.SeenAddBits.ControlTrace machine
    Lantern.RISCV64.SeenAddBits.controlExecution :=
  Lantern.RISCV64.SeenAddBits.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.SeenAddBits.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.RISCV64.SeenAddBits.nonVacuity

end Lantern.RISCV64.lantern_seen_add_bits
