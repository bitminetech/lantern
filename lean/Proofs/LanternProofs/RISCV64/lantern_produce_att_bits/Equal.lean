import LanternReference.ProduceAttBits
import LanternProofs.RISCV64.ProduceAttBits

noncomputable section

namespace Lantern.RISCV64.lantern_produce_att_bits

abbrev machine := Lantern.RISCV64.ProduceAttBits.machine
abbrev stepBound := Lantern.RISCV64.ProduceAttBits.stepBound

theorem equal : Lantern.Reference.ProduceAttBits.spec.Equal .riscv64 stepBound machine :=
  Lantern.RISCV64.ProduceAttBits.equal

theorem publicTrace : Lantern.Reference.ProduceAttBits.spec.PublicTrace machine :=
  Lantern.RISCV64.ProduceAttBits.publicTrace

theorem controlTrace : Lantern.Reference.ProduceAttBits.ControlTrace machine
    Lantern.RISCV64.ProduceAttBits.controlExecution :=
  Lantern.RISCV64.ProduceAttBits.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.ProduceAttBits.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.RISCV64.ProduceAttBits.nonVacuity

end Lantern.RISCV64.lantern_produce_att_bits
