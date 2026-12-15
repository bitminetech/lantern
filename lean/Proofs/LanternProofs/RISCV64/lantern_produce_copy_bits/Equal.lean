import LanternReference.ProduceCopyBits
import LanternProofs.RISCV64.ProduceCopyBits

noncomputable section

namespace Lantern.RISCV64.lantern_produce_copy_bits

abbrev machine := Lantern.RISCV64.ProduceCopyBits.machine
abbrev stepBound := Lantern.RISCV64.ProduceCopyBits.stepBound

theorem equal : Lantern.Reference.ProduceCopyBits.spec.Equal .riscv64 stepBound machine :=
  Lantern.RISCV64.ProduceCopyBits.equal

theorem publicTrace : Lantern.Reference.ProduceCopyBits.spec.PublicTrace machine :=
  Lantern.RISCV64.ProduceCopyBits.publicTrace

theorem controlTrace : Lantern.Reference.ProduceCopyBits.ControlTrace machine
    Lantern.RISCV64.ProduceCopyBits.controlExecution :=
  Lantern.RISCV64.ProduceCopyBits.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.ProduceCopyBits.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.RISCV64.ProduceCopyBits.nonVacuity

end Lantern.RISCV64.lantern_produce_copy_bits
