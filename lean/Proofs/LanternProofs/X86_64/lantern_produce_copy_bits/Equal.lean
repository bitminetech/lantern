import LanternReference.ProduceCopyBits
import LanternProofs.X86_64.ProduceCopyBits

namespace Lantern.X86_64.lantern_produce_copy_bits

abbrev machine := Lantern.X86_64.ProduceCopyBits.machine
abbrev stepBound := Lantern.X86_64.ProduceCopyBits.stepBound

theorem equal : Lantern.Reference.ProduceCopyBits.spec.Equal .x86_64 stepBound machine :=
  Lantern.X86_64.ProduceCopyBits.equal

theorem publicTrace : Lantern.Reference.ProduceCopyBits.spec.PublicTrace machine :=
  Lantern.X86_64.ProduceCopyBits.publicTrace

theorem controlTrace : Lantern.Reference.ProduceCopyBits.ControlTrace machine
    Lantern.X86_64.ProduceCopyBits.controlExecution :=
  Lantern.X86_64.ProduceCopyBits.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.ProduceCopyBits.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.X86_64.ProduceCopyBits.nonVacuity

end Lantern.X86_64.lantern_produce_copy_bits
