import LanternReference.ProduceCopyBits
import LanternProofs.ARM64.ProduceCopyBits

namespace Lantern.ARM64.lantern_produce_copy_bits

abbrev machine := Lantern.ARM64.ProduceCopyBits.machine
abbrev stepBound := Lantern.ARM64.ProduceCopyBits.stepBound

theorem equal : Lantern.Reference.ProduceCopyBits.spec.Equal .arm64 stepBound machine :=
  Lantern.ARM64.ProduceCopyBits.equal

theorem publicTrace : Lantern.Reference.ProduceCopyBits.spec.PublicTrace machine :=
  Lantern.ARM64.ProduceCopyBits.publicTrace

theorem controlTrace : Lantern.Reference.ProduceCopyBits.ControlTrace machine
    Lantern.ARM64.ProduceCopyBits.controlExecution :=
  Lantern.ARM64.ProduceCopyBits.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.ProduceCopyBits.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.ARM64.ProduceCopyBits.nonVacuity

end Lantern.ARM64.lantern_produce_copy_bits
