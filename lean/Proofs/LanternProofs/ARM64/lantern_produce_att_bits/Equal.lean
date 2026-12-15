import LanternReference.ProduceAttBits
import LanternProofs.ARM64.ProduceAttBits

namespace Lantern.ARM64.lantern_produce_att_bits

abbrev machine := Lantern.ARM64.ProduceAttBits.machine
abbrev stepBound := Lantern.ARM64.ProduceAttBits.stepBound

theorem equal : Lantern.Reference.ProduceAttBits.spec.Equal .arm64 stepBound machine :=
  Lantern.ARM64.ProduceAttBits.equal

theorem publicTrace : Lantern.Reference.ProduceAttBits.spec.PublicTrace machine :=
  Lantern.ARM64.ProduceAttBits.publicTrace

theorem controlTrace : Lantern.Reference.ProduceAttBits.ControlTrace machine
    Lantern.ARM64.ProduceAttBits.controlExecution :=
  Lantern.ARM64.ProduceAttBits.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.ProduceAttBits.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.ARM64.ProduceAttBits.nonVacuity

end Lantern.ARM64.lantern_produce_att_bits
