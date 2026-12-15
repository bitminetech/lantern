import LanternReference.ProduceAttBits
import LanternProofs.X86_64.ProduceAttBits

namespace Lantern.X86_64.lantern_produce_att_bits

abbrev machine := Lantern.X86_64.ProduceAttBits.machine
abbrev stepBound := Lantern.X86_64.ProduceAttBits.stepBound

theorem equal : Lantern.Reference.ProduceAttBits.spec.Equal .x86_64 stepBound machine :=
  Lantern.X86_64.ProduceAttBits.equal

theorem publicTrace : Lantern.Reference.ProduceAttBits.spec.PublicTrace machine :=
  Lantern.X86_64.ProduceAttBits.publicTrace

theorem controlTrace : Lantern.Reference.ProduceAttBits.ControlTrace machine
    Lantern.X86_64.ProduceAttBits.controlExecution :=
  Lantern.X86_64.ProduceAttBits.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.ProduceAttBits.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.X86_64.ProduceAttBits.nonVacuity

end Lantern.X86_64.lantern_produce_att_bits
