import LanternReference.SeenAddBits
import LanternProofs.X86_64.SeenAddBits

namespace Lantern.X86_64.lantern_seen_add_bits

abbrev machine := Lantern.X86_64.SeenAddBits.machine
abbrev stepBound := Lantern.X86_64.SeenAddBits.stepBound

theorem equal : Lantern.Reference.SeenAddBits.spec.Equal .x86_64 stepBound machine :=
  Lantern.X86_64.SeenAddBits.equal

theorem publicTrace : Lantern.Reference.SeenAddBits.spec.PublicTrace machine :=
  Lantern.X86_64.SeenAddBits.publicTrace

theorem controlTrace : Lantern.Reference.SeenAddBits.ControlTrace machine
    Lantern.X86_64.SeenAddBits.controlExecution :=
  Lantern.X86_64.SeenAddBits.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.SeenAddBits.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.X86_64.SeenAddBits.nonVacuity

end Lantern.X86_64.lantern_seen_add_bits
