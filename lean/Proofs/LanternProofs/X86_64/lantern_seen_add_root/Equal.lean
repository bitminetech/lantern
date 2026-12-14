import LanternReference.SeenAddRoot
import LanternProofs.X86_64.SeenAddRoot

namespace Lantern.X86_64.lantern_seen_add_root

abbrev machine := Lantern.X86_64.SeenAddRoot.machine
abbrev stepBound := Lantern.X86_64.SeenAddRoot.stepBound

theorem equal : Lantern.Reference.SeenAddRoot.spec.Equal .x86_64 stepBound machine :=
  Lantern.X86_64.SeenAddRoot.equal

theorem publicTrace : Lantern.Reference.SeenAddRoot.spec.PublicTrace machine :=
  Lantern.X86_64.SeenAddRoot.publicTrace

theorem controlTrace : Lantern.Reference.SeenAddRoot.ControlTrace machine
    Lantern.X86_64.SeenAddRoot.controlExecution :=
  Lantern.X86_64.SeenAddRoot.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.SeenAddRoot.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.X86_64.SeenAddRoot.nonVacuity

end Lantern.X86_64.lantern_seen_add_root
