import LanternReference.SeenSuperset
import LanternProofs.X86_64.SeenSuperset

namespace Lantern.X86_64.lantern_seen_superset

abbrev machine := Lantern.X86_64.SeenSuperset.machine
abbrev stepBound := Lantern.X86_64.SeenSuperset.stepBound

theorem equal : Lantern.Reference.SeenSuperset.spec.Equal .x86_64 stepBound machine :=
  Lantern.X86_64.SeenSuperset.equal

theorem publicTrace : Lantern.Reference.SeenSuperset.spec.PublicTrace machine :=
  Lantern.X86_64.SeenSuperset.publicTrace

theorem controlTrace : Lantern.Reference.SeenSuperset.ControlTrace machine
    Lantern.X86_64.SeenSuperset.controlExecution :=
  Lantern.X86_64.SeenSuperset.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.SeenSuperset.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.X86_64.SeenSuperset.nonVacuity

end Lantern.X86_64.lantern_seen_superset
