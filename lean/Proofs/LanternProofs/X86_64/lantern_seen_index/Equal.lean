import LanternReference.SeenIndex
import LanternProofs.X86_64.SeenIndex

namespace Lantern.X86_64.lantern_seen_index

abbrev machine := Lantern.X86_64.SeenIndex.machine
abbrev stepBound := Lantern.X86_64.SeenIndex.stepBound

theorem equal : Lantern.Reference.SeenIndex.spec.Equal .x86_64 stepBound machine :=
  Lantern.X86_64.SeenIndex.equal

theorem publicTrace : Lantern.Reference.SeenIndex.spec.PublicTrace machine :=
  Lantern.X86_64.SeenIndex.publicTrace

theorem controlTrace : Lantern.Reference.SeenIndex.ControlTrace machine
    Lantern.X86_64.SeenIndex.controlExecution :=
  Lantern.X86_64.SeenIndex.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.SeenIndex.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.X86_64.SeenIndex.nonVacuity

end Lantern.X86_64.lantern_seen_index
