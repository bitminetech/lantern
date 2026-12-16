import LanternReference.SeenIndex
import LanternProofs.ARM64.SeenIndex

namespace Lantern.ARM64.lantern_seen_index

abbrev machine := Lantern.ARM64.SeenIndex.machine
abbrev stepBound := Lantern.ARM64.SeenIndex.stepBound

theorem equal : Lantern.Reference.SeenIndex.spec.Equal .arm64 stepBound machine :=
  Lantern.ARM64.SeenIndex.equal

theorem publicTrace : Lantern.Reference.SeenIndex.spec.PublicTrace machine :=
  Lantern.ARM64.SeenIndex.publicTrace

theorem controlTrace : Lantern.Reference.SeenIndex.ControlTrace machine
    Lantern.ARM64.SeenIndex.controlExecution :=
  Lantern.ARM64.SeenIndex.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.SeenIndex.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.ARM64.SeenIndex.nonVacuity

end Lantern.ARM64.lantern_seen_index
