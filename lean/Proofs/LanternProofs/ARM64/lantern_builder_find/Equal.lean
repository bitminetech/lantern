import LanternReference.BuilderFind
import LanternProofs.ARM64.PubkeyLookup

namespace Lantern.ARM64.lantern_builder_find

abbrev machine := Lantern.ARM64.PubkeyLookup.machine
abbrev stepBound := Lantern.ARM64.PubkeyLookup.stepBound

theorem equal : Lantern.Reference.BuilderFind.spec.Equal .arm64 stepBound machine :=
  Lantern.ARM64.PubkeyLookup.equal .builder

theorem publicTrace : Lantern.Reference.BuilderFind.spec.PublicTrace machine :=
  Lantern.ARM64.PubkeyLookup.publicTrace

theorem controlTrace : Lantern.Reference.PubkeyLookup.ControlTrace .builder machine
    Lantern.ARM64.PubkeyLookup.controlExecution :=
  Lantern.ARM64.PubkeyLookup.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.BuilderFind.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.ARM64.PubkeyLookup.nonVacuity

end Lantern.ARM64.lantern_builder_find
