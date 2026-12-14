import LanternReference.BuilderFind
import LanternProofs.X86_64.PubkeyLookup

namespace Lantern.X86_64.lantern_builder_find

abbrev machine := Lantern.X86_64.PubkeyLookup.machine
abbrev stepBound := Lantern.X86_64.PubkeyLookup.stepBound

theorem equal : Lantern.Reference.BuilderFind.spec.Equal .x86_64 stepBound machine :=
  Lantern.X86_64.PubkeyLookup.equal .builder

theorem publicTrace : Lantern.Reference.BuilderFind.spec.PublicTrace machine :=
  Lantern.X86_64.PubkeyLookup.publicTrace

theorem controlTrace : Lantern.Reference.PubkeyLookup.ControlTrace .builder machine
    Lantern.X86_64.PubkeyLookup.controlExecution :=
  Lantern.X86_64.PubkeyLookup.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.BuilderFind.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.X86_64.PubkeyLookup.nonVacuity

end Lantern.X86_64.lantern_builder_find
