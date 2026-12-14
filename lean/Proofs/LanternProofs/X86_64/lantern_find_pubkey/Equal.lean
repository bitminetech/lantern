import LanternReference.FindPubkey
import LanternProofs.X86_64.PubkeyLookup

namespace Lantern.X86_64.lantern_find_pubkey

abbrev machine := Lantern.X86_64.PubkeyLookup.machine
abbrev stepBound := Lantern.X86_64.PubkeyLookup.stepBound

theorem equal : Lantern.Reference.FindPubkey.spec.Equal .x86_64 stepBound machine :=
  Lantern.X86_64.PubkeyLookup.equal .validator

theorem publicTrace : Lantern.Reference.FindPubkey.spec.PublicTrace machine :=
  Lantern.X86_64.PubkeyLookup.publicTrace

theorem controlTrace : Lantern.Reference.PubkeyLookup.ControlTrace .validator machine
    Lantern.X86_64.PubkeyLookup.controlExecution :=
  Lantern.X86_64.PubkeyLookup.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.FindPubkey.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.X86_64.PubkeyLookup.nonVacuity

end Lantern.X86_64.lantern_find_pubkey
