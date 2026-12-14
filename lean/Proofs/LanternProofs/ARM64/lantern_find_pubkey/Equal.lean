import LanternReference.FindPubkey
import LanternProofs.ARM64.PubkeyLookup

namespace Lantern.ARM64.lantern_find_pubkey

abbrev machine := Lantern.ARM64.PubkeyLookup.machine
abbrev stepBound := Lantern.ARM64.PubkeyLookup.stepBound

theorem equal : Lantern.Reference.FindPubkey.spec.Equal .arm64 stepBound machine :=
  Lantern.ARM64.PubkeyLookup.equal .validator

theorem publicTrace : Lantern.Reference.FindPubkey.spec.PublicTrace machine :=
  Lantern.ARM64.PubkeyLookup.publicTrace

theorem controlTrace : Lantern.Reference.PubkeyLookup.ControlTrace .validator machine
    Lantern.ARM64.PubkeyLookup.controlExecution :=
  Lantern.ARM64.PubkeyLookup.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.FindPubkey.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.ARM64.PubkeyLookup.nonVacuity

end Lantern.ARM64.lantern_find_pubkey
