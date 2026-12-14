import LanternReference.FindPubkey
import LanternProofs.RISCV64.PubkeyLookup

noncomputable section

namespace Lantern.RISCV64.lantern_find_pubkey

abbrev machine := Lantern.RISCV64.PubkeyLookup.machine
abbrev stepBound := Lantern.RISCV64.PubkeyLookup.stepBound

theorem equal : Lantern.Reference.FindPubkey.spec.Equal .riscv64 stepBound machine :=
  Lantern.RISCV64.PubkeyLookup.equal .validator

theorem publicTrace : Lantern.Reference.FindPubkey.spec.PublicTrace machine :=
  Lantern.RISCV64.PubkeyLookup.publicTrace

theorem controlTrace : Lantern.Reference.PubkeyLookup.ControlTrace .validator machine
    Lantern.RISCV64.PubkeyLookup.controlExecution :=
  Lantern.RISCV64.PubkeyLookup.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.FindPubkey.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.RISCV64.PubkeyLookup.nonVacuity

end Lantern.RISCV64.lantern_find_pubkey
