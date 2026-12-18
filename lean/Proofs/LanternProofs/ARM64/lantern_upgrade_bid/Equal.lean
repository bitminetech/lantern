import LanternReference.UpgradeBid
import LanternProofs.ARM64.UpgradeBid.Public
import LanternProofs.ARM64.UpgradeBid.Witness

noncomputable section

namespace Lantern.ARM64.lantern_upgrade_bid

abbrev machine := Lantern.Proofs.ARM64.UpgradeBid.machine
abbrev stepBound := Lantern.Proofs.ARM64.UpgradeBid.stepBound

theorem equal : Lantern.Reference.UpgradeBid.spec.Equal .arm64 stepBound machine :=
  Lantern.Proofs.ARM64.UpgradeBid.equal

theorem publicTrace : Lantern.Reference.UpgradeBid.spec.PublicTrace machine :=
  Lantern.Proofs.ARM64.UpgradeBid.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.UpgradeBid.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.ARM64.UpgradeBid.nonVacuity

theorem controlTrace :
    ∀ (e d : machine.Env) (m n : Lantern.Reference.Memory) (a : Lantern.Reference.UpgradeBid.Args)
      (f g : machine.Final) (xs ys : List Lantern.Reference.Address),
      Lantern.Reference.UpgradeBid.spec.entry m a → Lantern.Reference.UpgradeBid.spec.entry n a →
      machine.admissible e m a → machine.admissible d n a → machine.samePublic e d →
      (∀ p, Lantern.Reference.UpgradeBid.spec.readable m a p → ¬Lantern.Reference.UpgradeBid.spec.secret m a p → m p = n p) →
      Lantern.Proofs.ARM64.UpgradeBid.controlExecution e f xs → Lantern.Proofs.ARM64.UpgradeBid.controlExecution d g ys → xs = ys :=
  Lantern.Proofs.ARM64.UpgradeBid.controlTrace

end Lantern.ARM64.lantern_upgrade_bid
