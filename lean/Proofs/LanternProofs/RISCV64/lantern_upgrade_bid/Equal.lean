import LanternReference.UpgradeBid
import LanternProofs.RISCV64.UpgradeBid.Public
import LanternProofs.RISCV64.UpgradeBid.Witness

noncomputable section

namespace Lantern.RISCV64.lantern_upgrade_bid

abbrev machine := Lantern.Proofs.RISCV64.UpgradeBid.machine
abbrev stepBound := Lantern.Proofs.RISCV64.UpgradeBid.stepBound

theorem equal : Lantern.Reference.UpgradeBid.spec.Equal .riscv64 stepBound machine :=
  Lantern.Proofs.RISCV64.UpgradeBid.equal

theorem publicTrace : Lantern.Reference.UpgradeBid.spec.PublicTrace machine :=
  Lantern.Proofs.RISCV64.UpgradeBid.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.UpgradeBid.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.RISCV64.UpgradeBid.nonVacuity

theorem controlTrace :
    ∀ (e d : machine.Env) (m n : Lantern.Reference.Memory) (a : Lantern.Reference.UpgradeBid.Args)
      (f g : machine.Final) (xs ys : List Lantern.Reference.Address),
      Lantern.Reference.UpgradeBid.spec.entry m a → Lantern.Reference.UpgradeBid.spec.entry n a →
      machine.admissible e m a → machine.admissible d n a → machine.samePublic e d →
      (∀ p, Lantern.Reference.UpgradeBid.spec.readable m a p → ¬Lantern.Reference.UpgradeBid.spec.secret m a p → m p = n p) →
      Lantern.Proofs.RISCV64.UpgradeBid.controlExecution e f xs → Lantern.Proofs.RISCV64.UpgradeBid.controlExecution d g ys → xs = ys :=
  Lantern.Proofs.RISCV64.UpgradeBid.controlTrace

end Lantern.RISCV64.lantern_upgrade_bid
