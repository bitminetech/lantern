import LanternReference.GetBaseReward
import LanternProofs.ARM64.ValidatorReward.Witness

noncomputable section

namespace Lantern.ARM64.lantern_get_base_reward

abbrev machine := Lantern.Proofs.ARM64.ValidatorReward.machine
abbrev stepBound := Lantern.Proofs.ARM64.ValidatorReward.stepBound

theorem equal : Lantern.Reference.GetBaseReward.spec.Equal .arm64 stepBound machine :=
  Lantern.Proofs.ARM64.ValidatorReward.equal

theorem publicTrace : Lantern.Reference.GetBaseReward.spec.PublicTrace machine :=
  Lantern.Proofs.ARM64.ValidatorReward.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.GetBaseReward.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.ARM64.ValidatorReward.nonVacuity

theorem controlTrace :
    ∀ (e d : machine.Env) (m n : Lantern.Reference.Memory) (a : Lantern.Reference.GetBaseReward.Args)
      (f g : machine.Final) (xs ys : List Lantern.Reference.Address),
      Lantern.Reference.GetBaseReward.spec.entry m a → Lantern.Reference.GetBaseReward.spec.entry n a →
      machine.admissible e m a → machine.admissible d n a → machine.samePublic e d →
      (∀ p, Lantern.Reference.GetBaseReward.spec.readable m a p → ¬Lantern.Reference.GetBaseReward.spec.secret m a p → m p = n p) →
      Lantern.Proofs.ARM64.ValidatorReward.controlExecution e f xs → Lantern.Proofs.ARM64.ValidatorReward.controlExecution d g ys → xs = ys :=
  Lantern.Proofs.ARM64.ValidatorReward.controlTrace

end Lantern.ARM64.lantern_get_base_reward
