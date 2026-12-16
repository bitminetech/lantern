import LanternReference.GetBaseRewardPerIncrement
import LanternProofs.ARM64.BaseReward.Witness

noncomputable section

namespace Lantern.ARM64.lantern_get_base_reward_per_increment

abbrev machine := Lantern.Proofs.ARM64.BaseReward.machine
abbrev stepBound := Lantern.Proofs.ARM64.BaseReward.stepBound

theorem equal : Lantern.Reference.GetBaseRewardPerIncrement.spec.Equal .arm64 stepBound machine :=
  Lantern.Proofs.ARM64.BaseReward.equal

theorem publicTrace : Lantern.Reference.GetBaseRewardPerIncrement.spec.PublicTrace machine :=
  Lantern.Proofs.ARM64.BaseReward.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.GetBaseRewardPerIncrement.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.ARM64.BaseReward.nonVacuity

theorem controlTrace :
    ∀ (e d : machine.Env) (m n : Lantern.Reference.Memory) (a : Lantern.Reference.GetBaseRewardPerIncrement.Args)
      (f g : machine.Final) (xs ys : List Lantern.Reference.Address),
      Lantern.Reference.GetBaseRewardPerIncrement.spec.entry m a → Lantern.Reference.GetBaseRewardPerIncrement.spec.entry n a →
      machine.admissible e m a → machine.admissible d n a → machine.samePublic e d →
      (∀ p, Lantern.Reference.GetBaseRewardPerIncrement.spec.readable m a p → ¬Lantern.Reference.GetBaseRewardPerIncrement.spec.secret m a p → m p = n p) →
      Lantern.Proofs.ARM64.BaseReward.controlExecution e f xs → Lantern.Proofs.ARM64.BaseReward.controlExecution d g ys → xs = ys :=
  Lantern.Proofs.ARM64.BaseReward.controlTrace

end Lantern.ARM64.lantern_get_base_reward_per_increment
