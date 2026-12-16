import LanternReference.GetBaseReward
import LanternProofs.X86_64.ValidatorReward.Witness

noncomputable section

namespace Lantern.X86_64.lantern_get_base_reward

abbrev machine := Lantern.Proofs.X86_64.ValidatorReward.machine
abbrev stepBound := Lantern.Proofs.X86_64.ValidatorReward.stepBound

theorem equal : Lantern.Reference.GetBaseReward.spec.Equal .x86_64 stepBound machine :=
  Lantern.Proofs.X86_64.ValidatorReward.equal

theorem publicTrace : Lantern.Reference.GetBaseReward.spec.PublicTrace machine :=
  Lantern.Proofs.X86_64.ValidatorReward.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.GetBaseReward.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.X86_64.ValidatorReward.nonVacuity

theorem controlTrace :
    ∀ (e d : machine.Env) (m n : Lantern.Reference.Memory) (a : Lantern.Reference.GetBaseReward.Args)
      (f g : machine.Final) (xs ys : List Lantern.Reference.Address),
      Lantern.Reference.GetBaseReward.spec.entry m a → Lantern.Reference.GetBaseReward.spec.entry n a →
      machine.admissible e m a → machine.admissible d n a → machine.samePublic e d →
      (∀ p, Lantern.Reference.GetBaseReward.spec.readable m a p → ¬Lantern.Reference.GetBaseReward.spec.secret m a p → m p = n p) →
      Lantern.Proofs.X86_64.ValidatorReward.controlExecution e f xs → Lantern.Proofs.X86_64.ValidatorReward.controlExecution d g ys → xs = ys :=
  Lantern.Proofs.X86_64.ValidatorReward.controlTrace

end Lantern.X86_64.lantern_get_base_reward
