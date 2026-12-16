import LanternReference.GetProposerReward
import LanternProofs.ARM64.ProposerReward.Witness

noncomputable section

namespace Lantern.ARM64.lantern_get_proposer_reward

abbrev machine := Lantern.Proofs.ARM64.ProposerReward.machine
abbrev stepBound := Lantern.Proofs.ARM64.ProposerReward.stepBound

theorem equal : Lantern.Reference.GetProposerReward.spec.Equal .arm64 stepBound machine :=
  Lantern.Proofs.ARM64.ProposerReward.equal

theorem publicTrace : Lantern.Reference.GetProposerReward.spec.PublicTrace machine :=
  Lantern.Proofs.ARM64.ProposerReward.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.GetProposerReward.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.ARM64.ProposerReward.nonVacuity

theorem controlTrace :
    ∀ (e d : machine.Env) (m n : Lantern.Reference.Memory) (a : Lantern.Reference.GetProposerReward.Args)
      (f g : machine.Final) (xs ys : List Lantern.Reference.Address),
      Lantern.Reference.GetProposerReward.spec.entry m a → Lantern.Reference.GetProposerReward.spec.entry n a →
      machine.admissible e m a → machine.admissible d n a → machine.samePublic e d →
      (∀ p, Lantern.Reference.GetProposerReward.spec.readable m a p → ¬Lantern.Reference.GetProposerReward.spec.secret m a p → m p = n p) →
      Lantern.Proofs.ARM64.ProposerReward.controlExecution e f xs → Lantern.Proofs.ARM64.ProposerReward.controlExecution d g ys → xs = ys :=
  Lantern.Proofs.ARM64.ProposerReward.controlTrace

end Lantern.ARM64.lantern_get_proposer_reward
