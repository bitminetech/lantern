import LanternReference.GetProposerReward
import LanternProofs.X86_64.ProposerReward.Witness

noncomputable section

namespace Lantern.X86_64.lantern_get_proposer_reward

abbrev machine := Lantern.Proofs.X86_64.ProposerReward.machine
abbrev stepBound := Lantern.Proofs.X86_64.ProposerReward.stepBound

theorem equal : Lantern.Reference.GetProposerReward.spec.Equal .x86_64 stepBound machine :=
  Lantern.Proofs.X86_64.ProposerReward.equal

theorem publicTrace : Lantern.Reference.GetProposerReward.spec.PublicTrace machine :=
  Lantern.Proofs.X86_64.ProposerReward.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.GetProposerReward.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.X86_64.ProposerReward.nonVacuity

theorem controlTrace :
    ∀ (e d : machine.Env) (m n : Lantern.Reference.Memory) (a : Lantern.Reference.GetProposerReward.Args)
      (f g : machine.Final) (xs ys : List Lantern.Reference.Address),
      Lantern.Reference.GetProposerReward.spec.entry m a → Lantern.Reference.GetProposerReward.spec.entry n a →
      machine.admissible e m a → machine.admissible d n a → machine.samePublic e d →
      (∀ p, Lantern.Reference.GetProposerReward.spec.readable m a p → ¬Lantern.Reference.GetProposerReward.spec.secret m a p → m p = n p) →
      Lantern.Proofs.X86_64.ProposerReward.controlExecution e f xs → Lantern.Proofs.X86_64.ProposerReward.controlExecution d g ys → xs = ys :=
  Lantern.Proofs.X86_64.ProposerReward.controlTrace

end Lantern.X86_64.lantern_get_proposer_reward
