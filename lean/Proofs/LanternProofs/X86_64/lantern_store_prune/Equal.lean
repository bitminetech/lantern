import LanternReference.StorePrune
import LanternProofs.X86_64.StorePrune.Public
import LanternProofs.X86_64.StorePrune.Witness

noncomputable section

namespace Lantern.Proofs.X86_64.StorePrune

abbrev Setup.fetch (e : Setup) := e.env.fetch

end Lantern.Proofs.X86_64.StorePrune
namespace Lantern.X86_64.lantern_store_prune

abbrev machine := Lantern.Proofs.X86_64.StorePrune.machine
abbrev stepBound := Lantern.Proofs.X86_64.StorePrune.stepBound

theorem equal : Lantern.Reference.StorePrune.spec.Equal .x86_64 stepBound machine :=
  Lantern.Proofs.X86_64.StorePrune.equal

theorem publicTrace : Lantern.Reference.StorePrune.spec.PublicTrace machine :=
  Lantern.Proofs.X86_64.StorePrune.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.StorePrune.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.X86_64.StorePrune.nonVacuity

theorem controlTrace :
    ∀ (e d : machine.Env) (m n : Lantern.Reference.Memory) (a : Lantern.Reference.StorePrune.Args)
      (f g : machine.Final) (xs ys : List Lantern.Reference.Address),
      Lantern.Reference.StorePrune.spec.entry m a → Lantern.Reference.StorePrune.spec.entry n a →
      machine.admissible e m a → machine.admissible d n a → machine.samePublic e d →
      (∀ p, Lantern.Reference.StorePrune.spec.readable m a p → ¬Lantern.Reference.StorePrune.spec.secret m a p → m p = n p) →
      Lantern.Proofs.X86_64.StorePrune.controlExecution e f xs → Lantern.Proofs.X86_64.StorePrune.controlExecution d g ys → xs = ys :=
  Lantern.Proofs.X86_64.StorePrune.controlTrace

end Lantern.X86_64.lantern_store_prune
