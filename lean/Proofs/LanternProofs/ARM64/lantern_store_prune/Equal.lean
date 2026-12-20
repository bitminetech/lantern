import LanternReference.StorePrune
import LanternProofs.ARM64.StorePrune.Public
import LanternProofs.ARM64.StorePrune.Witness

noncomputable section

namespace Lantern.Proofs.ARM64.StorePrune

abbrev Setup.prog (e : Setup) := e.env.prog
abbrev Setup.mkEvent (e : Setup) := e.env.mkEvent

end Lantern.Proofs.ARM64.StorePrune
namespace Lantern.ARM64.lantern_store_prune

abbrev machine := Lantern.Proofs.ARM64.StorePrune.machine
abbrev stepBound := Lantern.Proofs.ARM64.StorePrune.stepBound

theorem equal : Lantern.Reference.StorePrune.spec.Equal .arm64 stepBound machine :=
  Lantern.Proofs.ARM64.StorePrune.equal

theorem publicTrace : Lantern.Reference.StorePrune.spec.PublicTrace machine :=
  Lantern.Proofs.ARM64.StorePrune.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.StorePrune.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.ARM64.StorePrune.nonVacuity

theorem controlTrace :
    ∀ (e d : machine.Env) (m n : Lantern.Reference.Memory) (a : Lantern.Reference.StorePrune.Args)
      (f g : machine.Final) (xs ys : List Lantern.Reference.Address),
      Lantern.Reference.StorePrune.spec.entry m a → Lantern.Reference.StorePrune.spec.entry n a →
      machine.admissible e m a → machine.admissible d n a → machine.samePublic e d →
      (∀ p, Lantern.Reference.StorePrune.spec.readable m a p → ¬Lantern.Reference.StorePrune.spec.secret m a p → m p = n p) →
      Lantern.Proofs.ARM64.StorePrune.controlExecution e f xs → Lantern.Proofs.ARM64.StorePrune.controlExecution d g ys → xs = ys :=
  Lantern.Proofs.ARM64.StorePrune.controlTrace

end Lantern.ARM64.lantern_store_prune
