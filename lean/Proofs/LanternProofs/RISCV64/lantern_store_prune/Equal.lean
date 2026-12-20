import LanternReference.StorePrune
import LanternProofs.RISCV64.StorePrune.Public
import LanternProofs.RISCV64.StorePrune.Witness

noncomputable section

namespace Lantern.Proofs.RISCV64.StorePrune

abbrev Setup.execRun (e : Setup) := e.env.execRun

end Lantern.Proofs.RISCV64.StorePrune
namespace Lantern.RISCV64.lantern_store_prune

abbrev machine := Lantern.Proofs.RISCV64.StorePrune.machine
abbrev stepBound := Lantern.Proofs.RISCV64.StorePrune.stepBound

theorem equal : Lantern.Reference.StorePrune.spec.Equal .riscv64 stepBound machine :=
  Lantern.Proofs.RISCV64.StorePrune.equal

theorem publicTrace : Lantern.Reference.StorePrune.spec.PublicTrace machine :=
  Lantern.Proofs.RISCV64.StorePrune.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.StorePrune.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.RISCV64.StorePrune.nonVacuity

theorem controlTrace :
    ∀ (e d : machine.Env) (m n : Lantern.Reference.Memory) (a : Lantern.Reference.StorePrune.Args)
      (f g : machine.Final) (xs ys : List Lantern.Reference.Address),
      Lantern.Reference.StorePrune.spec.entry m a → Lantern.Reference.StorePrune.spec.entry n a →
      machine.admissible e m a → machine.admissible d n a → machine.samePublic e d →
      (∀ p, Lantern.Reference.StorePrune.spec.readable m a p → ¬Lantern.Reference.StorePrune.spec.secret m a p → m p = n p) →
      Lantern.Proofs.RISCV64.StorePrune.controlExecution e f xs → Lantern.Proofs.RISCV64.StorePrune.controlExecution d g ys → xs = ys :=
  Lantern.Proofs.RISCV64.StorePrune.controlTrace

end Lantern.RISCV64.lantern_store_prune
