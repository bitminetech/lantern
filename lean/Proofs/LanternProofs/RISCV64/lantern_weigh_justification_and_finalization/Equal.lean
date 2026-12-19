import LanternReference.WeighJustificationAndFinalization
import LanternProofs.RISCV64.WeighJustificationAndFinalization.Public
import LanternProofs.RISCV64.WeighJustificationAndFinalization.Witness

noncomputable section

namespace Lantern.RISCV64.lantern_weigh_justification_and_finalization

abbrev machine := Lantern.Proofs.RISCV64.WeighJustificationAndFinalization.machine
abbrev stepBound := Lantern.Proofs.RISCV64.WeighJustificationAndFinalization.stepBound

theorem equal : Lantern.Reference.WeighJustificationAndFinalization.spec.Equal .riscv64 stepBound machine :=
  Lantern.Proofs.RISCV64.WeighJustificationAndFinalization.equal

theorem publicTrace : Lantern.Reference.WeighJustificationAndFinalization.spec.PublicTrace machine :=
  Lantern.Proofs.RISCV64.WeighJustificationAndFinalization.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.WeighJustificationAndFinalization.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.RISCV64.WeighJustificationAndFinalization.nonVacuity

theorem controlTrace :
    ∀ (e d : machine.Env) (m n : Lantern.Reference.Memory) (a : Lantern.Reference.WeighJustificationAndFinalization.Args)
      (f g : machine.Final) (xs ys : List Lantern.Reference.Address),
      Lantern.Reference.WeighJustificationAndFinalization.spec.entry m a → Lantern.Reference.WeighJustificationAndFinalization.spec.entry n a →
      machine.admissible e m a → machine.admissible d n a → machine.samePublic e d →
      (∀ p, Lantern.Reference.WeighJustificationAndFinalization.spec.readable m a p → ¬Lantern.Reference.WeighJustificationAndFinalization.spec.secret m a p → m p = n p) →
      Lantern.Proofs.RISCV64.WeighJustificationAndFinalization.controlExecution e f xs → Lantern.Proofs.RISCV64.WeighJustificationAndFinalization.controlExecution d g ys → xs = ys :=
  Lantern.Proofs.RISCV64.WeighJustificationAndFinalization.controlTrace

end Lantern.RISCV64.lantern_weigh_justification_and_finalization
