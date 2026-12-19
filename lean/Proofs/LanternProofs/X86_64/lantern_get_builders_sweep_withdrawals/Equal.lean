import LanternReference.GetBuildersSweepWithdrawals
import LanternProofs.X86_64.GetBuildersSweepWithdrawals.Public
import LanternProofs.X86_64.GetBuildersSweepWithdrawals.Witness

noncomputable section

namespace Lantern.X86_64.lantern_get_builders_sweep_withdrawals

abbrev machine := Lantern.Proofs.X86_64.GetBuildersSweepWithdrawals.machine
abbrev stepBound := Lantern.Proofs.X86_64.GetBuildersSweepWithdrawals.stepBound

theorem equal : Lantern.Reference.GetBuildersSweepWithdrawals.spec.Equal .x86_64 stepBound machine :=
  Lantern.Proofs.X86_64.GetBuildersSweepWithdrawals.equal

theorem publicTrace : Lantern.Reference.GetBuildersSweepWithdrawals.spec.PublicTrace machine :=
  Lantern.Proofs.X86_64.GetBuildersSweepWithdrawals.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.GetBuildersSweepWithdrawals.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.X86_64.GetBuildersSweepWithdrawals.nonVacuity

theorem controlTrace :
    ∀ (e d : machine.Env) (m n : Lantern.Reference.Memory) (a : Lantern.Reference.GetBuildersSweepWithdrawals.Args)
      (f g : machine.Final) (xs ys : List Lantern.Reference.Address),
      Lantern.Reference.GetBuildersSweepWithdrawals.spec.entry m a → Lantern.Reference.GetBuildersSweepWithdrawals.spec.entry n a →
      machine.admissible e m a → machine.admissible d n a → machine.samePublic e d →
      (∀ p, Lantern.Reference.GetBuildersSweepWithdrawals.spec.readable m a p → ¬Lantern.Reference.GetBuildersSweepWithdrawals.spec.secret m a p → m p = n p) →
      Lantern.Proofs.X86_64.GetBuildersSweepWithdrawals.controlExecution e f xs → Lantern.Proofs.X86_64.GetBuildersSweepWithdrawals.controlExecution d g ys → xs = ys :=
  Lantern.Proofs.X86_64.GetBuildersSweepWithdrawals.controlTrace

end Lantern.X86_64.lantern_get_builders_sweep_withdrawals
