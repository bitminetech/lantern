import LanternReference.OnTick
import LanternProofs.RISCV64.OnTick.Public
import LanternProofs.RISCV64.OnTick.Witness

noncomputable section

namespace Lantern.RISCV64.lantern_on_tick

abbrev machine := Lantern.Proofs.RISCV64.OnTick.machine
abbrev stepBound := Lantern.Proofs.RISCV64.OnTick.stepBound

theorem equal : Lantern.Reference.OnTick.spec.Equal .riscv64 stepBound machine :=
  Lantern.Proofs.RISCV64.OnTick.equal

theorem publicTrace : Lantern.Reference.OnTick.spec.PublicTrace machine :=
  Lantern.Proofs.RISCV64.OnTick.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.OnTick.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.RISCV64.OnTick.nonVacuity

theorem controlTrace :
    ∀ (e d : machine.Env) (m n : Lantern.Reference.Memory) (a : Lantern.Reference.OnTick.Args)
      (f g : machine.Final) (xs ys : List Lantern.Reference.Address),
      Lantern.Reference.OnTick.spec.entry m a → Lantern.Reference.OnTick.spec.entry n a →
      machine.admissible e m a → machine.admissible d n a → machine.samePublic e d →
      (∀ p, Lantern.Reference.OnTick.spec.readable m a p → ¬Lantern.Reference.OnTick.spec.secret m a p → m p = n p) →
      Lantern.Proofs.RISCV64.OnTick.controlExecution e f xs → Lantern.Proofs.RISCV64.OnTick.controlExecution d g ys → xs = ys :=
  Lantern.Proofs.RISCV64.OnTick.controlTrace

end Lantern.RISCV64.lantern_on_tick
