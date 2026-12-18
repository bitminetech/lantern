import LanternReference.OnTick
import LanternProofs.X86_64.OnTick.Public
import LanternProofs.X86_64.OnTick.Witness

noncomputable section

namespace Lantern.X86_64.lantern_on_tick

abbrev machine := Lantern.Proofs.X86_64.OnTick.machine
abbrev stepBound := Lantern.Proofs.X86_64.OnTick.stepBound

theorem equal : Lantern.Reference.OnTick.spec.Equal .x86_64 stepBound machine :=
  Lantern.Proofs.X86_64.OnTick.equal

theorem publicTrace : Lantern.Reference.OnTick.spec.PublicTrace machine :=
  Lantern.Proofs.X86_64.OnTick.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.OnTick.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.X86_64.OnTick.nonVacuity

theorem controlTrace :
    ∀ (e d : machine.Env) (m n : Lantern.Reference.Memory) (a : Lantern.Reference.OnTick.Args)
      (f g : machine.Final) (xs ys : List Lantern.Reference.Address),
      Lantern.Reference.OnTick.spec.entry m a → Lantern.Reference.OnTick.spec.entry n a →
      machine.admissible e m a → machine.admissible d n a → machine.samePublic e d →
      (∀ p, Lantern.Reference.OnTick.spec.readable m a p → ¬Lantern.Reference.OnTick.spec.secret m a p → m p = n p) →
      Lantern.Proofs.X86_64.OnTick.controlExecution e f xs → Lantern.Proofs.X86_64.OnTick.controlExecution d g ys → xs = ys :=
  Lantern.Proofs.X86_64.OnTick.controlTrace

end Lantern.X86_64.lantern_on_tick
