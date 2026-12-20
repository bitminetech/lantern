import LanternReference.GetCommitteeCountPerSlot
import LanternProofs.RISCV64.GetCommitteeCountPerSlot.Public
import LanternProofs.RISCV64.GetCommitteeCountPerSlot.Witness

noncomputable section

namespace Lantern.Proofs.RISCV64.GetCommitteeCountPerSlot

abbrev Setup.execRun (e : Setup) := e.env.execRun

end Lantern.Proofs.RISCV64.GetCommitteeCountPerSlot

namespace Lantern.RISCV64.lantern_get_committee_count_per_slot

abbrev machine := Lantern.Proofs.RISCV64.GetCommitteeCountPerSlot.machine
abbrev stepBound := Lantern.Proofs.RISCV64.GetCommitteeCountPerSlot.stepBound

theorem equal : Lantern.Reference.GetCommitteeCountPerSlot.spec.Equal .riscv64 stepBound machine :=
  Lantern.Proofs.RISCV64.GetCommitteeCountPerSlot.equal

theorem publicTrace : Lantern.Reference.GetCommitteeCountPerSlot.spec.PublicTrace machine :=
  Lantern.Proofs.RISCV64.GetCommitteeCountPerSlot.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.GetCommitteeCountPerSlot.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.RISCV64.GetCommitteeCountPerSlot.nonVacuity

theorem controlTrace :
    ∀ (e d : machine.Env) (m n : Lantern.Reference.Memory) (a : Lantern.Reference.GetCommitteeCountPerSlot.Args)
      (f g : machine.Final) (xs ys : List Lantern.Reference.Address),
      Lantern.Reference.GetCommitteeCountPerSlot.spec.entry m a → Lantern.Reference.GetCommitteeCountPerSlot.spec.entry n a →
      machine.admissible e m a → machine.admissible d n a → machine.samePublic e d →
      (∀ p, Lantern.Reference.GetCommitteeCountPerSlot.spec.readable m a p → ¬Lantern.Reference.GetCommitteeCountPerSlot.spec.secret m a p → m p = n p) →
      Lantern.Proofs.RISCV64.GetCommitteeCountPerSlot.controlExecution e f xs → Lantern.Proofs.RISCV64.GetCommitteeCountPerSlot.controlExecution d g ys → xs = ys :=
  Lantern.Proofs.RISCV64.GetCommitteeCountPerSlot.controlTrace

end Lantern.RISCV64.lantern_get_committee_count_per_slot
