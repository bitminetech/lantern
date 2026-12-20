import LanternReference.GetCommitteeCountPerSlot
import LanternProofs.ARM64.GetCommitteeCountPerSlot.Public
import LanternProofs.ARM64.GetCommitteeCountPerSlot.Witness

noncomputable section

namespace Lantern.Proofs.ARM64.GetCommitteeCountPerSlot

abbrev Setup.prog (e : Setup) := e.env.prog
abbrev Setup.mkEvent (e : Setup) := e.env.mkEvent

end Lantern.Proofs.ARM64.GetCommitteeCountPerSlot

namespace Lantern.ARM64.lantern_get_committee_count_per_slot

abbrev machine := Lantern.Proofs.ARM64.GetCommitteeCountPerSlot.machine
abbrev stepBound := Lantern.Proofs.ARM64.GetCommitteeCountPerSlot.stepBound

theorem equal : Lantern.Reference.GetCommitteeCountPerSlot.spec.Equal .arm64 stepBound machine :=
  Lantern.Proofs.ARM64.GetCommitteeCountPerSlot.equal

theorem publicTrace : Lantern.Reference.GetCommitteeCountPerSlot.spec.PublicTrace machine :=
  Lantern.Proofs.ARM64.GetCommitteeCountPerSlot.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.GetCommitteeCountPerSlot.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.ARM64.GetCommitteeCountPerSlot.nonVacuity

theorem controlTrace :
    ∀ (e d : machine.Env) (m n : Lantern.Reference.Memory) (a : Lantern.Reference.GetCommitteeCountPerSlot.Args)
      (f g : machine.Final) (xs ys : List Lantern.Reference.Address),
      Lantern.Reference.GetCommitteeCountPerSlot.spec.entry m a → Lantern.Reference.GetCommitteeCountPerSlot.spec.entry n a →
      machine.admissible e m a → machine.admissible d n a → machine.samePublic e d →
      (∀ p, Lantern.Reference.GetCommitteeCountPerSlot.spec.readable m a p → ¬Lantern.Reference.GetCommitteeCountPerSlot.spec.secret m a p → m p = n p) →
      Lantern.Proofs.ARM64.GetCommitteeCountPerSlot.controlExecution e f xs → Lantern.Proofs.ARM64.GetCommitteeCountPerSlot.controlExecution d g ys → xs = ys :=
  Lantern.Proofs.ARM64.GetCommitteeCountPerSlot.controlTrace

end Lantern.ARM64.lantern_get_committee_count_per_slot
