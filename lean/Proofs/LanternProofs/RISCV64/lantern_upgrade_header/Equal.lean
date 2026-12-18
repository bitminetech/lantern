import LanternProofs.RISCV64.lantern_upgrade_header.Capella
import LanternProofs.RISCV64.lantern_upgrade_header.Deneb

namespace Lantern.RISCV64.lantern_upgrade_header

open Lantern.Reference Lantern.Reference.UpgradeHeader

/-- The linked fork determines the fixed layout and the code image. -/
def machine : Lantern.Contract.Machine Args :=
  { Capella.machine with
    admissible := fun e m a => Capella.machine.admissible e m a ∨ Deneb.machine.admissible e m a }

abbrev stepBound := Deneb.stepBound

theorem equal : spec.Equal .riscv64 stepBound machine := by
  intro e m a he h
  rcases h with h | h
  · exact Capella.equal e m a he h
  · exact Deneb.equal e m a he h

theorem publicTrace : spec.PublicTrace machine := by
  intro e f m n a g h x y hm hn he hf hp data left right
  rcases he with e1 | e2 <;> rcases hf with f1 | f2
  · exact Capella.publicTrace e f m n a g h x y hm hn e1 f1 hp data left right
  · exact (Stage.noConfusion (e1.2.symm.trans f2.2))
  · exact (Stage.noConfusion (e2.2.symm.trans f1.2))
  · exact Deneb.publicTrace e f m n a g h x y hm hn e2 f2 hp data left right

abbrev ControlTrace := Lantern.Reference.UpgradeHeader.ControlTrace machine Capella.controlExecution

theorem controlTrace : ControlTrace := by
  intro e f m n a g h x y hm hn he hf hp data left right
  rcases he with e1 | e2 <;> rcases hf with f1 | f2
  · exact Capella.controlTrace e f m n a g h x y hm hn e1 f1 hp data left right
  · exact (Stage.noConfusion (e1.2.symm.trans f2.2))
  · exact (Stage.noConfusion (e2.2.symm.trans f1.2))
  · exact Deneb.controlTrace e f m n a g h x y hm hn e2 f2 hp data left right

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  obtain ⟨e,m,a,he,ha⟩ := Capella.nonVacuity
  exact ⟨e,m,a,he,Or.inl ha⟩

theorem denebNonVacuity : ∃ e m, ∃ a : Args, a.stage = .deneb ∧ spec.entry m a ∧ machine.admissible e m a := by
  obtain ⟨e,m,a,he,ha⟩ := Deneb.nonVacuity
  exact ⟨e,m,a,ha.2,he,Or.inr ha⟩

end Lantern.RISCV64.lantern_upgrade_header
