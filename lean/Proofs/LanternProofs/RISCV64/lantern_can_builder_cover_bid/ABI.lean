import LanternProofs.RISCV64.lantern_can_builder_cover_bid.Equal
import LanternProofs.RISCV64.lantern_can_builder_cover_bid.Witness

namespace Lantern.RISCV64.lantern_can_builder_cover_bid

open Lantern.Reference.CanBuilderCoverBid (AbiArgs abiSpec abiMachine)

abbrev machine : Lantern.Contract.Machine AbiArgs :=
  abiMachine Lantern.Proofs.RISCV64.lantern_can_builder_cover_bid.machine
    (fun e p => e.canRead p 1 = true)
    (fun e f => Lantern.Proofs.RISCV64.Helpers.SystemRegistersAgree e.sail f.sail)
    (fun e₁ e₂ => e₁.calleeName = e₂.calleeName)

abbrev stepBound (m : Lantern.Reference.Memory) (a : AbiArgs) : Nat :=
  Lantern.Proofs.RISCV64.lantern_can_builder_cover_bid.stepBound m a.toArgs

theorem equal : abiSpec.Equal .riscv64 stepBound machine := by
  apply Lantern.Reference.CanBuilderCoverBid.abiEqual _ _ _ Lantern.Proofs.RISCV64.lantern_can_builder_cover_bid.equal
  intro e m a f run entry admitted executed
  exact Lantern.Proofs.RISCV64.lantern_can_builder_cover_bid.exec_preserves_system e m a.toArgs (Lantern.Reference.CanBuilderCoverBid.abiEntry_footprint entry) admitted.1 executed

theorem publicTrace : abiSpec.PublicTrace machine :=
  Lantern.Reference.CanBuilderCoverBid.abiPublicTrace _ _ _
    Lantern.Proofs.RISCV64.lantern_can_builder_cover_bid.publicTrace

private def controlExecution (e : machine.Env) (f : machine.Final)
    (pcs : List Lantern.Reference.Address) : Prop :=
  ∃ trace : List Lantern.Proofs.RISCV64.Contract.Event,
    e.execRun e.sail e.cpu f.sail f.cpu trace ∧
    pcs = trace.map Lantern.Proofs.RISCV64.Contract.Event.pc

theorem controlTrace : Lantern.Reference.CanBuilderCoverBid.ControlTrace machine controlExecution := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ entry₁ entry₂ admitted₁ admitted₂ same inputs
  rintro ⟨tr₁, run₁, rfl⟩ ⟨tr₂, run₂, rfl⟩
  apply Lantern.Proofs.RISCV64.lantern_can_builder_cover_bid.pcTrace_eq e₁ e₂ m₁ m₂ a.toArgs
    (Lantern.Reference.CanBuilderCoverBid.abiEntry_footprint entry₁)
    (Lantern.Reference.CanBuilderCoverBid.abiEntry_footprint entry₂)
    admitted₁.1 admitted₂.1 same.1 same.2 _ run₁ run₂
  apply Lantern.Reference.CanBuilderCoverBid.publicInputsAgree
    (Lantern.Reference.CanBuilderCoverBid.abiEntry_footprint entry₁)
  intro p hp
  exact inputs p (Lantern.Reference.CanBuilderCoverBid.footprint_readable entry₁ hp.inFootprint) (fun h => h hp)

theorem nonVacuity : ∃ e m a, abiSpec.entry m a ∧ machine.admissible e m a := by
  obtain ⟨e, m, a, h, ha, hstate⟩ := Lantern.Proofs.RISCV64.lantern_can_builder_cover_bid.fullWitness
  exact ⟨e, m, a, h, ha, hstate⟩

end Lantern.RISCV64.lantern_can_builder_cover_bid
