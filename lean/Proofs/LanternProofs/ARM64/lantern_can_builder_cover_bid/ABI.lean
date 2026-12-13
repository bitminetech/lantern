import LanternProofs.ARM64.lantern_can_builder_cover_bid.Equal

namespace Lantern.ARM64.lantern_can_builder_cover_bid

open Lantern.Reference.CanBuilderCoverBid (AbiArgs abiSpec abiMachine)

open Lantern.Proofs.ARM64.lantern_can_builder_cover_bid (floatingState)

abbrev machine : Lantern.Contract.Machine AbiArgs :=
  abiMachine Lantern.Proofs.ARM64.lantern_can_builder_cover_bid.machine
    (fun e p => e.state.mem.canRead p 1 = true)
    (fun e f => floatingState f = floatingState e.state)
    (fun e₁ e₂ => e₁.prog = e₂.prog)

abbrev stepBound (m : Lantern.Reference.Memory) (a : AbiArgs) : Nat :=
  Lantern.Proofs.ARM64.lantern_can_builder_cover_bid.stepBound m a.toArgs

theorem equal : abiSpec.Equal .arm64 stepBound machine := by
  apply Lantern.Reference.CanBuilderCoverBid.abiEqual _ _ _ Lantern.Proofs.ARM64.lantern_can_builder_cover_bid.equal
  intro e m a f run entry admitted executed
  exact Lantern.Proofs.ARM64.lantern_can_builder_cover_bid.exec_preserves_floatingState e m a.toArgs (Lantern.Reference.CanBuilderCoverBid.abiEntry_footprint entry) admitted.1 executed

theorem publicTrace : abiSpec.PublicTrace machine :=
  Lantern.Reference.CanBuilderCoverBid.abiPublicTrace _ _ _
    Lantern.Proofs.ARM64.lantern_can_builder_cover_bid.publicTrace

private def controlExecution (e : machine.Env) (f : machine.Final)
    (pcs : List Lantern.Reference.Address) : Prop :=
  ∃ trace : List Lantern.Proofs.ARM64.Contract.Event,
    Lantern.Proofs.ARM64.Contract.DWalk e.prog e.mkEvent 0 e.state f trace ∧
    pcs = trace.map Lantern.Proofs.ARM64.Contract.Event.pc

theorem controlTrace : Lantern.Reference.CanBuilderCoverBid.ControlTrace machine controlExecution := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ entry₁ entry₂ admitted₁ admitted₂ same inputs
  rintro ⟨tr₁, run₁, rfl⟩ ⟨tr₂, run₂, rfl⟩
  apply Lantern.Proofs.ARM64.lantern_can_builder_cover_bid.pcTrace_eq e₁ e₂ m₁ m₂ a.toArgs
    (Lantern.Reference.CanBuilderCoverBid.abiEntry_footprint entry₁)
    (Lantern.Reference.CanBuilderCoverBid.abiEntry_footprint entry₂)
    admitted₁.1 admitted₂.1 same.1 same.2 _ run₁ run₂
  apply Lantern.Reference.CanBuilderCoverBid.publicInputsAgree
    (Lantern.Reference.CanBuilderCoverBid.abiEntry_footprint entry₁)
  intro p hp
  exact inputs p (Lantern.Reference.CanBuilderCoverBid.footprint_readable entry₁ hp.inFootprint) (fun h => h hp)

theorem nonVacuity : ∃ e m a, abiSpec.entry m a ∧ machine.admissible e m a := by
  obtain ⟨e, m, a, h, ha, hstate⟩ := Lantern.Proofs.ARM64.lantern_can_builder_cover_bid.fullWitness
  exact ⟨e, m, a, h, ha, hstate⟩

end Lantern.ARM64.lantern_can_builder_cover_bid
