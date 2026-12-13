import LanternProofs.X86_64.lantern_can_builder_cover_bid.Equal

namespace Lantern.X86_64.lantern_can_builder_cover_bid

open Lantern.Reference.CanBuilderCoverBid (AbiArgs abiSpec abiMachine)

open Lantern.Proofs.X86_64.lantern_can_builder_cover_bid (nonintegerState linkedCallInstruction)

abbrev machine : Lantern.Contract.Machine AbiArgs :=
  abiMachine Lantern.Proofs.X86_64.lantern_can_builder_cover_bid.machine
    (fun e p => e.authority.readable p)
    (fun e f => nonintegerState f = nonintegerState e.cpu)
    (fun e₁ e₂ => linkedCallInstruction e₁ = linkedCallInstruction e₂)

abbrev stepBound (m : Lantern.Reference.Memory) (a : AbiArgs) : Nat :=
  Lantern.Proofs.X86_64.lantern_can_builder_cover_bid.stepBound m a.toArgs

theorem equal : abiSpec.Equal .x86_64 stepBound machine := by
  apply Lantern.Reference.CanBuilderCoverBid.abiEqual _ _ _ Lantern.Proofs.X86_64.lantern_can_builder_cover_bid.equal
  intro e m a f run _entry admitted executed
  exact Lantern.Proofs.X86_64.lantern_can_builder_cover_bid.exec_preserves_nonintegerState e m a.toArgs admitted.1 executed

theorem publicTrace : abiSpec.PublicTrace machine :=
  Lantern.Reference.CanBuilderCoverBid.abiPublicTrace _ _ _
    Lantern.Proofs.X86_64.lantern_can_builder_cover_bid.publicTrace

private def controlExecution (e : machine.Env) (f : machine.Final)
    (pcs : List Lantern.Reference.Address) : Prop :=
  ∃ trace : List (BitVec 64 × X86.Instr),
    Lantern.Models.X86_64.Run e.fetch e.cpu trace f ∧
    Lantern.Proofs.X86_64.Contract.closes 0 trace = true ∧
    pcs = trace.map Prod.fst

theorem controlTrace : Lantern.Reference.CanBuilderCoverBid.ControlTrace machine controlExecution := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ entry₁ entry₂ admitted₁ admitted₂ same inputs
  rintro ⟨tr₁, run₁, close₁, rfl⟩ ⟨tr₂, run₂, close₂, rfl⟩
  apply Lantern.Proofs.X86_64.lantern_can_builder_cover_bid.pcTrace_eq e₁ e₂ m₁ m₂ a.toArgs
    (Lantern.Reference.CanBuilderCoverBid.abiEntry_footprint entry₁)
    (Lantern.Reference.CanBuilderCoverBid.abiEntry_footprint entry₂)
    admitted₁.1 admitted₂.1 same.1 same.2 _ run₁ run₂ close₁ close₂
  apply Lantern.Reference.CanBuilderCoverBid.publicInputsAgree
    (Lantern.Reference.CanBuilderCoverBid.abiEntry_footprint entry₁)
  intro p hp
  exact inputs p (Lantern.Reference.CanBuilderCoverBid.footprint_readable entry₁ hp.inFootprint) (fun h => h hp)

theorem nonVacuity : ∃ e m a, abiSpec.entry m a ∧ machine.admissible e m a := by
  obtain ⟨e, m, a, h, ha, hstate⟩ := Lantern.Proofs.X86_64.lantern_can_builder_cover_bid.fullWitness
  exact ⟨e, m, a, h, ha, hstate⟩

end Lantern.X86_64.lantern_can_builder_cover_bid
