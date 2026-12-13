import LanternProofs.X86_64.lantern_can_builder_cover_bid.Equal

namespace Lantern.X86_64.lantern_can_builder_cover_bid

open Lantern.Reference.CanBuilderCoverBid (AbiArgs abiSpec abiMachine)

abbrev machine : Lantern.Contract.Machine AbiArgs :=
  abiMachine Lantern.Proofs.X86_64.lantern_can_builder_cover_bid.machine
    (fun e p => e.authority.readable p)

abbrev stepBound (m : Lantern.Reference.Memory) (a : AbiArgs) : Nat :=
  Lantern.Proofs.X86_64.lantern_can_builder_cover_bid.stepBound m a.toArgs

theorem equal : abiSpec.Equal .x86_64 stepBound machine :=
  Lantern.Reference.CanBuilderCoverBid.abiEqual _
    Lantern.Proofs.X86_64.lantern_can_builder_cover_bid.equal

theorem publicTrace : abiSpec.PublicTrace machine :=
  Lantern.Reference.CanBuilderCoverBid.abiPublicTrace _
    Lantern.Proofs.X86_64.lantern_can_builder_cover_bid.publicTrace

theorem nonVacuity : ∃ e m a, abiSpec.entry m a ∧ machine.admissible e m a := by
  obtain ⟨e, m, a, h, ha, hstate⟩ := Lantern.Proofs.X86_64.lantern_can_builder_cover_bid.fullWitness
  exact ⟨e, m, a, h, ha, hstate⟩

end Lantern.X86_64.lantern_can_builder_cover_bid
