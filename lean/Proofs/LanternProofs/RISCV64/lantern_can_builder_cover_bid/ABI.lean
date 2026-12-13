import LanternProofs.RISCV64.lantern_can_builder_cover_bid.Equal
import LanternProofs.RISCV64.lantern_can_builder_cover_bid.Witness

namespace Lantern.RISCV64.lantern_can_builder_cover_bid

open Lantern.Reference.CanBuilderCoverBid (AbiArgs abiSpec abiMachine)

abbrev machine : Lantern.Contract.Machine AbiArgs :=
  abiMachine Lantern.Proofs.RISCV64.lantern_can_builder_cover_bid.machine
    (fun e p => e.canRead p 1 = true)

abbrev stepBound (m : Lantern.Reference.Memory) (a : AbiArgs) : Nat :=
  Lantern.Proofs.RISCV64.lantern_can_builder_cover_bid.stepBound m a.toArgs

theorem equal : abiSpec.Equal .riscv64 stepBound machine :=
  Lantern.Reference.CanBuilderCoverBid.abiEqual _
    Lantern.Proofs.RISCV64.lantern_can_builder_cover_bid.equal

theorem publicTrace : abiSpec.PublicTrace machine :=
  Lantern.Reference.CanBuilderCoverBid.abiPublicTrace _
    Lantern.Proofs.RISCV64.lantern_can_builder_cover_bid.publicTrace

theorem nonVacuity : ∃ e m a, abiSpec.entry m a ∧ machine.admissible e m a := by
  obtain ⟨e, m, a, h, ha, hstate⟩ := Lantern.Proofs.RISCV64.lantern_can_builder_cover_bid.fullWitness
  exact ⟨e, m, a, h, ha, hstate⟩

end Lantern.RISCV64.lantern_can_builder_cover_bid
