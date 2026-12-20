import LanternProofs.BlockRoom.Backend
import LanternProofs.RISCV64.BlockRoom.Frame

noncomputable section
namespace Lantern.Proofs.RISCV64.BlockRoom

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.BlockRoom
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)

variable {e : Env} {s t : Final} {m : Lantern.Reference.Memory} {a : Args}

theorem blockSucceed (_ha : admitted e m a) (_he : Entry m a) :
    ∀ {s}, (backend e m a).succeed s →
    ∃ t, (backend e m a).done 0 t ∧ (backend e m a).segment s t (ticksSucceed .riscv64) ∧ (backend e m a).mem t = m := by
  intro s  hs
  let s856 := s.cpu
  let u856 := s.sail
  obtain ⟨h856,mem⟩ := hs
  obtain ⟨u860,s860,h860,p856,v856,k856,m856⟩ := writeReg h856 (by decide) (by decide) (addi 10 0 0) (tailWide (by decide) (by decide)) (decode856 _ _ h856.ready.board)
    (lantern_store_size.retireAddi _ _ h856.ready.agree h856.ready.board _ _ _) rfl 10 (by decide) (addr 0) (rfl) rfl
  exact ⟨⟨u860,s860⟩,⟨h860,
      v856⟩,
    p856, (m856).trans mem⟩

end Lantern.Proofs.RISCV64.BlockRoom
