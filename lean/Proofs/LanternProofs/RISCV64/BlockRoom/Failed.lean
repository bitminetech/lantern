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

theorem blockFailed (_ha : admitted e m a) (_he : Entry m a) :
    ∀ {s}, (backend e m a).failed s →
    ∃ t, (backend e m a).done 1 t ∧ (backend e m a).segment s t (ticksFailed .riscv64) ∧ (backend e m a).mem t = m := by
  intro s  hs
  let s864 := s.cpu
  let u864 := s.sail
  obtain ⟨h864,mem⟩ := hs
  obtain ⟨u868,s868,h868,p864,v864,k864,m864⟩ := writeReg h864 (by decide) (by decide) (addi 10 0 1) (tailWide (by decide) (by decide)) (decode864 _ _ h864.ready.board)
    (lantern_store_size.retireAddi _ _ h864.ready.agree h864.ready.board _ _ _) rfl 10 (by decide) (addr 1) (rfl) rfl
  exact ⟨⟨u868,s868⟩,⟨h868,
      v864⟩,
    p864, (m864).trans mem⟩

end Lantern.Proofs.RISCV64.BlockRoom
