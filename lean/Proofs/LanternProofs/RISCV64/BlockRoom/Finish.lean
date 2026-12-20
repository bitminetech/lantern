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

theorem blockFinish (_ha : admitted e m a) (_he : Entry m a) :
    ∀ {s}, (backend e m a).finish s →
    ∃ t, (backend e m a).succeed t ∧ (backend e m a).segment s t (ticksFinish .riscv64) := by
  intro s  hs
  let s720 := s.cpu
  let u720 := s.sail
  obtain ⟨h720,mem⟩ := hs
  obtain ⟨u856,s856,h856,p720,k720,m720⟩ := jumpStep h720 (by decide) (by decide) (jump (136)) (tailWide (by decide) (by decide)) (decode720 _ _ h720.ready.board)
    (ProduceInSlashing.retireJump _ _ h720.ready.agree h720.ready.board (136) (by decide) (h720.ready.even (by decide) (by decide))) 856 rfl (by
      change (({s720 with pc := s720.pc + (136 : Addr)} : CPU)) = _
      rw [h720.ready.pc,BitVec.add_assoc];rfl) rfl
  exact ⟨⟨u856,s856⟩,⟨h856,
      (m720).trans mem⟩,
    p720⟩

end Lantern.Proofs.RISCV64.BlockRoom
