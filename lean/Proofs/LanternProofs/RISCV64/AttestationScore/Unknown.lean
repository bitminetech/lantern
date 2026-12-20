import LanternProofs.AttestationScore.Backend
import LanternProofs.RISCV64.AttestationScore.Frame

noncomputable section
namespace Lantern.Proofs.RISCV64.AttestationScore

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.AttestationScore
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)

variable {e : Env} {s t : Final} {m : Lantern.Reference.Memory} {a : Args}

theorem blockUnknown (_ha : admitted e m a) (_he : Entry m a) :
    ∀ {s}, (backend e m a).unknown s →
    ∃ t, (backend e m a).done (.unknown) t ∧ (backend e m a).segment s t (ticksUnknown .riscv64) ∧ (backend e m a).mem t = m := by
  intro s   hs
  let s284 := s.cpu
  let u284 := s.sail
  obtain ⟨h284,mem⟩ := hs
  obtain ⟨u288,s288,h288,p284,v284,k284,m284⟩ := writeReg h284 (by decide) (by decide) (addi 10 0 33) (wide284 _) (decode284 _ _ h284.ready.board)
    (lantern_store_size.retireAddi _ _ h284.ready.agree h284.ready.board _ _ _) rfl 10 (by decide) (addr 33) (rfl) rfl
  exact ⟨⟨u288,s288⟩,⟨h288,
      v284⟩,
    p284,
    (m284).trans mem⟩

end Lantern.Proofs.RISCV64.AttestationScore
