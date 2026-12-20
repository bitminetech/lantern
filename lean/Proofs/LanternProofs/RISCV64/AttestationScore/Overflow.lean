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

theorem blockOverflow (_ha : admitted e m a) (_he : Entry m a) :
    ∀ {s}, (backend e m a).overflow s →
    ∃ t, (backend e m a).done (.overflow) t ∧ (backend e m a).segment s t (ticksOverflow .riscv64) ∧ (backend e m a).mem t = m := by
  intro s   hs
  let s276 := s.cpu
  let u276 := s.sail
  obtain ⟨h276,mem⟩ := hs
  obtain ⟨u280,s280,h280,p276,v276,k276,m276⟩ := writeReg h276 (by decide) (by decide) (addi 10 0 4) (wide276 _) (decode276 _ _ h276.ready.board)
    (lantern_store_size.retireAddi _ _ h276.ready.agree h276.ready.board _ _ _) rfl 10 (by decide) (addr 4) (rfl) rfl
  exact ⟨⟨u280,s280⟩,⟨h280,
      v276⟩,
    p276,
    (m276).trans mem⟩

end Lantern.Proofs.RISCV64.AttestationScore
