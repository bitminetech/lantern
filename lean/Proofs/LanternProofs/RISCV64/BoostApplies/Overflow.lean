import LanternProofs.BoostApplies.Backend
import LanternProofs.RISCV64.BoostApplies.Frame

noncomputable section
namespace Lantern.Proofs.RISCV64.BoostApplies

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.BoostApplies
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)

variable {e : Env} {s t : Final} {m : Lantern.Reference.Memory} {a : Args}

theorem blockOverflow (_ha : admitted e m a) (_he : Entry m a) :
    ∀ {s}, (backend e m a).overflow s →
    ∃ t, (backend e m a).done .overflow t ∧ (backend e m a).segment s t (ticksOverflow .riscv64) ∧ (backend e m a).mem t = m := by
  intro s  hs
  let s172 := s.cpu
  let u172 := s.sail
  obtain ⟨h172,mem⟩ := hs
  obtain ⟨u176,s176,h176,p172,v172,k172,m172⟩ := writeReg h172 (by decide) (by decide) (addi 10 0 4) (wide172 _) (decode172 _ _ h172.ready.board)
    (lantern_store_size.retireAddi _ _ h172.ready.agree h172.ready.board _ _ _) rfl 10 (by decide) (addr 4) (rfl) rfl
  exact ⟨⟨u176,s176⟩,⟨h176,
      v172⟩,
    p172,
    (m172).trans mem⟩

end Lantern.Proofs.RISCV64.BoostApplies
