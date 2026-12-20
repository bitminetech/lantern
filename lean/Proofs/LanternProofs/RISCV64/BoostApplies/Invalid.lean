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

theorem blockInvalid (_ha : admitted e m a) (_he : Entry m a) :
    ∀ {s}, (backend e m a).invalid s →
    ∃ t, (backend e m a).done .invalidIndex t ∧ (backend e m a).segment s t (ticksInvalid .riscv64) ∧ (backend e m a).mem t = m := by
  intro s  hs
  let s180 := s.cpu
  let u180 := s.sail
  obtain ⟨h180,mem⟩ := hs
  obtain ⟨u184,s184,h184,p180,v180,k180,m180⟩ := writeReg h180 (by decide) (by decide) (addi 10 0 31) (wide180 _) (decode180 _ _ h180.ready.board)
    (lantern_store_size.retireAddi _ _ h180.ready.agree h180.ready.board _ _ _) rfl 10 (by decide) (addr 31) (rfl) rfl
  exact ⟨⟨u184,s184⟩,⟨h184,
      v180⟩,
    p180,
    (m180).trans mem⟩

end Lantern.Proofs.RISCV64.BoostApplies
