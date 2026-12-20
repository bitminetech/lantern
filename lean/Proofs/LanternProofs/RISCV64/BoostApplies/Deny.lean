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

theorem blockDeny (ha : admitted e m a) (he : Entry m a) :
    ∀ {s}, (backend e m a).deny s →
    ∃ t, (backend e m a).done .suppress t ∧ (backend e m a).segment s t (ticksDeny a .riscv64) ∧ HoldsU64 ((backend e m a).mem t) a.out 0 ∧ (∀ q, ¬Writable a q → (backend e m a).mem t q = m q) := by
  intro s  hs
  let s160 := s.cpu
  let u160 := s.sail
  obtain ⟨h160,arg0,mem⟩ := hs
  obtain ⟨u164,s164,h164,p160,v160,k160,m160⟩ := writeReg h160 (by decide) (by decide) (addi 10 0 0) (wide160 _) (decode160 _ _ h160.ready.board)
    (lantern_store_size.retireAddi _ _ h160.ready.agree h160.ready.board _ _ _) rfl 10 (by decide) (addr 0) (rfl) rfl
  obtain ⟨u168,s168,h168,p164,k164,wr⟩ := storeData ha h164 (by decide) (by decide) 10 13 0 (wide164 _) (decode164 _ _ h164.ready.board) he.outWord (by rw [((k160 13 (by decide)).trans arg0)];exact BitVec.add_zero _) 0 (by decide) v160
  exact ⟨⟨u168,s168⟩,⟨h168,
      ((k164 10).trans v160)⟩,
    (p160.join p164),
    wr,h168.memory⟩

end Lantern.Proofs.RISCV64.BoostApplies
