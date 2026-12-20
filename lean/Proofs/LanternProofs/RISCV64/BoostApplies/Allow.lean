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

theorem blockAllow (ha : admitted e m a) (he : Entry m a) :
    ∀ {s}, (backend e m a).allow s →
    ∃ t, (backend e m a).done .applyBoost t ∧ (backend e m a).segment s t (ticksAllow a .riscv64) ∧ HoldsU64 ((backend e m a).mem t) a.out 1 ∧ (∀ q, ¬Writable a q → (backend e m a).mem t q = m q) := by
  intro s  hs
  let s144 := s.cpu
  let u144 := s.sail
  obtain ⟨h144,arg0,mem⟩ := hs
  obtain ⟨u148,s148,h148,p144,v144,k144,m144⟩ := writeReg h144 (by decide) (by decide) (addi 17 0 1) (wide144 _) (decode144 _ _ h144.ready.board)
    (lantern_store_size.retireAddi _ _ h144.ready.agree h144.ready.board _ _ _) rfl 17 (by decide) (addr 1) (rfl) rfl
  obtain ⟨u152,s152,h152,p148,k148,wr⟩ := storeData ha h148 (by decide) (by decide) 17 13 0 (wide148 _) (decode148 _ _ h148.ready.board) he.outWord (by rw [((k144 13 (by decide)).trans arg0)];exact BitVec.add_zero _) 1 (by decide) v144
  obtain ⟨u156,s156,h156,p152,v152,k152,m152⟩ := writeReg h152 (by decide) (by decide) (addi 10 0 0) (wide152 _) (decode152 _ _ h152.ready.board)
    (lantern_store_size.retireAddi _ _ h152.ready.agree h152.ready.board _ _ _) rfl 10 (by decide) (addr 0) (rfl) rfl
  exact ⟨⟨u156,s156⟩,⟨h156,
      v152⟩,
    (p144.join (p148.join p152)),
    (by rw [← m152] at wr;exact wr),h156.memory⟩

end Lantern.Proofs.RISCV64.BoostApplies
