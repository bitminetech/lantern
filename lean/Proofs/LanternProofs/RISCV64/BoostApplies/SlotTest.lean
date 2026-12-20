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

theorem blockSlotTest (ha : admitted e m a) (he : Entry m a) :
    ∀ {s i n}, i+n+1 = a.nodes → (backend e m a).slotTest i n s →
    ∃ t, (if slot m (node a i) = slot m a.parent then (backend e m a).deny t else (backend e m a).nextB i n t) ∧ (backend e m a).segment s t (ticksSlotTest a i .riscv64) := by
  intro s i n hi hs
  let s124 := s.cpu
  let u124 := s.sail
  obtain ⟨h124,arg0,arg1,arg2,arg3,arg4,arg5,mem⟩ := hs

  have smallNode (j : Nat) (hj : j < a.nodes) : node a j < cap := by
    have fit := (he.nodeWord hj (Or.inl rfl)).fits
    unfold Fits at fit;unfold cap;omega
  have smallParent : a.parent < cap := by
    obtain ⟨j,hj,r⟩ := he.live
    rw [r];exact smallNode j hj
  obtain ⟨u128,s128,h128,p124,v124,k124,m124⟩ := loadInput ha he h124 (by decide) (by decide) 17 15 64 (by decide) (wide124 _) (decode124 _ _ h124.ready.board)
    (he.nodeWord (by omega) (Or.inl rfl)) (by rw [arg4];exact addrPlus _ 64) (slot m (node a i)) (rfl)
  have hx : slot m (node a i) < cap := SeenSize.u64At_lt ..
  have hy : slot m a.parent < cap := SeenSize.u64At_lt ..
  have hh : addr (slot m (node a i)) = addr (slot m a.parent) ↔ slot m (node a i) = slot m a.parent := by
    rw [← BitVec.toNat_inj,addrNat hx,addrNat hy]
  by_cases ok : slot m (node a i) = slot m a.parent
  · simp only [ite_eq_left ok]
    have same : addr (slot m (node a i)) = addr (slot m a.parent) := hh.mpr ok
    obtain ⟨u160,s160,h160,p128,k128,m128⟩ := jumpStep h128 (by decide) (by decide) (br 17 12 32 .BEQ) (wide128 _) (decode128 _ _ h128.ready.board)
      (ProduceInSlashing.retireBeq _ _ h128.ready.agree h128.ready.board 17 12 (32) (by decide) (h128.ready.even (by decide) (by decide))) 160 rfl (by
        change (if decide (s128.reg 17 = s128.reg 12) then ({s128 with pc := s128.pc + (32 : Addr)} : CPU) else cpuAdvance s128 4) = _
        simp only [decide_eq_true (show s128.reg 17 = s128.reg 12 by rw [v124,((k124 12 (by decide)).trans arg1)];simp [same]),ite_true,ite_false,Bool.false_eq_true]
        rw [h128.ready.pc,BitVec.add_assoc];rfl) rfl
    exact ⟨⟨u160,s160⟩,⟨h160,
        ((k128 13).trans ((k124 13 (by decide)).trans arg2)),
        ((m128.trans m124)).trans mem⟩,
      (p124.join p128)⟩
  · simp only [ite_eq_right ok]
    have same : ¬ addr (slot m (node a i)) = addr (slot m a.parent) := fun eq => ok (hh.mp eq)
    obtain ⟨u132,s132,h132,p128,k128,m128⟩ := jumpStep h128 (by decide) (by decide) (br 17 12 32 .BEQ) (wide128 _) (decode128 _ _ h128.ready.board)
      (ProduceInSlashing.retireBeq _ _ h128.ready.agree h128.ready.board 17 12 (32) (by decide) (h128.ready.even (by decide) (by decide))) 132 rfl (by
        change (if decide (s128.reg 17 = s128.reg 12) then ({s128 with pc := s128.pc + (32 : Addr)} : CPU) else cpuAdvance s128 4) = _
        simp only [decide_eq_false (show ¬s128.reg 17 = s128.reg 12 by rw [v124,((k124 12 (by decide)).trans arg1)];simp [same]),ite_true,ite_false,Bool.false_eq_true]
        have nxt : s128.pc + 4#64 = e.base + addr 132 := advanceAt h128.ready.pc 4
        unfold cpuAdvance;rw [nxt]) rfl
    exact ⟨⟨u132,s132⟩,⟨h132,
        ((k128 11).trans ((k124 11 (by decide)).trans arg0)),
        ((k128 12).trans ((k124 12 (by decide)).trans arg1)),
        ((k128 13).trans ((k124 13 (by decide)).trans arg2)),
        ((k128 14).trans ((k124 14 (by decide)).trans arg3)),
        ((k128 15).trans ((k124 15 (by decide)).trans arg4)),
        ((k128 16).trans ((k124 16 (by decide)).trans arg5)),
        ((m128.trans m124)).trans mem⟩,
      (p124.join p128)⟩

end Lantern.Proofs.RISCV64.BoostApplies
