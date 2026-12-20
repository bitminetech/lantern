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

theorem blockAuthorTest (ha : admitted e m a) (he : Entry m a) :
    ∀ {s i n}, i+n+1 = a.nodes → (backend e m a).authorTest i n s →
    ∃ t, (if proposer m (node a i) = proposer m a.parent then (backend e m a).slotTest i n t else (backend e m a).nextB i n t) ∧ (backend e m a).segment s t (ticksAuthorTest a i .riscv64) := by
  intro s i n hi hs
  let s116 := s.cpu
  let u116 := s.sail
  obtain ⟨h116,arg0,arg1,arg2,arg3,arg4,arg5,mem⟩ := hs

  have smallNode (j : Nat) (hj : j < a.nodes) : node a j < cap := by
    have fit := (he.nodeWord hj (Or.inl rfl)).fits
    unfold Fits at fit;unfold cap;omega
  have smallParent : a.parent < cap := by
    obtain ⟨j,hj,r⟩ := he.live
    rw [r];exact smallNode j hj
  obtain ⟨u120,s120,h120,p116,v116,k116,m116⟩ := loadInput ha he h116 (by decide) (by decide) 17 15 72 (by decide) (wide116 _) (decode116 _ _ h116.ready.board)
    (he.nodeWord (by omega) (Or.inr (Or.inl rfl))) (by rw [arg4];exact addrPlus _ 72) (proposer m (node a i)) (rfl)
  have hx : proposer m (node a i) < cap := SeenSize.u64At_lt ..
  have hy : proposer m a.parent < cap := SeenSize.u64At_lt ..
  have hh : addr (proposer m (node a i)) = addr (proposer m a.parent) ↔ proposer m (node a i) = proposer m a.parent := by
    rw [← BitVec.toNat_inj,addrNat hx,addrNat hy]
  by_cases ok : proposer m (node a i) = proposer m a.parent
  · simp only [ite_eq_left ok]
    have same : addr (proposer m (node a i)) = addr (proposer m a.parent) := hh.mpr ok
    obtain ⟨u124,s124,h124,p120,k120,m120⟩ := jumpStep h120 (by decide) (by decide) (br 17 14 12 .BNE) (wide120 _) (decode120 _ _ h120.ready.board)
      (lantern_store_size.retireBne _ _ h120.ready.agree h120.ready.board 17 14 (12) (by decide) (h120.ready.even (by decide) (by decide))) 124 rfl (by
        change (if decide (s120.reg 17 ≠ s120.reg 14) then ({s120 with pc := s120.pc + (12 : Addr)} : CPU) else cpuAdvance s120 4) = _
        simp only [decide_eq_false (show ¬s120.reg 17 ≠ s120.reg 14 by rw [v116,((k116 14 (by decide)).trans arg3)];simp [same]),ite_true,ite_false,Bool.false_eq_true]
        have nxt : s120.pc + 4#64 = e.base + addr 124 := advanceAt h120.ready.pc 4
        unfold cpuAdvance;rw [nxt]) rfl
    exact ⟨⟨u124,s124⟩,⟨h124,
        ((k120 11).trans ((k116 11 (by decide)).trans arg0)),
        ((k120 12).trans ((k116 12 (by decide)).trans arg1)),
        ((k120 13).trans ((k116 13 (by decide)).trans arg2)),
        ((k120 14).trans ((k116 14 (by decide)).trans arg3)),
        ((k120 15).trans ((k116 15 (by decide)).trans arg4)),
        ((k120 16).trans ((k116 16 (by decide)).trans arg5)),
        ((m120.trans m116)).trans mem⟩,
      (p116.join p120)⟩
  · simp only [ite_eq_right ok]
    have same : ¬ addr (proposer m (node a i)) = addr (proposer m a.parent) := fun eq => ok (hh.mp eq)
    obtain ⟨u132,s132,h132,p120,k120,m120⟩ := jumpStep h120 (by decide) (by decide) (br 17 14 12 .BNE) (wide120 _) (decode120 _ _ h120.ready.board)
      (lantern_store_size.retireBne _ _ h120.ready.agree h120.ready.board 17 14 (12) (by decide) (h120.ready.even (by decide) (by decide))) 132 rfl (by
        change (if decide (s120.reg 17 ≠ s120.reg 14) then ({s120 with pc := s120.pc + (12 : Addr)} : CPU) else cpuAdvance s120 4) = _
        simp only [decide_eq_true (show s120.reg 17 ≠ s120.reg 14 by rw [v116,((k116 14 (by decide)).trans arg3)];simp [same]),ite_true,ite_false,Bool.false_eq_true]
        rw [h120.ready.pc,BitVec.add_assoc];rfl) rfl
    exact ⟨⟨u132,s132⟩,⟨h132,
        ((k120 11).trans ((k116 11 (by decide)).trans arg0)),
        ((k120 12).trans ((k116 12 (by decide)).trans arg1)),
        ((k120 13).trans ((k116 13 (by decide)).trans arg2)),
        ((k120 14).trans ((k116 14 (by decide)).trans arg3)),
        ((k120 15).trans ((k116 15 (by decide)).trans arg4)),
        ((k120 16).trans ((k116 16 (by decide)).trans arg5)),
        ((m120.trans m116)).trans mem⟩,
      (p116.join p120)⟩

end Lantern.Proofs.RISCV64.BoostApplies
