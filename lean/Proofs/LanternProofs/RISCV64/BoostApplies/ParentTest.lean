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

theorem blockParentTest (_ha : admitted e m a) (he : Entry m a) :
    ∀ {s i n}, i+n+1 = a.nodes → (backend e m a).parentTest i n s →
    ∃ t, (if node a i = a.parent then (backend e m a).nextB i n t else (backend e m a).timeTest i n t) ∧ (backend e m a).segment s t (ticksParentTest .riscv64) := by
  intro s i n hi hs
  let s100 := s.cpu
  let u100 := s.sail
  obtain ⟨h100,arg0,arg1,arg2,arg3,arg4,arg5,mem⟩ := hs

  have smallNode (j : Nat) (hj : j < a.nodes) : node a j < cap := by
    have fit := (he.nodeWord hj (Or.inl rfl)).fits
    unfold Fits at fit;unfold cap;omega
  have smallParent : a.parent < cap := by
    obtain ⟨j,hj,r⟩ := he.live
    rw [r];exact smallNode j hj

  have hx : node a i < cap := smallNode i (by omega)
  have hy : a.parent < cap := smallParent
  have hh : addr (node a i) = addr (a.parent) ↔ node a i = a.parent := by
    rw [← BitVec.toNat_inj,addrNat hx,addrNat hy]
  by_cases ok : node a i = a.parent
  · simp only [ite_eq_left ok]
    have same : addr (node a i) = addr (a.parent) := hh.mpr ok
    obtain ⟨u132,s132,h132,p100,k100,m100⟩ := jumpStep h100 (by decide) (by decide) (br 15 11 32 .BEQ) (wide100 _) (decode100 _ _ h100.ready.board)
      (ProduceInSlashing.retireBeq _ _ h100.ready.agree h100.ready.board 15 11 (32) (by decide) (h100.ready.even (by decide) (by decide))) 132 rfl (by
        change (if decide (s100.reg 15 = s100.reg 11) then ({s100 with pc := s100.pc + (32 : Addr)} : CPU) else cpuAdvance s100 4) = _
        simp only [decide_eq_true (show s100.reg 15 = s100.reg 11 by rw [arg4,arg0];simp [same]),ite_true,ite_false,Bool.false_eq_true]
        rw [h100.ready.pc,BitVec.add_assoc];rfl) rfl
    exact ⟨⟨u132,s132⟩,⟨h132,
        ((k100 11).trans arg0),
        ((k100 12).trans arg1),
        ((k100 13).trans arg2),
        ((k100 14).trans arg3),
        ((k100 15).trans arg4),
        ((k100 16).trans arg5),
        (m100).trans mem⟩,
      p100⟩
  · simp only [ite_eq_right ok]
    have same : ¬ addr (node a i) = addr (a.parent) := fun eq => ok (hh.mp eq)
    obtain ⟨u104,s104,h104,p100,k100,m100⟩ := jumpStep h100 (by decide) (by decide) (br 15 11 32 .BEQ) (wide100 _) (decode100 _ _ h100.ready.board)
      (ProduceInSlashing.retireBeq _ _ h100.ready.agree h100.ready.board 15 11 (32) (by decide) (h100.ready.even (by decide) (by decide))) 104 rfl (by
        change (if decide (s100.reg 15 = s100.reg 11) then ({s100 with pc := s100.pc + (32 : Addr)} : CPU) else cpuAdvance s100 4) = _
        simp only [decide_eq_false (show ¬s100.reg 15 = s100.reg 11 by rw [arg4,arg0];simp [same]),ite_true,ite_false,Bool.false_eq_true]
        have nxt : s100.pc + 4#64 = e.base + addr 104 := advanceAt h100.ready.pc 4
        unfold cpuAdvance;rw [nxt]) rfl
    exact ⟨⟨u104,s104⟩,⟨h104,
        ((k100 11).trans arg0),
        ((k100 12).trans arg1),
        ((k100 13).trans arg2),
        ((k100 14).trans arg3),
        ((k100 15).trans arg4),
        ((k100 16).trans arg5),
        (m100).trans mem⟩,
      p100⟩

end Lantern.Proofs.RISCV64.BoostApplies
