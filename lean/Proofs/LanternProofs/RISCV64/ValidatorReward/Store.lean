import LanternProofs.RISCV64.ValidatorReward.Compute

noncomputable section
namespace Lantern.Proofs.RISCV64.ValidatorReward

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models
open Lantern.Models.RISCV64
open Lantern.Reference
open Lantern.Contract
open Lantern.Proofs.RISCV64
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.SailData.Mem

open Lantern.Reference.GetBaseReward

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000


set_option maxRecDepth 120000
set_option linter.unusedSimpArgs false

open _root_.Lantern.Proofs.RISCV64.BaseReward (access0_of_mod2_local sail_update_even retire_store_8_expanded signExtend_auipc_shift
  read64Mem_congr read64Mem_store64Mem apart_of_not_both_within apart_zero_of_mod8 addr_add_nat pc_step
  cpuPut_reg_ne cpuPut_reg_eq lp64d_preserved_ne mask1_eq_of_even canReadSpan_of ramWindow_of_canRead8
  byteIn Saved)
open _root_.Lantern.RISCV64.lantern_get_total_active_balance (isRet isCall SailDWalk iAuipc iJalr)
variable {e d viewer : Env} {m n : Lantern.Reference.Memory} {a : Args}
    {l : Site} {s t f g : CPU} {u w z : SailMachine}

open _root_.Lantern.Proofs.RISCV64.BaseReward (visible span8 readsAt activeReadsEq mem_stackUse_le_of_foldl agreed)

open BalanceCall (Inputs inputs status)

open GetTotalActiveBalance (validatorsOffset validatorsCountOffset validatorsPartOffset)

variable {s0 : CPU} {u0 : SailMachine}
def storeEv (e : Env) (a : Args) (l : Site) : List Event :=
  [⟨e.base + addr (off100 l),frame e a,[⟨true,addr a.out,8⟩],none⟩,⟨e.base + addr (off104 l),frame e a,[],none⟩]

set_option linter.constructorNameAsVariable false in
structure Post (e : Env) (m : Lantern.Reference.Memory) (a : Args) (s : CPU) : Prop where
  caller : read64Mem s.mem (cell e a (save a)) = e.cpu.reg 1#5
  outside : ∀ p, ¬Within a.out 8 p → ¬stack e p → s.mem p = m p
  result : result m a (s.reg 10#5).toNat s.mem

theorem storeResult (h : Layout e a l) (v : Valid e m a) (ent : Entry m a) {w : SailMachine} (r : RootDone e m a l w t)
    (ok : good m a) (ready : Ready e a l u0 s0 (off100 l)) (mem0 : s0.mem = t.mem)
    (dest : s0.reg 28#5 = addr a.out) (amt : (s0.reg 5#5).toNat = reward m a) :
    ∃ u s, Segment e u0 s0 u s (storeEv e a l) ∧ Ready e a l u s (off106 l) ∧ Post e m a s := by

  have dim := dims a
  have fitSave : save a + 8 ≤ own a := by unfold save;omega
  have H0 := ready.act h v
  obtain ⟨b0,a0,pc0,sp0,save0,ld0⟩ := ready
  obtain ⟨_,_,_,_,_,_,al8,fit,_⟩ := ent.balance
  have winOut : RAMWindow (s0.reg 28#5) 8 := by
    rw [dest]
    apply ramWindow_of_canRead8 e.canRead h.ram fit
    intro j hj
    refine (v.writePerm _ ?_).1
    change Within a.out 8 _
    unfold Within addr
    unfold Fits at fit
    rw [← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    omega
  have align : (s0.reg 28#5).toNat % 8 = 0 := by
    unfold Fits at fit
    rw [dest,addr,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : a.out < 2^64)]
    exact al8
  obtain ⟨u1,hs0,b1,a1⟩ := execute H0 pc0 (at100 l) (retire_005e3023 H0 winOut align)
  obtain ⟨s1,eq0⟩ : ∃ x, x = cpuStep s0 (i100 l) := ⟨_,rfl⟩
  rw [← eq0] at a1
  have event0 : mkEvent s0 (i100 l) = ⟨e.base + addr (off100 l),frame e a,[⟨true,addr a.out,8⟩],none⟩ := by
    change Event.mk s0.pc (s0.reg 2#5) [⟨true,s0.reg 28#5,8⟩] none = _
    rw [pc0,sp0,dest]
  have p0 := Segment.one (e := e) (i := (i100 l)) (s := s0) rfl rfl hs0 eq0 a1
  rw [event0] at p0
  have reg1 : ∀ x, s1.reg x = s0.reg x := by intro x;rw [eq0];rfl
  have save1 : Saved e s1 := by intro x hx nx;rw [reg1];exact save0 x hx nx
  have sp1 : s1.reg 2#5 = frame e a := by rw [reg1,sp0]
  have mem1 : s1.mem = store64Mem t.mem (addr a.out) (s0.reg 5#5) := by
    rw [eq0,← dest,← mem0]; rfl
  have pc1 : s1.pc = e.base + addr (off104 l) := by
    rw [eq0]
    change s0.pc + BitVec.ofNat 64 4 = _
    rw [pc0,BitVec.add_assoc] <;> (unfold off100 off104;cases l.k <;> cases l.preset <;> rfl)
  have kept (p : Addr) (np : ¬Within a.out 8 p) : s1.mem p = t.mem p := by
    rw [mem1]; exact store64Mem_outside _ _ _ fit _ np
  have ld1 : Loaded e l s1 := by
    apply reloadText h v
    intro p hp
    rw [kept p (fun hout => v.dataApart _ hout hp)]
    exact r.outside p (fun st => (v.stackApart p st).1 hp)

  have R1 : Ready e a l u1 s1 (off104 l) := ⟨b1,a1,pc1,sp1,save1,ld1⟩
  obtain ⟨u2,s2,R2,P1,M2,V2,K2⟩ := putStep (pc := off106 l) h v R1 (at104 l)
    (retire_4501 (R1.act h v))
    10#5 (0#64) [] (by decide) (by decide) (by decide) rfl rfl
    rfl rfl (by unfold off104 off106;cases l.k <;> cases l.preset <;> rfl)
  refine ⟨_,_,p0.join P1,R2,?_,?_,?_⟩
  · rw [M2,← r.caller]
    apply read64Mem_congr
    intro i hi
    exact kept _ (v.stackApart _ (cellIn v (save a) fitSave _ (byteIn (cellWin v (save a) fitSave) hi))).2.2
  · intro p np ns
    rw [M2,kept p np,r.outside p ns,v.memory]
  · rw [M2,mem1,V2]
    change GetBaseReward.code m a = Status.OK at ok
    change result m a Status.OK _
    with_reducible refine Lantern.Reference.GetBaseReward.finish (st := Status.OK) (f := store64Mem t.mem (addr a.out) (s0.reg 5#5)) ent (Eq.symm ok) ?_ ?_
    · exact fun no => (no rfl).elim
    intro _
    exact ⟨amt ▸ (s0.reg 5#5).isLt,(u64At_store64Mem _ _ _ fit).trans amt⟩

end Lantern.Proofs.RISCV64.ValidatorReward
