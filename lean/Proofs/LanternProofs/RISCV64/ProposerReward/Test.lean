import LanternProofs.RISCV64.ProposerReward.Invoke

noncomputable section
namespace Lantern.Proofs.RISCV64.ProposerReward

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

open Lantern.Reference.GetProposerReward

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000

set_option maxRecDepth 120000
set_option linter.unusedSimpArgs false

open _root_.Lantern.Proofs.RISCV64.BaseReward (access0_of_mod2_local sail_update_even retire_store_8_expanded signExtend_auipc_shift
  read64Mem_congr read64Mem_store64Mem apart_of_not_both_within apart_zero_of_mod8 addr_add_nat pc_step
  cpuPut_reg_ne cpuPut_reg_eq lp64d_preserved_ne mask1_eq_of_even canReadSpan_of ramWindow_of_canRead8
  byteIn Saved)
open _root_.Lantern.RISCV64.lantern_get_total_active_balance (isRet isCall SailDWalk iAuipc iJalr)

variable {e d : Env} {m n : Lantern.Reference.Memory} {a : Args}
    {l : Site} {s t f g : CPU} {u w z : SailMachine}

open _root_.Lantern.Proofs.RISCV64.BaseReward (visible span8 readsAt activeReadsEq mem_stackUse_le_of_foldl agreed)

open BalanceCall (Inputs inputs status)

open GetTotalActiveBalance (validatorsOffset validatorsCountOffset validatorsPartOffset)

theorem Ready.act {off : Nat} (rd : Ready e a l u s off) (h : Layout e a l) (v : Valid e m a) :
    Active e l u s := active h v rd.board rd.view rd.code

theorem putStep {off n pc : Nat} {i : instruction} (h : Layout e a l) (v : Valid e m a)
    (ready : Ready e a l u s off) (atPc : At l off n i) (ret : Retires e n i u s)
    (r : Reg) (x : Addr) (ds : List DataAccess)
    (free : r = 1#5 ∨ r = 5#5 ∨ r = 6#5 ∨ r = 7#5 ∨ r = 10#5 ∨ r = 11#5 ∨
      r = 12#5 ∨ r = 13#5 ∨ r = 17#5 ∨ r = 28#5 ∨ r = 2#5)
    (nz : r ≠ 0#5) (ns : r ≠ 2#5)
    (nc : isCall i = false) (nr : isRet i = false)
    (step : cpuStep s i = cpuPut (cpuAdvance s n) r x)
    (ev : mkEvent s i = ⟨s.pc,s.reg 2#5,ds,none⟩) (next : off + n = pc) :
    ∃ w t, Ready e a l w t pc ∧
      Segment e u s w t [⟨e.base + addr off,frame e a,ds,none⟩] ∧ t.mem = s.mem ∧
      t.reg r = x ∧ ∀ j, j ≠ 0#5 → j ≠ r → t.reg j = s.reg j := by
  obtain ⟨w,run,b,ag⟩ := execute (ready.act h v) ready.pc atPc ret
  have one := Segment.one (e := e) nc nr run (s := s) rfl ag
  rw [step,ev,ready.pc,ready.stack] at one
  rw [step] at ag
  let t := cpuPut (cpuAdvance s n) r x
  have keep : ∀ j, j ≠ 0#5 → j ≠ r → t.reg j = s.reg j :=
    fun _ zero ne => cpuPut_reg_ne (cpuAdvance s n) zero ne x
  refine ⟨w,t,⟨b,ag,?_,(keep _ (by decide) (Ne.symm ns)).trans ready.stack,
    regKept free ready.saved keep,?_⟩,one,?_,cpuPut_reg_eq _ nz x,keep⟩
  · rw [show t.pc = (cpuAdvance s n).pc by unfold t;rw [cpuPut_pc]]
    change s.pc + addr n = _
    rw [ready.pc,pc_step,next]
  · unfold Loaded t;rw [cpuPut_mem];exact ready.code
  · unfold t;rw [cpuPut_mem];rfl

def branchPC (_l : Site) (m : Memory) (a : Args) := if good m a then 18 else 34
variable {u0 : SailMachine} {s0 : CPU}

theorem testStatus (h : Layout e a l) (v : Valid e m a)
    (ready : Ready e a l u0 s0 16) (r : Resume e m a s0) :
    ∃ u1 s1, Segment e u0 s0 u1 s1 [⟨e.base + 16#64,frame e a,[],none⟩] ∧
      Ready e a l u1 s1 (branchPC l m a) ∧ Resume e m a s1 := by
  obtain ⟨b0,a0,pc0,sp0,save0,ld0⟩ := ready
  have H := active h v b0 a0 ld0
  have even : s0.pc.toNat % 2 = 0 := by
    rw [pc0]; have := H.aligned;bv_omega
  have ret := retire_e909 H even
  obtain ⟨u1,hs,b1,a1⟩ := execute H pc0 (at16 l) ret
  obtain ⟨s1,eq⟩ : ∃ x, x = cpuStep s0 (ope909) := ⟨_,rfl⟩
  rw [← eq] at a1
  have ev : mkEvent s0 (ope909) = ⟨e.base+16#64,frame e a,[],none⟩ := by
    suffices mkEvent s0 (ope909) = ⟨s0.pc,s0.reg 2#5,[],none⟩ by rw [this,pc0,sp0]
    rfl
  have p := Segment.one (e := e) (i := ope909) (s := s0)
    (by rfl)
    (by rfl) hs eq a1
  rw [ev] at p
  have reg : ∀ x, s1.reg x = s0.reg x := by intro x;rw [eq];rfl
  have mem : s1.mem = s0.mem := by rw [eq];rfl
  have iff : s0.reg 10#5 = 0#64 ↔ good m a := by
    unfold good;rw [← r.status]
    exact ⟨by intro h;rw [h];rfl,fun h => BitVec.eq_of_toNat_eq h⟩
  have pc1 : s1.pc = e.base + addr (branchPC l m a) := by
    have jump : s1.pc = if s0.reg 10#5 ≠ 0#64 then s0.pc + addr (34 - 16) else s0.pc + 2#64 := by
      rw [eq];rfl
    rw [jump,pc0];unfold branchPC
    by_cases ok : good m a
    · rw [ite_eq_left ok,ite_eq_right (fun no => no (iff.mpr ok)),BitVec.add_assoc];rfl
    · rw [ite_eq_right ok,ite_eq_left (mt iff.mp ok),BitVec.add_assoc]
      rfl
  refine ⟨_,_,p,⟨b1,a1,pc1,(reg _).trans sp0,fun x hx ne => (reg _).trans (save0 x hx ne),?_⟩,
    ?_,?_,?_,?_,?_⟩
  · unfold Loaded;rw [mem];exact ld0
  · unfold Outside;rw [mem];exact r.outside
  · rw [mem]; exact r.out
  · rw [mem]; exact r.caller
  · rw [reg]; exact r.status
  · rw [mem]; exact r.result

end Lantern.Proofs.RISCV64.ProposerReward
