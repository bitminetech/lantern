import LanternProofs.RISCV64.DbFindRoot.Load

noncomputable section
namespace Lantern.Proofs.RISCV64.DbFindRoot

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

open Lantern.Reference.DbFindRoot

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

open Lantern.Reference (Memory)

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


def branchPC (m : Memory) (a : Args) := if found m a = missing then 36 else 28

theorem test (h : Layout e a l) (v : Valid e m a) (ent : Entry m a)
    (ready : Ready e a l u s 24) (x : s.reg 10#5 = addr (found m a))
    (y : s.reg 5#5 = addr missing) :
    ∃ w t, Segment e u s w t [⟨e.base + 24#64,frame e a,[],none⟩] ∧
      Ready e a l w t (branchPC m a) ∧ t.mem = s.mem ∧ t.reg 10#5 = addr (found m a) := by
  have H := ready.act h v
  have even : s.pc.toNat % 2 = 0 := by rw [ready.pc]; have := H.aligned; bv_omega
  obtain ⟨w,hs,b,ag⟩ := execute H ready.pc (at24 l) (retire_00550663 H even)
  obtain ⟨t,eq⟩ : ∃ t, t = cpuStep s op00550663 := ⟨_,rfl⟩
  rw [← eq] at ag
  have ev : mkEvent s op00550663 = ⟨s.pc,s.reg 2#5,[],none⟩ := rfl
  have p := Segment.one (e:=e) (i:=op00550663) (s:=s) rfl rfl hs eq ag
  rw [ev,ready.pc,ready.stack] at p
  have step : t = if s.reg 10#5 = s.reg 5#5 then {s with pc := s.pc + 12#64} else cpuAdvance s 4 := eq
  have iff : s.reg 10#5 = s.reg 5#5 ↔ found m a = missing := by
    rw [x,y]
    refine ⟨fun h => ?_,fun h => by rw [h]⟩
    have hn := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt ent.foundLt] at hn
    exact hn
  have reg (k) : t.reg k = s.reg k := by rw [step];split <;> rfl
  have mem : t.mem = s.mem := by rw [step];split <;> rfl
  refine ⟨w,t,p,⟨b,ag,?_,(reg _).trans ready.stack,fun x hx ne => (reg _).trans (ready.saved x hx ne),?_⟩,
    mem,(reg _).trans x⟩
  · unfold branchPC
    rw [step];split
    · rename_i hh; rw [ite_eq_left (iff.mp hh)];change s.pc + 12#64 = _;rw [ready.pc,BitVec.add_assoc];rfl
    · rename_i hh; rw [ite_eq_right (mt iff.mpr hh)];change s.pc + 4#64 = _;rw [ready.pc,BitVec.add_assoc];rfl
  · unfold Loaded;rw [mem];exact ready.code

end Lantern.Proofs.RISCV64.DbFindRoot
