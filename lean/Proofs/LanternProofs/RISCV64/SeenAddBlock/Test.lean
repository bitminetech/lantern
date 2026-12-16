import LanternProofs.SeenAddBlockStores
import LanternProofs.RISCV64.SeenAddBlock.Resume

noncomputable section
namespace Lantern.Proofs.RISCV64.SeenAddBlock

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

open Lantern.Reference.SeenAddBlock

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


structure Cursor (e : Env) (a : Args) (l : Site) (u : SailMachine) (s : CPU) (off : Nat) : Prop where
  board : ScalarBoard u
  view : StateAgrees e.canRead u s
  pc : s.pc = e.base + BitVec.ofNat 64 off
  stack : s.reg 2#5 = frame e a
  saved : Saved e s
  code : Loaded e l s


open Lantern.Reference (Memory)

theorem Cursor.act {off : Nat} (rd : Cursor e a l u s off) (h : Layout e a l) (v : Valid e m a) :
    Active e l u s := active h v rd.board rd.view rd.code

theorem putStep {off n pc : Nat} {i : instruction} (h : Layout e a l) (v : Valid e m a)
    (ready : Cursor e a l u s off) (atPc : At l off n i) (ret : Retires e n i u s)
    (r : Reg) (x : Addr) (ds : List DataAccess)
    (free : r = 1#5 ∨ r = 5#5 ∨ r = 6#5 ∨ r = 7#5 ∨ r = 10#5 ∨ r = 11#5 ∨
      r = 12#5 ∨ r = 13#5 ∨ r = 17#5 ∨ r = 28#5 ∨ r = 2#5)
    (nz : r ≠ 0#5) (ns : r ≠ 2#5)
    (nc : isCall i = false) (nr : isRet i = false)
    (step : cpuStep s i = cpuPut (cpuAdvance s n) r x)
    (ev : mkEvent s i = ⟨s.pc,s.reg 2#5,ds,none⟩) (next : off + n = pc) :
    ∃ w t, Cursor e a l w t pc ∧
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



theorem Resume.cursor (r : Resume e m a l u s) : Cursor e a l u s 88 :=
  ⟨r.board,r.view,r.pc,r.stack,r.saved,r.code⟩

theorem jump {off n pc : Nat} {i : instruction} (h : Layout e a l) (v : Valid e m a)
    (c : Cursor e a l u s off) (atPc : At l off n i) (ret : Retires e n i u s)
    (nc : isCall i = false) (nr : isRet i = false)
    (step : cpuStep s i = {s with pc:=e.base+addr pc})
    (ev : mkEvent s i = ⟨s.pc,s.reg 2#5,[],none⟩) :
    ∃ w t, Cursor e a l w t pc ∧ Segment e u s w t [⟨e.base + addr off,frame e a,[],none⟩] ∧
      t.mem = s.mem ∧ ∀ j, t.reg j = s.reg j := by
  obtain ⟨w,run,b,ag⟩ := execute (c.act h v) c.pc atPc ret
  have one := Segment.one (e:=e) nc nr run (s:=s) rfl ag
  rw [step,ev,c.pc,c.stack] at one
  rw [step] at ag
  exact ⟨w,_,⟨b,ag,rfl,c.stack,fun j hj ne => c.saved j hj ne,c.code⟩,one,rfl,fun _ => rfl⟩

end Lantern.Proofs.RISCV64.SeenAddBlock
