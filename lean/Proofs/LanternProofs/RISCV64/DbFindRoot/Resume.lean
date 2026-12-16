import LanternProofs.RISCV64.DbFindRoot.Enter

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

structure Ready (e : Env) (a : Args) (l : Site) (u : SailMachine) (s : CPU) (off : Nat) : Prop where
  board : ScalarBoard u
  view : StateAgrees e.canRead u s
  pc : s.pc = e.base + BitVec.ofNat 64 off
  stack : s.reg 2#5 = frame e a
  saved : Saved e s
  code : Loaded e l s


open Lantern.Reference (Memory)

def model (e : Env) (a : Args) (l : Site) :=
  child e l e.sail (cpuPut e.cpu 2#5 (frame e a))

theorem modelSP (e : Env) (a : Args) (l : Site) :
    (model e a l).cpu.reg 2 = frame e a :=
  cpuPut_reg_eq e.cpu (by decide) _

def body (e : Env) (l : Site) (m : Memory) (a : Args) :=
  DbFind.footprint (model e a l) m a

structure Resume (e : Env) (m : Memory) (a : Args) (t : CPU) : Prop where
  outside : ∀ q, ¬stack e q → ¬Writable a q → t.mem q = m q
  db : read64Mem t.mem (cell e a 0) = addr a.table
  out : read64Mem t.mem (cell e a 8) = addr a.out
  caller : read64Mem t.mem (cell e a 16) = e.cpu.reg 1#5
  result : HoldsU64 t.mem a.out (found m a)
  read : Inputs m t.mem a

theorem invoke (h : Layout e a l) (v : Valid e m a) (ent : Entry m a)
    (pre : Pre e a l u s) :
    ∃ w t, Ready e a l w t 16 ∧ Resume e m a t ∧
      ∀ z f ys, Walk e.canRead w t z f ys →
        Walk e.canRead e.sail e.cpu z f (firstTrace e a l ++ body e l m a ++ ys) := by
  have inp := inputEq v ent pre
  let c := child e l u s
  obtain ⟨r⟩ := DbFind.replay c s.mem a (enter h v pre) (inp.child ent)
  let t := r.final.cpu
  have unch (q) (nw : ¬Writable a q) : t.mem q = s.mem q := r.frame q nw
  have outer (q) (ns : ¬stack e q) (nw : ¬Writable a q) : t.mem q = m q :=
    (unch q nw).trans ((pre.outside q ns).trans (v.memory q))
  have same (j : Nat) (hj : j+8 ≤ own a) :
      read64Mem t.mem (cell e a j) = read64Mem s.mem (cell e a j) := by
    apply read64Mem_congr
    intro i hi
    exact unch _ (v.stackApart _ (cellIn v j hj _ (byteIn (cellWin v j hj) hi))).2.2
  have tr : body e l m a = DbFind.footprint c s.mem a :=
    DbFind.sameLogAt ent.toEntry rfl ((modelSP e a l).trans pre.stack.symm) (fun p hp _ => inp p hp)
  have saved := r.returnAbi.1.2
  refine ⟨r.final.sail,t,⟨r.board,r.agreement,r.returnAbi.1.1.trans pre.ra,
    (saved 2 (by decide)).trans pre.stack,fun k hk nk => (saved k hk).trans (pre.saved k hk nk),?_⟩,
    ⟨outer,(same 0 (by unfold own;decide)).trans pre.db,(same 8 (by unfold own;decide)).trans pre.out,
     (same 16 (by unfold own;decide)).trans pre.caller,?_,?_⟩,?_⟩
  · apply reloadText h v
    intro q im
    exact (outer q (fun st => (v.stackApart q st).1 im) (fun wr => v.dataApart q wr im)).trans (v.memory q).symm
  · rw [inp.same ent]
    exact r.written.2
  · exact fun q rd => (outer q (fun st => (v.stackApart q st).2.1 (.inl rd)) (ent.apart rd)).symm
  · intro z f ys tail
    rw [tr,List.append_assoc]
    exact pre.lift r.walk tail

end Lantern.Proofs.RISCV64.DbFindRoot
