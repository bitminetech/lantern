import LanternProofs.RISCV64.NodeEntryServing.Enter

noncomputable section
namespace Lantern.Proofs.RISCV64.NodeEntryServing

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

open Lantern.Reference.NodeEntryServing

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

structure Cursor (e : Env) (a : Args) (l : Site) (u : SailMachine) (s : CPU) (off : Nat) : Prop where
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

def body (e : Env) (l : Site) (m : Memory) (a : Args) (off : Nat) :=
  NodeServing.footprint (model e a l) m (query a off)

structure Slots (e : Env) (a : Args) (s : CPU) : Prop where
  table : read64Mem s.mem (cell e a 0) = addr a.table
  layout : read64Mem s.mem (cell e a 8) = addr a.layout
  entry : read64Mem s.mem (cell e a 16) = addr a.block
  out : read64Mem s.mem (cell e a 24) = addr a.out
  caller : read64Mem s.mem (cell e a 32) = e.cpu.reg 1#5

def Stable (e : Env) (a : Args) (s : CPU) :=
  ∀ q, ¬stack e q → ¬Within a.out 8 q → s.mem q = e.cpu.mem q

theorem invoke (h : Layout e a l) (v : Valid e m a) (ent : Entry m a)
    {off back : Nat} (key : off = 72 ∨ off = 216)
    (pre : Ready e a l off u s) (ra : s.reg 1 = e.base + addr back)
    (slots : Slots e a s) (keep : Saved e s) :
    ∃ w t, Cursor e a l w t back ∧ Slots e a t ∧ Stable e a t ∧
      HoldsU64 t.mem a.out (NodeServing.ref m (query a off)) ∧
      (t.reg 10).toNat = Status.OK ∧ NodeServing.SailWalk e.canRead u s w t (body e l m a off) := by
  have inp := inputEq v ent pre
  let c := child e l u s
  obtain ⟨r⟩ := NodeServing.replay c s.mem (query a off) (enter h v ent key pre) ((ent.transport inp).callee key)
  let t := r.final.cpu
  have unch (q) (nw : ¬Within a.out 8 q) : t.mem q = s.mem q := r.frame q nw
  have outer (q) (ns : ¬stack e q) (nw : ¬Within a.out 8 q) : t.mem q = e.cpu.mem q :=
    (unch q nw).trans (pre.outside q ns nw)
  have same (j : Nat) (hj : j+8 ≤ own a) :
      read64Mem t.mem (cell e a j) = read64Mem s.mem (cell e a j) := by
    apply read64Mem_congr
    intro i hi
    exact unch _ (v.stackApart _ (cellIn v j hj _ (byteIn (cellWin v j hj) hi))).2.2
  have tr : body e l m a off = NodeServing.footprint c s.mem (query a off) :=
    NodeServing.sameLogAt (ent.callee key) rfl ((modelSP e a l).trans pre.stack.symm) (fun p hp _ => inp p (readable key hp))
  have saved := r.returnAbi.1.2
  refine ⟨r.final.sail,t,⟨r.board,r.agreement,r.returnAbi.1.1.trans ra,
    (saved 2 (by decide)).trans pre.stack,fun k hk nk => (saved k hk).trans (keep k hk nk),?_⟩,
    ⟨(same 0 (by unfold own;decide)).trans slots.table,
     (same 8 (by unfold own;decide)).trans slots.layout,
     (same 16 (by unfold own;decide)).trans slots.entry,
     (same 24 (by unfold own;decide)).trans slots.out,
     (same 32 (by unfold own;decide)).trans slots.caller⟩,outer,?_,r.written.1,?_⟩
  · apply reloadText h v
    intro q im
    exact outer q (fun st => (v.stackApart q st).1 im) (fun wr => v.dataApart q wr im)
  · rw [queryAgree ent key inp]
    exact r.written.2
  · rw [tr]
    exact r.walk

end Lantern.Proofs.RISCV64.NodeEntryServing
