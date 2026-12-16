import LanternProofs.RISCV64.ValidatorReward.Increment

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
def good (m : Lantern.Reference.Memory) (a : Args) := Lantern.Reference.BalanceCall.status m a.toArgs = Status.OK
instance (m : Lantern.Reference.Memory) (a : Args) : Decidable (good m a) := by unfold good; infer_instance

structure Ready (e : Env) (a : Args) (l : Site) (u : SailMachine) (s : CPU) (off : Nat) : Prop where
  board : ScalarBoard u
  view : StateAgrees e.canRead u s
  pc : s.pc = e.base + BitVec.ofNat 64 off
  stack : s.reg 2#5 = frame e a
  saved : Saved e s
  code : Loaded e l s

structure Resume (e : Env) (m : Lantern.Reference.Memory) (a : Args) (t : CPU) : Prop where
  outside : Outside e t
  out : read64Mem t.mem (cell e a 16) = addr a.out
  arg0 : read64Mem t.mem (cell e a 0) = addr a.state
  arg1 : read64Mem t.mem (cell e a 8) = addr a.index
  caller : read64Mem t.mem (cell e a (save a)) = e.cpu.reg 1#5
  status : (t.reg 10#5).toNat = Lantern.Reference.BalanceCall.status m a.toArgs
  result : good m a → HoldsU64 t.mem (tmp e a) (response m a)

theorem masked (incl : ∀ p, stack e p → stack viewer p) (v : Valid e m a) (j : Nat) (hj : j + 8 ≤ own a) : span8 viewer (cell e a j) = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro p hp
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
  simp [visible,incl _ (cellIn v j hj _ (byteIn (cellWin v j hj) (List.mem_range.mp hi)))]


def bounded (e : Env) (a : Args) (xs : List Event) := ∀ x ∈ xs, (sp e - x.sp).toNat ≤ depth a

theorem liftDepth (pre : Pre e a l u s) {xs : List Event} {j : Nat} (lt : j + own a ≤ depth a)
    (le : ∀ x ∈ xs, (s.reg 2#5 - x.sp).toNat ≤ j) : bounded e a xs := by
  intro x hx
  have dim := dims a
  have bound := le x hx
  rw [pre.stack] at bound
  have eq : sp e - x.sp = (frame e a - x.sp) + addr (own a) := by unfold frame; bv_omega
  rw [eq,BitVec.toNat_add,addr,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : own a < 2^64)]
  omega

theorem restore (v : Valid e m a)
    (unch : ∀ p, ¬Within (tmp e a) 8 p → p.toNat ≥ (frame e a).toNat → t.mem p = s.mem p)
    (j : Nat) (hj : j = 0 ∨ j = 8 ∨ j = 16 ∨ j = save a) :
    read64Mem t.mem (cell e a j) = read64Mem s.mem (cell e a j) := by
  have dim := dims a
  unfold save at hj
  apply read64Mem_congr
  intro i hi
  have wh := byteIn (cellWin v j (by omega)) hi
  rw [cellNat v j (by omega)] at wh
  unfold Within at wh
  refine unch _ ?_ (by rw [frameNat v];omega)
  change ¬Within (cell e a 24).toNat 8 _
  rw [cellNat v 24 (by omega)]
  unfold Within;omega

def canonicalInc (e : Env) (a : Args) (l : Site) :=
  incEnv e l e.sail (cpuPut e.cpu 2#5 (frame e a))

theorem canonicalSP (e : Env) (a : Args) (l : Site) :
    BaseReward.sp (canonicalInc e a l) = frame e a :=
  cpuPut_reg_eq e.cpu (by decide) _

def feed (e : Env) (a : Args) (l : Site) :=
  if l.k then args e a else BaseReward.args (canonicalInc e a l) (args e a)

def helperPC (e : Env) (l : Site) (m : Memory) (a : Args) :=
  if l.k then BaseReward.activePCs l.toSite m (args e a)
  else BaseReward.control (canonicalInc e a l) m (args e a) l.toSite

def helperNames (l : Site) (m : Memory) (a : Args) :=
  if l.k then ["lantern_get_current_epoch","lantern_compute_epoch_at_slot"]
  else BaseReward.names m a.toArgs

structure Invoked (e viewer : Env) (m : Memory) (a : Args) (l : Site)
    (w : SailMachine) (t : CPU) (xs : List Event) : Prop where
  lift : ∀ ⦃z f ys⦄, Walk e.canRead w t z f ys →
    Walk e.canRead e.sail e.cpu z f (firstTrace e a l ++ (xs ++ ys))
  post : Resume e m a t
  ready : Ready e a l w t 22
  pcs : xs.map Event.pc = helperPC e l m a
  len : xs.length ≤ BaseReward.stepBound m a.toArgs
  depth : bounded e a xs
  reads : dataBytes viewer false xs = readsAt viewer m (feed e a l)
  writes : dataBytes viewer true xs = []
  calls : Contract.calls e xs = helperNames l m a

end Lantern.Proofs.RISCV64.ValidatorReward
