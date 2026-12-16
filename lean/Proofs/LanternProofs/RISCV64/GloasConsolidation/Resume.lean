import LanternProofs.RISCV64.GloasConsolidation.Enter

noncomputable section
set_option maxRecDepth 262144

namespace Lantern.Proofs.RISCV64.GloasConsolidation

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

open Lantern.Reference.GloasConsolidation

variable {k : Kind} {e d viewer : Env} {m n : Lantern.Reference.Memory} {a : Args}
    {l : Site} {s t f g : CPU} {u w z : SailMachine}


def good (m : Lantern.Reference.Memory) (a : Args) := Lantern.Reference.BalanceCall.status m a.toBalance = Status.OK
instance (m : Lantern.Reference.Memory) (a : Args) : Decidable (good m a) := by unfold good; infer_instance

structure Ready (k : Kind) (e : Env) (l : Site) (u : SailMachine) (s : CPU) (off : Nat) : Prop where
  board : ScalarBoard u
  view : StateAgrees e.canRead u s
  pc : s.pc = e.base + BitVec.ofNat 64 off
  stack : s.reg 2#5 = frame e
  saved : Saved e s
  code : Loaded k e l s

structure Resume (e : Env) (m : Lantern.Reference.Memory) (a : Args) (t : CPU) : Prop where
  outside : Outside e t
  cfg : read64Mem t.mem (cell e 0) = addr a.config
  out : read64Mem t.mem (cell e 8) = addr a.out
  caller : read64Mem t.mem (cell e 32) = e.cpu.reg 1#5
  status : (t.reg 10#5).toNat = Lantern.Reference.BalanceCall.status m a.toBalance
  result : good m a → HoldsU64 t.mem (tmp e) (Lantern.Reference.GetTotalActiveBalance.expectedTotalActiveBalance m a.toBalance)

def visible (e : Env) (p : Addr) := !decide (stack e p) && !decide (image e p)
def span8 (e : Env) (p : Addr) :=
  ((List.range 8).map fun i => p + BitVec.ofNat 64 i).filter (visible e)

theorem masked (incl : ∀ p, stack e p → stack viewer p) (v : Valid k e m a) (j : Nat) (hj : j + 8 ≤ 48) : span8 viewer (cell e j) = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro p hp
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
  simp [visible,incl _ (cellIn v j hj _ (byteIn (cellWin v j hj) (List.mem_range.mp hi)))]

def readsAt (e : Env) (m : Lantern.Reference.Memory) (b : GetTotalActiveBalance.Args) :=
  ((_root_.Lantern.RISCV64.lantern_get_total_active_balance.allReads m b).flatMap DataAccess.addresses).filter (visible e)

def activePCs (l : Site) (m : Lantern.Reference.Memory) (b : GetTotalActiveBalance.Args) :=
  _root_.Lantern.RISCV64.lantern_get_total_active_balance.controlPCs l.callee l.epoch l.slot m b

open GetTotalActiveBalance in
theorem activeReadsEq {b : GetTotalActiveBalance.Args} (inp : Lantern.Reference.BalanceCall.Inputs m n b) :
    _root_.Lantern.RISCV64.lantern_get_total_active_balance.allReads m b = _root_.Lantern.RISCV64.lantern_get_total_active_balance.allReads n b := by
  have ad (i : Nat) : validatorAddr m b i = validatorAddr n b i := by
    have off := inp.offset
    unfold validatorsPartOffset at off
    unfold validatorAddr validatorAddrAt
    rw [off]
  have lr : ∀ len i, _root_.Lantern.RISCV64.lantern_get_total_active_balance.loopReads m b i len = _root_.Lantern.RISCV64.lantern_get_total_active_balance.loopReads n b i len := by
    intro len
    induction len with
    | zero => intros; rfl
    | succ len ih =>
      intro i
      simp only [_root_.Lantern.RISCV64.lantern_get_total_active_balance.loopReads,_root_.Lantern.RISCV64.lantern_get_total_active_balance.iterReads,ad,ih]
  unfold _root_.Lantern.RISCV64.lantern_get_total_active_balance.allReads
  rw [inp.scratch,inp.required,lr,inp.visits]

theorem mem_stackUse_le_of_foldl {e : Env} {evs : List Event} {bound : Nat}
    (h : Contract.stackUse e evs ≤ bound) :
    ∀ ev ∈ evs, (sp e - ev.sp).toNat ≤ bound := by
  have aux : ∀ (l : List Event) (acc : Nat),
      (l.map fun ev => (sp e - ev.sp).toNat).foldl max acc ≤ bound →
      ∀ ev ∈ l, (sp e - ev.sp).toNat ≤ bound := by
    intro l acc hfold ev hev
    induction l generalizing acc with
    | nil => cases hev
    | cons x xs ih =>
      simp only [List.map_cons, List.foldl_cons] at hfold
      have hmax_le : ∀ (ys : List Nat) (a : Nat), a ≤ ys.foldl max a := by
        intro ys; induction ys with
        | nil => intro a; exact Nat.le_refl _
        | cons y ys ihy =>
          intro a; simp only [List.foldl_cons]
          exact Nat.le_trans (Nat.le_max_left a y) (ihy (max a y))
      rcases List.mem_cons.mp hev with rfl | hmem
      · exact Nat.le_trans (Nat.le_max_right acc _) (Nat.le_trans (hmax_le _ _) hfold)
      · exact ih _ hfold hmem
  exact aux evs 0 h


def bounded (e : Env) (xs : List Event) := ∀ x ∈ xs, (sp e - x.sp).toNat ≤ 176

theorem liftDepth (pre : Pre e a l u s) {xs : List Event}
    (le : stackUse (child e l u s) xs ≤ 128) : bounded e xs := by
  intro x hx
  have d : (s.reg 2#5 - x.sp).toNat ≤ 128 := mem_stackUse_le_of_foldl le x hx
  rw [pre.stack] at d
  have eq : sp e - x.sp = (frame e - x.sp) + 48#64 := by unfold frame; bv_omega
  rw [eq,BitVec.toNat_add]
  have : (48#64 : Addr).toNat = 48 := rfl
  omega

theorem restore (v : Valid k e m a) (pre : Pre e a l u s)
    (unch : ∀ p, ¬Within (tmp e) 8 p → ¬stack (child e l u s) p → t.mem p = s.mem p)
    (j : Nat) (hj : j = 0 ∨ j = 8 ∨ j = 32) : read64Mem t.mem (cell e j) = read64Mem s.mem (cell e j) := by
  apply read64Mem_congr
  intro i hi
  have wh := byteIn (cellWin v j (by omega)) hi
  refine unch _ ?_ (slotAbove v pre j (by omega) _ wh)
  change ¬Within (cell e 16).toNat 8 _
  rw [cellNat v 16 (by decide)]
  rw [cellNat v j (by omega)] at wh
  unfold Within at wh ⊢
  omega

structure Invoked (k : Kind) (e viewer : Env) (m : Lantern.Reference.Memory) (a : Args) (l : Site)
    (w : SailMachine) (t : CPU) (xs : List Event) : Prop where
  lift : ∀ ⦃z f ys⦄, SailDWalk e.canRead 0 w t z f ys →
    SailDWalk e.canRead 0 e.sail e.cpu z f (firstTrace e l ++ (xs ++ ys))
  post : Resume e m a t
  ready : Ready k e l w t 20
  pcs : xs.map Event.pc = activePCs l m (args e a)
  len : xs.length ≤ _root_.Lantern.RISCV64.lantern_get_total_active_balance.stepBound m a.toBalance
  depth : bounded e xs
  reads : dataBytes viewer false xs = readsAt viewer m (args e a)
  writes : dataBytes viewer true xs = []
  calls : Contract.calls e xs = ["lantern_get_current_epoch","lantern_compute_epoch_at_slot"]

end Lantern.Proofs.RISCV64.GloasConsolidation
