import LanternProofs.RISCV64.ActivationChurn.Enter

noncomputable section
set_option maxRecDepth 262144

namespace Lantern.Proofs.RISCV64.ActivationChurn

open Lantern.Proofs.RISCV64.BalanceChurn (SailDWalk cpuPut_reg_eq read64Mem_congr)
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

open Lantern.Reference.ActivationChurn

variable {k : Kind} {e d : Env} {m n : Lantern.Reference.Memory} {a : Args}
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

structure Resume (k : Kind) (e : Env) (m : Lantern.Reference.Memory) (a : Args) (t : CPU) : Prop where
  outside : Outside e t
  cfg : read64Mem t.mem (cell e (bias k)) = addr a.config
  out : read64Mem t.mem (cell e (bias k + 8)) = addr a.out
  caller : read64Mem t.mem (cell e 32) = e.cpu.reg 1#5
  status : (t.reg 10#5).toNat = Lantern.Reference.BalanceCall.status m a.toBalance
  result : good m a → HoldsU64 t.mem (tmp k e) (Lantern.Reference.BalanceChurn.rounded k m a)

def visible (e : Env) (p : Addr) := !decide (stack e p) && !decide (image e p)
def span8 (e : Env) (p : Addr) :=
  ((List.range 8).map fun i => p + BitVec.ofNat 64 i).filter (visible e)

theorem masked (v : Valid k e m a) (j : Nat) (hj : j + 8 ≤ 48) : span8 e (cell e j) = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro p hp
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
  simp [visible,cellIn v j hj _ (byteIn (cellWin v j hj) (List.mem_range.mp hi))]

def bounded (e : Env) (xs : List Event) := ∀ x ∈ xs, (sp e - x.sp).toNat ≤ 224

theorem liftDepth (pre : Pre k e a l u s) {xs : List Event}
    (le : stackUse (child k e l u s) xs ≤ 176) : bounded e xs := by
  intro x hx
  have d : (s.reg 2#5 - x.sp).toNat ≤ 176 := Lantern.Proofs.RISCV64.BalanceChurn.mem_stackUse_le_of_foldl le x hx
  rw [pre.stack] at d
  have eq : sp e - x.sp = (frame e - x.sp) + 48#64 := by unfold frame; bv_omega
  rw [eq,BitVec.toNat_add]
  have : (48#64 : Addr).toNat = 48 := rfl
  omega

theorem restore (v : Valid k e m a) (pre : Pre k e a l u s)
    (unch : ∀ p, ¬Within (tmp k e) 8 p → ¬stack (child k e l u s) p → t.mem p = s.mem p)
    (j : Nat) (hj : j = bias k ∨ j = bias k + 8 ∨ j = 32) : read64Mem t.mem (cell e j) = read64Mem s.mem (cell e j) := by
  have : bias k = 0 ∨ bias k = 8 := by cases k <;> decide
  apply read64Mem_congr
  intro i hi
  have wh := byteIn (cellWin v j (by omega)) hi
  refine unch _ ?_ (slotAbove v pre j (by omega) _ wh)
  change ¬Within (cell e (bias k + 16)).toNat 8 _
  rw [cellNat v (bias k + 16) (by omega)]
  rw [cellNat v j (by omega)] at wh
  unfold Within at wh ⊢
  omega


def targetEnv (k : Kind) (e : Env) (l : Site) :=
  child k e l e.sail (cpuPut e.cpu 2#5 (frame e))

def subPC (k : Kind) (e : Env) (l : Site) (m : Lantern.Reference.Memory) (a : Args) :=
  Lantern.Proofs.RISCV64.BalanceChurn.control k (targetEnv k e l) m (args k e a) l.chain


def subReads (k : Kind) (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  Lantern.Proofs.RISCV64.BalanceChurn.readsAt e m (Lantern.Reference.BalanceCall.redirect (args k e a).toBalance (frame e - 48#64 + 16#64).toNat) ++
    if Lantern.Proofs.RISCV64.BalanceChurn.good m (args k e a) then
      Lantern.Proofs.RISCV64.BalanceChurn.span8 e (addr (a.config + Lantern.Reference.BalanceChurn.divisorOffset k)) ++ Lantern.Proofs.RISCV64.BalanceChurn.span8 e (addr (a.config + 176))
    else []

theorem shifted {b : GetTotalActiveBalance.Args} (inp : Lantern.Reference.BalanceCall.Inputs m n b) (x : Nat) :
    Lantern.Reference.BalanceCall.Inputs m n (Lantern.Reference.BalanceCall.redirect b x) := by
  refine ⟨inp.size,inp.balances,inp.scratch,inp.count,inp.offset,inp.required,inp.epoch,
    inp.activation,inp.exitEpoch,inp.active,inp.effective,?_,?_⟩
  · have eq (mem : Lantern.Reference.Memory) : ∀ len i acc,
        Lantern.Reference.GetTotalActiveBalance.checkedVisits mem (Lantern.Reference.BalanceCall.redirect b x) i acc len = Lantern.Reference.GetTotalActiveBalance.checkedVisits mem b i acc len := by
      intro len
      induction len with
      | zero => intros; rfl
      | succ len ih =>
        intro i acc
        have act : Lantern.Reference.GetTotalActiveBalance.isActiveAt mem (Lantern.Reference.BalanceCall.redirect b x) i = Lantern.Reference.GetTotalActiveBalance.isActiveAt mem b i := rfl
        have eff : Lantern.Reference.GetTotalActiveBalance.validatorEffectiveBalance mem (Lantern.Reference.BalanceCall.redirect b x) i = Lantern.Reference.GetTotalActiveBalance.validatorEffectiveBalance mem b i := rfl
        rw [Lantern.Reference.GetTotalActiveBalance.checkedVisits,Lantern.Reference.GetTotalActiveBalance.checkedVisits,act,eff,ih]
    rw [eq,eq n]
    exact inp.visits
  · rw [Lantern.Reference.BalanceCall.redirected_sum,Lantern.Reference.BalanceCall.redirected_sum,inp.total]

theorem congrPC {b : Args} (x y : Env) (chain : Lantern.Proofs.RISCV64.BalanceChurn.Site) (base : x.base = y.base)
    (st : Lantern.Proofs.RISCV64.BalanceChurn.sp x = Lantern.Proofs.RISCV64.BalanceChurn.sp y) (inp : Lantern.Reference.ActivationCall.Inputs k m n b) :
    Lantern.Proofs.RISCV64.BalanceChurn.control k x m b chain = Lantern.Proofs.RISCV64.BalanceChurn.control k y n b chain := by
  have frameEq : Lantern.Proofs.RISCV64.BalanceChurn.frame x = Lantern.Proofs.RISCV64.BalanceChurn.frame y := by unfold Lantern.Proofs.RISCV64.BalanceChurn.frame; rw [st]
  have argsEq : Lantern.Proofs.RISCV64.BalanceChurn.args x b = Lantern.Proofs.RISCV64.BalanceChurn.args y b := by unfold Lantern.Proofs.RISCV64.BalanceChurn.args Lantern.Proofs.RISCV64.BalanceChurn.tmp; rw [frameEq]
  have eq : Lantern.Proofs.RISCV64.BalanceChurn.activePCs chain m (Lantern.Proofs.RISCV64.BalanceChurn.args x b) = Lantern.Proofs.RISCV64.BalanceChurn.activePCs chain n (Lantern.Proofs.RISCV64.BalanceChurn.args x b) :=
    _root_.Lantern.RISCV64.lantern_get_total_active_balance.pcs_congr (shifted inp.base (Lantern.Proofs.RISCV64.BalanceChurn.tmp x)) _ _ _
  have status : Lantern.Proofs.RISCV64.BalanceChurn.good m b = Lantern.Proofs.RISCV64.BalanceChurn.good n b := by unfold Lantern.Proofs.RISCV64.BalanceChurn.good; rw [inp.base.status_eq]
  have q : Lantern.Proofs.RISCV64.BalanceChurn.quota k m b = Lantern.Proofs.RISCV64.BalanceChurn.quota k n b := by
    unfold Lantern.Proofs.RISCV64.BalanceChurn.quota Lantern.Reference.GetTotalActiveBalance.expectedTotalActiveBalance
    rw [inp.base.total,inp.div]
  rw [Lantern.Proofs.RISCV64.BalanceChurn.control,Lantern.Proofs.RISCV64.BalanceChurn.control,eq,argsEq]
  simp only [Lantern.Proofs.RISCV64.BalanceChurn.firstTrace,Lantern.Proofs.RISCV64.BalanceChurn.restEv,Lantern.Proofs.RISCV64.BalanceChurn.successEv,Lantern.Proofs.RISCV64.BalanceChurn.chooseEv,inp.low,q,status,Lantern.Proofs.RISCV64.BalanceChurn.cfgEv,Lantern.Proofs.RISCV64.BalanceChurn.loadEv,Lantern.Proofs.RISCV64.BalanceChurn.divEv,
    Lantern.Proofs.RISCV64.BalanceChurn.roundEv,Lantern.Proofs.RISCV64.BalanceChurn.lastEv,Lantern.Proofs.RISCV64.BalanceChurn.destEv,Lantern.Proofs.RISCV64.BalanceChurn.storeEv,Lantern.Proofs.RISCV64.BalanceChurn.epiEv,Lantern.Proofs.RISCV64.BalanceChurn.cell,frameEq,base,st]

theorem targetSP : Lantern.Proofs.RISCV64.BalanceChurn.sp (targetEnv k e l) = frame e :=
  cpuPut_reg_eq e.cpu (r := 2#5) (by decide) _

theorem atArgs (inp : Lantern.Reference.ActivationCall.Inputs k m n a) (j : Nat) : Lantern.Reference.ActivationCall.Inputs k m n (Lantern.Reference.ActivationCall.redirect a j) :=
  ⟨shifted inp.base j,inp.div,inp.low⟩
structure Invoked (k : Kind) (e : Env) (m : Lantern.Reference.Memory) (a : Args) (l : Site)
    (w : SailMachine) (t : CPU) (xs : List Event) : Prop where
  lift : ∀ ⦃z f ys⦄, SailDWalk e.canRead 0 w t z f ys →
    SailDWalk e.canRead 0 e.sail e.cpu z f (firstTrace k e l ++ (xs ++ ys))
  post : Resume k e m a t
  ready : Ready k e l w t (body k + 8)
  pcs : xs.map Event.pc = subPC k e l m a
  len : xs.length ≤ Lantern.Proofs.RISCV64.BalanceChurn.stepBound m a
  depth : bounded e xs
  reads : dataBytes e false xs = subReads k e m a
  writes : dataBytes e true xs = []
  calls : Contract.calls e xs = ["lantern_get_total_active_balance","lantern_get_current_epoch","lantern_compute_epoch_at_slot"]

end Lantern.Proofs.RISCV64.ActivationChurn
