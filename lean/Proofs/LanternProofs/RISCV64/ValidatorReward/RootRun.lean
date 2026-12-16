import LanternProofs.RISCV64.ValidatorReward.RootCall
import LanternProofs.RISCV64.ValidatorReward.Flow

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

def divisor (m : Memory) (a : Args) := IntegerSquareroot.ref (total m a)
def perIncrement (m : Memory) (a : Args) := GetBaseRewardPerIncrement.reward (total m a)

structure RootDone (e : Env) (m : Memory) (a : Args) (l : Site) (w : SailMachine) (f : CPU) : Prop where
  ready : Ready e a l w f (off36 l)
  outside : Outside e f
  out : read64Mem f.mem (cell e a 16) = addr a.out
  arg0 : read64Mem f.mem (cell e a 0) = addr a.state
  arg1 : read64Mem f.mem (cell e a 8) = addr a.index
  caller : read64Mem f.mem (cell e a (save a)) = e.cpu.reg 1#5
  root : l.k = true → HoldsU64 f.mem (cell e a 32).toNat (divisor m a)
  lower : l.k = true → 0 < divisor m a
  later : l.k = false → HoldsU64 f.mem (cell e a 24).toNat (perIncrement m a)

def rootAccess (e : Env) (a : Args) : List DataAccess :=
  [⟨false,cell e a 24,8⟩,⟨true,cell e a 32,8⟩]

theorem later (h : Layout e a l) (late : l.k = false) (r : Resume e m a t)
    (ready : Ready e a l w t 24) (ok : good m a) : RootDone e m a l w t := by
  refine ⟨by unfold off36;rw [late];exact ready,r.outside,r.out,r.arg0,r.arg1,r.caller,
    by simp [late],by simp [late],?_⟩
  intro _
  have data := r.result ok
  rw [response,← h.fork,late,ite_eq_right (by decide : ¬false = true)] at data
  exact data

set_option maxHeartbeats 900000 in
theorem rootRun (h : Layout e a l) (v : Valid e m a) (r : Resume e m a t)
    (hk : l.k = true) (pre : AtRoot e a l u s) (mem : s.mem = t.mem) (ok : good m a) :
    ∃ w f xs, RootDone e m a l w f ∧ SailDWalk e.canRead 0 u s w f xs ∧
      xs.map Event.pc = lantern_integer_squareroot.pcs l.root (total m a) ∧
      xs.length ≤ 394 ∧ xs.flatMap Event.accesses = rootAccess e a ∧
      (∀ ev ∈ xs, ev.sp = frame e a ∧ ev.target = none) := by
  have dim := dims a
  have data := r.result ok
  rw [response,← h.fork,hk,ite_eq_left rfl] at data
  have inp : u64At s.mem (rootArgs e a).n = total m a := by rw [mem]; exact data.2
  let c := rootEnv e l u s
  obtain ⟨f,xs,_,walk,sys,pcs,len,access,flat,ret,_,root,unch⟩ :=
    lantern_integer_squareroot.eval_entry c s.mem (rootArgs e a) rootFix
      (rootAdmissible h v pre) (rootEntry v)
  have out : Outside e f.cpu := fun p hp =>
    (unch p (fun q => hp (cellIn v 32 (by omega) p q))).trans (pre.outside p hp)
  have keep (j : Nat) (hj : j = 0 ∨ j = 8 ∨ j = 16 ∨ j = save a) :
      read64Mem f.cpu.mem (cell e a j) = read64Mem t.mem (cell e a j) := by
    have depth64 : own a = 64 := by unfold own;rw [← h.fork,hk];rfl
    unfold save at hj
    rw [← mem]
    apply read64Mem_congr
    intro i hi
    have wh := byteIn (cellWin v j (by omega)) hi
    apply unch
    change ¬Within (cell e a 32).toNat 8 _
    rw [cellNat v 32 (by omega)]
    rw [cellNat v j (by omega)] at wh
    unfold Within at wh ⊢
    omega
  refine ⟨f.sail,f.cpu,xs,⟨⟨pre.board.of_system sys,agreed walk,by unfold off36;rw [hk];exact ret.1.trans pre.ra,
    (ret.2 2 (by decide)).trans pre.stack,fun j hj ne => (ret.2 j hj).trans (pre.saved j hj ne),
    textOf h v out⟩,out,(keep 16 (by simp)).trans r.out,(keep 0 (by simp)).trans r.arg0,
    (keep 8 (by simp)).trans r.arg1,(keep (save a) (by simp)).trans r.caller,?_,
    fun _ => GetBaseRewardPerIncrement.positive m a.toArgs data.1,by simp [hk]⟩,walk,?_,?_,?_,?_⟩
  · intro _
    rw [inp] at root;exact root
  · exact pcs.trans (congrArg (lantern_integer_squareroot.pcs l.root) inp)
  · rw [len,inp]
    have lt : total m a < 2^64 := data.1
    split
    · omega
    · have := IntegerSquareroot.newtonCount_le (total m a) (by omega)
      omega
  · rw [access]
    change [DataAccess.mk false (addr (cell e a 24).toNat) 8,DataAccess.mk true (addr (cell e a 32).toNat) 8] = _
    rw [addrNat,addrNat]; rfl
  · exact fun ev he => ⟨(flat _ he).1.trans pre.stack,(flat _ he).2⟩

end Lantern.Proofs.RISCV64.ValidatorReward
