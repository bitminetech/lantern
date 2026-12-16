import LanternProofs.RISCV64.BaseReward.RootCall

noncomputable section
set_option maxRecDepth 262144

namespace Lantern.Proofs.RISCV64.BaseReward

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

open Lantern.Reference.GetBaseRewardPerIncrement

variable {e d viewer : Env} {m n : Lantern.Reference.Memory} {a : Args}
    {l : Site} {s t f g : CPU} {u w z : SailMachine}

def total (m : Memory) (a : Args) := GetTotalActiveBalance.expectedTotalActiveBalance m a
def divisor (m : Memory) (a : Args) := IntegerSquareroot.ref (total m a)

structure RootDone (e : Env) (m : Memory) (a : Args) (l : Site) (w : SailMachine) (f : CPU) : Prop where
  ready : Ready e l w f 30
  outside : Outside e f
  out : read64Mem f.mem (cell e 0) = addr a.out
  caller : read64Mem f.mem (cell e 32) = e.cpu.reg 1#5
  root : HoldsU64 f.mem (cell e 16).toNat (divisor m a)
  lower : 0 < divisor m a
  upper : divisor m a < 2 ^ 64

def rootAccess (e : Env) : List DataAccess :=
  [⟨false,cell e 8,8⟩,⟨true,cell e 16,8⟩]

set_option maxHeartbeats 900000 in
theorem rootRun (h : Layout e a l) (v : Valid e m a) (r : Resume e m a t)
    (pre : AtRoot e l u s) (mem : s.mem = t.mem) (ok : good m a) :
    ∃ w f xs, RootDone e m a l w f ∧ SailDWalk e.canRead 0 u s w f xs ∧
      xs.map Event.pc = lantern_integer_squareroot.pcs l.root (total m a) ∧
      xs.length ≤ 394 ∧ xs.flatMap Event.accesses = rootAccess e ∧
      (∀ ev ∈ xs, ev.sp = frame e ∧ ev.target = none) := by
  have data := r.result ok
  have inp : u64At s.mem (rootArgs e).n = total m a := by rw [mem]; exact data.2
  let c := rootEnv e l u s
  obtain ⟨f,xs,_,walk,sys,pcs,len,access,flat,ret,_,root,unch⟩ :=
    lantern_integer_squareroot.eval_entry c s.mem (rootArgs e) rootFix
      (rootAdmissible h v pre) (rootEntry v)
  have out : Outside e f.cpu := fun p hp =>
    (unch p (fun q => hp (cellIn v 16 (by decide) p q))).trans (pre.outside p hp)
  have keep (j : Nat) (hj : j = 0 ∨ j = 32) :
      read64Mem f.cpu.mem (cell e j) = read64Mem t.mem (cell e j) := by
    rw [← mem]
    apply read64Mem_congr
    intro i hi
    have wh := byteIn (cellWin v j (by omega)) hi
    apply unch
    change ¬Within (cell e 16).toNat 8 _
    rw [cellNat v 16 (by decide)]
    rw [cellNat v j (by omega)] at wh
    unfold Within at wh ⊢
    omega
  refine ⟨f.sail,f.cpu,xs,⟨⟨pre.board.of_system sys,agreed walk,ret.1.trans pre.ra,
    (ret.2 2 (by decide)).trans pre.stack,fun j hj ne => (ret.2 j hj).trans (pre.saved j hj ne),
    textOf h v out⟩,out,(keep 0 (.inl rfl)).trans r.out,(keep 32 (.inr rfl)).trans r.caller,
    ?_,positive m a data.1,IntegerSquareroot.ref_lt _ data.1⟩,walk,?_,?_,?_,?_⟩
  · rw [inp] at root; exact root
  · exact pcs.trans (congrArg (lantern_integer_squareroot.pcs l.root) inp)
  · rw [len,inp]
    have lt : total m a < 2^64 := data.1
    split
    · omega
    · have := IntegerSquareroot.newtonCount_le (total m a) (by omega)
      omega
  · rw [access]
    change [DataAccess.mk false (addr (cell e 8).toNat) 8,DataAccess.mk true (addr (cell e 16).toNat) 8] = _
    rw [addrNat,addrNat]; rfl
  · exact fun ev he => ⟨(flat _ he).1.trans pre.stack,(flat _ he).2⟩

end Lantern.Proofs.RISCV64.BaseReward
