import LanternProofs.BoostApplies.Backend
import LanternProofs.X86_64.BoostApplies.Frame
namespace Lantern.X86_64.BoostApplies

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.BoostApplies Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 14000000
set_option maxRecDepth 8192

open Lantern.Proofs.X86_64.lantern_node_eth1_check
  (slot sp retAddr push pop subSp addSp moveSp pushState popState pushStep popStep subStep addStep
    savedWords frameMemory frameWord frameReturnWord stackHeight addrSlot writeOutside)

variable {e : Env} {m : Memory} {a : Args} {s b : Cpu} {i : Nat}

open Lantern.Proofs.X86_64.lantern_node_eth1_check
  (putRegSame putRegOther setRegSame setRegOther setSp put returned retStep retInst)

theorem blockParentTest (ha : admitted e m a) (he : Entry m a) :
    ∀ {s i n}, i+n+1 = a.nodes → (backend e m a).parentTest i n s →
    ∃ t, (if node a i = a.parent then (backend e m a).nextB i n t else (backend e m a).timeTest i n t) ∧ (backend e m a).segment s t (ticksParentTest .x86_64) := by
  intro s107 i n hi hs
  obtain ⟨h107,arg0,arg1,arg2,arg3,arg4,arg5,arg6,arg7,arg8,arg9,arg10,arg11,mem⟩ := hs

  have smallNode (j : Nat) (hj : j < a.nodes) : node a j < cap := by
    have fit := (he.nodeWord hj (Or.inl rfl)).fits
    unfold Fits at fit;unfold cap;omega
  have smallParent : a.parent < cap := by
    obtain ⟨j,hj,r⟩ := he.live
    rw [r];exact smallNode j hj
  obtain ⟨s110,E107⟩ : ∃ t, t = step i107 s107 := ⟨_,rfl⟩
  have p107 := atom ha h107 (op:=i107) rfl (by change 110 ≤ 185;decide) E107 rfl rfl rfl .none rfl
  obtain ⟨T107,F107,k107⟩ := i107Write h107.atPc E107
  obtain ⟨h110,m107⟩ := h107.same T107
  have hx : node a i < cap := smallNode i (by omega)
  have hy : a.parent < cap := smallParent
  have hh : addr (node a i) = addr (a.parent) ↔ node a i = a.parent := by
    rw [← BitVec.toNat_inj,addrNat hx,addrNat hy]
  by_cases ok : node a i = a.parent
  · simp only [ite_eq_left ok]
    have same : addr (node a i) = addr (a.parent) := hh.mpr ok
    obtain ⟨s143,E110⟩ : ∃ t, t = step i110 s110 := ⟨_,rfl⟩
    have p110 := atom ha h110 (op:=i110) rfl (by change 112 ≤ 185;decide) E110 rfl rfl rfl .none rfl
    have flag110 : Cc.eval .e s110.flags = true := by
      rw [F107,arg4,arg0];simp [Cc.eval,Flags.sub,Flags.fromResult,Flags.subResult,Value.isZero,trunc_q,show ∀ a b : BitVec 64, a - b = 0#64 ↔ a = b from by intros; bv_omega,same]
    obtain ⟨T110,k110,_⟩ := jump110 ha h110.atPc h110.guard E110 true flag110
    obtain ⟨h143,m110⟩ := h110.same T110
    exact ⟨s143,⟨h143,
        ((congrArg (fun b => b.get .rsi) k110).trans ((congrArg (fun b => b.get .rsi) k107).trans arg0)),
        ((congrArg (fun b => b.get .rdx) k110).trans ((congrArg (fun b => b.get .rdx) k107).trans arg1)),
        ((congrArg (fun b => b.get .rcx) k110).trans ((congrArg (fun b => b.get .rcx) k107).trans arg2)),
        ((congrArg (fun b => b.get .r8) k110).trans ((congrArg (fun b => b.get .r8) k107).trans arg3)),
        ((congrArg (fun b => b.get .r9) k110).trans ((congrArg (fun b => b.get .r9) k107).trans arg4)),
        ((congrArg (fun b => b.get .r10) k110).trans ((congrArg (fun b => b.get .r10) k107).trans arg5)),
        ((congrArg (fun b => b.get .rbx) k110).trans ((congrArg (fun b => b.get .rbx) k107).trans arg6)),
        ((congrArg (fun b => b.get .rbp) k110).trans ((congrArg (fun b => b.get .rbp) k107).trans arg7)),
        ((congrArg (fun b => b.get .r12) k110).trans ((congrArg (fun b => b.get .r12) k107).trans arg8)),
        ((congrArg (fun b => b.get .r13) k110).trans ((congrArg (fun b => b.get .r13) k107).trans arg9)),
        ((congrArg (fun b => b.get .r14) k110).trans ((congrArg (fun b => b.get .r14) k107).trans arg10)),
        ((congrArg (fun b => b.get .r15) k110).trans ((congrArg (fun b => b.get .r15) k107).trans arg11)),
        ((congrArg Mem.read m110).trans ((congrArg Mem.read m107).trans mem))⟩,
      (p107.join p110)⟩
  · simp only [ite_eq_right ok]
    have same : ¬ addr (node a i) = addr (a.parent) := fun eq => ok (hh.mp eq)
    obtain ⟨s112,E110⟩ : ∃ t, t = step i110 s110 := ⟨_,rfl⟩
    have p110 := atom ha h110 (op:=i110) rfl (by change 112 ≤ 185;decide) E110 rfl rfl rfl .none rfl
    have flag110 : Cc.eval .e s110.flags = false := by
      rw [F107,arg4,arg0];simp [Cc.eval,Flags.sub,Flags.fromResult,Flags.subResult,Value.isZero,trunc_q,show ∀ a b : BitVec 64, a - b = 0#64 ↔ a = b from by intros; bv_omega,same]
    obtain ⟨T110,k110,_⟩ := jump110 ha h110.atPc h110.guard E110 false flag110
    obtain ⟨h112,m110⟩ := h110.same T110
    exact ⟨s112,⟨h112,
        ((congrArg (fun b => b.get .rsi) k110).trans ((congrArg (fun b => b.get .rsi) k107).trans arg0)),
        ((congrArg (fun b => b.get .rdx) k110).trans ((congrArg (fun b => b.get .rdx) k107).trans arg1)),
        ((congrArg (fun b => b.get .rcx) k110).trans ((congrArg (fun b => b.get .rcx) k107).trans arg2)),
        ((congrArg (fun b => b.get .r8) k110).trans ((congrArg (fun b => b.get .r8) k107).trans arg3)),
        ((congrArg (fun b => b.get .r9) k110).trans ((congrArg (fun b => b.get .r9) k107).trans arg4)),
        ((congrArg (fun b => b.get .r10) k110).trans ((congrArg (fun b => b.get .r10) k107).trans arg5)),
        ((congrArg (fun b => b.get .rbx) k110).trans ((congrArg (fun b => b.get .rbx) k107).trans arg6)),
        ((congrArg (fun b => b.get .rbp) k110).trans ((congrArg (fun b => b.get .rbp) k107).trans arg7)),
        ((congrArg (fun b => b.get .r12) k110).trans ((congrArg (fun b => b.get .r12) k107).trans arg8)),
        ((congrArg (fun b => b.get .r13) k110).trans ((congrArg (fun b => b.get .r13) k107).trans arg9)),
        ((congrArg (fun b => b.get .r14) k110).trans ((congrArg (fun b => b.get .r14) k107).trans arg10)),
        ((congrArg (fun b => b.get .r15) k110).trans ((congrArg (fun b => b.get .r15) k107).trans arg11)),
        ((congrArg Mem.read m110).trans ((congrArg Mem.read m107).trans mem))⟩,
      (p107.join p110)⟩

end Lantern.X86_64.BoostApplies
