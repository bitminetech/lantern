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

theorem blockPresent (ha : admitted e m a) (_he : Entry m a) :
    ∀ {s i n w}, i+n+1 = a.validators → w < cap → (backend e m a).present i n w s →
    ∃ t, (if Lantern.Reference.BoostApplies.flags m a i = 22 then (backend e m a).addWeight i n w t else (backend e m a).nextV i n w t) ∧ (backend e m a).segment s t (ticksPresent .x86_64) := by
  intro s44 i n w hi hw hs
  obtain ⟨h44,arg0,arg1,arg2,arg3,arg4,arg5,arg6,arg7,arg8,arg9,arg10,arg11,arg12,arg13,mem⟩ := hs
  obtain ⟨s48,E44⟩ : ∃ t, t = step i44 s44 := ⟨_,rfl⟩
  have p44 := atom ha h44 (op:=i44) rfl (by change 48 ≤ 185;decide) E44 rfl rfl rfl .none rfl
  obtain ⟨T44,F44,k44⟩ := i44Write h44.atPc E44
  obtain ⟨h48,m44⟩ := h44.same T44
  have hx : Lantern.Reference.BoostApplies.flags m a i < cap := by unfold Lantern.Reference.BoostApplies.flags;exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  have hy : 22 < cap := by decide
  have hh : addr (Lantern.Reference.BoostApplies.flags m a i) = addr (22) ↔ Lantern.Reference.BoostApplies.flags m a i = 22 := by
    rw [← BitVec.toNat_inj,addrNat hx,addrNat hy]
  by_cases ok : Lantern.Reference.BoostApplies.flags m a i = 22
  · simp only [ite_eq_left ok]
    have same : addr (Lantern.Reference.BoostApplies.flags m a i) = addr (22) := hh.mpr ok
    obtain ⟨s50,E48⟩ : ∃ t, t = step i48 s48 := ⟨_,rfl⟩
    have p48 := atom ha h48 (op:=i48) rfl (by change 50 ≤ 185;decide) E48 rfl rfl rfl .none rfl
    have flag48 : Cc.eval .ne s48.flags = false := by
      rw [F44,arg7,show (22 : Val) = addr 22 from rfl];simp [Cc.eval,Flags.sub,Flags.fromResult,Flags.subResult,Value.isZero,trunc_q,show ∀ a b : BitVec 64, a - b = 0#64 ↔ a = b from by intros; bv_omega,same]
    obtain ⟨T48,k48,_⟩ := jump48 ha h48.atPc h48.guard E48 false flag48
    obtain ⟨h50,m48⟩ := h48.same T48
    exact ⟨s50,⟨h50,
        ((congrArg (fun b => b.get .rdi) k48).trans ((congrArg (fun b => b.get .rdi) k44).trans arg0)),
        ((congrArg (fun b => b.get .rsi) k48).trans ((congrArg (fun b => b.get .rsi) k44).trans arg1)),
        ((congrArg (fun b => b.get .rdx) k48).trans ((congrArg (fun b => b.get .rdx) k44).trans arg2)),
        ((congrArg (fun b => b.get .rcx) k48).trans ((congrArg (fun b => b.get .rcx) k44).trans arg3)),
        ((congrArg (fun b => b.get .r8) k48).trans ((congrArg (fun b => b.get .r8) k44).trans arg4)),
        ((congrArg (fun b => b.get .r9) k48).trans ((congrArg (fun b => b.get .r9) k44).trans arg5)),
        ((congrArg (fun b => b.get .r10) k48).trans ((congrArg (fun b => b.get .r10) k44).trans arg6)),
        ((congrArg (fun b => b.get .rbx) k48).trans ((congrArg (fun b => b.get .rbx) k44).trans arg8)),
        ((congrArg (fun b => b.get .rbp) k48).trans ((congrArg (fun b => b.get .rbp) k44).trans arg9)),
        ((congrArg (fun b => b.get .r12) k48).trans ((congrArg (fun b => b.get .r12) k44).trans arg10)),
        ((congrArg (fun b => b.get .r13) k48).trans ((congrArg (fun b => b.get .r13) k44).trans arg11)),
        ((congrArg (fun b => b.get .r14) k48).trans ((congrArg (fun b => b.get .r14) k44).trans arg12)),
        ((congrArg (fun b => b.get .r15) k48).trans ((congrArg (fun b => b.get .r15) k44).trans arg13)),
        ((congrArg Mem.read m48).trans ((congrArg Mem.read m44).trans mem))⟩,
      (p44.join p48)⟩
  · simp only [ite_eq_right ok]
    have same : ¬ addr (Lantern.Reference.BoostApplies.flags m a i) = addr (22) := fun eq => ok (hh.mp eq)
    obtain ⟨s59,E48⟩ : ∃ t, t = step i48 s48 := ⟨_,rfl⟩
    have p48 := atom ha h48 (op:=i48) rfl (by change 50 ≤ 185;decide) E48 rfl rfl rfl .none rfl
    have flag48 : Cc.eval .ne s48.flags = true := by
      rw [F44,arg7,show (22 : Val) = addr 22 from rfl];simp [Cc.eval,Flags.sub,Flags.fromResult,Flags.subResult,Value.isZero,trunc_q,show ∀ a b : BitVec 64, a - b = 0#64 ↔ a = b from by intros; bv_omega,same]
    obtain ⟨T48,k48,_⟩ := jump48 ha h48.atPc h48.guard E48 true flag48
    obtain ⟨h59,m48⟩ := h48.same T48
    exact ⟨s59,⟨h59,
        ((congrArg (fun b => b.get .rdi) k48).trans ((congrArg (fun b => b.get .rdi) k44).trans arg0)),
        ((congrArg (fun b => b.get .rsi) k48).trans ((congrArg (fun b => b.get .rsi) k44).trans arg1)),
        ((congrArg (fun b => b.get .rdx) k48).trans ((congrArg (fun b => b.get .rdx) k44).trans arg2)),
        ((congrArg (fun b => b.get .rcx) k48).trans ((congrArg (fun b => b.get .rcx) k44).trans arg3)),
        ((congrArg (fun b => b.get .r8) k48).trans ((congrArg (fun b => b.get .r8) k44).trans arg4)),
        ((congrArg (fun b => b.get .r9) k48).trans ((congrArg (fun b => b.get .r9) k44).trans arg5)),
        ((congrArg (fun b => b.get .r10) k48).trans ((congrArg (fun b => b.get .r10) k44).trans arg6)),
        ((congrArg (fun b => b.get .rbx) k48).trans ((congrArg (fun b => b.get .rbx) k44).trans arg8)),
        ((congrArg (fun b => b.get .rbp) k48).trans ((congrArg (fun b => b.get .rbp) k44).trans arg9)),
        ((congrArg (fun b => b.get .r12) k48).trans ((congrArg (fun b => b.get .r12) k44).trans arg10)),
        ((congrArg (fun b => b.get .r13) k48).trans ((congrArg (fun b => b.get .r13) k44).trans arg11)),
        ((congrArg (fun b => b.get .r14) k48).trans ((congrArg (fun b => b.get .r14) k44).trans arg12)),
        ((congrArg (fun b => b.get .r15) k48).trans ((congrArg (fun b => b.get .r15) k44).trans arg13)),
        ((congrArg Mem.read m48).trans ((congrArg Mem.read m44).trans mem))⟩,
      (p44.join p48)⟩

end Lantern.X86_64.BoostApplies
