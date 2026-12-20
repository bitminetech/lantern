import LanternProofs.AttestationScore.Backend
import LanternProofs.X86_64.AttestationScore.Frame
namespace Lantern.X86_64.AttestationScore

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.AttestationScore Lantern.Contract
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

theorem blockMatchStatus (ha : admitted e m a) (_he : Entry m a) :
    ∀ {s i n w p}, i+n+1 = a.validators → p < cap → (backend e m a).matchStatus i n w p s →
    ∃ t, (if selector m a = p then (backend e m a).addWeight i n w t else (backend e m a).nextV i n w t) ∧ (backend e m a).segment s t (ticksMatchStatus .x86_64) := by
  intro s252 i n w p hi hp hs
  obtain ⟨h252,arg0,arg1,arg2,arg3,arg4,arg5,arg6,arg7,arg8,arg9,arg10,arg11,arg12,arg13,arg14,mem⟩ := hs
  obtain ⟨s255,E252⟩ : ∃ t, t = step i252 s252 := ⟨_,rfl⟩
  have p252 := atom ha h252 (op:=i252) rfl (by change 255 ≤ 306;decide) E252 rfl rfl rfl .none rfl
  obtain ⟨T252,F252,k252⟩ := i252Write h252.atPc E252
  obtain ⟨h255,m252⟩ := h252.same T252
  have hx : selector m a < cap := SeenSize.u64At_lt ..
  have hy : p < cap := hp
  have hh : addr (selector m a) = addr (p) ↔ selector m a = p := by
    rw [← BitVec.toNat_inj,addrNat hx,addrNat hy]
  by_cases ok : selector m a = p
  · simp only [ite_eq_left ok]
    have same : addr (selector m a) = addr (p) := hh.mpr ok
    obtain ⟨s257,E255⟩ : ∃ t, t = step i255 s255 := ⟨_,rfl⟩
    have p255 := atom ha h255 (op:=i255) rfl (by change 257 ≤ 306;decide) E255 rfl rfl rfl .none rfl
    have flag255 : Cc.eval .ne s255.flags = false := by
      rw [F252,arg7,arg8];simp [Cc.eval,Flags.sub,Flags.fromResult,Flags.subResult,Value.isZero,trunc_q,show ∀ a b : BitVec 64, a - b = 0#64 ↔ a = b from by intros; bv_omega,same]
    obtain ⟨T255,k255,_⟩ := jump255 ha h255.atPc h255.guard E255 false flag255
    obtain ⟨h257,m255⟩ := h255.same T255
    exact ⟨s257,⟨h257,
        ((congrArg (fun b => b.get .rsi) k255).trans ((congrArg (fun b => b.get .rsi) k252).trans arg0)),
        ((congrArg (fun b => b.get .rdx) k255).trans ((congrArg (fun b => b.get .rdx) k252).trans arg1)),
        ((congrArg (fun b => b.get .rcx) k255).trans ((congrArg (fun b => b.get .rcx) k252).trans arg2)),
        ((congrArg (fun b => b.get .r8) k255).trans ((congrArg (fun b => b.get .r8) k252).trans arg3)),
        ((congrArg (fun b => b.get .r9) k255).trans ((congrArg (fun b => b.get .r9) k252).trans arg4)),
        ((congrArg (fun b => b.get .r10) k255).trans ((congrArg (fun b => b.get .r10) k252).trans arg5)),
        ((congrArg (fun b => b.get .r11) k255).trans ((congrArg (fun b => b.get .r11) k252).trans arg6)),
        ((congrArg (fun b => b.get .rbx) k255).trans ((congrArg (fun b => b.get .rbx) k252).trans arg9)),
        ((congrArg (fun b => b.get .rbp) k255).trans ((congrArg (fun b => b.get .rbp) k252).trans arg10)),
        ((congrArg (fun b => b.get .r12) k255).trans ((congrArg (fun b => b.get .r12) k252).trans arg11)),
        ((congrArg (fun b => b.get .r13) k255).trans ((congrArg (fun b => b.get .r13) k252).trans arg12)),
        ((congrArg (fun b => b.get .r14) k255).trans ((congrArg (fun b => b.get .r14) k252).trans arg13)),
        ((congrArg (fun b => b.get .r15) k255).trans ((congrArg (fun b => b.get .r15) k252).trans arg14)),
        ((congrArg Mem.read m255).trans ((congrArg Mem.read m252).trans mem))⟩,
      (p252.join p255)⟩
  · simp only [ite_eq_right ok]
    have same : ¬ addr (selector m a) = addr (p) := fun eq => ok (hh.mp eq)
    obtain ⟨s270,E255⟩ : ∃ t, t = step i255 s255 := ⟨_,rfl⟩
    have p255 := atom ha h255 (op:=i255) rfl (by change 257 ≤ 306;decide) E255 rfl rfl rfl .none rfl
    have flag255 : Cc.eval .ne s255.flags = true := by
      rw [F252,arg7,arg8];simp [Cc.eval,Flags.sub,Flags.fromResult,Flags.subResult,Value.isZero,trunc_q,show ∀ a b : BitVec 64, a - b = 0#64 ↔ a = b from by intros; bv_omega,same]
    obtain ⟨T255,k255,_⟩ := jump255 ha h255.atPc h255.guard E255 true flag255
    obtain ⟨h270,m255⟩ := h255.same T255
    exact ⟨s270,⟨h270,
        ((congrArg (fun b => b.get .rsi) k255).trans ((congrArg (fun b => b.get .rsi) k252).trans arg0)),
        ((congrArg (fun b => b.get .rdx) k255).trans ((congrArg (fun b => b.get .rdx) k252).trans arg1)),
        ((congrArg (fun b => b.get .rcx) k255).trans ((congrArg (fun b => b.get .rcx) k252).trans arg2)),
        ((congrArg (fun b => b.get .r8) k255).trans ((congrArg (fun b => b.get .r8) k252).trans arg3)),
        ((congrArg (fun b => b.get .r9) k255).trans ((congrArg (fun b => b.get .r9) k252).trans arg4)),
        ((congrArg (fun b => b.get .r10) k255).trans ((congrArg (fun b => b.get .r10) k252).trans arg5)),
        ((congrArg (fun b => b.get .r11) k255).trans ((congrArg (fun b => b.get .r11) k252).trans arg6)),
        ((congrArg (fun b => b.get .rbx) k255).trans ((congrArg (fun b => b.get .rbx) k252).trans arg9)),
        ((congrArg (fun b => b.get .rbp) k255).trans ((congrArg (fun b => b.get .rbp) k252).trans arg10)),
        ((congrArg (fun b => b.get .r12) k255).trans ((congrArg (fun b => b.get .r12) k252).trans arg11)),
        ((congrArg (fun b => b.get .r13) k255).trans ((congrArg (fun b => b.get .r13) k252).trans arg12)),
        ((congrArg (fun b => b.get .r14) k255).trans ((congrArg (fun b => b.get .r14) k252).trans arg13)),
        ((congrArg (fun b => b.get .r15) k255).trans ((congrArg (fun b => b.get .r15) k252).trans arg14)),
        ((congrArg Mem.read m255).trans ((congrArg Mem.read m252).trans mem))⟩,
      (p252.join p255)⟩

end Lantern.X86_64.AttestationScore
