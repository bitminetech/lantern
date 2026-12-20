import LanternProofs.BlockRoom.Backend
import LanternProofs.X86_64.BlockRoom.Frame
namespace Lantern.X86_64.BlockRoom

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.BlockRoom Lantern.Contract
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

theorem blockOldTest (ha : admitted e m a) (_he : Entry m a) :
    ∀ {s n p left}, n < cap → (backend e m a).oldTest p n left s →
    ∃ t, (if n = 0 then (backend e m a).oldEnough left t else (backend e m a).oldItem p (n-1) left t) ∧ (backend e m a).segment s t (ticksOldTest .x86_64) := by
  intro s783 n p left hl hs
  obtain ⟨h783,arg0,arg1,arg2,arg3,arg4,arg5,arg6,arg7,arg8,arg9,arg10,arg11,mem⟩ := hs
  by_cases ok : n = 0
  · simp only [ite_eq_left ok]
    obtain ⟨s786,E783⟩ : ∃ t, t = step i783 s783 := ⟨_,rfl⟩
    have p783 := atom ha h783 (op:=i783) rfl (by change 786 ≤ 868;decide) E783 rfl rfl rfl .none rfl
    obtain ⟨T783,F783,k783⟩ := i783Write h783.atPc E783
    obtain ⟨h786,m783⟩ := h783.same T783
    obtain ⟨s803,E786⟩ : ∃ t, t = step i786 s786 := ⟨_,rfl⟩
    have p786 := atom ha h786 (op:=i786) rfl (by change 788 ≤ 868;decide) E786 rfl rfl rfl .none rfl
    have flag786 : Cc.eval .e s786.flags = true := by
      rw [F783,testZero];exact decide_eq_true (by rw [arg4,ok];rfl)
    obtain ⟨T786,k786,_⟩ := jump786 ha h786.atPc h786.guard E786 true flag786
    obtain ⟨h803,m786⟩ := h786.same T786
    exact ⟨s803,⟨h803,
        ((congrArg (fun b => b.get .rdi) k786).trans ((congrArg (fun b => b.get .rdi) k783).trans arg0)),
        ((congrArg (fun b => b.get .r10) k786).trans ((congrArg (fun b => b.get .r10) k783).trans arg1)),
        ((congrArg (fun b => b.get .r11) k786).trans ((congrArg (fun b => b.get .r11) k783).trans arg2)),
        ((congrArg (fun b => b.get .rdx) k786).trans ((congrArg (fun b => b.get .rdx) k783).trans arg5)),
        ((congrArg (fun b => b.get .rbx) k786).trans ((congrArg (fun b => b.get .rbx) k783).trans arg6)),
        ((congrArg (fun b => b.get .rbp) k786).trans ((congrArg (fun b => b.get .rbp) k783).trans arg7)),
        ((congrArg (fun b => b.get .r12) k786).trans ((congrArg (fun b => b.get .r12) k783).trans arg8)),
        ((congrArg (fun b => b.get .r13) k786).trans ((congrArg (fun b => b.get .r13) k783).trans arg9)),
        ((congrArg (fun b => b.get .r14) k786).trans ((congrArg (fun b => b.get .r14) k783).trans arg10)),
        ((congrArg (fun b => b.get .r15) k786).trans ((congrArg (fun b => b.get .r15) k783).trans arg11)),
        ((congrArg Mem.read m786).trans ((congrArg Mem.read m783).trans mem))⟩,
      (p783.join p786)⟩
  · simp only [ite_eq_right ok]
    obtain ⟨s786,E783⟩ : ∃ t, t = step i783 s783 := ⟨_,rfl⟩
    have p783 := atom ha h783 (op:=i783) rfl (by change 786 ≤ 868;decide) E783 rfl rfl rfl .none rfl
    obtain ⟨T783,F783,k783⟩ := i783Write h783.atPc E783
    obtain ⟨h786,m783⟩ := h783.same T783
    obtain ⟨s788,E786⟩ : ∃ t, t = step i786 s786 := ⟨_,rfl⟩
    have p786 := atom ha h786 (op:=i786) rfl (by change 788 ≤ 868;decide) E786 rfl rfl rfl .none rfl
    have flag786 : Cc.eval .e s786.flags = false := by
      rw [F783,testZero];exact decide_eq_false (by rw [arg4];exact notZero (Nat.pos_of_ne_zero ok) hl)
    obtain ⟨T786,k786,_⟩ := jump786 ha h786.atPc h786.guard E786 false flag786
    obtain ⟨h788,m786⟩ := h786.same T786
    exact ⟨s788,⟨h788,
        ((congrArg (fun b => b.get .rdi) k786).trans ((congrArg (fun b => b.get .rdi) k783).trans arg0)),
        ((congrArg (fun b => b.get .r10) k786).trans ((congrArg (fun b => b.get .r10) k783).trans arg1)),
        ((congrArg (fun b => b.get .r11) k786).trans ((congrArg (fun b => b.get .r11) k783).trans arg2)),
        ((congrArg (fun b => b.get .rax) k786).trans ((congrArg (fun b => b.get .rax) k783).trans arg3)),
        (((congrArg (fun b => b.get .r9) k786).trans ((congrArg (fun b => b.get .r9) k783).trans arg4)).trans (congrArg addr (show n = n-1+1 by omega))),
        ((congrArg (fun b => b.get .rdx) k786).trans ((congrArg (fun b => b.get .rdx) k783).trans arg5)),
        ((congrArg (fun b => b.get .rbx) k786).trans ((congrArg (fun b => b.get .rbx) k783).trans arg6)),
        ((congrArg (fun b => b.get .rbp) k786).trans ((congrArg (fun b => b.get .rbp) k783).trans arg7)),
        ((congrArg (fun b => b.get .r12) k786).trans ((congrArg (fun b => b.get .r12) k783).trans arg8)),
        ((congrArg (fun b => b.get .r13) k786).trans ((congrArg (fun b => b.get .r13) k783).trans arg9)),
        ((congrArg (fun b => b.get .r14) k786).trans ((congrArg (fun b => b.get .r14) k783).trans arg10)),
        ((congrArg (fun b => b.get .r15) k786).trans ((congrArg (fun b => b.get .r15) k783).trans arg11)),
        ((congrArg Mem.read m786).trans ((congrArg Mem.read m783).trans mem))⟩,
      (p783.join p786)⟩

end Lantern.X86_64.BlockRoom
