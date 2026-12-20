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

theorem blockFinalTest (ha : admitted e m a) (_he : Entry m a) :
    ∀ {s w}, (backend e m a).finalTest w s →
    ∃ t, (if w < cap then (backend e m a).publish w t else (backend e m a).overflow t) ∧ (backend e m a).segment s t (ticksFinalTest .x86_64) := by
  intro s283 w  hs
  obtain ⟨h283,arg0,arg1,arg2,arg3,arg4,arg5,arg6,arg7,arg8,mem⟩ := hs
  obtain ⟨s286,E283⟩ : ∃ t, t = step i283 s283 := ⟨_,rfl⟩
  have p283 := atom ha h283 (op:=i283) rfl (by change 286 ≤ 306;decide) E283 rfl rfl rfl .none rfl
  obtain ⟨T283,F283,k283⟩ := i283Write h283.atPc E283
  obtain ⟨h286,m283⟩ := h283.same T283
  by_cases ok : w < cap
  · simp only [ite_eq_left ok]
    have test : packed 0 w = 0 := by simp [packed,ok]
    obtain ⟨s288,E286⟩ : ∃ t, t = step i286 s286 := ⟨_,rfl⟩
    have p286 := atom ha h286 (op:=i286) rfl (by change 288 ≤ 306;decide) E286 rfl rfl rfl .none rfl
    have flag286 : Cc.eval .ne s286.flags = false := by
      rw [F283,arg1,test];rfl
    obtain ⟨T286,k286,_⟩ := jump286 ha h286.atPc h286.guard E286 false flag286
    obtain ⟨h288,m286⟩ := h286.same T286
    exact ⟨s288,⟨h288,
        ((congrArg (fun b => b.get .rdx) k286).trans ((congrArg (fun b => b.get .rdx) k283).trans arg0)),
        (((congrArg (fun b => b.get .r11) k286).trans ((congrArg (fun b => b.get .r11) k283).trans arg2)).trans (congrArg addr (Nat.mod_eq_of_lt ok))),
        ((congrArg (fun b => b.get .rbx) k286).trans ((congrArg (fun b => b.get .rbx) k283).trans arg3)),
        ((congrArg (fun b => b.get .rbp) k286).trans ((congrArg (fun b => b.get .rbp) k283).trans arg4)),
        ((congrArg (fun b => b.get .r12) k286).trans ((congrArg (fun b => b.get .r12) k283).trans arg5)),
        ((congrArg (fun b => b.get .r13) k286).trans ((congrArg (fun b => b.get .r13) k283).trans arg6)),
        ((congrArg (fun b => b.get .r14) k286).trans ((congrArg (fun b => b.get .r14) k283).trans arg7)),
        ((congrArg (fun b => b.get .r15) k286).trans ((congrArg (fun b => b.get .r15) k283).trans arg8)),
        ((congrArg Mem.read m286).trans ((congrArg Mem.read m283).trans mem))⟩,
      (p283.join p286)⟩
  · simp only [ite_eq_right ok]
    have test : packed 0 w = 1 := by simp [packed,ok]
    obtain ⟨s294,E286⟩ : ∃ t, t = step i286 s286 := ⟨_,rfl⟩
    have p286 := atom ha h286 (op:=i286) rfl (by change 288 ≤ 306;decide) E286 rfl rfl rfl .none rfl
    have flag286 : Cc.eval .ne s286.flags = true := by
      rw [F283,arg1,test];rfl
    obtain ⟨T286,k286,_⟩ := jump286 ha h286.atPc h286.guard E286 true flag286
    obtain ⟨h294,m286⟩ := h286.same T286
    exact ⟨s294,⟨h294,
        ((congrArg (fun b => b.get .rbx) k286).trans ((congrArg (fun b => b.get .rbx) k283).trans arg3)),
        ((congrArg (fun b => b.get .rbp) k286).trans ((congrArg (fun b => b.get .rbp) k283).trans arg4)),
        ((congrArg (fun b => b.get .r12) k286).trans ((congrArg (fun b => b.get .r12) k283).trans arg5)),
        ((congrArg (fun b => b.get .r13) k286).trans ((congrArg (fun b => b.get .r13) k283).trans arg6)),
        ((congrArg (fun b => b.get .r14) k286).trans ((congrArg (fun b => b.get .r14) k283).trans arg7)),
        ((congrArg (fun b => b.get .r15) k286).trans ((congrArg (fun b => b.get .r15) k283).trans arg8)),
        ((congrArg Mem.read m286).trans ((congrArg Mem.read m283).trans mem))⟩,
      (p283.join p286)⟩

end Lantern.X86_64.AttestationScore
