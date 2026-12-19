import LanternProofs.SlotsRoom
import LanternProofs.X86_64.SlotsRoom.Frame
namespace Lantern.X86_64.SlotsRoom

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.SlotsRoom Lantern.Contract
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

theorem blockEpoch (ha : admitted e m a) (he : Entry m a) :
    ∀ {s h}, (backend e m a).epochAt h s →
    ∃ t, (if a.epochs = 0 then (backend e m a).publishAt t else (backend e m a).pendingAt h t) ∧ (backend e m a).segment s t (epochTest .x86_64) := by
  intro s191 h hs
  obtain ⟨h191,arg0,arg1,arg2,arg3,arg4,arg5,arg6,arg7,arg8,arg9,mem⟩ := hs

  by_cases ok : a.epochs = 0
  · simp only [ite_eq_left ok]
    obtain ⟨s194,E191⟩ : ∃ t, t = step i191 s191 := ⟨_,rfl⟩
    have p191 := atom ha h191 (op:=i191) rfl (by change 194 ≤ 265;decide) E191 rfl rfl rfl .none rfl
    obtain ⟨T191,F191,k191⟩ := i191Write h191.atPc E191
    obtain ⟨h194,m191⟩ := h191.same T191
    obtain ⟨s253,E194⟩ : ∃ t, t = step i194 s194 := ⟨_,rfl⟩
    have p194 := atom ha h194 (op:=i194) rfl (by change 196 ≤ 265;decide) E194 rfl rfl rfl .none rfl
    have flag194 : Cc.eval .e s194.flags = true := by
      rw [F191,testZero];exact decide_eq_true (by rw [arg2,ok];rfl)
    obtain ⟨T194,k194,_⟩ := jump194 ha h194.atPc h194.guard E194 true flag194
    obtain ⟨h253,m194⟩ := h194.same T194
    exact ⟨s253,⟨h253,
        ((congrArg (fun b => b.get .r8) k194).trans ((congrArg (fun b => b.get .r8) k191).trans arg3)),
        ((congrArg (fun b => b.get .r11) k194).trans ((congrArg (fun b => b.get .r11) k191).trans arg2)),
        ((congrArg (fun b => b.get .rbx) k194).trans ((congrArg (fun b => b.get .rbx) k191).trans arg4)),
        ((congrArg (fun b => b.get .rbp) k194).trans ((congrArg (fun b => b.get .rbp) k191).trans arg5)),
        ((congrArg (fun b => b.get .r12) k194).trans ((congrArg (fun b => b.get .r12) k191).trans arg6)),
        ((congrArg (fun b => b.get .r13) k194).trans ((congrArg (fun b => b.get .r13) k191).trans arg7)),
        ((congrArg (fun b => b.get .r14) k194).trans ((congrArg (fun b => b.get .r14) k191).trans arg8)),
        ((congrArg (fun b => b.get .r15) k194).trans ((congrArg (fun b => b.get .r15) k191).trans arg9)),
        ((congrArg Mem.read m194).trans ((congrArg Mem.read m191).trans mem))⟩,
      (p191.join p194)⟩
  · simp only [ite_eq_right ok]
    obtain ⟨s194,E191⟩ : ∃ t, t = step i191 s191 := ⟨_,rfl⟩
    have p191 := atom ha h191 (op:=i191) rfl (by change 194 ≤ 265;decide) E191 rfl rfl rfl .none rfl
    obtain ⟨T191,F191,k191⟩ := i191Write h191.atPc E191
    obtain ⟨h194,m191⟩ := h191.same T191
    obtain ⟨s196,E194⟩ : ∃ t, t = step i194 s194 := ⟨_,rfl⟩
    have p194 := atom ha h194 (op:=i194) rfl (by change 196 ≤ 265;decide) E194 rfl rfl rfl .none rfl
    have flag194 : Cc.eval .e s194.flags = false := by
      rw [F191,testZero];exact decide_eq_false (by rw [arg2];exact notZero (Nat.pos_of_ne_zero ok) (he.epochsLt))
    obtain ⟨T194,k194,_⟩ := jump194 ha h194.atPc h194.guard E194 false flag194
    obtain ⟨h196,m194⟩ := h194.same T194
    exact ⟨s196,⟨h196,
        ((congrArg (fun b => b.get .rdi) k194).trans ((congrArg (fun b => b.get .rdi) k191).trans arg0)),
        ((congrArg (fun b => b.get .r10) k194).trans ((congrArg (fun b => b.get .r10) k191).trans arg1)),
        ((congrArg (fun b => b.get .r11) k194).trans ((congrArg (fun b => b.get .r11) k191).trans arg2)),
        ((congrArg (fun b => b.get .r8) k194).trans ((congrArg (fun b => b.get .r8) k191).trans arg3)),
        ((congrArg (fun b => b.get .rbx) k194).trans ((congrArg (fun b => b.get .rbx) k191).trans arg4)),
        ((congrArg (fun b => b.get .rbp) k194).trans ((congrArg (fun b => b.get .rbp) k191).trans arg5)),
        ((congrArg (fun b => b.get .r12) k194).trans ((congrArg (fun b => b.get .r12) k191).trans arg6)),
        ((congrArg (fun b => b.get .r13) k194).trans ((congrArg (fun b => b.get .r13) k191).trans arg7)),
        ((congrArg (fun b => b.get .r14) k194).trans ((congrArg (fun b => b.get .r14) k191).trans arg8)),
        ((congrArg (fun b => b.get .r15) k194).trans ((congrArg (fun b => b.get .r15) k191).trans arg9)),
        ((congrArg Mem.read m194).trans ((congrArg Mem.read m191).trans mem))⟩,
      (p191.join p194)⟩

end Lantern.X86_64.SlotsRoom
