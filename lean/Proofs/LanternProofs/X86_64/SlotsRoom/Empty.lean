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

theorem blockEmpty (ha : admitted e m a) (_he : Entry m a) :
    ∀ {s p left}, (backend e m a).scanning p 0 left s →
    ∃ t, (backend e m a).publishAt t ∧ (backend e m a).segment s t (scanTest .x86_64) := by
  intro s228 p left hs
  obtain ⟨h228,arg0,arg1,arg2,arg3,arg4,arg5,arg6,arg7,arg8,arg9,arg10,mem⟩ := hs
  obtain ⟨s231,E228⟩ : ∃ t, t = step i228 s228 := ⟨_,rfl⟩
  have p228 := atom ha h228 (op:=i228) rfl (by change 231 ≤ 265;decide) E228 rfl rfl rfl .none rfl
  obtain ⟨T228,F228,k228⟩ := i228Write h228.atPc E228
  obtain ⟨h231,m228⟩ := h228.same T228
  obtain ⟨s253,E231⟩ : ∃ t, t = step i231 s231 := ⟨_,rfl⟩
  have p231 := atom ha h231 (op:=i231) rfl (by change 233 ≤ 265;decide) E231 rfl rfl rfl .none rfl
  have flag231 : Cc.eval .e s231.flags = true := by
    rw [F228,testZero];exact decide_eq_true (by rw [arg3];rfl)
  obtain ⟨T231,k231,_⟩ := jump231 ha h231.atPc h231.guard E231 true flag231
  obtain ⟨h253,m231⟩ := h231.same T231
  exact ⟨s253,⟨h253,
      ((congrArg (fun b => b.get .r8) k231).trans ((congrArg (fun b => b.get .r8) k228).trans arg0)),
      ((congrArg (fun b => b.get .r11) k231).trans ((congrArg (fun b => b.get .r11) k228).trans arg1)),
      ((congrArg (fun b => b.get .rbx) k231).trans ((congrArg (fun b => b.get .rbx) k228).trans arg5)),
      ((congrArg (fun b => b.get .rbp) k231).trans ((congrArg (fun b => b.get .rbp) k228).trans arg6)),
      ((congrArg (fun b => b.get .r12) k231).trans ((congrArg (fun b => b.get .r12) k228).trans arg7)),
      ((congrArg (fun b => b.get .r13) k231).trans ((congrArg (fun b => b.get .r13) k228).trans arg8)),
      ((congrArg (fun b => b.get .r14) k231).trans ((congrArg (fun b => b.get .r14) k228).trans arg9)),
      ((congrArg (fun b => b.get .r15) k231).trans ((congrArg (fun b => b.get .r15) k228).trans arg10)),
      ((congrArg Mem.read m231).trans ((congrArg Mem.read m228).trans mem))⟩,
    (p228.join p231)⟩

end Lantern.X86_64.SlotsRoom
