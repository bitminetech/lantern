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

theorem blockOldEnough (ha : admitted e m a) (he : Entry m a) :
    ∀ {s left}, a.fork = .phase0 → left < cap → (backend e m a).oldEnough left s →
    ∃ t, (if a.attBytes ≤ left then (backend e m a).curStart t else (backend e m a).failed t) ∧ (backend e m a).segment s t (ticksOldEnough .x86_64) := by
  intro s803 left hp hl hs
  obtain ⟨h803,arg0,arg1,arg2,arg3,arg4,arg5,arg6,arg7,arg8,arg9,mem⟩ := hs
  obtain ⟨s806,E803⟩ : ∃ t, t = step i803 s803 := ⟨_,rfl⟩
  have p803 := atom ha h803 (op:=i803) rfl (by change 806 ≤ 868;decide) E803 rfl rfl rfl .none rfl
  obtain ⟨T803,F803,k803⟩ := i803Write h803.atPc E803
  obtain ⟨h806,m803⟩ := h803.same T803
  by_cases ok : a.attBytes ≤ left
  · simp only [ite_eq_left ok]
    obtain ⟨s808,E806⟩ : ∃ t, t = step i806 s806 := ⟨_,rfl⟩
    have p806 := atom ha h806 (op:=i806) rfl (by change 808 ≤ 868;decide) E806 rfl rfl rfl .none rfl
    have flag806 : Cc.eval .b s806.flags = false := by
      rw [F803,arg3,arg2,below _ _ (hl) ((he.registry (phaseLegacy a hp)).attLt hp)];exact decide_eq_false (Nat.not_lt.mpr ok)
    obtain ⟨T806,k806,_⟩ := jump806 ha h806.atPc h806.guard E806 false flag806
    obtain ⟨h808,m806⟩ := h806.same T806
    exact ⟨s808,⟨h808,
        ((congrArg (fun b => b.get .rdi) k806).trans ((congrArg (fun b => b.get .rdi) k803).trans arg0)),
        ((congrArg (fun b => b.get .r10) k806).trans ((congrArg (fun b => b.get .r10) k803).trans arg1)),
        ((congrArg (fun b => b.get .r11) k806).trans ((congrArg (fun b => b.get .r11) k803).trans arg2)),
        ((congrArg (fun b => b.get .rbx) k806).trans ((congrArg (fun b => b.get .rbx) k803).trans arg4)),
        ((congrArg (fun b => b.get .rbp) k806).trans ((congrArg (fun b => b.get .rbp) k803).trans arg5)),
        ((congrArg (fun b => b.get .r12) k806).trans ((congrArg (fun b => b.get .r12) k803).trans arg6)),
        ((congrArg (fun b => b.get .r13) k806).trans ((congrArg (fun b => b.get .r13) k803).trans arg7)),
        ((congrArg (fun b => b.get .r14) k806).trans ((congrArg (fun b => b.get .r14) k803).trans arg8)),
        ((congrArg (fun b => b.get .r15) k806).trans ((congrArg (fun b => b.get .r15) k803).trans arg9)),
        ((congrArg Mem.read m806).trans ((congrArg Mem.read m803).trans mem))⟩,
      (p803.join p806)⟩
  · simp only [ite_eq_right ok]
    obtain ⟨s862,E806⟩ : ∃ t, t = step i806 s806 := ⟨_,rfl⟩
    have p806 := atom ha h806 (op:=i806) rfl (by change 808 ≤ 868;decide) E806 rfl rfl rfl .none rfl
    have flag806 : Cc.eval .b s806.flags = true := by
      rw [F803,arg3,arg2,below _ _ (hl) ((he.registry (phaseLegacy a hp)).attLt hp)];exact decide_eq_true (Nat.lt_of_not_le ok)
    obtain ⟨T806,k806,_⟩ := jump806 ha h806.atPc h806.guard E806 true flag806
    obtain ⟨h862,m806⟩ := h806.same T806
    exact ⟨s862,⟨h862,
        ((congrArg (fun b => b.get .rbx) k806).trans ((congrArg (fun b => b.get .rbx) k803).trans arg4)),
        ((congrArg (fun b => b.get .rbp) k806).trans ((congrArg (fun b => b.get .rbp) k803).trans arg5)),
        ((congrArg (fun b => b.get .r12) k806).trans ((congrArg (fun b => b.get .r12) k803).trans arg6)),
        ((congrArg (fun b => b.get .r13) k806).trans ((congrArg (fun b => b.get .r13) k803).trans arg7)),
        ((congrArg (fun b => b.get .r14) k806).trans ((congrArg (fun b => b.get .r14) k803).trans arg8)),
        ((congrArg (fun b => b.get .r15) k806).trans ((congrArg (fun b => b.get .r15) k803).trans arg9)),
        ((congrArg Mem.read m806).trans ((congrArg Mem.read m803).trans mem))⟩,
      (p803.join p806)⟩

end Lantern.X86_64.BlockRoom
