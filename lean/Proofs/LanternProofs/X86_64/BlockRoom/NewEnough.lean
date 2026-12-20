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

theorem blockNewEnough (ha : admitted e m a) (he : Entry m a) :
    ∀ {s left}, a.fork = .phase0 → left < cap → (backend e m a).newEnough left s →
    ∃ t, (if a.attBytes ≤ left then (backend e m a).succeed t else (backend e m a).failed t) ∧ (backend e m a).segment s t (ticksNewEnough .x86_64) := by
  intro s851 left hp hl hs
  obtain ⟨h851,arg0,arg1,arg2,arg3,arg4,arg5,arg6,arg7,mem⟩ := hs
  obtain ⟨s854,E851⟩ : ∃ t, t = step i851 s851 := ⟨_,rfl⟩
  have p851 := atom ha h851 (op:=i851) rfl (by change 854 ≤ 868;decide) E851 rfl rfl rfl .none rfl
  obtain ⟨T851,F851,k851⟩ := i851Write h851.atPc E851
  obtain ⟨h854,m851⟩ := h851.same T851
  by_cases ok : a.attBytes ≤ left
  · simp only [ite_eq_left ok]
    obtain ⟨s856,E854⟩ : ∃ t, t = step i854 s854 := ⟨_,rfl⟩
    have p854 := atom ha h854 (op:=i854) rfl (by change 856 ≤ 868;decide) E854 rfl rfl rfl .none rfl
    have flag854 : Cc.eval .b s854.flags = false := by
      rw [F851,arg1,arg0,below _ _ (hl) ((he.registry (phaseLegacy a hp)).attLt hp)];exact decide_eq_false (Nat.not_lt.mpr ok)
    obtain ⟨T854,k854,_⟩ := jump854 ha h854.atPc h854.guard E854 false flag854
    obtain ⟨h856,m854⟩ := h854.same T854
    exact ⟨s856,⟨h856,
        ((congrArg (fun b => b.get .rbx) k854).trans ((congrArg (fun b => b.get .rbx) k851).trans arg2)),
        ((congrArg (fun b => b.get .rbp) k854).trans ((congrArg (fun b => b.get .rbp) k851).trans arg3)),
        ((congrArg (fun b => b.get .r12) k854).trans ((congrArg (fun b => b.get .r12) k851).trans arg4)),
        ((congrArg (fun b => b.get .r13) k854).trans ((congrArg (fun b => b.get .r13) k851).trans arg5)),
        ((congrArg (fun b => b.get .r14) k854).trans ((congrArg (fun b => b.get .r14) k851).trans arg6)),
        ((congrArg (fun b => b.get .r15) k854).trans ((congrArg (fun b => b.get .r15) k851).trans arg7)),
        ((congrArg Mem.read m854).trans ((congrArg Mem.read m851).trans mem))⟩,
      (p851.join p854)⟩
  · simp only [ite_eq_right ok]
    obtain ⟨s862,E854⟩ : ∃ t, t = step i854 s854 := ⟨_,rfl⟩
    have p854 := atom ha h854 (op:=i854) rfl (by change 856 ≤ 868;decide) E854 rfl rfl rfl .none rfl
    have flag854 : Cc.eval .b s854.flags = true := by
      rw [F851,arg1,arg0,below _ _ (hl) ((he.registry (phaseLegacy a hp)).attLt hp)];exact decide_eq_true (Nat.lt_of_not_le ok)
    obtain ⟨T854,k854,_⟩ := jump854 ha h854.atPc h854.guard E854 true flag854
    obtain ⟨h862,m854⟩ := h854.same T854
    exact ⟨s862,⟨h862,
        ((congrArg (fun b => b.get .rbx) k854).trans ((congrArg (fun b => b.get .rbx) k851).trans arg2)),
        ((congrArg (fun b => b.get .rbp) k854).trans ((congrArg (fun b => b.get .rbp) k851).trans arg3)),
        ((congrArg (fun b => b.get .r12) k854).trans ((congrArg (fun b => b.get .r12) k851).trans arg4)),
        ((congrArg (fun b => b.get .r13) k854).trans ((congrArg (fun b => b.get .r13) k851).trans arg5)),
        ((congrArg (fun b => b.get .r14) k854).trans ((congrArg (fun b => b.get .r14) k851).trans arg6)),
        ((congrArg (fun b => b.get .r15) k854).trans ((congrArg (fun b => b.get .r15) k851).trans arg7)),
        ((congrArg Mem.read m854).trans ((congrArg Mem.read m851).trans mem))⟩,
      (p851.join p854)⟩

end Lantern.X86_64.BlockRoom
