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

theorem blockFinish (ha : admitted e m a) (_he : Entry m a) :
    ∀ {s}, (backend e m a).finish s →
    ∃ t, (backend e m a).succeed t ∧ (backend e m a).segment s t (ticksFinish .x86_64) := by
  intro s735  hs
  obtain ⟨h735,arg0,arg1,arg2,arg3,arg4,arg5,mem⟩ := hs
  obtain ⟨s856,E735⟩ : ∃ t, t = step i735 s735 := ⟨_,rfl⟩
  have p735 := atom ha h735 (op:=i735) rfl (by change 737 ≤ 868;decide) E735 rfl rfl rfl .none rfl
  obtain ⟨T735,k735⟩ := jump735 ha h735.atPc h735.guard E735
  obtain ⟨h856,m735⟩ := h735.same T735
  exact ⟨s856,⟨h856,
      ((congrArg (fun b => b.get .rbx) k735).trans arg0),
      ((congrArg (fun b => b.get .rbp) k735).trans arg1),
      ((congrArg (fun b => b.get .r12) k735).trans arg2),
      ((congrArg (fun b => b.get .r13) k735).trans arg3),
      ((congrArg (fun b => b.get .r14) k735).trans arg4),
      ((congrArg (fun b => b.get .r15) k735).trans arg5),
      ((congrArg Mem.read m735).trans mem)⟩,
    p735⟩

end Lantern.X86_64.BlockRoom
