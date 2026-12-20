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

theorem blockSucceed (ha : admitted e m a) (_he : Entry m a) :
    ∀ {s}, (backend e m a).succeed s →
    ∃ t, (backend e m a).done 0 t ∧ (backend e m a).segment s t (ticksSucceed .x86_64) ∧ (backend e m a).mem t = m := by
  intro s856  hs
  obtain ⟨h856,arg0,arg1,arg2,arg3,arg4,arg5,mem⟩ := hs
  obtain ⟨s861,E856⟩ : ∃ t, t = step i856 s856 := ⟨_,rfl⟩
  have p856 := atom ha h856 (op:=i856) rfl (by change 861 ≤ 868;decide) E856 rfl rfl rfl .none rfl
  obtain ⟨T856,U856,k856⟩ := i856Write h856.atPc E856
  obtain ⟨h861,m856⟩ := h856.same T856
  have v856 : s861.regs.get .rax = addr (0) := by rw [U856] <;> rfl
  exact ⟨s861,⟨h861,
      v856,
      ((k856 .rbx (by decide)).trans arg0),
      ((k856 .rbp (by decide)).trans arg1),
      ((k856 .r12 (by decide)).trans arg2),
      ((k856 .r13 (by decide)).trans arg3),
      ((k856 .r14 (by decide)).trans arg4),
      ((k856 .r15 (by decide)).trans arg5)⟩,
    p856, ((congrArg Mem.read m856).trans mem)⟩

end Lantern.X86_64.BlockRoom
