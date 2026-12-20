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

theorem blockFailed (ha : admitted e m a) (_he : Entry m a) :
    ∀ {s}, (backend e m a).failed s →
    ∃ t, (backend e m a).done 1 t ∧ (backend e m a).segment s t (ticksFailed .x86_64) ∧ (backend e m a).mem t = m := by
  intro s862  hs
  obtain ⟨h862,arg0,arg1,arg2,arg3,arg4,arg5,mem⟩ := hs
  obtain ⟨s867,E862⟩ : ∃ t, t = step i862 s862 := ⟨_,rfl⟩
  have p862 := atom ha h862 (op:=i862) rfl (by change 867 ≤ 868;decide) E862 rfl rfl rfl .none rfl
  obtain ⟨T862,U862,k862⟩ := i862Write h862.atPc E862
  obtain ⟨h867,m862⟩ := h862.same T862
  have v862 : s867.regs.get .rax = addr (1) := by rw [U862] <;> rfl
  exact ⟨s867,⟨h867,
      v862,
      ((k862 .rbx (by decide)).trans arg0),
      ((k862 .rbp (by decide)).trans arg1),
      ((k862 .r12 (by decide)).trans arg2),
      ((k862 .r13 (by decide)).trans arg3),
      ((k862 .r14 (by decide)).trans arg4),
      ((k862 .r15 (by decide)).trans arg5)⟩,
    p862, ((congrArg Mem.read m862).trans mem)⟩

end Lantern.X86_64.BlockRoom
