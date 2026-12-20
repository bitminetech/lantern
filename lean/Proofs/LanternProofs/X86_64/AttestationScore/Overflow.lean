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

theorem blockOverflow (ha : admitted e m a) (_he : Entry m a) :
    ∀ {s}, (backend e m a).overflow s →
    ∃ t, (backend e m a).done (.overflow) t ∧ (backend e m a).segment s t (ticksOverflow .x86_64) ∧ (backend e m a).mem t = m := by
  intro s294   hs
  obtain ⟨h294,arg0,arg1,arg2,arg3,arg4,arg5,mem⟩ := hs
  obtain ⟨s299,E294⟩ : ∃ t, t = step i294 s294 := ⟨_,rfl⟩
  have p294 := atom ha h294 (op:=i294) rfl (by change 299 ≤ 306;decide) E294 rfl rfl rfl .none rfl
  obtain ⟨T294,U294,k294⟩ := i294Write h294.atPc E294
  obtain ⟨h299,m294⟩ := h294.same T294
  have v294 : s299.regs.get .rax = addr (4) := by rw [U294] <;> rfl
  exact ⟨s299,⟨h299,
      v294,
      ((k294 .rbx (by decide)).trans arg0),
      ((k294 .rbp (by decide)).trans arg1),
      ((k294 .r12 (by decide)).trans arg2),
      ((k294 .r13 (by decide)).trans arg3),
      ((k294 .r14 (by decide)).trans arg4),
      ((k294 .r15 (by decide)).trans arg5)⟩,
    p294,
    ((congrArg Mem.read m294).trans mem)⟩

end Lantern.X86_64.AttestationScore
