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

theorem blockUnknown (ha : admitted e m a) (_he : Entry m a) :
    ∀ {s}, (backend e m a).unknown s →
    ∃ t, (backend e m a).done (.unknown) t ∧ (backend e m a).segment s t (ticksUnknown .x86_64) ∧ (backend e m a).mem t = m := by
  intro s300   hs
  obtain ⟨h300,arg0,arg1,arg2,arg3,arg4,arg5,mem⟩ := hs
  obtain ⟨s305,E300⟩ : ∃ t, t = step i300 s300 := ⟨_,rfl⟩
  have p300 := atom ha h300 (op:=i300) rfl (by change 305 ≤ 306;decide) E300 rfl rfl rfl .none rfl
  obtain ⟨T300,U300,k300⟩ := i300Write h300.atPc E300
  obtain ⟨h305,m300⟩ := h300.same T300
  have v300 : s305.regs.get .rax = addr (33) := by rw [U300] <;> rfl
  exact ⟨s305,⟨h305,
      v300,
      ((k300 .rbx (by decide)).trans arg0),
      ((k300 .rbp (by decide)).trans arg1),
      ((k300 .r12 (by decide)).trans arg2),
      ((k300 .r13 (by decide)).trans arg3),
      ((k300 .r14 (by decide)).trans arg4),
      ((k300 .r15 (by decide)).trans arg5)⟩,
    p300,
    ((congrArg Mem.read m300).trans mem)⟩

end Lantern.X86_64.AttestationScore
