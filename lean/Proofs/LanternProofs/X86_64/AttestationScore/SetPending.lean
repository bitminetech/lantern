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

theorem blockSetPending (ha : admitted e m a) (_he : Entry m a) :
    ∀ {s i n w j}, i+n+1 = a.validators → j < a.nodes → (backend e m a).setPending i n w j s →
    ∃ t, (backend e m a).walkTest i n w j 2 t ∧ (backend e m a).segment s t (ticksSetPending .x86_64) := by
  intro s194 i n w j hi hj hs
  obtain ⟨h194,arg0,arg1,arg2,arg3,arg4,arg5,arg6,arg7,arg8,arg9,arg10,arg11,arg12,arg13,mem⟩ := hs
  obtain ⟨s199,E194⟩ : ∃ t, t = step i194 s194 := ⟨_,rfl⟩
  have p194 := atom ha h194 (op:=i194) rfl (by change 199 ≤ 306;decide) E194 rfl rfl rfl .none rfl
  obtain ⟨T194,U194,k194⟩ := i194Write h194.atPc E194
  obtain ⟨h199,m194⟩ := h194.same T194
  have v194 : s199.regs.get .rdi = addr (2) := by rw [U194] <;> rfl
  exact ⟨s199,⟨h199,
      ((k194 .rsi (by decide)).trans arg0),
      ((k194 .rdx (by decide)).trans arg1),
      ((k194 .rcx (by decide)).trans arg2),
      ((k194 .r8 (by decide)).trans arg3),
      ((k194 .r9 (by decide)).trans arg4),
      ((k194 .r10 (by decide)).trans arg5),
      ((k194 .r11 (by decide)).trans arg6),
      ((k194 .rax (by decide)).trans arg7),
      v194,
      ((k194 .rbx (by decide)).trans arg8),
      ((k194 .rbp (by decide)).trans arg9),
      ((k194 .r12 (by decide)).trans arg10),
      ((k194 .r13 (by decide)).trans arg11),
      ((k194 .r14 (by decide)).trans arg12),
      ((k194 .r15 (by decide)).trans arg13),
      ((congrArg Mem.read m194).trans mem)⟩,
    p194⟩

end Lantern.X86_64.AttestationScore
