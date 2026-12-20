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

theorem blockInitSum (ha : admitted e m a) (_he : Entry m a) :
    ∀ {s}, (backend e m a).initSum s →
    ∃ t, (backend e m a).vtest 0 a.validators 0 t ∧ (backend e m a).segment s t (ticksInitSum .x86_64) := by
  intro s40   hs
  obtain ⟨h40,arg0,arg1,arg2,arg3,arg4,arg5,arg6,arg7,arg8,arg9,arg10,arg11,mem⟩ := hs
  obtain ⟨s46,E40⟩ : ∃ t, t = step i40 s40 := ⟨_,rfl⟩
  have p40 := atom ha h40 (op:=i40) rfl (by change 46 ≤ 306;decide) E40 rfl rfl rfl .none rfl
  obtain ⟨T40,U40,k40⟩ := i40Write h40.atPc E40
  obtain ⟨h46,m40⟩ := h40.same T40
  have v40 : s46.regs.get .r11 = addr (0) := by rw [U40] <;> rfl
  exact ⟨s46,⟨h46,
      ((k40 .rsi (by decide)).trans arg0),
      ((k40 .rdx (by decide)).trans arg1),
      ((k40 .rcx (by decide)).trans arg2),
      ((k40 .r8 (by decide)).trans arg3),
      ((k40 .r9 (by decide)).trans arg4),
      ((k40 .r10 (by decide)).trans arg5),
      v40,
      ((k40 .rbx (by decide)).trans arg6),
      ((k40 .rbp (by decide)).trans arg7),
      ((k40 .r12 (by decide)).trans arg8),
      ((k40 .r13 (by decide)).trans arg9),
      ((k40 .r14 (by decide)).trans arg10),
      ((k40 .r15 (by decide)).trans arg11),
      ((congrArg Mem.read m40).trans mem)⟩,
    p40⟩

end Lantern.X86_64.AttestationScore
