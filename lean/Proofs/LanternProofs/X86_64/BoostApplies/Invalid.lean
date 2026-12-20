import LanternProofs.BoostApplies.Backend
import LanternProofs.X86_64.BoostApplies.Frame
namespace Lantern.X86_64.BoostApplies

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.BoostApplies Lantern.Contract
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

theorem blockInvalid (ha : admitted e m a) (_he : Entry m a) :
    ∀ {s}, (backend e m a).invalid s →
    ∃ t, (backend e m a).done .invalidIndex t ∧ (backend e m a).segment s t (ticksInvalid .x86_64) ∧ (backend e m a).mem t = m := by
  intro s179  hs
  obtain ⟨h179,arg0,arg1,arg2,arg3,arg4,arg5,mem⟩ := hs
  obtain ⟨s184,E179⟩ : ∃ t, t = step i179 s179 := ⟨_,rfl⟩
  have p179 := atom ha h179 (op:=i179) rfl (by change 184 ≤ 185;decide) E179 rfl rfl rfl .none rfl
  obtain ⟨T179,U179,k179⟩ := i179Write h179.atPc E179
  obtain ⟨h184,m179⟩ := h179.same T179
  have v179 : s184.regs.get .rax = addr (31) := by rw [U179] <;> rfl
  exact ⟨s184,⟨h184,
      v179,
      ((k179 .rbx (by decide)).trans arg0),
      ((k179 .rbp (by decide)).trans arg1),
      ((k179 .r12 (by decide)).trans arg2),
      ((k179 .r13 (by decide)).trans arg3),
      ((k179 .r14 (by decide)).trans arg4),
      ((k179 .r15 (by decide)).trans arg5)⟩,
    p179,
    ((congrArg Mem.read m179).trans mem)⟩

end Lantern.X86_64.BoostApplies
