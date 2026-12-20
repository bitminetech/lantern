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

theorem blockOverflow (ha : admitted e m a) (_he : Entry m a) :
    ∀ {s}, (backend e m a).overflow s →
    ∃ t, (backend e m a).done .overflow t ∧ (backend e m a).segment s t (ticksOverflow .x86_64) ∧ (backend e m a).mem t = m := by
  intro s173  hs
  obtain ⟨h173,arg0,arg1,arg2,arg3,arg4,arg5,mem⟩ := hs
  obtain ⟨s178,E173⟩ : ∃ t, t = step i173 s173 := ⟨_,rfl⟩
  have p173 := atom ha h173 (op:=i173) rfl (by change 178 ≤ 185;decide) E173 rfl rfl rfl .none rfl
  obtain ⟨T173,U173,k173⟩ := i173Write h173.atPc E173
  obtain ⟨h178,m173⟩ := h173.same T173
  have v173 : s178.regs.get .rax = addr (4) := by rw [U173] <;> rfl
  exact ⟨s178,⟨h178,
      v173,
      ((k173 .rbx (by decide)).trans arg0),
      ((k173 .rbp (by decide)).trans arg1),
      ((k173 .r12 (by decide)).trans arg2),
      ((k173 .r13 (by decide)).trans arg3),
      ((k173 .r14 (by decide)).trans arg4),
      ((k173 .r15 (by decide)).trans arg5)⟩,
    p173,
    ((congrArg Mem.read m173).trans mem)⟩

end Lantern.X86_64.BoostApplies
