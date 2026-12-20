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

theorem blockStart (ha : admitted e m a) (_he : Entry m a) :
    ∀ {s}, (backend e m a).start s →
    ∃ t, (backend e m a).vote t ∧ (backend e m a).segment s t (ticksStart .x86_64) := by
  intro s0  hs
  obtain ⟨h0,arg0,arg1,arg2,arg3,arg4,arg5,arg6,arg7,mem⟩ := hs
  obtain ⟨s7,E0⟩ : ∃ t, t = step (i0 (displacement e a)) s0 := ⟨_,rfl⟩
  have p0 := atom ha h0 (op:=i0 (displacement e a)) rfl (by change 7 ≤ 868;decide) E0 rfl rfl rfl .none rfl
  obtain ⟨T0,U0,k0⟩ := addressWrite _ h0.atPc E0
  obtain ⟨h7,m0⟩ := h0.same T0
  have v0 : s7.regs.get .r10 = addr a.table := by
    rw [U0,h0.atPc.pc,show addr 0 = 0#64 from rfl,BitVec.add_zero,displacement];bv_omega

  exact ⟨s7,⟨h7,
      ((k0 .rdi (by decide)).trans arg0),
      ((k0 .rsi (by decide)).trans arg1),
      v0,
      ((k0 .rbx (by decide)).trans arg2),
      ((k0 .rbp (by decide)).trans arg3),
      ((k0 .r12 (by decide)).trans arg4),
      ((k0 .r13 (by decide)).trans arg5),
      ((k0 .r14 (by decide)).trans arg6),
      ((k0 .r15 (by decide)).trans arg7),
      (congrArg Mem.read m0).trans mem⟩,
    p0⟩

end Lantern.X86_64.BlockRoom
