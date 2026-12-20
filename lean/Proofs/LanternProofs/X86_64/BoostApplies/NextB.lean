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

theorem blockNextB (ha : admitted e m a) (_he : Entry m a) :
    ∀ {s i n}, i+n+1 = a.nodes → (backend e m a).nextB i n s →
    ∃ t, (backend e m a).btest (i+1) n t ∧ (backend e m a).segment s t (ticksNextB .x86_64) := by
  intro s143 i n hi hs
  obtain ⟨h143,arg0,arg1,arg2,arg3,arg4,arg5,arg6,arg7,arg8,arg9,arg10,arg11,mem⟩ := hs
  have pos : addr (node a i) + addr (stride a.preset) = addr (node a (i+1)) := by
    rw [addrPlus];simp [node,Nat.add_mul,Nat.add_assoc]
  obtain ⟨s150,E143⟩ : ∃ t, t = step (i143 a.preset) s143 := ⟨_,rfl⟩
  have p143 := atom ha h143 (op:=i143 a.preset) rfl (by change 150 ≤ 185;decide) E143 rfl rfl rfl .none rfl
  obtain ⟨T143,U143,k143⟩ := i143Write a.preset h143.atPc E143
  obtain ⟨h150,m143⟩ := h143.same T143
  have v143 : s150.regs.get .r9 = addr (node a (i+1)) := by rw [U143,arg4,pos] <;> rfl
  obtain ⟨s154,E150⟩ : ∃ t, t = step i150 s150 := ⟨_,rfl⟩
  have p150 := atom ha h150 (op:=i150) rfl (by change 154 ≤ 185;decide) E150 rfl rfl rfl .none rfl
  obtain ⟨T150,U150,k150⟩ := i150Write h150.atPc E150
  obtain ⟨h154,m150⟩ := h150.same T150
  have v150 : s154.regs.get .r10 = addr (n) := by rw [U150,((k143 .r10 (by decide)).trans arg5),show addr (n+1) - (1 : Val) = addr n by exact (addrMinus (by omega : 1 ≤ n+1)).trans (by simp)] <;> rfl
  obtain ⟨s102,E154⟩ : ∃ t, t = step i154 s154 := ⟨_,rfl⟩
  have p154 := atom ha h154 (op:=i154) rfl (by change 156 ≤ 185;decide) E154 rfl rfl rfl .none rfl
  obtain ⟨T154,k154⟩ := jump154 ha h154.atPc h154.guard E154
  obtain ⟨h102,m154⟩ := h154.same T154
  exact ⟨s102,⟨h102,
      ((congrArg (fun b => b.get .rsi) k154).trans ((k150 .rsi (by decide)).trans ((k143 .rsi (by decide)).trans arg0))),
      ((congrArg (fun b => b.get .rdx) k154).trans ((k150 .rdx (by decide)).trans ((k143 .rdx (by decide)).trans arg1))),
      ((congrArg (fun b => b.get .rcx) k154).trans ((k150 .rcx (by decide)).trans ((k143 .rcx (by decide)).trans arg2))),
      ((congrArg (fun b => b.get .r8) k154).trans ((k150 .r8 (by decide)).trans ((k143 .r8 (by decide)).trans arg3))),
      ((congrArg (fun b => b.get .r9) k154).trans ((k150 .r9 (by decide)).trans v143)),
      ((congrArg (fun b => b.get .r10) k154).trans v150),
      ((congrArg (fun b => b.get .rbx) k154).trans ((k150 .rbx (by decide)).trans ((k143 .rbx (by decide)).trans arg6))),
      ((congrArg (fun b => b.get .rbp) k154).trans ((k150 .rbp (by decide)).trans ((k143 .rbp (by decide)).trans arg7))),
      ((congrArg (fun b => b.get .r12) k154).trans ((k150 .r12 (by decide)).trans ((k143 .r12 (by decide)).trans arg8))),
      ((congrArg (fun b => b.get .r13) k154).trans ((k150 .r13 (by decide)).trans ((k143 .r13 (by decide)).trans arg9))),
      ((congrArg (fun b => b.get .r14) k154).trans ((k150 .r14 (by decide)).trans ((k143 .r14 (by decide)).trans arg10))),
      ((congrArg (fun b => b.get .r15) k154).trans ((k150 .r15 (by decide)).trans ((k143 .r15 (by decide)).trans arg11))),
      ((congrArg Mem.read m154).trans ((congrArg Mem.read m150).trans ((congrArg Mem.read m143).trans mem)))⟩,
    (p143.join (p150.join p154))⟩

end Lantern.X86_64.BoostApplies
