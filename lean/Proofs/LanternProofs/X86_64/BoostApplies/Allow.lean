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

theorem blockAllow (ha : admitted e m a) (he : Entry m a) :
    ∀ {s}, (backend e m a).allow s →
    ∃ t, (backend e m a).done .applyBoost t ∧ (backend e m a).segment s t (ticksAllow a .x86_64) ∧ HoldsU64 ((backend e m a).mem t) a.out 1 ∧ (∀ q, ¬Writable a q → (backend e m a).mem t q = m q) := by
  intro s156  hs
  obtain ⟨h156,arg0,arg1,arg2,arg3,arg4,arg5,arg6,mem⟩ := hs
  obtain ⟨s161,E156⟩ : ∃ t, t = step i156 s156 := ⟨_,rfl⟩
  have p156 := atom ha h156 (op:=i156) rfl (by change 161 ≤ 185;decide) E156 rfl rfl rfl .none rfl
  obtain ⟨T156,U156,k156⟩ := i156Write h156.atPc E156
  obtain ⟨h161,m156⟩ := h156.same T156
  have v156 : s161.regs.get .rax = addr (1) := by rw [U156] <;> rfl
  obtain ⟨s164,E161⟩ : ∃ t, t = step i161 s161 := ⟨_,rfl⟩
  have L161 : s161.regs.get .rcx = addr (a.out) := by rw [((k156 .rcx (by decide)).trans arg0)]
  have A161 : accessOf i161 s161 = [⟨true,addr (a.out),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i161,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L161
  have p161 := atom ha h161 (op:=i161) rfl (by change 164 ≤ 185;decide) E161 rfl rfl rfl (.write (a.out)) A161
  obtain ⟨T161,k161⟩ := i161Write h161.atPc E161
  rw [L161,v156] at T161
  obtain ⟨h164,wr⟩ := h161.store he.outWord (by decide) T161
  obtain ⟨s166,E164⟩ : ∃ t, t = step i164 s164 := ⟨_,rfl⟩
  have p164 := atom ha h164 (op:=i164) rfl (by change 166 ≤ 185;decide) E164 rfl rfl rfl .none rfl
  obtain ⟨T164,U164,k164⟩ := i164Write h164.atPc E164
  obtain ⟨h166,m164⟩ := h164.same T164
  have v164 : s166.regs.get .rax = addr (0) := by rw [U164] <;> rfl
  exact ⟨s166,⟨h166,
      v164,
      ((k164 .rbx (by decide)).trans ((congrArg (fun b => b.get .rbx) k161).trans ((k156 .rbx (by decide)).trans arg1))),
      ((k164 .rbp (by decide)).trans ((congrArg (fun b => b.get .rbp) k161).trans ((k156 .rbp (by decide)).trans arg2))),
      ((k164 .r12 (by decide)).trans ((congrArg (fun b => b.get .r12) k161).trans ((k156 .r12 (by decide)).trans arg3))),
      ((k164 .r13 (by decide)).trans ((congrArg (fun b => b.get .r13) k161).trans ((k156 .r13 (by decide)).trans arg4))),
      ((k164 .r14 (by decide)).trans ((congrArg (fun b => b.get .r14) k161).trans ((k156 .r14 (by decide)).trans arg5))),
      ((k164 .r15 (by decide)).trans ((congrArg (fun b => b.get .r15) k161).trans ((k156 .r15 (by decide)).trans arg6)))⟩,
    (p156.join (p161.join p164)),
    (by rw [← m164] at wr;exact wr),fun q hw => (h166.guard.outside q hw).trans (ha.2.memory q)⟩

end Lantern.X86_64.BoostApplies
