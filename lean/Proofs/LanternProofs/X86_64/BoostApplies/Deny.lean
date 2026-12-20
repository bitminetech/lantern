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

theorem blockDeny (ha : admitted e m a) (he : Entry m a) :
    ∀ {s}, (backend e m a).deny s →
    ∃ t, (backend e m a).done .suppress t ∧ (backend e m a).segment s t (ticksDeny a .x86_64) ∧ HoldsU64 ((backend e m a).mem t) a.out 0 ∧ (∀ q, ¬Writable a q → (backend e m a).mem t q = m q) := by
  intro s167  hs
  obtain ⟨h167,arg0,arg1,arg2,arg3,arg4,arg5,arg6,mem⟩ := hs
  obtain ⟨s169,E167⟩ : ∃ t, t = step i167 s167 := ⟨_,rfl⟩
  have p167 := atom ha h167 (op:=i167) rfl (by change 169 ≤ 185;decide) E167 rfl rfl rfl .none rfl
  obtain ⟨T167,U167,k167⟩ := i167Write h167.atPc E167
  obtain ⟨h169,m167⟩ := h167.same T167
  have v167 : s169.regs.get .rax = addr (0) := by rw [U167] <;> rfl
  obtain ⟨s172,E169⟩ : ∃ t, t = step i169 s169 := ⟨_,rfl⟩
  have L169 : s169.regs.get .rcx = addr (a.out) := by rw [((k167 .rcx (by decide)).trans arg0)]
  have A169 : accessOf i169 s169 = [⟨true,addr (a.out),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i169,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L169
  have p169 := atom ha h169 (op:=i169) rfl (by change 172 ≤ 185;decide) E169 rfl rfl rfl (.write (a.out)) A169
  obtain ⟨T169,k169⟩ := i169Write h169.atPc E169
  rw [L169,v167] at T169
  obtain ⟨h172,wr⟩ := h169.store he.outWord (by decide) T169
  exact ⟨s172,⟨h172,
      ((congrArg (fun b => b.get .rax) k169).trans v167),
      ((congrArg (fun b => b.get .rbx) k169).trans ((k167 .rbx (by decide)).trans arg1)),
      ((congrArg (fun b => b.get .rbp) k169).trans ((k167 .rbp (by decide)).trans arg2)),
      ((congrArg (fun b => b.get .r12) k169).trans ((k167 .r12 (by decide)).trans arg3)),
      ((congrArg (fun b => b.get .r13) k169).trans ((k167 .r13 (by decide)).trans arg4)),
      ((congrArg (fun b => b.get .r14) k169).trans ((k167 .r14 (by decide)).trans arg5)),
      ((congrArg (fun b => b.get .r15) k169).trans ((k167 .r15 (by decide)).trans arg6))⟩,
    (p167.join p169),
    wr,fun q hw => (h172.guard.outside q hw).trans (ha.2.memory q)⟩

end Lantern.X86_64.BoostApplies
