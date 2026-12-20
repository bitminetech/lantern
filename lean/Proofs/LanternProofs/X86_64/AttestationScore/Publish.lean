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

theorem blockPublish (ha : admitted e m a) (he : Entry m a) :
    ∀ {s w}, w < cap → (backend e m a).publish w s →
    ∃ t, (backend e m a).done (.ok w) t ∧ (backend e m a).segment s t (ticksPublish a .x86_64) ∧ HoldsU64 ((backend e m a).mem t) a.out w ∧ (∀ q, ¬Writable a q → (backend e m a).mem t q = m q) := by
  intro s288 w hw hs
  obtain ⟨h288,arg0,arg1,arg2,arg3,arg4,arg5,arg6,arg7,mem⟩ := hs
  obtain ⟨s291,E288⟩ : ∃ t, t = step i288 s288 := ⟨_,rfl⟩
  have L288 : s288.regs.get .rdx = addr (a.out) := by rw [arg0]
  have A288 : accessOf i288 s288 = [⟨true,addr (a.out),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i288,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L288
  have p288 := atom ha h288 (op:=i288) rfl (by change 291 ≤ 306;decide) E288 rfl rfl rfl (.write (a.out)) A288
  obtain ⟨T288,k288⟩ := i288Write h288.atPc E288
  rw [L288,arg1] at T288
  obtain ⟨h291,wr⟩ := h288.store he.outWord hw T288
  obtain ⟨s293,E291⟩ : ∃ t, t = step i291 s291 := ⟨_,rfl⟩
  have p291 := atom ha h291 (op:=i291) rfl (by change 293 ≤ 306;decide) E291 rfl rfl rfl .none rfl
  obtain ⟨T291,U291,k291⟩ := i291Write h291.atPc E291
  obtain ⟨h293,m291⟩ := h291.same T291
  have v291 : s293.regs.get .rax = addr (0) := by rw [U291] <;> rfl
  exact ⟨s293,⟨h293,
      v291,
      ((k291 .rbx (by decide)).trans ((congrArg (fun b => b.get .rbx) k288).trans arg2)),
      ((k291 .rbp (by decide)).trans ((congrArg (fun b => b.get .rbp) k288).trans arg3)),
      ((k291 .r12 (by decide)).trans ((congrArg (fun b => b.get .r12) k288).trans arg4)),
      ((k291 .r13 (by decide)).trans ((congrArg (fun b => b.get .r13) k288).trans arg5)),
      ((k291 .r14 (by decide)).trans ((congrArg (fun b => b.get .r14) k288).trans arg6)),
      ((k291 .r15 (by decide)).trans ((congrArg (fun b => b.get .r15) k288).trans arg7))⟩,
    (p288.join p291),
    (by rw [← m291] at wr;exact wr),fun q hw => (h293.guard.outside q hw).trans (ha.2.memory q)⟩

end Lantern.X86_64.AttestationScore
