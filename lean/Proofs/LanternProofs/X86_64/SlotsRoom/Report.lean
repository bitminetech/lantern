import LanternProofs.SlotsRoom
import LanternProofs.X86_64.SlotsRoom.Frame
namespace Lantern.X86_64.SlotsRoom

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.SlotsRoom Lantern.Contract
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

theorem blockReport (ha : admitted e m a) (he : Entry m a) :
    ∀ {s}, (backend e m a).publishAt s →
    ∃ t, (backend e m a).done Status.OK t ∧ Output m a ((backend e m a).mem t) ∧ (backend e m a).segment s t (Lantern.Reference.SlotsRoom.report a .x86_64) := by
  intro s253 hs
  have hp := he.epochsLt
  obtain ⟨h253,r2,r4,r9,r10,r11,r12,r13,r14,mem⟩ := hs
  obtain ⟨s256,E253⟩ : ∃ t, t = step i253 s253 := ⟨_,rfl⟩
  have G253 := he.outWord
  have L253 : (s253.regs.get .r8) = addr a.out := by rw [r2]
  have A253 : accessOf i253 s253 = [⟨true,addr a.out,8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i253,Ea.addr,Ea.offset]
    simpa [addr,BitVec.add_assoc] using L253
  have w253 := atom ha h253 (op:=i253) rfl (by change 256 ≤ 265;decide) E253 rfl rfl rfl (.write a.out) A253
  obtain ⟨T253,k253⟩ := i253Write h253.atPc E253
  have S253 : s253.regs.get .r11 = addr a.epochs := r4
  rw [L253,S253] at T253
  obtain ⟨h256,put253⟩ := h253.store G253 (hp) T253
  obtain ⟨s258,E256⟩ : ∃ t, t = step i256 s256 := ⟨_,rfl⟩
  have w256 := atom ha h256 (op:=i256) rfl (by change 258 ≤ 265;decide) E256 rfl rfl rfl .none rfl
  obtain ⟨T256,U256,k256⟩ := i256Write h256.atPc E256
  obtain ⟨h258,m256⟩ := h256.same T256
  have v256 : s258.regs.get .rax = addr 0 := by rw [U256] <;> rfl
  have published : HoldsU64 s258.mem.read a.out a.epochs := by rw [m256];exact put253
  have out : Output m a s258.mem.read := by
    unfold Output
    exact ⟨published,fun q hw => (h258.guard.outside q hw).trans (ha.2.memory q)⟩
  exact ⟨s258,⟨h258,
    v256,
    ((k256 .rbx (by decide)).trans ((congrArg (fun b => b.get .rbx) k253).trans r9)),
    ((k256 .rbp (by decide)).trans ((congrArg (fun b => b.get .rbp) k253).trans r10)),
    ((k256 .r12 (by decide)).trans ((congrArg (fun b => b.get .r12) k253).trans r11)),
    ((k256 .r13 (by decide)).trans ((congrArg (fun b => b.get .r13) k253).trans r12)),
    ((k256 .r14 (by decide)).trans ((congrArg (fun b => b.get .r14) k253).trans r13)),
    ((k256 .r15 (by decide)).trans ((congrArg (fun b => b.get .r15) k253).trans r14))⟩,
    out,w253.join w256⟩

theorem blockError (ha : admitted e m a) (_he : Entry m a) :
    ∀ {s}, (backend e m a).failed s →
    ∃ t, (backend e m a).done Status.BUFFER_TOO_SMALL t ∧ (backend e m a).mem t = m ∧ (backend e m a).segment s t (Lantern.Reference.SlotsRoom.fail .x86_64) := by
  intro s259 hs
  obtain ⟨h259,r9,r10,r11,r12,r13,r14,mem⟩ := hs
  obtain ⟨s264,E259⟩ : ∃ t, t = step i259 s259 := ⟨_,rfl⟩
  have w259 := atom ha h259 (op:=i259) rfl (by change 264 ≤ 265;decide) E259 rfl rfl rfl .none rfl
  obtain ⟨T259,U259,k259⟩ := i259Write h259.atPc E259
  obtain ⟨h264,m259⟩ := h259.same T259
  have v259 : s264.regs.get .rax = addr 1 := by rw [U259] <;> rfl
  exact ⟨s264,⟨h264,
    v259,
    ((k259 .rbx (by decide)).trans r9),
    ((k259 .rbp (by decide)).trans r10),
    ((k259 .r12 (by decide)).trans r11),
    ((k259 .r13 (by decide)).trans r12),
    ((k259 .r14 (by decide)).trans r13),
    ((k259 .r15 (by decide)).trans r14)⟩,
    (congrArg Mem.read m259).trans mem,w259⟩

end Lantern.X86_64.SlotsRoom
