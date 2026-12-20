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

theorem blockWeak (ha : admitted e m a) (he : Entry m a) :
    ∀ {s}, (backend e m a).weak s →
    ∃ t, (backend e m a).btest 0 a.nodes t ∧ (backend e m a).segment s t (ticksWeak a .x86_64) := by
  intro s77  hs
  obtain ⟨h77,arg0,arg1,arg2,arg3,arg4,arg5,arg6,arg7,arg8,mem⟩ := hs
  obtain ⟨s81,E77⟩ : ∃ t, t = step i77 s77 := ⟨_,rfl⟩
  have L77 : s77.regs.get .rsi + 64 = addr (a.parent+64) := by rw [arg1] <;> exact addrPlus _ 64
  have A77 : accessOf i77 s77 = [⟨false,addr (a.parent+64),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i77,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L77
  have p77 := atom ha h77 (op:=i77) rfl (by change 81 ≤ 185;decide) E77 rfl rfl rfl (.read (a.parent+64)) A77
  obtain ⟨T77,U77,k77⟩ := i77Write h77.atPc E77
  obtain ⟨h81,m77⟩ := h77.same T77
  have v77 : s81.regs.get .rdx = addr (slot m a.parent) := by rw [U77,L77,h77.read ha he (he.parentWord (Or.inl rfl)) (rfl)] <;> rfl
  obtain ⟨s85,E81⟩ : ∃ t, t = step i81 s81 := ⟨_,rfl⟩
  have L81 : s81.regs.get .rsi + 72 = addr (a.parent+72) := by rw [((k77 .rsi (by decide)).trans arg1)] <;> exact addrPlus _ 72
  have A81 : accessOf i81 s81 = [⟨false,addr (a.parent+72),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i81,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L81
  have p81 := atom ha h81 (op:=i81) rfl (by change 85 ≤ 185;decide) E81 rfl rfl rfl (.read (a.parent+72)) A81
  obtain ⟨T81,U81,k81⟩ := i81Write h81.atPc E81
  obtain ⟨h85,m81⟩ := h81.same T81
  have v81 : s85.regs.get .r8 = addr (proposer m a.parent) := by rw [U81,L81,h81.read ha he (he.parentWord (Or.inr (Or.inl rfl))) (rfl)] <;> rfl
  obtain ⟨s92,E85⟩ : ∃ t, t = step i85 s85 := ⟨_,rfl⟩
  have L85 : s85.regs.get .rdi + 264 = addr (a.store+264) := by rw [((k81 .rdi (by decide)).trans ((k77 .rdi (by decide)).trans arg0))] <;> exact addrPlus _ 264
  have A85 : accessOf i85 s85 = [⟨false,addr (a.store+264),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i85,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L85
  have p85 := atom ha h85 (op:=i85) rfl (by change 92 ≤ 185;decide) E85 rfl rfl rfl (.read (a.store+264)) A85
  obtain ⟨T85,U85,k85⟩ := i85Write h85.atPc E85
  obtain ⟨h92,m85⟩ := h85.same T85
  have v85 : s92.regs.get .r9 = addr (Ancestor.start) := by rw [U85,L85,h85.read ha he (he.headerWord (by decide) (by decide)) (he.blocks)] <;> rfl
  obtain ⟨s95,E92⟩ : ∃ t, t = step i92 s92 := ⟨_,rfl⟩
  have p92 := atom ha h92 (op:=i92) rfl (by change 95 ≤ 185;decide) E92 rfl rfl rfl .none rfl
  obtain ⟨T92,U92,k92⟩ := i92Write h92.atPc E92
  obtain ⟨h95,m92⟩ := h92.same T92
  have v92 : s95.regs.get .r9 = addr (node a 0) := by rw [U92,v85,((k85 .rdi (by decide)).trans ((k81 .rdi (by decide)).trans ((k77 .rdi (by decide)).trans arg0))),BitVec.add_comm,addrPlus,show node a 0 = a.store + Ancestor.start by simp [node]] <;> rfl
  obtain ⟨s102,E95⟩ : ∃ t, t = step i95 s95 := ⟨_,rfl⟩
  have L95 : s95.regs.get .rdi + 272 = addr (a.store+272) := by rw [((k92 .rdi (by decide)).trans ((k85 .rdi (by decide)).trans ((k81 .rdi (by decide)).trans ((k77 .rdi (by decide)).trans arg0))))] <;> exact addrPlus _ 272
  have A95 : accessOf i95 s95 = [⟨false,addr (a.store+272),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i95,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L95
  have p95 := atom ha h95 (op:=i95) rfl (by change 102 ≤ 185;decide) E95 rfl rfl rfl (.read (a.store+272)) A95
  obtain ⟨T95,U95,k95⟩ := i95Write h95.atPc E95
  obtain ⟨h102,m95⟩ := h95.same T95
  have v95 : s102.regs.get .r10 = addr (a.nodes) := by rw [U95,L95,h95.read ha he (he.headerWord (by decide) (by decide)) (he.count)] <;> rfl
  exact ⟨s102,⟨h102,
      ((k95 .rsi (by decide)).trans ((k92 .rsi (by decide)).trans ((k85 .rsi (by decide)).trans ((k81 .rsi (by decide)).trans ((k77 .rsi (by decide)).trans arg1))))),
      ((k95 .rdx (by decide)).trans ((k92 .rdx (by decide)).trans ((k85 .rdx (by decide)).trans ((k81 .rdx (by decide)).trans v77)))),
      ((k95 .rcx (by decide)).trans ((k92 .rcx (by decide)).trans ((k85 .rcx (by decide)).trans ((k81 .rcx (by decide)).trans ((k77 .rcx (by decide)).trans arg2))))),
      ((k95 .r8 (by decide)).trans ((k92 .r8 (by decide)).trans ((k85 .r8 (by decide)).trans v81))),
      ((k95 .r9 (by decide)).trans v92),
      v95,
      ((k95 .rbx (by decide)).trans ((k92 .rbx (by decide)).trans ((k85 .rbx (by decide)).trans ((k81 .rbx (by decide)).trans ((k77 .rbx (by decide)).trans arg3))))),
      ((k95 .rbp (by decide)).trans ((k92 .rbp (by decide)).trans ((k85 .rbp (by decide)).trans ((k81 .rbp (by decide)).trans ((k77 .rbp (by decide)).trans arg4))))),
      ((k95 .r12 (by decide)).trans ((k92 .r12 (by decide)).trans ((k85 .r12 (by decide)).trans ((k81 .r12 (by decide)).trans ((k77 .r12 (by decide)).trans arg5))))),
      ((k95 .r13 (by decide)).trans ((k92 .r13 (by decide)).trans ((k85 .r13 (by decide)).trans ((k81 .r13 (by decide)).trans ((k77 .r13 (by decide)).trans arg6))))),
      ((k95 .r14 (by decide)).trans ((k92 .r14 (by decide)).trans ((k85 .r14 (by decide)).trans ((k81 .r14 (by decide)).trans ((k77 .r14 (by decide)).trans arg7))))),
      ((k95 .r15 (by decide)).trans ((k92 .r15 (by decide)).trans ((k85 .r15 (by decide)).trans ((k81 .r15 (by decide)).trans ((k77 .r15 (by decide)).trans arg8))))),
      ((congrArg Mem.read m95).trans ((congrArg Mem.read m92).trans ((congrArg Mem.read m85).trans ((congrArg Mem.read m81).trans ((congrArg Mem.read m77).trans mem)))))⟩,
    (p77.join (p81.join (p85.join (p92.join p95))))⟩

end Lantern.X86_64.BoostApplies
