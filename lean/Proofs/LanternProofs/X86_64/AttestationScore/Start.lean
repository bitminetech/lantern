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

theorem blockStart (ha : admitted e m a) (he : Entry m a) :
    ∀ {s}, (backend e m a).start s →
    ∃ t, (backend e m a).initRows t ∧ (backend e m a).segment s t (ticksStart a .x86_64) := by
  intro s0   hs
  obtain ⟨h0,arg0,arg1,arg2,arg3,arg4,arg5,arg6,arg7,arg8,mem⟩ := hs
  obtain ⟨s7,E0⟩ : ∃ t, t = step i0 s0 := ⟨_,rfl⟩
  have L0 : s0.regs.get .rdi + 264 = addr (a.store+264) := by rw [arg0] <;> exact addrPlus _ 264
  have A0 : accessOf i0 s0 = [⟨false,addr (a.store+264),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i0,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L0
  have p0 := atom ha h0 (op:=i0) rfl (by change 7 ≤ 306;decide) E0 rfl rfl rfl (.read (a.store+264)) A0
  obtain ⟨T0,U0,k0⟩ := i0Write h0.atPc E0
  obtain ⟨h7,m0⟩ := h0.same T0
  have v0 : s7.regs.get .r8 = addr (Ancestor.start) := by rw [U0,L0,h0.read ha he (he.headerWord (by decide) (by decide)) (he.blocks)] <;> rfl
  obtain ⟨s10,E7⟩ : ∃ t, t = step i7 s7 := ⟨_,rfl⟩
  have p7 := atom ha h7 (op:=i7) rfl (by change 10 ≤ 306;decide) E7 rfl rfl rfl .none rfl
  obtain ⟨T7,U7,k7⟩ := i7Write h7.atPc E7
  obtain ⟨h10,m7⟩ := h7.same T7
  have v7 : s10.regs.get .r8 = addr (base a) := by rw [U7,v0,((k0 .rdi (by decide)).trans arg0),BitVec.add_comm,addrPlus] <;> rfl
  obtain ⟨s13,E10⟩ : ∃ t, t = step i10 s10 := ⟨_,rfl⟩
  have L10 : s10.regs.get .rsi = addr (a.query+0) := by rw [((k7 .rsi (by decide)).trans ((k0 .rsi (by decide)).trans arg1))] <;> rfl
  have A10 : accessOf i10 s10 = [⟨false,addr (a.query+0),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i10,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L10
  have p10 := atom ha h10 (op:=i10) rfl (by change 13 ≤ 306;decide) E10 rfl rfl rfl (.read (a.query+0)) A10
  obtain ⟨T10,U10,k10⟩ := i10Write h10.atPc E10
  obtain ⟨h13,m10⟩ := h10.same T10
  have v10 : s13.regs.get .r9 = addr (offset a a.target) := by rw [U10,L10,h10.read ha he (he.queryWord (i:=0) (by simp)) (he.requested)] <;> rfl
  obtain ⟨s16,E13⟩ : ∃ t, t = step i13 s13 := ⟨_,rfl⟩
  have p13 := atom ha h13 (op:=i13) rfl (by change 16 ≤ 306;decide) E13 rfl rfl rfl .none rfl
  obtain ⟨T13,U13,k13⟩ := i13Write h13.atPc E13
  obtain ⟨h16,m13⟩ := h13.same T13
  have v13 : s16.regs.get .r9 = addr (node a a.target) := by rw [U13,v10,((k10 .r8 (by decide)).trans v7),BitVec.add_comm,addrPlus] <;> rfl
  obtain ⟨s20,E16⟩ : ∃ t, t = step i16 s16 := ⟨_,rfl⟩
  have L16 : s16.regs.get .r9 + 64 = addr (node a a.target+64) := by rw [v13] <;> exact addrPlus _ 64
  have A16 : accessOf i16 s16 = [⟨false,addr (node a a.target+64),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i16,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L16
  have p16 := atom ha h16 (op:=i16) rfl (by change 20 ≤ 306;decide) E16 rfl rfl rfl (.read (node a a.target+64)) A16
  obtain ⟨T16,U16,k16⟩ := i16Write h16.atPc E16
  obtain ⟨h20,m16⟩ := h16.same T16
  have v16 : s20.regs.get .r9 = addr (targetSlot m a) := by rw [U16,L16,h16.read ha he (he.nodeWord he.live (by simp)) (rfl)] <;> rfl
  exact ⟨s20,⟨h20,
      ((k16 .rdi (by decide)).trans ((k13 .rdi (by decide)).trans ((k10 .rdi (by decide)).trans ((k7 .rdi (by decide)).trans ((k0 .rdi (by decide)).trans arg0))))),
      ((k16 .rsi (by decide)).trans ((k13 .rsi (by decide)).trans ((k10 .rsi (by decide)).trans ((k7 .rsi (by decide)).trans ((k0 .rsi (by decide)).trans arg1))))),
      ((k16 .rdx (by decide)).trans ((k13 .rdx (by decide)).trans ((k10 .rdx (by decide)).trans ((k7 .rdx (by decide)).trans ((k0 .rdx (by decide)).trans arg2))))),
      ((k16 .r8 (by decide)).trans ((k13 .r8 (by decide)).trans ((k10 .r8 (by decide)).trans v7))),
      v16,
      ((k16 .rbx (by decide)).trans ((k13 .rbx (by decide)).trans ((k10 .rbx (by decide)).trans ((k7 .rbx (by decide)).trans ((k0 .rbx (by decide)).trans arg3))))),
      ((k16 .rbp (by decide)).trans ((k13 .rbp (by decide)).trans ((k10 .rbp (by decide)).trans ((k7 .rbp (by decide)).trans ((k0 .rbp (by decide)).trans arg4))))),
      ((k16 .r12 (by decide)).trans ((k13 .r12 (by decide)).trans ((k10 .r12 (by decide)).trans ((k7 .r12 (by decide)).trans ((k0 .r12 (by decide)).trans arg5))))),
      ((k16 .r13 (by decide)).trans ((k13 .r13 (by decide)).trans ((k10 .r13 (by decide)).trans ((k7 .r13 (by decide)).trans ((k0 .r13 (by decide)).trans arg6))))),
      ((k16 .r14 (by decide)).trans ((k13 .r14 (by decide)).trans ((k10 .r14 (by decide)).trans ((k7 .r14 (by decide)).trans ((k0 .r14 (by decide)).trans arg7))))),
      ((k16 .r15 (by decide)).trans ((k13 .r15 (by decide)).trans ((k10 .r15 (by decide)).trans ((k7 .r15 (by decide)).trans ((k0 .r15 (by decide)).trans arg8))))),
      ((congrArg Mem.read m16).trans ((congrArg Mem.read m13).trans ((congrArg Mem.read m10).trans ((congrArg Mem.read m7).trans ((congrArg Mem.read m0).trans mem)))))⟩,
    (p0.join (p7.join (p10.join (p13.join p16))))⟩

end Lantern.X86_64.AttestationScore
