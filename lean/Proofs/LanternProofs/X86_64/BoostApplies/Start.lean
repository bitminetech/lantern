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

theorem blockStart (ha : admitted e m a) (he : Entry m a) :
    ∀ {s}, (backend e m a).start s →
    ∃ t, (backend e m a).vtest 0 a.validators (score m a) t ∧ (backend e m a).segment s t (ticksStart a .x86_64) := by
  intro s0  hs
  obtain ⟨h0,arg0,arg1,arg2,arg3,arg4,arg5,arg6,arg7,arg8,arg9,mem⟩ := hs
  obtain ⟨s4,E0⟩ : ∃ t, t = step i0 s0 := ⟨_,rfl⟩
  have L0 : s0.regs.get .rdx + 8 = addr (a.scores+8) := by rw [arg2] <;> exact addrPlus _ 8
  have A0 : accessOf i0 s0 = [⟨false,addr (a.scores+8),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i0,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L0
  have p0 := atom ha h0 (op:=i0) rfl (by change 4 ≤ 185;decide) E0 rfl rfl rfl (.read (a.scores+8)) A0
  obtain ⟨T0,U0,k0⟩ := i0Write h0.atPc E0
  obtain ⟨h4,m0⟩ := h0.same T0
  have v0 : s4.regs.get .r8 = addr (score m a) := by rw [U0,L0,h0.read ha he (he.scoreWord (Or.inr rfl)) (rfl)] <;> rfl
  obtain ⟨s11,E4⟩ : ∃ t, t = step i4 s4 := ⟨_,rfl⟩
  have L4 : s4.regs.get .rdi + 280 = addr (a.store+280) := by rw [((k0 .rdi (by decide)).trans arg0)] <;> exact addrPlus _ 280
  have A4 : accessOf i4 s4 = [⟨false,addr (a.store+280),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i4,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L4
  have p4 := atom ha h4 (op:=i4) rfl (by change 11 ≤ 185;decide) E4 rfl rfl rfl (.read (a.store+280)) A4
  obtain ⟨T4,U4,k4⟩ := i4Write h4.atPc E4
  obtain ⟨h11,m4⟩ := h4.same T4
  have v4 : s11.regs.get .r9 = addr (a.valOffset) := by rw [U4,L4,h4.read ha he (he.headerWord (by decide) (by decide)) (he.vals)] <;> rfl
  obtain ⟨s14,E11⟩ : ∃ t, t = step i11 s11 := ⟨_,rfl⟩
  have p11 := atom ha h11 (op:=i11) rfl (by change 14 ≤ 185;decide) E11 rfl rfl rfl .none rfl
  obtain ⟨T11,U11,k11⟩ := i11Write h11.atPc E11
  obtain ⟨h14,m11⟩ := h11.same T11
  have v11 : s14.regs.get .r9 = addr (member a 0) := by rw [U11,v4,((k4 .rdi (by decide)).trans ((k0 .rdi (by decide)).trans arg0)),BitVec.add_comm,addrPlus] <;> rfl
  obtain ⟨s21,E14⟩ : ∃ t, t = step i14 s14 := ⟨_,rfl⟩
  have L14 : s14.regs.get .rdi + 288 = addr (a.store+288) := by rw [((k11 .rdi (by decide)).trans ((k4 .rdi (by decide)).trans ((k0 .rdi (by decide)).trans arg0)))] <;> exact addrPlus _ 288
  have A14 : accessOf i14 s14 = [⟨false,addr (a.store+288),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i14,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L14
  have p14 := atom ha h14 (op:=i14) rfl (by change 21 ≤ 185;decide) E14 rfl rfl rfl (.read (a.store+288)) A14
  obtain ⟨T14,U14,k14⟩ := i14Write h14.atPc E14
  obtain ⟨h21,m14⟩ := h14.same T14
  have v14 : s21.regs.get .r10 = addr (a.validators) := by rw [U14,L14,h14.read ha he (he.headerWord (by decide) (by decide)) (he.size)] <;> rfl
  exact ⟨s21,⟨h21,
      ((k14 .rdi (by decide)).trans ((k11 .rdi (by decide)).trans ((k4 .rdi (by decide)).trans ((k0 .rdi (by decide)).trans arg0)))),
      ((k14 .rsi (by decide)).trans ((k11 .rsi (by decide)).trans ((k4 .rsi (by decide)).trans ((k0 .rsi (by decide)).trans arg1)))),
      ((k14 .rdx (by decide)).trans ((k11 .rdx (by decide)).trans ((k4 .rdx (by decide)).trans ((k0 .rdx (by decide)).trans arg2)))),
      ((k14 .rcx (by decide)).trans ((k11 .rcx (by decide)).trans ((k4 .rcx (by decide)).trans ((k0 .rcx (by decide)).trans arg3)))),
      ((k14 .r8 (by decide)).trans ((k11 .r8 (by decide)).trans ((k4 .r8 (by decide)).trans v0))),
      ((k14 .r9 (by decide)).trans v11),
      v14,
      ((k14 .rbx (by decide)).trans ((k11 .rbx (by decide)).trans ((k4 .rbx (by decide)).trans ((k0 .rbx (by decide)).trans arg4)))),
      ((k14 .rbp (by decide)).trans ((k11 .rbp (by decide)).trans ((k4 .rbp (by decide)).trans ((k0 .rbp (by decide)).trans arg5)))),
      ((k14 .r12 (by decide)).trans ((k11 .r12 (by decide)).trans ((k4 .r12 (by decide)).trans ((k0 .r12 (by decide)).trans arg6)))),
      ((k14 .r13 (by decide)).trans ((k11 .r13 (by decide)).trans ((k4 .r13 (by decide)).trans ((k0 .r13 (by decide)).trans arg7)))),
      ((k14 .r14 (by decide)).trans ((k11 .r14 (by decide)).trans ((k4 .r14 (by decide)).trans ((k0 .r14 (by decide)).trans arg8)))),
      ((k14 .r15 (by decide)).trans ((k11 .r15 (by decide)).trans ((k4 .r15 (by decide)).trans ((k0 .r15 (by decide)).trans arg9)))),
      ((congrArg Mem.read m14).trans ((congrArg Mem.read m11).trans ((congrArg Mem.read m4).trans ((congrArg Mem.read m0).trans mem))))⟩,
    (p0.join (p4.join (p11.join p14)))⟩

end Lantern.X86_64.BoostApplies
