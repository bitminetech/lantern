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

theorem blockInitRows (ha : admitted e m a) (he : Entry m a) :
    ∀ {s}, (backend e m a).initRows s →
    ∃ t, (backend e m a).initSum t ∧ (backend e m a).segment s t (ticksInitRows a .x86_64) := by
  intro s20   hs
  obtain ⟨h20,arg0,arg1,arg2,arg3,arg4,arg5,arg6,arg7,arg8,arg9,arg10,mem⟩ := hs
  obtain ⟨s27,E20⟩ : ∃ t, t = step i20 s20 := ⟨_,rfl⟩
  have L20 : s20.regs.get .rdi + 280 = addr (a.store+280) := by rw [arg0] <;> exact addrPlus _ 280
  have A20 : accessOf i20 s20 = [⟨false,addr (a.store+280),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i20,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L20
  have p20 := atom ha h20 (op:=i20) rfl (by change 27 ≤ 306;decide) E20 rfl rfl rfl (.read (a.store+280)) A20
  obtain ⟨T20,U20,k20⟩ := i20Write h20.atPc E20
  obtain ⟨h27,m20⟩ := h20.same T20
  have v20 : s27.regs.get .rcx = addr (a.valOffset) := by rw [U20,L20,h20.read ha he (he.headerWord (by decide) (by decide)) (he.vals)] <;> rfl
  obtain ⟨s30,E27⟩ : ∃ t, t = step i27 s27 := ⟨_,rfl⟩
  have p27 := atom ha h27 (op:=i27) rfl (by change 30 ≤ 306;decide) E27 rfl rfl rfl .none rfl
  obtain ⟨T27,U27,k27⟩ := i27Write h27.atPc E27
  obtain ⟨h30,m27⟩ := h27.same T27
  have v27 : s30.regs.get .rcx = addr (member a 0) := by rw [U27,v20,((k20 .rdi (by decide)).trans arg0),BitVec.add_comm,addrPlus] <;> rfl
  obtain ⟨s37,E30⟩ : ∃ t, t = step i30 s30 := ⟨_,rfl⟩
  have L30 : s30.regs.get .rdi + 288 = addr (a.store+288) := by rw [((k27 .rdi (by decide)).trans ((k20 .rdi (by decide)).trans arg0))] <;> exact addrPlus _ 288
  have A30 : accessOf i30 s30 = [⟨false,addr (a.store+288),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i30,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L30
  have p30 := atom ha h30 (op:=i30) rfl (by change 37 ≤ 306;decide) E30 rfl rfl rfl (.read (a.store+288)) A30
  obtain ⟨T30,U30,k30⟩ := i30Write h30.atPc E30
  obtain ⟨h37,m30⟩ := h30.same T30
  have v30 : s37.regs.get .r10 = addr (a.validators) := by rw [U30,L30,h30.read ha he (he.headerWord (by decide) (by decide)) (he.size)] <;> rfl
  obtain ⟨s40,E37⟩ : ∃ t, t = step i37 s37 := ⟨_,rfl⟩
  have p37 := atom ha h37 (op:=i37) rfl (by change 40 ≤ 306;decide) E37 rfl rfl rfl .none rfl
  obtain ⟨T37,U37,k37⟩ := i37Write h37.atPc E37
  obtain ⟨h40,m37⟩ := h37.same T37
  have v37 : s40.regs.get .r10 = addr (packed a.validators 0) := by rw [U37,v30,addrPlus,show a.validators+a.validators = packed a.validators 0 by simp [packed,cap,Nat.mul_two]] <;> rfl
  exact ⟨s40,⟨h40,
      ((k37 .rsi (by decide)).trans ((k30 .rsi (by decide)).trans ((k27 .rsi (by decide)).trans ((k20 .rsi (by decide)).trans arg1)))),
      ((k37 .rdx (by decide)).trans ((k30 .rdx (by decide)).trans ((k27 .rdx (by decide)).trans ((k20 .rdx (by decide)).trans arg2)))),
      ((k37 .rcx (by decide)).trans ((k30 .rcx (by decide)).trans v27)),
      ((k37 .r8 (by decide)).trans ((k30 .r8 (by decide)).trans ((k27 .r8 (by decide)).trans ((k20 .r8 (by decide)).trans arg3)))),
      ((k37 .r9 (by decide)).trans ((k30 .r9 (by decide)).trans ((k27 .r9 (by decide)).trans ((k20 .r9 (by decide)).trans arg4)))),
      v37,
      ((k37 .rbx (by decide)).trans ((k30 .rbx (by decide)).trans ((k27 .rbx (by decide)).trans ((k20 .rbx (by decide)).trans arg5)))),
      ((k37 .rbp (by decide)).trans ((k30 .rbp (by decide)).trans ((k27 .rbp (by decide)).trans ((k20 .rbp (by decide)).trans arg6)))),
      ((k37 .r12 (by decide)).trans ((k30 .r12 (by decide)).trans ((k27 .r12 (by decide)).trans ((k20 .r12 (by decide)).trans arg7)))),
      ((k37 .r13 (by decide)).trans ((k30 .r13 (by decide)).trans ((k27 .r13 (by decide)).trans ((k20 .r13 (by decide)).trans arg8)))),
      ((k37 .r14 (by decide)).trans ((k30 .r14 (by decide)).trans ((k27 .r14 (by decide)).trans ((k20 .r14 (by decide)).trans arg9)))),
      ((k37 .r15 (by decide)).trans ((k30 .r15 (by decide)).trans ((k27 .r15 (by decide)).trans ((k20 .r15 (by decide)).trans arg10)))),
      ((congrArg Mem.read m37).trans ((congrArg Mem.read m30).trans ((congrArg Mem.read m27).trans ((congrArg Mem.read m20).trans mem))))⟩,
    (p20.join (p27.join (p30.join p37)))⟩

end Lantern.X86_64.AttestationScore
