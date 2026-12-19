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

theorem blockRegistry (ha : admitted e m a) (he : Entry m a) :
    ∀ {s h}, Cursor m a h [] → (backend e m a).atTrailer h s →
    ∃ t, (backend e m a).scratchAt h t ∧ (backend e m a).segment s t (registryLoad a h .x86_64) := by
  intro s150 h cur hs
  obtain ⟨h150,arg0,arg1,arg2,arg3,arg4,arg5,arg6,arg7,arg8,arg9,arg10,mem⟩ := hs
  obtain ⟨s154,E150⟩ : ∃ t, t = step i150 s150 := ⟨_,rfl⟩
  have L150 : s150.regs.get .r10 + 8 = addr (a.table+h+8) := by rw [arg2] <;> exact addrPlus _ 8
  have A150 : accessOf i150 s150 = [⟨false,addr (a.table+h+8),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i150,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L150
  have p150 := atom ha h150 (op:=i150) rfl (by change 154 ≤ 265;decide) E150 rfl rfl rfl (.read (a.table+h+8)) A150
  obtain ⟨T150,U150,k150⟩ := i150Write h150.atPc E150
  obtain ⟨h154,m150⟩ := h150.same T150
  have v150 : s154.regs.get .rcx = addr (a.reg) := by rw [U150,L150,h150.read ha he (cur.endWord he (by decide) (by decide)) (cur.trailer.reg)] <;> rfl
  obtain ⟨s157,E154⟩ : ∃ t, t = step i154 s154 := ⟨_,rfl⟩
  have p154 := atom ha h154 (op:=i154) rfl (by change 157 ≤ 265;decide) E154 rfl rfl rfl .none rfl
  obtain ⟨T154,U154,k154⟩ := i154Write h154.atPc E154
  obtain ⟨h157,m154⟩ := h154.same T154
  have v154 : s157.regs.get .rcx = addr (a.state+a.reg) := by rw [U154,v150,((k150 .rdi (by decide)).trans arg0),BitVec.add_comm,addrPlus] <;> rfl
  obtain ⟨s160,E157⟩ : ∃ t, t = step i157 s157 := ⟨_,rfl⟩
  have L157 : s157.regs.get .rcx = addr (a.state+a.reg) := by rw [v154]
  have A157 : accessOf i157 s157 = [⟨false,addr (a.state+a.reg),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i157,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L157
  have p157 := atom ha h157 (op:=i157) rfl (by change 160 ≤ 265;decide) E157 rfl rfl rfl (.read (a.state+a.reg)) A157
  obtain ⟨T157,U157,k157⟩ := i157Write h157.atPc E157
  obtain ⟨h160,m157⟩ := h157.same T157
  have v157 : s160.regs.get .rcx = addr (a.validators) := by rw [U157,L157,h157.read ha he (he.regWord) (he.countEq)] <;> rfl
  obtain ⟨s164,E160⟩ : ∃ t, t = step i160 s160 := ⟨_,rfl⟩
  have L160 : s160.regs.get .r10 + 16 = addr (a.table+h+16) := by rw [((k157 .r10 (by decide)).trans ((k154 .r10 (by decide)).trans ((k150 .r10 (by decide)).trans arg2)))] <;> exact addrPlus _ 16
  have A160 : accessOf i160 s160 = [⟨false,addr (a.table+h+16),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i160,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L160
  have p160 := atom ha h160 (op:=i160) rfl (by change 164 ≤ 265;decide) E160 rfl rfl rfl (.read (a.table+h+16)) A160
  obtain ⟨T160,U160,k160⟩ := i160Write h160.atPc E160
  obtain ⟨h164,m160⟩ := h160.same T160
  have v160 : s164.regs.get .rax = addr (rate a.preset a.fork) := by rw [U160,L160,h160.read ha he (cur.endWord he (by decide) (by decide)) (cur.trailer.rateEq)] <;> rfl
  obtain ⟨s168,E164⟩ : ∃ t, t = step i164 s164 := ⟨_,rfl⟩
  have p164 := atom ha h164 (op:=i164) rfl (by change 168 ≤ 265;decide) E164 rfl rfl rfl .none rfl
  obtain ⟨T164,U164,k164⟩ := i164Write h164.atPc E164
  obtain ⟨h168,m164⟩ := h164.same T164
  have v164 : s168.regs.get .rax = addr (rate a.preset a.fork*a.epochs) := by rw [U164,v160,((k160 .r11 (by decide)).trans ((k157 .r11 (by decide)).trans ((k154 .r11 (by decide)).trans ((k150 .r11 (by decide)).trans arg4)))),addrMul] <;> rfl
  obtain ⟨s171,E168⟩ : ∃ t, t = step i168 s168 := ⟨_,rfl⟩
  have p168 := atom ha h168 (op:=i168) rfl (by change 171 ≤ 265;decide) E168 rfl rfl rfl .none rfl
  obtain ⟨T168,U168,k168⟩ := i168Write h168.atPc E168
  obtain ⟨h171,m168⟩ := h168.same T168
  have v168 : s171.regs.get .rax = addr (a.projected) := by rw [U168,v164,((k164 .rcx (by decide)).trans ((k160 .rcx (by decide)).trans v157)),addrPlus,Nat.add_comm (rate a.preset a.fork * a.epochs) a.validators] <;> rfl
  exact ⟨s171,⟨h171,
      ((k168 .rdi (by decide)).trans ((k164 .rdi (by decide)).trans ((k160 .rdi (by decide)).trans ((k157 .rdi (by decide)).trans ((k154 .rdi (by decide)).trans ((k150 .rdi (by decide)).trans arg0)))))),
      ((k168 .r8 (by decide)).trans ((k164 .r8 (by decide)).trans ((k160 .r8 (by decide)).trans ((k157 .r8 (by decide)).trans ((k154 .r8 (by decide)).trans ((k150 .r8 (by decide)).trans arg1)))))),
      ((k168 .r10 (by decide)).trans ((k164 .r10 (by decide)).trans ((k160 .r10 (by decide)).trans ((k157 .r10 (by decide)).trans ((k154 .r10 (by decide)).trans ((k150 .r10 (by decide)).trans arg2)))))),
      ((k168 .r9 (by decide)).trans ((k164 .r9 (by decide)).trans ((k160 .r9 (by decide)).trans ((k157 .r9 (by decide)).trans ((k154 .r9 (by decide)).trans ((k150 .r9 (by decide)).trans arg3)))))),
      ((k168 .r11 (by decide)).trans ((k164 .r11 (by decide)).trans ((k160 .r11 (by decide)).trans ((k157 .r11 (by decide)).trans ((k154 .r11 (by decide)).trans ((k150 .r11 (by decide)).trans arg4)))))),
      v168,
      ((k168 .rbx (by decide)).trans ((k164 .rbx (by decide)).trans ((k160 .rbx (by decide)).trans ((k157 .rbx (by decide)).trans ((k154 .rbx (by decide)).trans ((k150 .rbx (by decide)).trans arg5)))))),
      ((k168 .rbp (by decide)).trans ((k164 .rbp (by decide)).trans ((k160 .rbp (by decide)).trans ((k157 .rbp (by decide)).trans ((k154 .rbp (by decide)).trans ((k150 .rbp (by decide)).trans arg6)))))),
      ((k168 .r12 (by decide)).trans ((k164 .r12 (by decide)).trans ((k160 .r12 (by decide)).trans ((k157 .r12 (by decide)).trans ((k154 .r12 (by decide)).trans ((k150 .r12 (by decide)).trans arg7)))))),
      ((k168 .r13 (by decide)).trans ((k164 .r13 (by decide)).trans ((k160 .r13 (by decide)).trans ((k157 .r13 (by decide)).trans ((k154 .r13 (by decide)).trans ((k150 .r13 (by decide)).trans arg8)))))),
      ((k168 .r14 (by decide)).trans ((k164 .r14 (by decide)).trans ((k160 .r14 (by decide)).trans ((k157 .r14 (by decide)).trans ((k154 .r14 (by decide)).trans ((k150 .r14 (by decide)).trans arg9)))))),
      ((k168 .r15 (by decide)).trans ((k164 .r15 (by decide)).trans ((k160 .r15 (by decide)).trans ((k157 .r15 (by decide)).trans ((k154 .r15 (by decide)).trans ((k150 .r15 (by decide)).trans arg10)))))),
      ((congrArg Mem.read m168).trans ((congrArg Mem.read m164).trans ((congrArg Mem.read m160).trans ((congrArg Mem.read m157).trans ((congrArg Mem.read m154).trans ((congrArg Mem.read m150).trans mem))))))⟩,
    (p150.join (p154.join (p157.join (p160.join (p164.join p168)))))⟩

end Lantern.X86_64.SlotsRoom
