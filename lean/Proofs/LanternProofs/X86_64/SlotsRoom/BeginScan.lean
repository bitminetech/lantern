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

theorem blockBeginScan (ha : admitted e m a) (he : Entry m a) :
    ∀ {s}, Pending m a → (backend e m a).pending s →
    ∃ t, (backend e m a).scanning (a.state+a.current) a.sizes.length (a.current-a.prior) t ∧
      (backend e m a).segment s t (Lantern.Reference.SlotsRoom.beginScan a .x86_64) := by
  intro s205 v hs
  obtain ⟨h205,arg0,arg1,arg2,arg3,arg4,arg5,arg6,arg7,arg8,arg9,mem⟩ := hs
  obtain ⟨s208,E205⟩ : ∃ t, t = step i205 s205 := ⟨_,rfl⟩
  have p205 := atom ha h205 (op:=i205) rfl (by change 208 ≤ 265;decide) E205 rfl rfl rfl .none rfl
  obtain ⟨T205,U205,k205⟩ := i205Write h205.atPc E205
  obtain ⟨h208,m205⟩ := h205.same T205
  have v205 : s208.regs.get .rcx = addr (a.state+a.prev) := by rw [U205,arg1,arg0,BitVec.add_comm,addrPlus] <;> rfl
  obtain ⟨s211,E208⟩ : ∃ t, t = step i208 s208 := ⟨_,rfl⟩
  have L208 : s208.regs.get .rcx = addr (a.state+a.prev) := by rw [v205]
  have A208 : accessOf i208 s208 = [⟨false,addr (a.state+a.prev),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i208,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L208
  have p208 := atom ha h208 (op:=i208) rfl (by change 211 ≤ 265;decide) E208 rfl rfl rfl (.read (a.state+a.prev)) A208
  obtain ⟨T208,U208,k208⟩ := i208Write h208.atPc E208
  obtain ⟨h211,m208⟩ := h208.same T208
  have v208 : s211.regs.get .rdx = addr (a.prior) := by rw [U208,L208,h208.read ha he (show Grant a false (a.state+a.prev) from v.refWord (i:=0) he (by decide) (by decide)) (v.prior)] <;> rfl
  obtain ⟨s215,E211⟩ : ∃ t, t = step i211 s211 := ⟨_,rfl⟩
  have L211 : s211.regs.get .rcx + 16 = addr (a.state+a.prev+16) := by rw [((k208 .rcx (by decide)).trans v205)] <;> exact addrPlus _ 16
  have A211 : accessOf i211 s211 = [⟨false,addr (a.state+a.prev+16),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i211,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L211
  have p211 := atom ha h211 (op:=i211) rfl (by change 215 ≤ 265;decide) E211 rfl rfl rfl (.read (a.state+a.prev+16)) A211
  obtain ⟨T211,U211,k211⟩ := i211Write h211.atPc E211
  obtain ⟨h215,m211⟩ := h211.same T211
  have v211 : s215.regs.get .rsi = addr (a.current) := by rw [U211,L211,h211.read ha he (v.refWord (i:=16) he (by decide) (by decide)) (v.current)] <;> rfl
  obtain ⟨s219,E215⟩ : ∃ t, t = step i215 s215 := ⟨_,rfl⟩
  have L215 : s215.regs.get .rcx + 24 = addr (a.state+a.prev+24) := by rw [((k211 .rcx (by decide)).trans ((k208 .rcx (by decide)).trans v205))] <;> exact addrPlus _ 24
  have A215 : accessOf i215 s215 = [⟨false,addr (a.state+a.prev+24),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i215,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L215
  have p215 := atom ha h215 (op:=i215) rfl (by change 219 ≤ 265;decide) E215 rfl rfl rfl (.read (a.state+a.prev+24)) A215
  obtain ⟨T215,U215,k215⟩ := i215Write h215.atPc E215
  obtain ⟨h219,m215⟩ := h215.same T215
  have v215 : s219.regs.get .rax = addr (a.sizes.length) := by rw [U215,L215,h215.read ha he (v.refWord (i:=24) he (by decide) (by decide)) (v.count)] <;> rfl
  obtain ⟨s222,E219⟩ : ∃ t, t = step i219 s219 := ⟨_,rfl⟩
  have p219 := atom ha h219 (op:=i219) rfl (by change 222 ≤ 265;decide) E219 rfl rfl rfl .none rfl
  obtain ⟨T219,U219,k219⟩ := i219Write h219.atPc E219
  obtain ⟨h222,m219⟩ := h219.same T219
  have v219 : s222.regs.get .r9 = addr (a.current) := by rw [U219,((k215 .rsi (by decide)).trans v211)] <;> rfl
  obtain ⟨s225,E222⟩ : ∃ t, t = step i222 s222 := ⟨_,rfl⟩
  have p222 := atom ha h222 (op:=i222) rfl (by change 225 ≤ 265;decide) E222 rfl rfl rfl .none rfl
  obtain ⟨T222,U222,k222⟩ := i222Write h222.atPc E222
  obtain ⟨h225,m222⟩ := h222.same T222
  have v222 : s225.regs.get .r9 = addr (a.current-a.prior) := by rw [U222,v219,((k219 .rdx (by decide)).trans ((k215 .rdx (by decide)).trans ((k211 .rdx (by decide)).trans v208))),addrMinus v.ordered] <;> rfl
  obtain ⟨s228,E225⟩ : ∃ t, t = step i225 s225 := ⟨_,rfl⟩
  have p225 := atom ha h225 (op:=i225) rfl (by change 228 ≤ 265;decide) E225 rfl rfl rfl .none rfl
  obtain ⟨T225,U225,k225⟩ := i225Write h225.atPc E225
  obtain ⟨h228,m225⟩ := h225.same T225
  have v225 : s228.regs.get .rsi = addr (a.state+a.current) := by rw [U225,((k222 .rsi (by decide)).trans ((k219 .rsi (by decide)).trans ((k215 .rsi (by decide)).trans v211))),((k222 .rdi (by decide)).trans ((k219 .rdi (by decide)).trans ((k215 .rdi (by decide)).trans ((k211 .rdi (by decide)).trans ((k208 .rdi (by decide)).trans ((k205 .rdi (by decide)).trans arg0)))))),BitVec.add_comm,addrPlus] <;> rfl
  exact ⟨s228,⟨h228,
      ((k225 .r8 (by decide)).trans ((k222 .r8 (by decide)).trans ((k219 .r8 (by decide)).trans ((k215 .r8 (by decide)).trans ((k211 .r8 (by decide)).trans ((k208 .r8 (by decide)).trans ((k205 .r8 (by decide)).trans arg3))))))),
      ((k225 .r11 (by decide)).trans ((k222 .r11 (by decide)).trans ((k219 .r11 (by decide)).trans ((k215 .r11 (by decide)).trans ((k211 .r11 (by decide)).trans ((k208 .r11 (by decide)).trans ((k205 .r11 (by decide)).trans arg2))))))),
      v225,
      ((k225 .rax (by decide)).trans ((k222 .rax (by decide)).trans ((k219 .rax (by decide)).trans v215))),
      ((k225 .r9 (by decide)).trans v222),
      ((k225 .rbx (by decide)).trans ((k222 .rbx (by decide)).trans ((k219 .rbx (by decide)).trans ((k215 .rbx (by decide)).trans ((k211 .rbx (by decide)).trans ((k208 .rbx (by decide)).trans ((k205 .rbx (by decide)).trans arg4))))))),
      ((k225 .rbp (by decide)).trans ((k222 .rbp (by decide)).trans ((k219 .rbp (by decide)).trans ((k215 .rbp (by decide)).trans ((k211 .rbp (by decide)).trans ((k208 .rbp (by decide)).trans ((k205 .rbp (by decide)).trans arg5))))))),
      ((k225 .r12 (by decide)).trans ((k222 .r12 (by decide)).trans ((k219 .r12 (by decide)).trans ((k215 .r12 (by decide)).trans ((k211 .r12 (by decide)).trans ((k208 .r12 (by decide)).trans ((k205 .r12 (by decide)).trans arg6))))))),
      ((k225 .r13 (by decide)).trans ((k222 .r13 (by decide)).trans ((k219 .r13 (by decide)).trans ((k215 .r13 (by decide)).trans ((k211 .r13 (by decide)).trans ((k208 .r13 (by decide)).trans ((k205 .r13 (by decide)).trans arg7))))))),
      ((k225 .r14 (by decide)).trans ((k222 .r14 (by decide)).trans ((k219 .r14 (by decide)).trans ((k215 .r14 (by decide)).trans ((k211 .r14 (by decide)).trans ((k208 .r14 (by decide)).trans ((k205 .r14 (by decide)).trans arg8))))))),
      ((k225 .r15 (by decide)).trans ((k222 .r15 (by decide)).trans ((k219 .r15 (by decide)).trans ((k215 .r15 (by decide)).trans ((k211 .r15 (by decide)).trans ((k208 .r15 (by decide)).trans ((k205 .r15 (by decide)).trans arg9))))))),
      ((congrArg Mem.read m225).trans ((congrArg Mem.read m222).trans ((congrArg Mem.read m219).trans ((congrArg Mem.read m215).trans ((congrArg Mem.read m211).trans ((congrArg Mem.read m208).trans ((congrArg Mem.read m205).trans mem)))))))⟩,
    (p205.join (p208.join (p211.join (p215.join (p219.join (p222.join p225))))))⟩

end Lantern.X86_64.SlotsRoom
