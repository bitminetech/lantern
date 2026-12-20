import LanternProofs.BlockRoom.Backend
import LanternProofs.X86_64.BlockRoom.Frame
namespace Lantern.X86_64.BlockRoom

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.BlockRoom Lantern.Contract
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

theorem blockPreviousFlags (ha : admitted e m a) (he : Entry m a) :
    ∀ {s}, a.legacy → a.fork ≠ .phase0 → (backend e m a).previousFlags s →
    ∃ t, (if a.room 24 1 a.extra then (backend e m a).currentFlags t else (backend e m a).failed t) ∧ (backend e m a).segment s t (ticksPreviousFlags a .x86_64) := by
  intro s199 hl hp hs
  obtain ⟨h199,arg0,arg1,arg2,arg3,arg4,arg5,arg6,arg7,arg8,arg9,mem⟩ := hs
  have vr := he.registry hl
  have vp := (vr.previousFlags hp)
  have capacity : a.room 24 1 a.extra ↔ a.count 24+a.extra ≤ a.space 24 := by simp [Args.room]
  simp only [capacity]
  obtain ⟨s203,E199⟩ : ∃ t, t = step i199 s199 := ⟨_,rfl⟩
  have L199 : s199.regs.get .r10 + 24 = addr (a.table+24) := by rw [arg2] <;> exact addrPlus _ 24
  have A199 : accessOf i199 s199 = [⟨false,addr (a.table+24),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i199,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L199
  have p199 := atom ha h199 (op:=i199) rfl (by change 203 ≤ 868;decide) E199 rfl rfl rfl (.read (a.table+24)) A199
  obtain ⟨T199,U199,k199⟩ := i199Write h199.atPc E199
  obtain ⟨h203,m199⟩ := h199.same T199
  have v199 : s203.regs.get .rcx = addr (a.field 24) := by rw [U199,L199,h199.read ha he (he.tableWord 24 (by decide) (by decide)) (he.layout 24 (by decide) (by decide))] <;> rfl
  obtain ⟨s206,E203⟩ : ∃ t, t = step i203 s203 := ⟨_,rfl⟩
  have p203 := atom ha h203 (op:=i203) rfl (by change 206 ≤ 868;decide) E203 rfl rfl rfl .none rfl
  obtain ⟨T203,U203,k203⟩ := i203Write h203.atPc E203
  obtain ⟨h206,m203⟩ := h203.same T203
  have v203 : s206.regs.get .rcx = addr (a.slot 24) := by rw [U203,v199,((k199 .rdi (by decide)).trans arg0),BitVec.add_comm,addrPlus] <;> rfl
  obtain ⟨s210,E206⟩ : ∃ t, t = step i206 s206 := ⟨_,rfl⟩
  have L206 : s206.regs.get .r10 + 32 = addr (a.table+32) := by rw [((k203 .r10 (by decide)).trans ((k199 .r10 (by decide)).trans arg2))] <;> exact addrPlus _ 32
  have A206 : accessOf i206 s206 = [⟨false,addr (a.table+32),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i206,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L206
  have p206 := atom ha h206 (op:=i206) rfl (by change 210 ≤ 868;decide) E206 rfl rfl rfl (.read (a.table+32)) A206
  obtain ⟨T206,U206,k206⟩ := i206Write h206.atPc E206
  obtain ⟨h210,m206⟩ := h206.same T206
  have v206 : s210.regs.get .rdx = addr (a.field 32) := by rw [U206,L206,h206.read ha he (he.tableWord 32 (by decide) (by decide)) (he.layout 32 (by decide) (by decide))] <;> rfl
  obtain ⟨s213,E210⟩ : ∃ t, t = step i210 s210 := ⟨_,rfl⟩
  have p210 := atom ha h210 (op:=i210) rfl (by change 213 ≤ 868;decide) E210 rfl rfl rfl .none rfl
  obtain ⟨T210,U210,k210⟩ := i210Write h210.atPc E210
  obtain ⟨h213,m210⟩ := h210.same T210
  have v210 : s213.regs.get .rdx = addr (a.slot 32) := by rw [U210,v206,((k206 .rdi (by decide)).trans ((k203 .rdi (by decide)).trans ((k199 .rdi (by decide)).trans arg0))),BitVec.add_comm,addrPlus] <;> rfl
  obtain ⟨s216,E213⟩ : ∃ t, t = step i213 s213 := ⟨_,rfl⟩
  have L213 : s213.regs.get .rdx = addr (a.slot 32) := by rw [v210]
  have A213 : accessOf i213 s213 = [⟨false,addr (a.slot 32),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i213,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L213
  have p213 := atom ha h213 (op:=i213) rfl (by change 216 ≤ 868;decide) E213 rfl rfl rfl (.read (a.slot 32)) A213
  obtain ⟨T213,U213,k213⟩ := i213Write h213.atPc E213
  obtain ⟨h216,m213⟩ := h213.same T213
  have v213 : s216.regs.get .rdx = addr (a.first 32) := by rw [U213,L213,h213.read ha he (vp.stop.word he) (vp.stop.value)] <;> rfl
  obtain ⟨s219,E216⟩ : ∃ t, t = step i216 s216 := ⟨_,rfl⟩
  have L216 : s216.regs.get .rcx = addr (a.slot 24) := by rw [((k213 .rcx (by decide)).trans ((k210 .rcx (by decide)).trans ((k206 .rcx (by decide)).trans v203)))]
  have A216 : accessOf i216 s216 = [⟨false,addr (a.slot 24),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i216,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L216
  have p216 := atom ha h216 (op:=i216) rfl (by change 219 ≤ 868;decide) E216 rfl rfl rfl (.read (a.slot 24)) A216
  obtain ⟨T216,U216,k216⟩ := i216Write h216.atPc E216
  obtain ⟨h219,m216⟩ := h216.same T216
  have v216 : s219.regs.get .rax = addr (a.first 24) := by rw [U216,L216,h216.read ha he (vp.start.word he) (vp.start.value)] <;> rfl
  obtain ⟨s222,E219⟩ : ∃ t, t = step i219 s219 := ⟨_,rfl⟩
  have p219 := atom ha h219 (op:=i219) rfl (by change 222 ≤ 868;decide) E219 rfl rfl rfl .none rfl
  obtain ⟨T219,U219,k219⟩ := i219Write h219.atPc E219
  obtain ⟨h222,m219⟩ := h219.same T219
  have v219 : s222.regs.get .rdx = addr (a.space 24) := by rw [U219,((k216 .rdx (by decide)).trans v213),v216,addrMinus (vp.ordered)] <;> rfl
  obtain ⟨s226,E222⟩ : ∃ t, t = step i222 s222 := ⟨_,rfl⟩
  have L222 : s222.regs.get .rcx + 8 = addr (a.slot 24+8) := by rw [((k219 .rcx (by decide)).trans ((k216 .rcx (by decide)).trans ((k213 .rcx (by decide)).trans ((k210 .rcx (by decide)).trans ((k206 .rcx (by decide)).trans v203)))))] <;> exact addrPlus _ 8
  have A222 : accessOf i222 s222 = [⟨false,addr (a.slot 24+8),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i222,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L222
  have p222 := atom ha h222 (op:=i222) rfl (by change 226 ≤ 868;decide) E222 rfl rfl rfl (.read (a.slot 24+8)) A222
  obtain ⟨T222,U222,k222⟩ := i222Write h222.atPc E222
  obtain ⟨h226,m222⟩ := h222.same T222
  have v222 : s226.regs.get .rax = addr (a.count 24) := by rw [U222,L222,h222.read ha he (vp.word he) (vp.count)] <;> rfl
  obtain ⟨s229,E226⟩ : ∃ t, t = step i226 s226 := ⟨_,rfl⟩
  have p226 := atom ha h226 (op:=i226) rfl (by change 229 ≤ 868;decide) E226 rfl rfl rfl .none rfl
  obtain ⟨T226,U226,k226⟩ := i226Write h226.atPc E226
  obtain ⟨h229,m226⟩ := h226.same T226
  have v226 : s229.regs.get .rax = addr (a.count 24+a.extra) := by rw [U226,v222,((k222 .r11 (by decide)).trans ((k219 .r11 (by decide)).trans ((k216 .r11 (by decide)).trans ((k213 .r11 (by decide)).trans ((k210 .r11 (by decide)).trans ((k206 .r11 (by decide)).trans ((k203 .r11 (by decide)).trans ((k199 .r11 (by decide)).trans arg3)))))))),addrPlus] <;> rfl
  obtain ⟨s232,E229⟩ : ∃ t, t = step i229 s229 := ⟨_,rfl⟩
  have p229 := atom ha h229 (op:=i229) rfl (by change 232 ≤ 868;decide) E229 rfl rfl rfl .none rfl
  obtain ⟨T229,F229,k229⟩ := i229Write h229.atPc E229
  obtain ⟨h232,m229⟩ := h229.same T229
  by_cases ok : a.count 24+a.extra ≤ a.space 24
  · simp only [ite_eq_left ok]
    obtain ⟨s238,E232⟩ : ∃ t, t = step i232 s232 := ⟨_,rfl⟩
    have p232 := atom ha h232 (op:=i232) rfl (by change 238 ≤ 868;decide) E232 rfl rfl rfl .none rfl
    have flag232 : Cc.eval .b s232.flags = false := by
      rw [F229,((k226 .rdx (by decide)).trans ((k222 .rdx (by decide)).trans v219)),v226,below _ _ (vp.spaceLt he) (by simpa using vr.needLt (i:=24) (n:=1) (by decide) (Or.inr hp) (by decide))];exact decide_eq_false (Nat.not_lt.mpr ok)
    obtain ⟨T232,k232,_⟩ := jump232 ha h232.atPc h232.guard E232 false flag232
    obtain ⟨h238,m232⟩ := h232.same T232
    exact ⟨s238,⟨h238,
        ((congrArg (fun b => b.get .rdi) k232).trans ((congrArg (fun b => b.get .rdi) k229).trans ((k226 .rdi (by decide)).trans ((k222 .rdi (by decide)).trans ((k219 .rdi (by decide)).trans ((k216 .rdi (by decide)).trans ((k213 .rdi (by decide)).trans ((k210 .rdi (by decide)).trans ((k206 .rdi (by decide)).trans ((k203 .rdi (by decide)).trans ((k199 .rdi (by decide)).trans arg0))))))))))),
        ((congrArg (fun b => b.get .rsi) k232).trans ((congrArg (fun b => b.get .rsi) k229).trans ((k226 .rsi (by decide)).trans ((k222 .rsi (by decide)).trans ((k219 .rsi (by decide)).trans ((k216 .rsi (by decide)).trans ((k213 .rsi (by decide)).trans ((k210 .rsi (by decide)).trans ((k206 .rsi (by decide)).trans ((k203 .rsi (by decide)).trans ((k199 .rsi (by decide)).trans arg1))))))))))),
        ((congrArg (fun b => b.get .r10) k232).trans ((congrArg (fun b => b.get .r10) k229).trans ((k226 .r10 (by decide)).trans ((k222 .r10 (by decide)).trans ((k219 .r10 (by decide)).trans ((k216 .r10 (by decide)).trans ((k213 .r10 (by decide)).trans ((k210 .r10 (by decide)).trans ((k206 .r10 (by decide)).trans ((k203 .r10 (by decide)).trans ((k199 .r10 (by decide)).trans arg2))))))))))),
        ((congrArg (fun b => b.get .r11) k232).trans ((congrArg (fun b => b.get .r11) k229).trans ((k226 .r11 (by decide)).trans ((k222 .r11 (by decide)).trans ((k219 .r11 (by decide)).trans ((k216 .r11 (by decide)).trans ((k213 .r11 (by decide)).trans ((k210 .r11 (by decide)).trans ((k206 .r11 (by decide)).trans ((k203 .r11 (by decide)).trans ((k199 .r11 (by decide)).trans arg3))))))))))),
        ((congrArg (fun b => b.get .rbx) k232).trans ((congrArg (fun b => b.get .rbx) k229).trans ((k226 .rbx (by decide)).trans ((k222 .rbx (by decide)).trans ((k219 .rbx (by decide)).trans ((k216 .rbx (by decide)).trans ((k213 .rbx (by decide)).trans ((k210 .rbx (by decide)).trans ((k206 .rbx (by decide)).trans ((k203 .rbx (by decide)).trans ((k199 .rbx (by decide)).trans arg4))))))))))),
        ((congrArg (fun b => b.get .rbp) k232).trans ((congrArg (fun b => b.get .rbp) k229).trans ((k226 .rbp (by decide)).trans ((k222 .rbp (by decide)).trans ((k219 .rbp (by decide)).trans ((k216 .rbp (by decide)).trans ((k213 .rbp (by decide)).trans ((k210 .rbp (by decide)).trans ((k206 .rbp (by decide)).trans ((k203 .rbp (by decide)).trans ((k199 .rbp (by decide)).trans arg5))))))))))),
        ((congrArg (fun b => b.get .r12) k232).trans ((congrArg (fun b => b.get .r12) k229).trans ((k226 .r12 (by decide)).trans ((k222 .r12 (by decide)).trans ((k219 .r12 (by decide)).trans ((k216 .r12 (by decide)).trans ((k213 .r12 (by decide)).trans ((k210 .r12 (by decide)).trans ((k206 .r12 (by decide)).trans ((k203 .r12 (by decide)).trans ((k199 .r12 (by decide)).trans arg6))))))))))),
        ((congrArg (fun b => b.get .r13) k232).trans ((congrArg (fun b => b.get .r13) k229).trans ((k226 .r13 (by decide)).trans ((k222 .r13 (by decide)).trans ((k219 .r13 (by decide)).trans ((k216 .r13 (by decide)).trans ((k213 .r13 (by decide)).trans ((k210 .r13 (by decide)).trans ((k206 .r13 (by decide)).trans ((k203 .r13 (by decide)).trans ((k199 .r13 (by decide)).trans arg7))))))))))),
        ((congrArg (fun b => b.get .r14) k232).trans ((congrArg (fun b => b.get .r14) k229).trans ((k226 .r14 (by decide)).trans ((k222 .r14 (by decide)).trans ((k219 .r14 (by decide)).trans ((k216 .r14 (by decide)).trans ((k213 .r14 (by decide)).trans ((k210 .r14 (by decide)).trans ((k206 .r14 (by decide)).trans ((k203 .r14 (by decide)).trans ((k199 .r14 (by decide)).trans arg8))))))))))),
        ((congrArg (fun b => b.get .r15) k232).trans ((congrArg (fun b => b.get .r15) k229).trans ((k226 .r15 (by decide)).trans ((k222 .r15 (by decide)).trans ((k219 .r15 (by decide)).trans ((k216 .r15 (by decide)).trans ((k213 .r15 (by decide)).trans ((k210 .r15 (by decide)).trans ((k206 .r15 (by decide)).trans ((k203 .r15 (by decide)).trans ((k199 .r15 (by decide)).trans arg9))))))))))),
        ((congrArg Mem.read m232).trans ((congrArg Mem.read m229).trans ((congrArg Mem.read m226).trans ((congrArg Mem.read m222).trans ((congrArg Mem.read m219).trans ((congrArg Mem.read m216).trans ((congrArg Mem.read m213).trans ((congrArg Mem.read m210).trans ((congrArg Mem.read m206).trans ((congrArg Mem.read m203).trans ((congrArg Mem.read m199).trans mem)))))))))))⟩,
      (p199.join (p203.join (p206.join (p210.join (p213.join (p216.join (p219.join (p222.join (p226.join (p229.join p232))))))))))⟩
  · simp only [ite_eq_right ok]
    obtain ⟨s862,E232⟩ : ∃ t, t = step i232 s232 := ⟨_,rfl⟩
    have p232 := atom ha h232 (op:=i232) rfl (by change 238 ≤ 868;decide) E232 rfl rfl rfl .none rfl
    have flag232 : Cc.eval .b s232.flags = true := by
      rw [F229,((k226 .rdx (by decide)).trans ((k222 .rdx (by decide)).trans v219)),v226,below _ _ (vp.spaceLt he) (by simpa using vr.needLt (i:=24) (n:=1) (by decide) (Or.inr hp) (by decide))];exact decide_eq_true (Nat.lt_of_not_le ok)
    obtain ⟨T232,k232,_⟩ := jump232 ha h232.atPc h232.guard E232 true flag232
    obtain ⟨h862,m232⟩ := h232.same T232
    exact ⟨s862,⟨h862,
        ((congrArg (fun b => b.get .rbx) k232).trans ((congrArg (fun b => b.get .rbx) k229).trans ((k226 .rbx (by decide)).trans ((k222 .rbx (by decide)).trans ((k219 .rbx (by decide)).trans ((k216 .rbx (by decide)).trans ((k213 .rbx (by decide)).trans ((k210 .rbx (by decide)).trans ((k206 .rbx (by decide)).trans ((k203 .rbx (by decide)).trans ((k199 .rbx (by decide)).trans arg4))))))))))),
        ((congrArg (fun b => b.get .rbp) k232).trans ((congrArg (fun b => b.get .rbp) k229).trans ((k226 .rbp (by decide)).trans ((k222 .rbp (by decide)).trans ((k219 .rbp (by decide)).trans ((k216 .rbp (by decide)).trans ((k213 .rbp (by decide)).trans ((k210 .rbp (by decide)).trans ((k206 .rbp (by decide)).trans ((k203 .rbp (by decide)).trans ((k199 .rbp (by decide)).trans arg5))))))))))),
        ((congrArg (fun b => b.get .r12) k232).trans ((congrArg (fun b => b.get .r12) k229).trans ((k226 .r12 (by decide)).trans ((k222 .r12 (by decide)).trans ((k219 .r12 (by decide)).trans ((k216 .r12 (by decide)).trans ((k213 .r12 (by decide)).trans ((k210 .r12 (by decide)).trans ((k206 .r12 (by decide)).trans ((k203 .r12 (by decide)).trans ((k199 .r12 (by decide)).trans arg6))))))))))),
        ((congrArg (fun b => b.get .r13) k232).trans ((congrArg (fun b => b.get .r13) k229).trans ((k226 .r13 (by decide)).trans ((k222 .r13 (by decide)).trans ((k219 .r13 (by decide)).trans ((k216 .r13 (by decide)).trans ((k213 .r13 (by decide)).trans ((k210 .r13 (by decide)).trans ((k206 .r13 (by decide)).trans ((k203 .r13 (by decide)).trans ((k199 .r13 (by decide)).trans arg7))))))))))),
        ((congrArg (fun b => b.get .r14) k232).trans ((congrArg (fun b => b.get .r14) k229).trans ((k226 .r14 (by decide)).trans ((k222 .r14 (by decide)).trans ((k219 .r14 (by decide)).trans ((k216 .r14 (by decide)).trans ((k213 .r14 (by decide)).trans ((k210 .r14 (by decide)).trans ((k206 .r14 (by decide)).trans ((k203 .r14 (by decide)).trans ((k199 .r14 (by decide)).trans arg8))))))))))),
        ((congrArg (fun b => b.get .r15) k232).trans ((congrArg (fun b => b.get .r15) k229).trans ((k226 .r15 (by decide)).trans ((k222 .r15 (by decide)).trans ((k219 .r15 (by decide)).trans ((k216 .r15 (by decide)).trans ((k213 .r15 (by decide)).trans ((k210 .r15 (by decide)).trans ((k206 .r15 (by decide)).trans ((k203 .r15 (by decide)).trans ((k199 .r15 (by decide)).trans arg9))))))))))),
        ((congrArg Mem.read m232).trans ((congrArg Mem.read m229).trans ((congrArg Mem.read m226).trans ((congrArg Mem.read m222).trans ((congrArg Mem.read m219).trans ((congrArg Mem.read m216).trans ((congrArg Mem.read m213).trans ((congrArg Mem.read m210).trans ((congrArg Mem.read m206).trans ((congrArg Mem.read m203).trans ((congrArg Mem.read m199).trans mem)))))))))))⟩,
      (p199.join (p203.join (p206.join (p210.join (p213.join (p216.join (p219.join (p222.join (p226.join (p229.join p232))))))))))⟩

end Lantern.X86_64.BlockRoom
