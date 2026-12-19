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

theorem blockScratch (ha : admitted e m a) (he : Entry m a) :
    ∀ {s h}, Cursor m a h [] → a.need < cap → (backend e m a).scratchAt h s →
    ∃ t, (if a.need ≤ a.available then (backend e m a).epochAt h t else (backend e m a).failed t) ∧
      (backend e m a).segment s t (scratchCheck a h .x86_64) := by
  intro s171 h cur small hs
  obtain ⟨h171,arg0,arg1,arg2,arg3,arg4,arg5,arg6,arg7,arg8,arg9,arg10,arg11,mem⟩ := hs
  obtain ⟨s175,E171⟩ : ∃ t, t = step i171 s171 := ⟨_,rfl⟩
  have L171 : s171.regs.get .r10 + 24 = addr (a.table+h+24) := by rw [arg2] <;> exact addrPlus _ 24
  have A171 : accessOf i171 s171 = [⟨false,addr (a.table+h+24),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i171,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L171
  have p171 := atom ha h171 (op:=i171) rfl (by change 175 ≤ 265;decide) E171 rfl rfl rfl (.read (a.table+h+24)) A171
  obtain ⟨T171,U171,k171⟩ := i171Write h171.atPc E171
  obtain ⟨h175,m171⟩ := h171.same T171
  have v171 : s175.regs.get .rcx = addr (8*lists a.fork) := by rw [U171,L171,h171.read ha he (cur.endWord he (by decide) (by decide)) (cur.trailer.scale)] <;> rfl
  obtain ⟨s179,E175⟩ : ∃ t, t = step i175 s175 := ⟨_,rfl⟩
  have p175 := atom ha h175 (op:=i175) rfl (by change 179 ≤ 265;decide) E175 rfl rfl rfl .none rfl
  obtain ⟨T175,U175,k175⟩ := i175Write h175.atPc E175
  obtain ⟨h179,m175⟩ := h175.same T175
  have v175 : s179.regs.get .rax = addr (a.projected*(8*lists a.fork)) := by rw [U175,((k171 .rax (by decide)).trans arg5),v171,addrMul] <;> rfl
  obtain ⟨s183,E179⟩ : ∃ t, t = step i179 s179 := ⟨_,rfl⟩
  have L179 : s179.regs.get .r10 + 32 = addr (a.table+h+32) := by rw [((k175 .r10 (by decide)).trans ((k171 .r10 (by decide)).trans arg2))] <;> exact addrPlus _ 32
  have A179 : accessOf i179 s179 = [⟨false,addr (a.table+h+32),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i179,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L179
  have p179 := atom ha h179 (op:=i179) rfl (by change 183 ≤ 265;decide) E179 rfl rfl rfl (.read (a.table+h+32)) A179
  obtain ⟨T179,U179,k179⟩ := i179Write h179.atPc E179
  obtain ⟨h183,m179⟩ := h179.same T179
  have v179 : s183.regs.get .rcx = addr (base a.preset a.fork) := by rw [U179,L179,h179.read ha he (cur.endWord he (by decide) (by decide)) (cur.trailer.fixed)] <;> rfl
  have eq : a.projected * (8*lists a.fork)+base a.preset a.fork = a.need := by
    rw [← scratchEq,Args.projected,Nat.add_comm a.validators]
  obtain ⟨s186,E183⟩ : ∃ t, t = step i183 s183 := ⟨_,rfl⟩
  have p183 := atom ha h183 (op:=i183) rfl (by change 186 ≤ 265;decide) E183 rfl rfl rfl .none rfl
  obtain ⟨T183,U183,k183⟩ := i183Write h183.atPc E183
  obtain ⟨h186,m183⟩ := h183.same T183
  have v183 : s186.regs.get .rax = addr (a.need) := by rw [U183,((k179 .rax (by decide)).trans v175),v179,addrPlus,eq] <;> rfl
  obtain ⟨s189,E186⟩ : ∃ t, t = step i186 s186 := ⟨_,rfl⟩
  have p186 := atom ha h186 (op:=i186) rfl (by change 189 ≤ 265;decide) E186 rfl rfl rfl .none rfl
  obtain ⟨T186,F186,k186⟩ := i186Write h186.atPc E186
  obtain ⟨h189,m186⟩ := h186.same T186
  by_cases ok : a.need ≤ a.available
  · simp only [ite_eq_left ok]
    obtain ⟨s191,E189⟩ : ∃ t, t = step i189 s189 := ⟨_,rfl⟩
    have p189 := atom ha h189 (op:=i189) rfl (by change 191 ≤ 265;decide) E189 rfl rfl rfl .none rfl
    have flag189 : Cc.eval .b s189.flags = false := by
      rw [F186,((k183 .r9 (by decide)).trans ((k179 .r9 (by decide)).trans ((k175 .r9 (by decide)).trans ((k171 .r9 (by decide)).trans arg3)))),v183,below _ _ (he.availableLt) (small)];exact decide_eq_false (Nat.not_lt.mpr ok)
    obtain ⟨T189,k189,_⟩ := jump189 ha h189.atPc h189.guard E189 false flag189
    obtain ⟨h191,m189⟩ := h189.same T189
    exact ⟨s191,⟨h191,
        ((congrArg (fun b => b.get .rdi) k189).trans ((congrArg (fun b => b.get .rdi) k186).trans ((k183 .rdi (by decide)).trans ((k179 .rdi (by decide)).trans ((k175 .rdi (by decide)).trans ((k171 .rdi (by decide)).trans arg0)))))),
        ((congrArg (fun b => b.get .r10) k189).trans ((congrArg (fun b => b.get .r10) k186).trans ((k183 .r10 (by decide)).trans ((k179 .r10 (by decide)).trans ((k175 .r10 (by decide)).trans ((k171 .r10 (by decide)).trans arg2)))))),
        ((congrArg (fun b => b.get .r11) k189).trans ((congrArg (fun b => b.get .r11) k186).trans ((k183 .r11 (by decide)).trans ((k179 .r11 (by decide)).trans ((k175 .r11 (by decide)).trans ((k171 .r11 (by decide)).trans arg4)))))),
        ((congrArg (fun b => b.get .r8) k189).trans ((congrArg (fun b => b.get .r8) k186).trans ((k183 .r8 (by decide)).trans ((k179 .r8 (by decide)).trans ((k175 .r8 (by decide)).trans ((k171 .r8 (by decide)).trans arg1)))))),
        ((congrArg (fun b => b.get .rbx) k189).trans ((congrArg (fun b => b.get .rbx) k186).trans ((k183 .rbx (by decide)).trans ((k179 .rbx (by decide)).trans ((k175 .rbx (by decide)).trans ((k171 .rbx (by decide)).trans arg6)))))),
        ((congrArg (fun b => b.get .rbp) k189).trans ((congrArg (fun b => b.get .rbp) k186).trans ((k183 .rbp (by decide)).trans ((k179 .rbp (by decide)).trans ((k175 .rbp (by decide)).trans ((k171 .rbp (by decide)).trans arg7)))))),
        ((congrArg (fun b => b.get .r12) k189).trans ((congrArg (fun b => b.get .r12) k186).trans ((k183 .r12 (by decide)).trans ((k179 .r12 (by decide)).trans ((k175 .r12 (by decide)).trans ((k171 .r12 (by decide)).trans arg8)))))),
        ((congrArg (fun b => b.get .r13) k189).trans ((congrArg (fun b => b.get .r13) k186).trans ((k183 .r13 (by decide)).trans ((k179 .r13 (by decide)).trans ((k175 .r13 (by decide)).trans ((k171 .r13 (by decide)).trans arg9)))))),
        ((congrArg (fun b => b.get .r14) k189).trans ((congrArg (fun b => b.get .r14) k186).trans ((k183 .r14 (by decide)).trans ((k179 .r14 (by decide)).trans ((k175 .r14 (by decide)).trans ((k171 .r14 (by decide)).trans arg10)))))),
        ((congrArg (fun b => b.get .r15) k189).trans ((congrArg (fun b => b.get .r15) k186).trans ((k183 .r15 (by decide)).trans ((k179 .r15 (by decide)).trans ((k175 .r15 (by decide)).trans ((k171 .r15 (by decide)).trans arg11)))))),
        ((congrArg Mem.read m189).trans ((congrArg Mem.read m186).trans ((congrArg Mem.read m183).trans ((congrArg Mem.read m179).trans ((congrArg Mem.read m175).trans ((congrArg Mem.read m171).trans mem))))))⟩,
      (p171.join (p175.join (p179.join (p183.join (p186.join p189)))))⟩
  · simp only [ite_eq_right ok]
    obtain ⟨s259,E189⟩ : ∃ t, t = step i189 s189 := ⟨_,rfl⟩
    have p189 := atom ha h189 (op:=i189) rfl (by change 191 ≤ 265;decide) E189 rfl rfl rfl .none rfl
    have flag189 : Cc.eval .b s189.flags = true := by
      rw [F186,((k183 .r9 (by decide)).trans ((k179 .r9 (by decide)).trans ((k175 .r9 (by decide)).trans ((k171 .r9 (by decide)).trans arg3)))),v183,below _ _ (he.availableLt) (small)];exact decide_eq_true (Nat.lt_of_not_le ok)
    obtain ⟨T189,k189,_⟩ := jump189 ha h189.atPc h189.guard E189 true flag189
    obtain ⟨h259,m189⟩ := h189.same T189
    exact ⟨s259,⟨h259,
        ((congrArg (fun b => b.get .rbx) k189).trans ((congrArg (fun b => b.get .rbx) k186).trans ((k183 .rbx (by decide)).trans ((k179 .rbx (by decide)).trans ((k175 .rbx (by decide)).trans ((k171 .rbx (by decide)).trans arg6)))))),
        ((congrArg (fun b => b.get .rbp) k189).trans ((congrArg (fun b => b.get .rbp) k186).trans ((k183 .rbp (by decide)).trans ((k179 .rbp (by decide)).trans ((k175 .rbp (by decide)).trans ((k171 .rbp (by decide)).trans arg7)))))),
        ((congrArg (fun b => b.get .r12) k189).trans ((congrArg (fun b => b.get .r12) k186).trans ((k183 .r12 (by decide)).trans ((k179 .r12 (by decide)).trans ((k175 .r12 (by decide)).trans ((k171 .r12 (by decide)).trans arg8)))))),
        ((congrArg (fun b => b.get .r13) k189).trans ((congrArg (fun b => b.get .r13) k186).trans ((k183 .r13 (by decide)).trans ((k179 .r13 (by decide)).trans ((k175 .r13 (by decide)).trans ((k171 .r13 (by decide)).trans arg9)))))),
        ((congrArg (fun b => b.get .r14) k189).trans ((congrArg (fun b => b.get .r14) k186).trans ((k183 .r14 (by decide)).trans ((k179 .r14 (by decide)).trans ((k175 .r14 (by decide)).trans ((k171 .r14 (by decide)).trans arg10)))))),
        ((congrArg (fun b => b.get .r15) k189).trans ((congrArg (fun b => b.get .r15) k186).trans ((k183 .r15 (by decide)).trans ((k179 .r15 (by decide)).trans ((k175 .r15 (by decide)).trans ((k171 .r15 (by decide)).trans arg11)))))),
        ((congrArg Mem.read m189).trans ((congrArg Mem.read m186).trans ((congrArg Mem.read m183).trans ((congrArg Mem.read m179).trans ((congrArg Mem.read m175).trans ((congrArg Mem.read m171).trans mem))))))⟩,
      (p171.join (p175.join (p179.join (p183.join (p186.join p189)))))⟩

end Lantern.X86_64.SlotsRoom
