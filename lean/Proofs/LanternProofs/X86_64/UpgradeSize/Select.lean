import LanternProofs.X86_64.UpgradeSize.Report
namespace Lantern.X86_64.UpgradeSize

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.UpgradeSize Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

open Lantern.Proofs.X86_64.lantern_node_eth1_check
  (slot sp retAddr push pop subSp addSp moveSp pushState popState pushStep popStep subStep addStep
    savedWords frameMemory frameWord frameReturnWord stackHeight addrSlot writeOutside)

variable {e : Env} {m : Memory} {a : Args} {s b : Cpu} {i : Nat}

open Lantern.Proofs.X86_64.lantern_node_eth1_check
  (putRegSame putRegOther setRegSame setRegOther setSp put returned retStep retInst)

theorem blockSelectList (ha : admitted e m a) (he : Entry m a) :
    ∀ {s h pos}, Cursor m a h [] → (backend e m a).row h pos s →
    ∃ t, (if a.field = 0 then (backend e m a).publishAt pos t else (backend e m a).choose h pos t) ∧
      (backend e m a).segment s t (Lantern.Reference.UpgradeSize.fetch a h .x86_64 ++ Lantern.Reference.UpgradeSize.selectList a h .x86_64) := by
  intro s14 h pos cur hs
  obtain ⟨h14,arg0,arg1,arg2,arg3,arg4,arg5,arg6,arg7,arg8,arg9,arg10,mem⟩ := hs
  obtain ⟨s17,E14⟩ : ∃ t, t = step i3 s14 := ⟨_,rfl⟩
  have L14 : s14.regs.get .rcx = addr (a.table+h) := by rw [arg3]
  have A14 : accessOf i3 s14 = [⟨false,addr (a.table+h),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i3,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L14
  have p14 := atom ha h14 (op:=i3) rfl (by change 17 ≤ 259;decide) E14 rfl rfl rfl (.read (a.table+h)) A14
  obtain ⟨T14,U14,k14⟩ := i3Write h14.atPc E14
  obtain ⟨h17,m14⟩ := h14.same T14
  have v14 : s17.regs.get .rax = addr (0) := by rw [U14,L14,h14.read ha he (cur.firstWord he) cur.stop] <;> rfl
  obtain ⟨s20,E17⟩ : ∃ t, t = step i4 s17 := ⟨_,rfl⟩
  have p17 := atom ha h17 (op:=i4) rfl (by change 20 ≤ 259;decide) E17 rfl rfl rfl .none rfl
  obtain ⟨T17,F17,k17⟩ := i4Write h17.atPc E17
  obtain ⟨h20,m17⟩ := h17.same T17
  obtain ⟨s124,E20⟩ : ∃ t, t = step i5 s20 := ⟨_,rfl⟩
  have p20 := atom ha h20 (op:=i5) rfl (by change 22 ≤ 259;decide) E20 rfl rfl rfl .none rfl
  have flag20 : Cc.eval .e s20.flags = true := by
    rw [F17,testZero];exact decide_eq_true (by rw [v14];rfl)
  obtain ⟨T20,k20,_⟩ := jump5 ha h20.atPc h20.guard E20 true flag20
  obtain ⟨h124,m20⟩ := h20.same T20
  obtain ⟨s128,E124⟩ : ∃ t, t = step i132 s124 := ⟨_,rfl⟩
  have L124 : s124.regs.get .rcx + 8 = addr (a.table+h+8) := by rw [((congrArg (fun b => b.get .rcx) k20).trans ((congrArg (fun b => b.get .rcx) k17).trans ((k14 .rcx (by decide)).trans arg3)))] <;> exact addrPlus _ 8
  have A124 : accessOf i132 s124 = [⟨false,addr (a.table+h+8),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i132,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L124
  have p124 := atom ha h124 (op:=i132) rfl (by change 128 ≤ 259;decide) E124 rfl rfl rfl (.read (a.table+h+8)) A124
  obtain ⟨T124,U124,k124⟩ := i132Write h124.atPc E124
  obtain ⟨h128,m124⟩ := h124.same T124
  have v124 : s128.regs.get .rax = addr (a.field) := by rw [U124,L124,h124.read ha he (cur.endWord (i:=8) he (by decide) (by decide)) cur.trailer.field] <;> rfl
  by_cases hz : a.field = 0
  · simp only [ite_eq_left hz]
    obtain ⟨s131,E128⟩ : ∃ t, t = step i133 s128 := ⟨_,rfl⟩
    have p128 := atom ha h128 (op:=i133) rfl (by change 131 ≤ 259;decide) E128 rfl rfl rfl .none rfl
    obtain ⟨T128,F128,k128⟩ := i133Write h128.atPc E128
    obtain ⟨h131,m128⟩ := h128.same T128
    obtain ⟨s247,E131⟩ : ∃ t, t = step i134 s131 := ⟨_,rfl⟩
    have p131 := atom ha h131 (op:=i134) rfl (by change 133 ≤ 259;decide) E131 rfl rfl rfl .none rfl
    have flag131 : Cc.eval .e s131.flags = true := by
      rw [F128,testZero];exact decide_eq_true (by rw [v124,hz];rfl)
    obtain ⟨T131,k131,_⟩ := jump134 ha h131.atPc h131.guard E131 true flag131
    obtain ⟨h247,m131⟩ := h131.same T131
    exact ⟨s247,⟨h247,
        ((congrArg (fun b => b.get .rdx) k131).trans ((congrArg (fun b => b.get .rdx) k128).trans ((k124 .rdx (by decide)).trans ((congrArg (fun b => b.get .rdx) k20).trans ((congrArg (fun b => b.get .rdx) k17).trans ((k14 .rdx (by decide)).trans arg2)))))),
        ((congrArg (fun b => b.get .r8) k131).trans ((congrArg (fun b => b.get .r8) k128).trans ((k124 .r8 (by decide)).trans ((congrArg (fun b => b.get .r8) k20).trans ((congrArg (fun b => b.get .r8) k17).trans ((k14 .r8 (by decide)).trans arg4)))))),
        ((congrArg (fun b => b.get .rbx) k131).trans ((congrArg (fun b => b.get .rbx) k128).trans ((k124 .rbx (by decide)).trans ((congrArg (fun b => b.get .rbx) k20).trans ((congrArg (fun b => b.get .rbx) k17).trans ((k14 .rbx (by decide)).trans arg5)))))),
        ((congrArg (fun b => b.get .rbp) k131).trans ((congrArg (fun b => b.get .rbp) k128).trans ((k124 .rbp (by decide)).trans ((congrArg (fun b => b.get .rbp) k20).trans ((congrArg (fun b => b.get .rbp) k17).trans ((k14 .rbp (by decide)).trans arg6)))))),
        ((congrArg (fun b => b.get .r12) k131).trans ((congrArg (fun b => b.get .r12) k128).trans ((k124 .r12 (by decide)).trans ((congrArg (fun b => b.get .r12) k20).trans ((congrArg (fun b => b.get .r12) k17).trans ((k14 .r12 (by decide)).trans arg7)))))),
        ((congrArg (fun b => b.get .r13) k131).trans ((congrArg (fun b => b.get .r13) k128).trans ((k124 .r13 (by decide)).trans ((congrArg (fun b => b.get .r13) k20).trans ((congrArg (fun b => b.get .r13) k17).trans ((k14 .r13 (by decide)).trans arg8)))))),
        ((congrArg (fun b => b.get .r14) k131).trans ((congrArg (fun b => b.get .r14) k128).trans ((k124 .r14 (by decide)).trans ((congrArg (fun b => b.get .r14) k20).trans ((congrArg (fun b => b.get .r14) k17).trans ((k14 .r14 (by decide)).trans arg9)))))),
        ((congrArg (fun b => b.get .r15) k131).trans ((congrArg (fun b => b.get .r15) k128).trans ((k124 .r15 (by decide)).trans ((congrArg (fun b => b.get .r15) k20).trans ((congrArg (fun b => b.get .r15) k17).trans ((k14 .r15 (by decide)).trans arg10)))))),
        ((congrArg Mem.read m131).trans ((congrArg Mem.read m128).trans ((congrArg Mem.read m124).trans ((congrArg Mem.read m20).trans ((congrArg Mem.read m17).trans ((congrArg Mem.read m14).trans mem))))))⟩,
      (p14.join (p17.join (p20.join (p124.join (p128.join p131)))))⟩
  · simp only [ite_eq_right hz]
    obtain ⟨s131,E128⟩ : ∃ t, t = step i133 s128 := ⟨_,rfl⟩
    have p128 := atom ha h128 (op:=i133) rfl (by change 131 ≤ 259;decide) E128 rfl rfl rfl .none rfl
    obtain ⟨T128,F128,k128⟩ := i133Write h128.atPc E128
    obtain ⟨h131,m128⟩ := h128.same T128
    obtain ⟨s133,E131⟩ : ∃ t, t = step i134 s131 := ⟨_,rfl⟩
    have p131 := atom ha h131 (op:=i134) rfl (by change 133 ≤ 259;decide) E131 rfl rfl rfl .none rfl
    have flag131 : Cc.eval .e s131.flags = false := by
      rw [F128,testZero];exact decide_eq_false (by rw [v124];exact notZero (Nat.pos_of_ne_zero hz) (cur.trailer.field ▸ SaturatingSub.u64At_lt m _))
    obtain ⟨T131,k131,_⟩ := jump134 ha h131.atPc h131.guard E131 false flag131
    obtain ⟨h133,m131⟩ := h131.same T131
    exact ⟨s133,⟨h133,
        ((congrArg (fun b => b.get .rdx) k131).trans ((congrArg (fun b => b.get .rdx) k128).trans ((k124 .rdx (by decide)).trans ((congrArg (fun b => b.get .rdx) k20).trans ((congrArg (fun b => b.get .rdx) k17).trans ((k14 .rdx (by decide)).trans arg2)))))),
        ((congrArg (fun b => b.get .r8) k131).trans ((congrArg (fun b => b.get .r8) k128).trans ((k124 .r8 (by decide)).trans ((congrArg (fun b => b.get .r8) k20).trans ((congrArg (fun b => b.get .r8) k17).trans ((k14 .r8 (by decide)).trans arg4)))))),
        ((congrArg (fun b => b.get .rdi) k131).trans ((congrArg (fun b => b.get .rdi) k128).trans ((k124 .rdi (by decide)).trans ((congrArg (fun b => b.get .rdi) k20).trans ((congrArg (fun b => b.get .rdi) k17).trans ((k14 .rdi (by decide)).trans arg0)))))),
        ((congrArg (fun b => b.get .rcx) k131).trans ((congrArg (fun b => b.get .rcx) k128).trans ((k124 .rcx (by decide)).trans ((congrArg (fun b => b.get .rcx) k20).trans ((congrArg (fun b => b.get .rcx) k17).trans ((k14 .rcx (by decide)).trans arg3)))))),
        ((congrArg (fun b => b.get .rax) k131).trans ((congrArg (fun b => b.get .rax) k128).trans v124)),
        ((congrArg (fun b => b.get .rbx) k131).trans ((congrArg (fun b => b.get .rbx) k128).trans ((k124 .rbx (by decide)).trans ((congrArg (fun b => b.get .rbx) k20).trans ((congrArg (fun b => b.get .rbx) k17).trans ((k14 .rbx (by decide)).trans arg5)))))),
        ((congrArg (fun b => b.get .rbp) k131).trans ((congrArg (fun b => b.get .rbp) k128).trans ((k124 .rbp (by decide)).trans ((congrArg (fun b => b.get .rbp) k20).trans ((congrArg (fun b => b.get .rbp) k17).trans ((k14 .rbp (by decide)).trans arg6)))))),
        ((congrArg (fun b => b.get .r12) k131).trans ((congrArg (fun b => b.get .r12) k128).trans ((k124 .r12 (by decide)).trans ((congrArg (fun b => b.get .r12) k20).trans ((congrArg (fun b => b.get .r12) k17).trans ((k14 .r12 (by decide)).trans arg7)))))),
        ((congrArg (fun b => b.get .r13) k131).trans ((congrArg (fun b => b.get .r13) k128).trans ((k124 .r13 (by decide)).trans ((congrArg (fun b => b.get .r13) k20).trans ((congrArg (fun b => b.get .r13) k17).trans ((k14 .r13 (by decide)).trans arg8)))))),
        ((congrArg (fun b => b.get .r14) k131).trans ((congrArg (fun b => b.get .r14) k128).trans ((k124 .r14 (by decide)).trans ((congrArg (fun b => b.get .r14) k20).trans ((congrArg (fun b => b.get .r14) k17).trans ((k14 .r14 (by decide)).trans arg9)))))),
        ((congrArg (fun b => b.get .r15) k131).trans ((congrArg (fun b => b.get .r15) k128).trans ((k124 .r15 (by decide)).trans ((congrArg (fun b => b.get .r15) k20).trans ((congrArg (fun b => b.get .r15) k17).trans ((k14 .r15 (by decide)).trans arg10)))))),
        ((congrArg Mem.read m131).trans ((congrArg Mem.read m128).trans ((congrArg Mem.read m124).trans ((congrArg Mem.read m20).trans ((congrArg Mem.read m17).trans ((congrArg Mem.read m14).trans mem))))))⟩,
      (p14.join (p17.join (p20.join (p124.join (p128.join p131)))))⟩

theorem blockBeginScan (ha : admitted e m a) (he : Entry m a) :
    ∀ {s h pos}, Cursor m a h [] → a.field ≠ 0 → (backend e m a).choose h pos s →
    ∃ t, (backend e m a).scan pos 0 a.count t ∧ (backend e m a).segment s t
      (source a h .x86_64 ++ if a.other = 0 then [] else balances a h .x86_64) := by
  intro s133 h pos cur ne hs
  obtain ⟨h133,arg0,arg1,arg2,arg3,arg4,arg5,arg6,arg7,arg8,arg9,arg10,mem⟩ := hs
  have := he.stateAligned
  have := he.source.fit
  have := he.source.aligned
  have := he.source.otherFit
  have := he.source.otherAligned
  have ptr := he.stateWord (p:=a.state+a.field) (by omega) (by omega) (by omega)
  have len := he.stateWord (p:=a.state+a.field+8) (by omega) (by omega) (by omega)
  have funds := he.stateWord (p:=a.state+a.other) (by omega) (by omega) (by omega)
  obtain ⟨s136,E133⟩ : ∃ t, t = step i135 s133 := ⟨_,rfl⟩
  have p133 := atom ha h133 (op:=i135) rfl (by change 136 ≤ 259;decide) E133 rfl rfl rfl .none rfl
  obtain ⟨T133,U133,k133⟩ := i135Write h133.atPc E133
  obtain ⟨h136,m133⟩ := h133.same T133
  have v133 : s136.regs.get .rax = addr (a.state+a.field) := by rw [U133,arg4,arg2,BitVec.add_comm,addrPlus] <;> rfl
  obtain ⟨s140,E136⟩ : ∃ t, t = step i136 s136 := ⟨_,rfl⟩
  have L136 : s136.regs.get .rax + 8 = addr (a.state+a.field+8) := by rw [v133] <;> exact addrPlus _ 8
  have A136 : accessOf i136 s136 = [⟨false,addr (a.state+a.field+8),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i136,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L136
  have p136 := atom ha h136 (op:=i136) rfl (by change 140 ≤ 259;decide) E136 rfl rfl rfl (.read (a.state+a.field+8)) A136
  obtain ⟨T136,U136,k136⟩ := i136Write h136.atPc E136
  obtain ⟨h140,m136⟩ := h136.same T136
  have v136 : s140.regs.get .r10 = addr (a.count) := by rw [U136,L136,h136.read ha he (len) (he.source.length ne)] <;> rfl
  obtain ⟨s143,E140⟩ : ∃ t, t = step i137 s140 := ⟨_,rfl⟩
  have L140 : s140.regs.get .rax = addr (a.state+a.field) := by rw [((k136 .rax (by decide)).trans v133)]
  have A140 : accessOf i137 s140 = [⟨false,addr (a.state+a.field),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i137,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L140
  have p140 := atom ha h140 (op:=i137) rfl (by change 143 ≤ 259;decide) E140 rfl rfl rfl (.read (a.state+a.field)) A140
  obtain ⟨T140,U140,k140⟩ := i137Write h140.atPc E140
  obtain ⟨h143,m140⟩ := h140.same T140
  have v140 : s143.regs.get .rsi = addr (a.offset) := by rw [U140,L140,h140.read ha he (ptr) (he.source.pointer ne)] <;> rfl
  obtain ⟨s146,E143⟩ : ∃ t, t = step i138 s143 := ⟨_,rfl⟩
  have p143 := atom ha h143 (op:=i138) rfl (by change 146 ≤ 259;decide) E143 rfl rfl rfl .none rfl
  obtain ⟨T143,U143,k143⟩ := i138Write h143.atPc E143
  obtain ⟨h146,m143⟩ := h143.same T143
  have v143 : s146.regs.get .rsi = addr (a.state+a.offset) := by rw [U143,v140,((k140 .rdi (by decide)).trans ((k136 .rdi (by decide)).trans ((k133 .rdi (by decide)).trans arg2))),BitVec.add_comm,addrPlus] <;> rfl
  obtain ⟨s150,E146⟩ : ∃ t, t = step i139 s146 := ⟨_,rfl⟩
  have L146 : s146.regs.get .rcx + 16 = addr (a.table+h+16) := by rw [((k143 .rcx (by decide)).trans ((k140 .rcx (by decide)).trans ((k136 .rcx (by decide)).trans ((k133 .rcx (by decide)).trans arg3))))] <;> exact addrPlus _ 16
  have A146 : accessOf i139 s146 = [⟨false,addr (a.table+h+16),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i139,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L146
  have p146 := atom ha h146 (op:=i139) rfl (by change 150 ≤ 259;decide) E146 rfl rfl rfl (.read (a.table+h+16)) A146
  obtain ⟨T146,U146,k146⟩ := i139Write h146.atPc E146
  obtain ⟨h150,m146⟩ := h146.same T146
  have v146 : s150.regs.get .rax = addr (a.other) := by rw [U146,L146,h146.read ha he (cur.endWord (i:=16) he (by decide) (by decide)) cur.trailer.other] <;> rfl
  by_cases hz : a.other = 0
  · simp only [ite_eq_left hz]
    obtain ⟨s153,E150⟩ : ∃ t, t = step i140 s150 := ⟨_,rfl⟩
    have p150 := atom ha h150 (op:=i140) rfl (by change 153 ≤ 259;decide) E150 rfl rfl rfl .none rfl
    obtain ⟨T150,F150,k150⟩ := i140Write h150.atPc E150
    obtain ⟨h153,m150⟩ := h150.same T150
    obtain ⟨s217,E153⟩ : ∃ t, t = step i141 s153 := ⟨_,rfl⟩
    have p153 := atom ha h153 (op:=i141) rfl (by change 155 ≤ 259;decide) E153 rfl rfl rfl .none rfl
    have flag153 : Cc.eval .e s153.flags = true := by
      rw [F150,testZero];exact decide_eq_true (by rw [v146,hz];rfl)
    obtain ⟨T153,k153,_⟩ := jump141 ha h153.atPc h153.guard E153 true flag153
    obtain ⟨h217,m153⟩ := h153.same T153
    exact ⟨s217,⟨by rw [ite_eq_left hz];exact h217,
        ((congrArg (fun b => b.get .rdx) k153).trans ((congrArg (fun b => b.get .rdx) k150).trans ((k146 .rdx (by decide)).trans ((k143 .rdx (by decide)).trans ((k140 .rdx (by decide)).trans ((k136 .rdx (by decide)).trans ((k133 .rdx (by decide)).trans arg0))))))),
        ((congrArg (fun b => b.get .r8) k153).trans ((congrArg (fun b => b.get .r8) k150).trans ((k146 .r8 (by decide)).trans ((k143 .r8 (by decide)).trans ((k140 .r8 (by decide)).trans ((k136 .r8 (by decide)).trans ((k133 .r8 (by decide)).trans arg1))))))),
        (by rw [Args.item,Nat.zero_mul,Nat.add_zero];exact ((congrArg (fun b => b.get .rsi) k153).trans ((congrArg (fun b => b.get .rsi) k150).trans ((k146 .rsi (by decide)).trans v143)))),
        ((congrArg (fun b => b.get .r10) k153).trans ((congrArg (fun b => b.get .r10) k150).trans ((k146 .r10 (by decide)).trans ((k143 .r10 (by decide)).trans ((k140 .r10 (by decide)).trans v136))))),
        (fun ne => False.elim (ne hz)),
        (fun ne => False.elim (ne hz)),
        ((congrArg (fun b => b.get .rbx) k153).trans ((congrArg (fun b => b.get .rbx) k150).trans ((k146 .rbx (by decide)).trans ((k143 .rbx (by decide)).trans ((k140 .rbx (by decide)).trans ((k136 .rbx (by decide)).trans ((k133 .rbx (by decide)).trans arg5))))))),
        ((congrArg (fun b => b.get .rbp) k153).trans ((congrArg (fun b => b.get .rbp) k150).trans ((k146 .rbp (by decide)).trans ((k143 .rbp (by decide)).trans ((k140 .rbp (by decide)).trans ((k136 .rbp (by decide)).trans ((k133 .rbp (by decide)).trans arg6))))))),
        ((congrArg (fun b => b.get .r12) k153).trans ((congrArg (fun b => b.get .r12) k150).trans ((k146 .r12 (by decide)).trans ((k143 .r12 (by decide)).trans ((k140 .r12 (by decide)).trans ((k136 .r12 (by decide)).trans ((k133 .r12 (by decide)).trans arg7))))))),
        ((congrArg (fun b => b.get .r13) k153).trans ((congrArg (fun b => b.get .r13) k150).trans ((k146 .r13 (by decide)).trans ((k143 .r13 (by decide)).trans ((k140 .r13 (by decide)).trans ((k136 .r13 (by decide)).trans ((k133 .r13 (by decide)).trans arg8))))))),
        ((congrArg (fun b => b.get .r14) k153).trans ((congrArg (fun b => b.get .r14) k150).trans ((k146 .r14 (by decide)).trans ((k143 .r14 (by decide)).trans ((k140 .r14 (by decide)).trans ((k136 .r14 (by decide)).trans ((k133 .r14 (by decide)).trans arg9))))))),
        ((congrArg (fun b => b.get .r15) k153).trans ((congrArg (fun b => b.get .r15) k150).trans ((k146 .r15 (by decide)).trans ((k143 .r15 (by decide)).trans ((k140 .r15 (by decide)).trans ((k136 .r15 (by decide)).trans ((k133 .r15 (by decide)).trans arg10))))))),
        ((congrArg Mem.read m153).trans ((congrArg Mem.read m150).trans ((congrArg Mem.read m146).trans ((congrArg Mem.read m143).trans ((congrArg Mem.read m140).trans ((congrArg Mem.read m136).trans ((congrArg Mem.read m133).trans mem)))))))⟩,
      (p133.join (p136.join (p140.join (p143.join (p146.join (p150.join p153))))))⟩
  · simp only [ite_eq_right hz]
    obtain ⟨s153,E150⟩ : ∃ t, t = step i140 s150 := ⟨_,rfl⟩
    have p150 := atom ha h150 (op:=i140) rfl (by change 153 ≤ 259;decide) E150 rfl rfl rfl .none rfl
    obtain ⟨T150,F150,k150⟩ := i140Write h150.atPc E150
    obtain ⟨h153,m150⟩ := h150.same T150
    obtain ⟨s155,E153⟩ : ∃ t, t = step i141 s153 := ⟨_,rfl⟩
    have p153 := atom ha h153 (op:=i141) rfl (by change 155 ≤ 259;decide) E153 rfl rfl rfl .none rfl
    have flag153 : Cc.eval .e s153.flags = false := by
      rw [F150,testZero];exact decide_eq_false (by rw [v146];exact notZero (Nat.pos_of_ne_zero hz) (cur.trailer.other ▸ SaturatingSub.u64At_lt m _))
    obtain ⟨T153,k153,_⟩ := jump141 ha h153.atPc h153.guard E153 false flag153
    obtain ⟨h155,m153⟩ := h153.same T153
    obtain ⟨s158,E155⟩ : ∃ t, t = step i142 s155 := ⟨_,rfl⟩
    have p155 := atom ha h155 (op:=i142) rfl (by change 158 ≤ 259;decide) E155 rfl rfl rfl .none rfl
    obtain ⟨T155,U155,k155⟩ := i142Write h155.atPc E155
    obtain ⟨h158,m155⟩ := h155.same T155
    have v155 : s158.regs.get .rax = addr (a.state+a.other) := by rw [U155,((congrArg (fun b => b.get .rax) k153).trans ((congrArg (fun b => b.get .rax) k150).trans v146)),((congrArg (fun b => b.get .rdi) k153).trans ((congrArg (fun b => b.get .rdi) k150).trans ((k146 .rdi (by decide)).trans ((k143 .rdi (by decide)).trans ((k140 .rdi (by decide)).trans ((k136 .rdi (by decide)).trans ((k133 .rdi (by decide)).trans arg2))))))),BitVec.add_comm,addrPlus] <;> rfl
    obtain ⟨s161,E158⟩ : ∃ t, t = step i143 s158 := ⟨_,rfl⟩
    have L158 : s158.regs.get .rax = addr (a.state+a.other) := by rw [v155]
    have A158 : accessOf i143 s158 = [⟨false,addr (a.state+a.other),8⟩] := by
      simp [accessOf,dataAccesses,operandAccess,i143,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
      simpa [addr,BitVec.add_assoc] using L158
    have p158 := atom ha h158 (op:=i143) rfl (by change 161 ≤ 259;decide) E158 rfl rfl rfl (.read (a.state+a.other)) A158
    obtain ⟨T158,U158,k158⟩ := i143Write h158.atPc E158
    obtain ⟨h161,m158⟩ := h158.same T158
    have v158 : s161.regs.get .rax = addr (a.balances) := by rw [U158,L158,h158.read ha he (funds) (he.source.funds hz)] <;> rfl
    obtain ⟨s164,E161⟩ : ∃ t, t = step i144 s161 := ⟨_,rfl⟩
    have p161 := atom ha h161 (op:=i144) rfl (by change 164 ≤ 259;decide) E161 rfl rfl rfl .none rfl
    obtain ⟨T161,U161,k161⟩ := i144Write h161.atPc E161
    obtain ⟨h164,m161⟩ := h161.same T161
    have v161 : s164.regs.get .rdi = addr (a.state+a.balances) := by rw [U161,((k158 .rdi (by decide)).trans ((k155 .rdi (by decide)).trans ((congrArg (fun b => b.get .rdi) k153).trans ((congrArg (fun b => b.get .rdi) k150).trans ((k146 .rdi (by decide)).trans ((k143 .rdi (by decide)).trans ((k140 .rdi (by decide)).trans ((k136 .rdi (by decide)).trans ((k133 .rdi (by decide)).trans arg2))))))))),v158,addrPlus] <;> rfl
    obtain ⟨s168,E164⟩ : ∃ t, t = step i145 s164 := ⟨_,rfl⟩
    have L164 : s164.regs.get .rcx + 24 = addr (a.table+h+24) := by rw [((k161 .rcx (by decide)).trans ((k158 .rcx (by decide)).trans ((k155 .rcx (by decide)).trans ((congrArg (fun b => b.get .rcx) k153).trans ((congrArg (fun b => b.get .rcx) k150).trans ((k146 .rcx (by decide)).trans ((k143 .rcx (by decide)).trans ((k140 .rcx (by decide)).trans ((k136 .rcx (by decide)).trans ((k133 .rcx (by decide)).trans arg3))))))))))] <;> exact addrPlus _ 24
    have A164 : accessOf i145 s164 = [⟨false,addr (a.table+h+24),8⟩] := by
      simp [accessOf,dataAccesses,operandAccess,i145,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
      simpa [addr,BitVec.add_assoc] using L164
    have p164 := atom ha h164 (op:=i145) rfl (by change 168 ≤ 259;decide) E164 rfl rfl rfl (.read (a.table+h+24)) A164
    obtain ⟨T164,U164,k164⟩ := i145Write h164.atPc E164
    obtain ⟨h168,m164⟩ := h164.same T164
    have v164 : s168.regs.get .r11 = addr (a.threshold) := by rw [U164,L164,h164.read ha he (cur.endWord (i:=24) he (by decide) (by decide)) cur.trailer.threshold] <;> rfl
    exact ⟨s168,⟨by rw [ite_eq_right hz];exact h168,
        ((k164 .rdx (by decide)).trans ((k161 .rdx (by decide)).trans ((k158 .rdx (by decide)).trans ((k155 .rdx (by decide)).trans ((congrArg (fun b => b.get .rdx) k153).trans ((congrArg (fun b => b.get .rdx) k150).trans ((k146 .rdx (by decide)).trans ((k143 .rdx (by decide)).trans ((k140 .rdx (by decide)).trans ((k136 .rdx (by decide)).trans ((k133 .rdx (by decide)).trans arg0))))))))))),
        ((k164 .r8 (by decide)).trans ((k161 .r8 (by decide)).trans ((k158 .r8 (by decide)).trans ((k155 .r8 (by decide)).trans ((congrArg (fun b => b.get .r8) k153).trans ((congrArg (fun b => b.get .r8) k150).trans ((k146 .r8 (by decide)).trans ((k143 .r8 (by decide)).trans ((k140 .r8 (by decide)).trans ((k136 .r8 (by decide)).trans ((k133 .r8 (by decide)).trans arg1))))))))))),
        (by rw [Args.item,Nat.zero_mul,Nat.add_zero];exact ((k164 .rsi (by decide)).trans ((k161 .rsi (by decide)).trans ((k158 .rsi (by decide)).trans ((k155 .rsi (by decide)).trans ((congrArg (fun b => b.get .rsi) k153).trans ((congrArg (fun b => b.get .rsi) k150).trans ((k146 .rsi (by decide)).trans v143)))))))),
        ((k164 .r10 (by decide)).trans ((k161 .r10 (by decide)).trans ((k158 .r10 (by decide)).trans ((k155 .r10 (by decide)).trans ((congrArg (fun b => b.get .r10) k153).trans ((congrArg (fun b => b.get .r10) k150).trans ((k146 .r10 (by decide)).trans ((k143 .r10 (by decide)).trans ((k140 .r10 (by decide)).trans v136))))))))),
        (fun _ => ((k164 .rdi (by decide)).trans v161)),
        (fun _ => v164),
        ((k164 .rbx (by decide)).trans ((k161 .rbx (by decide)).trans ((k158 .rbx (by decide)).trans ((k155 .rbx (by decide)).trans ((congrArg (fun b => b.get .rbx) k153).trans ((congrArg (fun b => b.get .rbx) k150).trans ((k146 .rbx (by decide)).trans ((k143 .rbx (by decide)).trans ((k140 .rbx (by decide)).trans ((k136 .rbx (by decide)).trans ((k133 .rbx (by decide)).trans arg5))))))))))),
        ((k164 .rbp (by decide)).trans ((k161 .rbp (by decide)).trans ((k158 .rbp (by decide)).trans ((k155 .rbp (by decide)).trans ((congrArg (fun b => b.get .rbp) k153).trans ((congrArg (fun b => b.get .rbp) k150).trans ((k146 .rbp (by decide)).trans ((k143 .rbp (by decide)).trans ((k140 .rbp (by decide)).trans ((k136 .rbp (by decide)).trans ((k133 .rbp (by decide)).trans arg6))))))))))),
        ((k164 .r12 (by decide)).trans ((k161 .r12 (by decide)).trans ((k158 .r12 (by decide)).trans ((k155 .r12 (by decide)).trans ((congrArg (fun b => b.get .r12) k153).trans ((congrArg (fun b => b.get .r12) k150).trans ((k146 .r12 (by decide)).trans ((k143 .r12 (by decide)).trans ((k140 .r12 (by decide)).trans ((k136 .r12 (by decide)).trans ((k133 .r12 (by decide)).trans arg7))))))))))),
        ((k164 .r13 (by decide)).trans ((k161 .r13 (by decide)).trans ((k158 .r13 (by decide)).trans ((k155 .r13 (by decide)).trans ((congrArg (fun b => b.get .r13) k153).trans ((congrArg (fun b => b.get .r13) k150).trans ((k146 .r13 (by decide)).trans ((k143 .r13 (by decide)).trans ((k140 .r13 (by decide)).trans ((k136 .r13 (by decide)).trans ((k133 .r13 (by decide)).trans arg8))))))))))),
        ((k164 .r14 (by decide)).trans ((k161 .r14 (by decide)).trans ((k158 .r14 (by decide)).trans ((k155 .r14 (by decide)).trans ((congrArg (fun b => b.get .r14) k153).trans ((congrArg (fun b => b.get .r14) k150).trans ((k146 .r14 (by decide)).trans ((k143 .r14 (by decide)).trans ((k140 .r14 (by decide)).trans ((k136 .r14 (by decide)).trans ((k133 .r14 (by decide)).trans arg9))))))))))),
        ((k164 .r15 (by decide)).trans ((k161 .r15 (by decide)).trans ((k158 .r15 (by decide)).trans ((k155 .r15 (by decide)).trans ((congrArg (fun b => b.get .r15) k153).trans ((congrArg (fun b => b.get .r15) k150).trans ((k146 .r15 (by decide)).trans ((k143 .r15 (by decide)).trans ((k140 .r15 (by decide)).trans ((k136 .r15 (by decide)).trans ((k133 .r15 (by decide)).trans arg10))))))))))),
        ((congrArg Mem.read m164).trans ((congrArg Mem.read m161).trans ((congrArg Mem.read m158).trans ((congrArg Mem.read m155).trans ((congrArg Mem.read m153).trans ((congrArg Mem.read m150).trans ((congrArg Mem.read m146).trans ((congrArg Mem.read m143).trans ((congrArg Mem.read m140).trans ((congrArg Mem.read m136).trans ((congrArg Mem.read m133).trans mem)))))))))))⟩,
      (p133.join (p136.join (p140.join (p143.join (p146.join (p150.join (p153.join (p155.join (p158.join (p161.join p164))))))))))⟩

end Lantern.X86_64.UpgradeSize
