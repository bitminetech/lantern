import LanternProofs.X86_64.StateCopySize.Start
namespace Lantern.X86_64.StateCopySize

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.StateCopySize Lantern.Contract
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

theorem blockQuery (ha : admitted e m a) (he : Entry m a) :
    ∀ {s h pos z rs}, Cursor m a h (z::rs) → (backend e m a).amount h pos z s →
    ∃ t, (if z.extra ≤ z.row.limit then (backend e m a).check h pos z t else (backend e m a).failed t) ∧
      (backend e m a).segment s t (Lantern.Reference.StateCopySize.query a h z .x86_64) := by
  intro s24 h pos z rs cur hs
  obtain ⟨h24,r0,r1,r2,r3,r4,r8,r9,r10,r11,r12,r13,r14,mem⟩ := hs
  obtain ⟨s25,E24⟩ : ∃ t, t = step i24 s24 := ⟨_,rfl⟩
  have G24 := cur.tableWord (i:=16) he (by decide) (by decide)
  have L24 : (s24.regs.get .rcx + 16) = addr (a.table+h+16) := by rw [r3]; exact addrPlus (a.table+h) 16
  have A24 : accessOf i24 s24 = [⟨false,addr (a.table+h+16),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i24,Ea.addr,Ea.offset]
    simpa [addr,BitVec.add_assoc] using L24
  have w24 := atom ha h24 (op:=i24) rfl (by change 80 ≤ 159;decide) E24 rfl rfl rfl (.read (a.table+h+16)) A24
  obtain ⟨T24,U24,k24⟩ := i24Write h24.atPc E24
  obtain ⟨h25,m24⟩ := h24.same T24
  have v24 : s25.regs.get .rax = addr z.row.room := by rw [U24,L24,h24.read ha he G24 cur.loaded.room]
  obtain ⟨s26,E25⟩ : ∃ t, t = step i25 s25 := ⟨_,rfl⟩
  have w25 := atom ha h25 (op:=i25) rfl (by change 83 ≤ 159;decide) E25 rfl rfl rfl .none rfl
  obtain ⟨T25,U25,k25⟩ := i25Write h25.atPc E25
  obtain ⟨h26,m25⟩ := h25.same T25
  have v25 : s26.regs.get .rax = addr (a.room+z.row.room) := by rw [U25,v24,((k24 .rsi (by decide)).trans r1),BitVec.add_comm,addrPlus] <;> rfl
  obtain ⟨s27,E26⟩ : ∃ t, t = step i26 s26 := ⟨_,rfl⟩
  have G26 := cur.roomWord he
  have L26 : (s26.regs.get .rax) = addr (a.room+z.row.room) := by rw [v25]
  have A26 : accessOf i26 s26 = [⟨false,addr (a.room+z.row.room),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i26,Ea.addr,Ea.offset]
    simpa [addr,BitVec.add_assoc] using L26
  have w26 := atom ha h26 (op:=i26) rfl (by change 86 ≤ 159;decide) E26 rfl rfl rfl (.read (a.room+z.row.room)) A26
  obtain ⟨T26,U26,k26⟩ := i26Write h26.atPc E26
  obtain ⟨h27,m26⟩ := h26.same T26
  have v26 : s27.regs.get .r10 = addr z.extra := by rw [U26,L26,h26.read ha he G26 cur.valid.extraEq]
  obtain ⟨s28,E27⟩ : ∃ t, t = step i27 s27 := ⟨_,rfl⟩
  have G27 := cur.tableWord (i:=40) he (by decide) (by decide)
  have L27 : (s27.regs.get .rcx + 40) = addr (a.table+h+40) := by rw [((k26 .rcx (by decide)).trans ((k25 .rcx (by decide)).trans ((k24 .rcx (by decide)).trans r3)))]; exact addrPlus (a.table+h) 40
  have A27 : accessOf i27 s27 = [⟨false,addr (a.table+h+40),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i27,Ea.addr,Ea.offset]
    simpa [addr,BitVec.add_assoc] using L27
  have w27 := atom ha h27 (op:=i27) rfl (by change 90 ≤ 159;decide) E27 rfl rfl rfl (.read (a.table+h+40)) A27
  obtain ⟨T27,U27,k27⟩ := i27Write h27.atPc E27
  obtain ⟨h28,m27⟩ := h27.same T27
  have v27 : s28.regs.get .r11 = addr z.row.limit := by rw [U27,L27,h27.read ha he G27 cur.loaded.limit]
  obtain ⟨s29,E28⟩ : ∃ t, t = step i28 s28 := ⟨_,rfl⟩
  have w28 := atom ha h28 (op:=i28) rfl (by change 93 ≤ 159;decide) E28 rfl rfl rfl .none rfl
  obtain ⟨T28,F28,k28⟩ := i28Write h28.atPc E28
  obtain ⟨h29,m28⟩ := h28.same T28
  have cond : Cc.eval .b s29.flags = decide (z.row.limit < z.extra) := by
    rw [F28,ccBelow,v27,((k27 .r10 (by decide)).trans v26)]
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq,decide_eq_true_eq,BitVec.lt_def,addrNat (show z.row.limit < cap from cur.loaded.limit ▸ SaturatingSub.u64At_lt m (a.table+h+40)),addrNat (show z.extra < cap from cur.valid.extraEq ▸ SaturatingSub.u64At_lt m (a.room+z.row.room))]
  by_cases hz : z.extra ≤ z.row.limit
  · simp only [ite_eq_left hz]
    obtain ⟨s30,E29⟩ : ∃ t, t = step i29 s29 := ⟨_,rfl⟩
    have w29 := atom ha h29 (op:=i29) rfl (by change 95 ≤ 159;decide) E29 rfl rfl rfl .none rfl
    have flag29 : Cc.eval .b s29.flags = false := by rw [cond,decide_eq_false (Nat.not_lt.mpr hz)]
    obtain ⟨T29,k29,_⟩ := jump29 ha h29.atPc h29.guard E29 false flag29
    obtain ⟨h30,m29⟩ := h29.same T29
    exact ⟨s30,⟨h30,
      ((congrArg (fun b => b.get .rdi) k29).trans ((congrArg (fun b => b.get .rdi) k28).trans ((k27 .rdi (by decide)).trans ((k26 .rdi (by decide)).trans ((k25 .rdi (by decide)).trans ((k24 .rdi (by decide)).trans r0)))))),
      ((congrArg (fun b => b.get .rsi) k29).trans ((congrArg (fun b => b.get .rsi) k28).trans ((k27 .rsi (by decide)).trans ((k26 .rsi (by decide)).trans ((k25 .rsi (by decide)).trans ((k24 .rsi (by decide)).trans r1)))))),
      ((congrArg (fun b => b.get .rdx) k29).trans ((congrArg (fun b => b.get .rdx) k28).trans ((k27 .rdx (by decide)).trans ((k26 .rdx (by decide)).trans ((k25 .rdx (by decide)).trans ((k24 .rdx (by decide)).trans r2)))))),
      ((congrArg (fun b => b.get .rcx) k29).trans ((congrArg (fun b => b.get .rcx) k28).trans ((k27 .rcx (by decide)).trans ((k26 .rcx (by decide)).trans ((k25 .rcx (by decide)).trans ((k24 .rcx (by decide)).trans r3)))))),
      ((congrArg (fun b => b.get .r8) k29).trans ((congrArg (fun b => b.get .r8) k28).trans ((k27 .r8 (by decide)).trans ((k26 .r8 (by decide)).trans ((k25 .r8 (by decide)).trans ((k24 .r8 (by decide)).trans r4)))))),
      ((congrArg (fun b => b.get .r9) k29).trans ((congrArg (fun b => b.get .r9) k28).trans ((k27 .r9 (by decide)).trans ((k26 .r9 (by decide)).trans ((k25 .r9 (by decide)).trans ((k24 .r9 (by decide)).trans r8)))))),
      ((congrArg (fun b => b.get .r10) k29).trans ((congrArg (fun b => b.get .r10) k28).trans ((k27 .r10 (by decide)).trans v26))),
      ((congrArg (fun b => b.get .rbx) k29).trans ((congrArg (fun b => b.get .rbx) k28).trans ((k27 .rbx (by decide)).trans ((k26 .rbx (by decide)).trans ((k25 .rbx (by decide)).trans ((k24 .rbx (by decide)).trans r9)))))),
      ((congrArg (fun b => b.get .rbp) k29).trans ((congrArg (fun b => b.get .rbp) k28).trans ((k27 .rbp (by decide)).trans ((k26 .rbp (by decide)).trans ((k25 .rbp (by decide)).trans ((k24 .rbp (by decide)).trans r10)))))),
      ((congrArg (fun b => b.get .r12) k29).trans ((congrArg (fun b => b.get .r12) k28).trans ((k27 .r12 (by decide)).trans ((k26 .r12 (by decide)).trans ((k25 .r12 (by decide)).trans ((k24 .r12 (by decide)).trans r11)))))),
      ((congrArg (fun b => b.get .r13) k29).trans ((congrArg (fun b => b.get .r13) k28).trans ((k27 .r13 (by decide)).trans ((k26 .r13 (by decide)).trans ((k25 .r13 (by decide)).trans ((k24 .r13 (by decide)).trans r12)))))),
      ((congrArg (fun b => b.get .r14) k29).trans ((congrArg (fun b => b.get .r14) k28).trans ((k27 .r14 (by decide)).trans ((k26 .r14 (by decide)).trans ((k25 .r14 (by decide)).trans ((k24 .r14 (by decide)).trans r13)))))),
      ((congrArg (fun b => b.get .r15) k29).trans ((congrArg (fun b => b.get .r15) k28).trans ((k27 .r15 (by decide)).trans ((k26 .r15 (by decide)).trans ((k25 .r15 (by decide)).trans ((k24 .r15 (by decide)).trans r14)))))),
      (congrArg Mem.read ((m29).trans ((m28).trans ((m27).trans ((m26).trans ((m25).trans m24)))))).trans mem⟩,
      ((w24).join ((w25).join ((w26).join ((w27).join ((w28).join w29)))))⟩
  · simp only [ite_eq_right hz]
    obtain ⟨s48,E29⟩ : ∃ t, t = step i29 s29 := ⟨_,rfl⟩
    have w29 := atom ha h29 (op:=i29) rfl (by change 95 ≤ 159;decide) E29 rfl rfl rfl .none rfl
    have flag29 : Cc.eval .b s29.flags = true := by rw [cond,decide_eq_true (Nat.lt_of_not_le hz)]
    obtain ⟨T29,k29,_⟩ := jump29 ha h29.atPc h29.guard E29 true flag29
    obtain ⟨h48,m29⟩ := h29.same T29
    exact ⟨s48,⟨h48,
      ((congrArg (fun b => b.get .rbx) k29).trans ((congrArg (fun b => b.get .rbx) k28).trans ((k27 .rbx (by decide)).trans ((k26 .rbx (by decide)).trans ((k25 .rbx (by decide)).trans ((k24 .rbx (by decide)).trans r9)))))),
      ((congrArg (fun b => b.get .rbp) k29).trans ((congrArg (fun b => b.get .rbp) k28).trans ((k27 .rbp (by decide)).trans ((k26 .rbp (by decide)).trans ((k25 .rbp (by decide)).trans ((k24 .rbp (by decide)).trans r10)))))),
      ((congrArg (fun b => b.get .r12) k29).trans ((congrArg (fun b => b.get .r12) k28).trans ((k27 .r12 (by decide)).trans ((k26 .r12 (by decide)).trans ((k25 .r12 (by decide)).trans ((k24 .r12 (by decide)).trans r11)))))),
      ((congrArg (fun b => b.get .r13) k29).trans ((congrArg (fun b => b.get .r13) k28).trans ((k27 .r13 (by decide)).trans ((k26 .r13 (by decide)).trans ((k25 .r13 (by decide)).trans ((k24 .r13 (by decide)).trans r12)))))),
      ((congrArg (fun b => b.get .r14) k29).trans ((congrArg (fun b => b.get .r14) k28).trans ((k27 .r14 (by decide)).trans ((k26 .r14 (by decide)).trans ((k25 .r14 (by decide)).trans ((k24 .r14 (by decide)).trans r13)))))),
      ((congrArg (fun b => b.get .r15) k29).trans ((congrArg (fun b => b.get .r15) k28).trans ((k27 .r15 (by decide)).trans ((k26 .r15 (by decide)).trans ((k25 .r15 (by decide)).trans ((k24 .r15 (by decide)).trans r14)))))),
      (congrArg Mem.read ((m29).trans ((m28).trans ((m27).trans ((m26).trans ((m25).trans m24)))))).trans mem⟩,
      ((w24).join ((w25).join ((w26).join ((w27).join ((w28).join w29)))))⟩

theorem blockMultiply (ha : admitted e m a) (he : Entry m a) :
    ∀ {s h pos z rs}, Cursor m a h (z::rs) → z.extra ≤ z.row.limit → (backend e m a).check h pos z s →
    ∃ t, (if z.used+z.request < cap then (backend e m a).plus h pos z t else (backend e m a).failed t) ∧
      (backend e m a).segment s t (product a h .x86_64) := by
  intro s30 h pos z rs cur limit hs
  obtain ⟨h30,r0,r1,r2,r3,r4,r8,r6,r9,r10,r11,r12,r13,r14,mem⟩ := hs
  obtain ⟨s31,E30⟩ : ∃ t, t = step i30 s30 := ⟨_,rfl⟩
  have G30 := cur.tableWord (i:=24) he (by decide) (by decide)
  have L30 : (s30.regs.get .rcx + 24) = addr (a.table+h+24) := by rw [r3]; exact addrPlus (a.table+h) 24
  have A30 : accessOf i30 s30 = [⟨false,addr (a.table+h+24),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i30,Ea.addr,Ea.offset]
    simpa [addr,BitVec.add_assoc] using L30
  have w30 := atom ha h30 (op:=i30) rfl (by change 99 ≤ 159;decide) E30 rfl rfl rfl (.read (a.table+h+24)) A30
  obtain ⟨T30,U30,k30⟩ := i30Write h30.atPc E30
  obtain ⟨h31,m30⟩ := h30.same T30
  have v30 : s31.regs.get .r11 = addr z.row.width := by rw [U30,L30,h30.read ha he G30 cur.loaded.width]
  obtain ⟨s32,E31⟩ : ∃ t, t = step i31 s31 := ⟨_,rfl⟩
  have w31 := atom ha h31 (op:=i31) rfl (by change 103 ≤ 159;decide) E31 rfl rfl rfl .none rfl
  obtain ⟨T31,U31,k31⟩ := i31Write h31.atPc E31
  obtain ⟨h32,m31⟩ := h31.same T31
  have v31 : s32.regs.get .r10 = addr z.request := by rw [U31,((k30 .r10 (by decide)).trans r6),v30,addrMul,Part.request] <;> rfl
  obtain ⟨s33,E32⟩ : ∃ t, t = step i32 s32 := ⟨_,rfl⟩
  have w32 := atom ha h32 (op:=i32) rfl (by change 106 ≤ 159;decide) E32 rfl rfl rfl .none rfl
  obtain ⟨T32,F32,U32,k32⟩ := i32Write h32.atPc E32
  obtain ⟨h33,m32⟩ := h32.same T32
  have v32 : s33.regs.get .r9 = addr (z.used+z.request) := by rw [U32,((k31 .r9 (by decide)).trans ((k30 .r9 (by decide)).trans r8)),v31,addrPlus] <;> rfl
  have cond : Cc.eval .b s33.flags = decide (cap ≤ z.used+z.request) := by
    rw [F32,carry,((k31 .r9 (by decide)).trans ((k30 .r9 (by decide)).trans r8)),v31,addrNat (cur.valid.usedLt he),addrNat ((limitTest cur.valid).mp limit)]
  by_cases hz : z.used+z.request < cap
  · simp only [ite_eq_left hz]
    obtain ⟨s34,E33⟩ : ∃ t, t = step i33 s33 := ⟨_,rfl⟩
    have w33 := atom ha h33 (op:=i33) rfl (by change 108 ≤ 159;decide) E33 rfl rfl rfl .none rfl
    have flag33 : Cc.eval .b s33.flags = false := by rw [cond,decide_eq_false (Nat.not_le.mpr hz)]
    obtain ⟨T33,k33,_⟩ := jump33 ha h33.atPc h33.guard E33 false flag33
    obtain ⟨h34,m33⟩ := h33.same T33
    exact ⟨s34,⟨h34,
      ((congrArg (fun b => b.get .rdi) k33).trans ((k32 .rdi (by decide)).trans ((k31 .rdi (by decide)).trans ((k30 .rdi (by decide)).trans r0)))),
      ((congrArg (fun b => b.get .rsi) k33).trans ((k32 .rsi (by decide)).trans ((k31 .rsi (by decide)).trans ((k30 .rsi (by decide)).trans r1)))),
      ((congrArg (fun b => b.get .rdx) k33).trans ((k32 .rdx (by decide)).trans ((k31 .rdx (by decide)).trans ((k30 .rdx (by decide)).trans r2)))),
      ((congrArg (fun b => b.get .rcx) k33).trans ((k32 .rcx (by decide)).trans ((k31 .rcx (by decide)).trans ((k30 .rcx (by decide)).trans r3)))),
      ((congrArg (fun b => b.get .r8) k33).trans ((k32 .r8 (by decide)).trans ((k31 .r8 (by decide)).trans ((k30 .r8 (by decide)).trans r4)))),
      ((congrArg (fun b => b.get .r9) k33).trans v32),
      ((congrArg (fun b => b.get .rbx) k33).trans ((k32 .rbx (by decide)).trans ((k31 .rbx (by decide)).trans ((k30 .rbx (by decide)).trans r9)))),
      ((congrArg (fun b => b.get .rbp) k33).trans ((k32 .rbp (by decide)).trans ((k31 .rbp (by decide)).trans ((k30 .rbp (by decide)).trans r10)))),
      ((congrArg (fun b => b.get .r12) k33).trans ((k32 .r12 (by decide)).trans ((k31 .r12 (by decide)).trans ((k30 .r12 (by decide)).trans r11)))),
      ((congrArg (fun b => b.get .r13) k33).trans ((k32 .r13 (by decide)).trans ((k31 .r13 (by decide)).trans ((k30 .r13 (by decide)).trans r12)))),
      ((congrArg (fun b => b.get .r14) k33).trans ((k32 .r14 (by decide)).trans ((k31 .r14 (by decide)).trans ((k30 .r14 (by decide)).trans r13)))),
      ((congrArg (fun b => b.get .r15) k33).trans ((k32 .r15 (by decide)).trans ((k31 .r15 (by decide)).trans ((k30 .r15 (by decide)).trans r14)))),
      (congrArg Mem.read ((m33).trans ((m32).trans ((m31).trans m30)))).trans mem⟩,
      ((w30).join ((w31).join ((w32).join w33)))⟩
  · simp only [ite_eq_right hz]
    obtain ⟨s48,E33⟩ : ∃ t, t = step i33 s33 := ⟨_,rfl⟩
    have w33 := atom ha h33 (op:=i33) rfl (by change 108 ≤ 159;decide) E33 rfl rfl rfl .none rfl
    have flag33 : Cc.eval .b s33.flags = true := by rw [cond,decide_eq_true (Nat.le_of_not_lt hz)]
    obtain ⟨T33,k33,_⟩ := jump33 ha h33.atPc h33.guard E33 true flag33
    obtain ⟨h48,m33⟩ := h33.same T33
    exact ⟨s48,⟨h48,
      ((congrArg (fun b => b.get .rbx) k33).trans ((k32 .rbx (by decide)).trans ((k31 .rbx (by decide)).trans ((k30 .rbx (by decide)).trans r9)))),
      ((congrArg (fun b => b.get .rbp) k33).trans ((k32 .rbp (by decide)).trans ((k31 .rbp (by decide)).trans ((k30 .rbp (by decide)).trans r10)))),
      ((congrArg (fun b => b.get .r12) k33).trans ((k32 .r12 (by decide)).trans ((k31 .r12 (by decide)).trans ((k30 .r12 (by decide)).trans r11)))),
      ((congrArg (fun b => b.get .r13) k33).trans ((k32 .r13 (by decide)).trans ((k31 .r13 (by decide)).trans ((k30 .r13 (by decide)).trans r12)))),
      ((congrArg (fun b => b.get .r14) k33).trans ((k32 .r14 (by decide)).trans ((k31 .r14 (by decide)).trans ((k30 .r14 (by decide)).trans r13)))),
      ((congrArg (fun b => b.get .r15) k33).trans ((k32 .r15 (by decide)).trans ((k31 .r15 (by decide)).trans ((k30 .r15 (by decide)).trans r14)))),
      (congrArg Mem.read ((m33).trans ((m32).trans ((m31).trans m30)))).trans mem⟩,
      ((w30).join ((w31).join ((w32).join w33)))⟩

theorem blockMinimum (ha : admitted e m a) (he : Entry m a) :
    ∀ {s h pos z rs}, Cursor m a h (z::rs) → z.used+z.request < cap → (backend e m a).plus h pos z s →
    ∃ t, (if z.allotted+7 < cap then (backend e m a).round h pos z t else (backend e m a).failed t) ∧
      (backend e m a).segment s t (reserve a h z .x86_64) := by
  intro s34 h pos z rs cur small hs
  obtain ⟨h34,r0,r1,r2,r3,r4,r8,r9,r10,r11,r12,r13,r14,mem⟩ := hs
  obtain ⟨s35,E34⟩ : ∃ t, t = step i34 s34 := ⟨_,rfl⟩
  have G34 := cur.tableWord (i:=32) he (by decide) (by decide)
  have L34 : (s34.regs.get .rcx + 32) = addr (a.table+h+32) := by rw [r3]; exact addrPlus (a.table+h) 32
  have A34 : accessOf i34 s34 = [⟨false,addr (a.table+h+32),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i34,Ea.addr,Ea.offset]
    simpa [addr,BitVec.add_assoc] using L34
  have w34 := atom ha h34 (op:=i34) rfl (by change 112 ≤ 159;decide) E34 rfl rfl rfl (.read (a.table+h+32)) A34
  obtain ⟨T34,U34,k34⟩ := i34Write h34.atPc E34
  obtain ⟨h35,m34⟩ := h34.same T34
  have v34 : s35.regs.get .rax = addr z.row.minimum := by rw [U34,L34,h34.read ha he G34 cur.loaded.minimum]
  obtain ⟨s36,E35⟩ : ∃ t, t = step i35 s35 := ⟨_,rfl⟩
  have w35 := atom ha h35 (op:=i35) rfl (by change 115 ≤ 159;decide) E35 rfl rfl rfl .none rfl
  obtain ⟨T35,F35,k35⟩ := i35Write h35.atPc E35
  obtain ⟨h36,m35⟩ := h35.same T35
  have mn : z.row.minimum < cap := cur.loaded.minimum ▸ SaturatingSub.u64At_lt m (a.table+h+32)
  have cond : Cc.eval .b s36.flags = decide (z.used+z.request < z.row.minimum) := by
    rw [F35,ccBelow,((k34 .r9 (by decide)).trans r8),v34]
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq,decide_eq_true_eq,BitVec.lt_def,addrNat small,addrNat mn]
  obtain ⟨s37,E36⟩ : ∃ t, t = step i36 s36 := ⟨_,rfl⟩
  have w36 := atom ha h36 (op:=i36) rfl (by change 119 ≤ 159;decide) E36 rfl rfl rfl .none rfl
  obtain ⟨T36,U36,k36⟩ := i36Write h36.atPc E36
  obtain ⟨h37,m36⟩ := h36.same T36
  have v36 : s37.regs.get .r9 = addr z.allotted := by
    rw [U36,cond,((congrArg (fun b => b.get .rax) k35).trans v34),((congrArg (fun b => b.get .r9) k35).trans ((k34 .r9 (by decide)).trans r8)),Part.allotted];simp only [decide_eq_true_eq];split
    · rename_i less;rw [Nat.max_eq_right (Nat.le_of_lt less)]
    · rename_i less;rw [Nat.max_eq_left (Nat.le_of_not_lt less)]
  obtain ⟨s38,E37⟩ : ∃ t, t = step i37 s37 := ⟨_,rfl⟩
  have w37 := atom ha h37 (op:=i37) rfl (by change 123 ≤ 159;decide) E37 rfl rfl rfl .none rfl
  obtain ⟨T37,F37,U37,k37⟩ := i37Write h37.atPc E37
  obtain ⟨h38,m37⟩ := h37.same T37
  have v37 : s38.regs.get .r9 = addr (z.allotted+7) := by rw [U37,v36,show (7 : Val) = addr 7 from rfl,addrPlus] <;> rfl
  have cond : Cc.eval .b s38.flags = decide (cap ≤ z.allotted+7) := by
    rw [F37,carry,v36,show (7 : Val) = addr 7 from rfl,addrNat (allottedLt cur.loaded small),addrNat (show 7 < cap by decide)]
  by_cases hz : z.allotted+7 < cap
  · simp only [ite_eq_left hz]
    obtain ⟨s39,E38⟩ : ∃ t, t = step i38 s38 := ⟨_,rfl⟩
    have w38 := atom ha h38 (op:=i38) rfl (by change 125 ≤ 159;decide) E38 rfl rfl rfl .none rfl
    have flag38 : Cc.eval .b s38.flags = false := by rw [cond,decide_eq_false (Nat.not_le.mpr hz)]
    obtain ⟨T38,k38,_⟩ := jump38 ha h38.atPc h38.guard E38 false flag38
    obtain ⟨h39,m38⟩ := h38.same T38
    exact ⟨s39,⟨h39,
      ((congrArg (fun b => b.get .rdi) k38).trans ((k37 .rdi (by decide)).trans ((k36 .rdi (by decide)).trans ((congrArg (fun b => b.get .rdi) k35).trans ((k34 .rdi (by decide)).trans r0))))),
      ((congrArg (fun b => b.get .rsi) k38).trans ((k37 .rsi (by decide)).trans ((k36 .rsi (by decide)).trans ((congrArg (fun b => b.get .rsi) k35).trans ((k34 .rsi (by decide)).trans r1))))),
      ((congrArg (fun b => b.get .rdx) k38).trans ((k37 .rdx (by decide)).trans ((k36 .rdx (by decide)).trans ((congrArg (fun b => b.get .rdx) k35).trans ((k34 .rdx (by decide)).trans r2))))),
      ((congrArg (fun b => b.get .rcx) k38).trans ((k37 .rcx (by decide)).trans ((k36 .rcx (by decide)).trans ((congrArg (fun b => b.get .rcx) k35).trans ((k34 .rcx (by decide)).trans r3))))),
      ((congrArg (fun b => b.get .r8) k38).trans ((k37 .r8 (by decide)).trans ((k36 .r8 (by decide)).trans ((congrArg (fun b => b.get .r8) k35).trans ((k34 .r8 (by decide)).trans r4))))),
      ((congrArg (fun b => b.get .r9) k38).trans v37),
      ((congrArg (fun b => b.get .rbx) k38).trans ((k37 .rbx (by decide)).trans ((k36 .rbx (by decide)).trans ((congrArg (fun b => b.get .rbx) k35).trans ((k34 .rbx (by decide)).trans r9))))),
      ((congrArg (fun b => b.get .rbp) k38).trans ((k37 .rbp (by decide)).trans ((k36 .rbp (by decide)).trans ((congrArg (fun b => b.get .rbp) k35).trans ((k34 .rbp (by decide)).trans r10))))),
      ((congrArg (fun b => b.get .r12) k38).trans ((k37 .r12 (by decide)).trans ((k36 .r12 (by decide)).trans ((congrArg (fun b => b.get .r12) k35).trans ((k34 .r12 (by decide)).trans r11))))),
      ((congrArg (fun b => b.get .r13) k38).trans ((k37 .r13 (by decide)).trans ((k36 .r13 (by decide)).trans ((congrArg (fun b => b.get .r13) k35).trans ((k34 .r13 (by decide)).trans r12))))),
      ((congrArg (fun b => b.get .r14) k38).trans ((k37 .r14 (by decide)).trans ((k36 .r14 (by decide)).trans ((congrArg (fun b => b.get .r14) k35).trans ((k34 .r14 (by decide)).trans r13))))),
      ((congrArg (fun b => b.get .r15) k38).trans ((k37 .r15 (by decide)).trans ((k36 .r15 (by decide)).trans ((congrArg (fun b => b.get .r15) k35).trans ((k34 .r15 (by decide)).trans r14))))),
      (congrArg Mem.read ((m38).trans ((m37).trans ((m36).trans ((m35).trans m34))))).trans mem⟩,
      ((w34).join ((w35).join ((w36).join ((w37).join w38))))⟩
  · simp only [ite_eq_right hz]
    obtain ⟨s48,E38⟩ : ∃ t, t = step i38 s38 := ⟨_,rfl⟩
    have w38 := atom ha h38 (op:=i38) rfl (by change 125 ≤ 159;decide) E38 rfl rfl rfl .none rfl
    have flag38 : Cc.eval .b s38.flags = true := by rw [cond,decide_eq_true (Nat.le_of_not_lt hz)]
    obtain ⟨T38,k38,_⟩ := jump38 ha h38.atPc h38.guard E38 true flag38
    obtain ⟨h48,m38⟩ := h38.same T38
    exact ⟨s48,⟨h48,
      ((congrArg (fun b => b.get .rbx) k38).trans ((k37 .rbx (by decide)).trans ((k36 .rbx (by decide)).trans ((congrArg (fun b => b.get .rbx) k35).trans ((k34 .rbx (by decide)).trans r9))))),
      ((congrArg (fun b => b.get .rbp) k38).trans ((k37 .rbp (by decide)).trans ((k36 .rbp (by decide)).trans ((congrArg (fun b => b.get .rbp) k35).trans ((k34 .rbp (by decide)).trans r10))))),
      ((congrArg (fun b => b.get .r12) k38).trans ((k37 .r12 (by decide)).trans ((k36 .r12 (by decide)).trans ((congrArg (fun b => b.get .r12) k35).trans ((k34 .r12 (by decide)).trans r11))))),
      ((congrArg (fun b => b.get .r13) k38).trans ((k37 .r13 (by decide)).trans ((k36 .r13 (by decide)).trans ((congrArg (fun b => b.get .r13) k35).trans ((k34 .r13 (by decide)).trans r12))))),
      ((congrArg (fun b => b.get .r14) k38).trans ((k37 .r14 (by decide)).trans ((k36 .r14 (by decide)).trans ((congrArg (fun b => b.get .r14) k35).trans ((k34 .r14 (by decide)).trans r13))))),
      ((congrArg (fun b => b.get .r15) k38).trans ((k37 .r15 (by decide)).trans ((k36 .r15 (by decide)).trans ((congrArg (fun b => b.get .r15) k35).trans ((k34 .r15 (by decide)).trans r14))))),
      (congrArg Mem.read ((m38).trans ((m37).trans ((m36).trans ((m35).trans m34))))).trans mem⟩,
      ((w34).join ((w35).join ((w36).join ((w37).join w38))))⟩

theorem blockAdd (ha : admitted e m a) (_he : Entry m a) :
    ∀ {s h pos} {z : Part}, pos < cap → z.allotted+7 < cap → (backend e m a).round h pos z s →
    ∃ t, (if pos+z.space < cap then (backend e m a).turnAt h (pos+z.space) t else (backend e m a).failed t) ∧
      (backend e m a).segment s t (advance .x86_64) := by
  intro s39 h pos z hp good hs
  obtain ⟨h39,r0,r1,r2,r3,r4,r8,r9,r10,r11,r12,r13,r14,mem⟩ := hs
  obtain ⟨s40,E39⟩ : ∃ t, t = step i39 s39 := ⟨_,rfl⟩
  have w39 := atom ha h39 (op:=i39) rfl (by change 129 ≤ 159;decide) E39 rfl rfl rfl .none rfl
  obtain ⟨T39,U39,k39⟩ := i39Write h39.atPc E39
  obtain ⟨h40,m39⟩ := h39.same T39
  have v39 : s40.regs.get .r9 = addr (z.allotted+7) >>> 3 := by rw [U39,r8] <;> rfl
  obtain ⟨s41,E40⟩ : ∃ t, t = step i40 s40 := ⟨_,rfl⟩
  have w40 := atom ha h40 (op:=i40) rfl (by change 133 ≤ 159;decide) E40 rfl rfl rfl .none rfl
  obtain ⟨T40,U40,k40⟩ := i40Write h40.atPc E40
  obtain ⟨h41,m40⟩ := h40.same T40
  have v40 : s41.regs.get .r9 = addr z.space := by rw [U40,v39,rounded _ good] <;> rfl
  obtain ⟨s42,E41⟩ : ∃ t, t = step i41 s41 := ⟨_,rfl⟩
  have w41 := atom ha h41 (op:=i41) rfl (by change 136 ≤ 159;decide) E41 rfl rfl rfl .none rfl
  obtain ⟨T41,F41,U41,k41⟩ := i41Write h41.atPc E41
  obtain ⟨h42,m41⟩ := h41.same T41
  have v41 : s42.regs.get .r8 = addr (pos+z.space) := by rw [U41,((k40 .r8 (by decide)).trans ((k39 .r8 (by decide)).trans r4)),v40,addrPlus] <;> rfl
  have cond : Cc.eval .b s42.flags = decide (cap ≤ pos+z.space) := by
    rw [F41,carry,((k40 .r8 (by decide)).trans ((k39 .r8 (by decide)).trans r4)),v40,addrNat hp,addrNat (spaceLt good)]
  by_cases hz : pos+z.space < cap
  · simp only [ite_eq_left hz]
    obtain ⟨s43,E42⟩ : ∃ t, t = step i42 s42 := ⟨_,rfl⟩
    have w42 := atom ha h42 (op:=i42) rfl (by change 138 ≤ 159;decide) E42 rfl rfl rfl .none rfl
    have flag42 : Cc.eval .b s42.flags = false := by rw [cond,decide_eq_false (Nat.not_le.mpr hz)]
    obtain ⟨T42,k42,_⟩ := jump42 ha h42.atPc h42.guard E42 false flag42
    obtain ⟨h43,m42⟩ := h42.same T42
    exact ⟨s43,⟨h43,
      ((congrArg (fun b => b.get .rdi) k42).trans ((k41 .rdi (by decide)).trans ((k40 .rdi (by decide)).trans ((k39 .rdi (by decide)).trans r0)))),
      ((congrArg (fun b => b.get .rsi) k42).trans ((k41 .rsi (by decide)).trans ((k40 .rsi (by decide)).trans ((k39 .rsi (by decide)).trans r1)))),
      ((congrArg (fun b => b.get .rdx) k42).trans ((k41 .rdx (by decide)).trans ((k40 .rdx (by decide)).trans ((k39 .rdx (by decide)).trans r2)))),
      ((congrArg (fun b => b.get .rcx) k42).trans ((k41 .rcx (by decide)).trans ((k40 .rcx (by decide)).trans ((k39 .rcx (by decide)).trans r3)))),
      ((congrArg (fun b => b.get .r8) k42).trans v41),
      ((congrArg (fun b => b.get .rbx) k42).trans ((k41 .rbx (by decide)).trans ((k40 .rbx (by decide)).trans ((k39 .rbx (by decide)).trans r9)))),
      ((congrArg (fun b => b.get .rbp) k42).trans ((k41 .rbp (by decide)).trans ((k40 .rbp (by decide)).trans ((k39 .rbp (by decide)).trans r10)))),
      ((congrArg (fun b => b.get .r12) k42).trans ((k41 .r12 (by decide)).trans ((k40 .r12 (by decide)).trans ((k39 .r12 (by decide)).trans r11)))),
      ((congrArg (fun b => b.get .r13) k42).trans ((k41 .r13 (by decide)).trans ((k40 .r13 (by decide)).trans ((k39 .r13 (by decide)).trans r12)))),
      ((congrArg (fun b => b.get .r14) k42).trans ((k41 .r14 (by decide)).trans ((k40 .r14 (by decide)).trans ((k39 .r14 (by decide)).trans r13)))),
      ((congrArg (fun b => b.get .r15) k42).trans ((k41 .r15 (by decide)).trans ((k40 .r15 (by decide)).trans ((k39 .r15 (by decide)).trans r14)))),
      (congrArg Mem.read ((m42).trans ((m41).trans ((m40).trans m39)))).trans mem⟩,
      ((w39).join ((w40).join ((w41).join w42)))⟩
  · simp only [ite_eq_right hz]
    obtain ⟨s48,E42⟩ : ∃ t, t = step i42 s42 := ⟨_,rfl⟩
    have w42 := atom ha h42 (op:=i42) rfl (by change 138 ≤ 159;decide) E42 rfl rfl rfl .none rfl
    have flag42 : Cc.eval .b s42.flags = true := by rw [cond,decide_eq_true (Nat.le_of_not_lt hz)]
    obtain ⟨T42,k42,_⟩ := jump42 ha h42.atPc h42.guard E42 true flag42
    obtain ⟨h48,m42⟩ := h42.same T42
    exact ⟨s48,⟨h48,
      ((congrArg (fun b => b.get .rbx) k42).trans ((k41 .rbx (by decide)).trans ((k40 .rbx (by decide)).trans ((k39 .rbx (by decide)).trans r9)))),
      ((congrArg (fun b => b.get .rbp) k42).trans ((k41 .rbp (by decide)).trans ((k40 .rbp (by decide)).trans ((k39 .rbp (by decide)).trans r10)))),
      ((congrArg (fun b => b.get .r12) k42).trans ((k41 .r12 (by decide)).trans ((k40 .r12 (by decide)).trans ((k39 .r12 (by decide)).trans r11)))),
      ((congrArg (fun b => b.get .r13) k42).trans ((k41 .r13 (by decide)).trans ((k40 .r13 (by decide)).trans ((k39 .r13 (by decide)).trans r12)))),
      ((congrArg (fun b => b.get .r14) k42).trans ((k41 .r14 (by decide)).trans ((k40 .r14 (by decide)).trans ((k39 .r14 (by decide)).trans r13)))),
      ((congrArg (fun b => b.get .r15) k42).trans ((k41 .r15 (by decide)).trans ((k40 .r15 (by decide)).trans ((k39 .r15 (by decide)).trans r14)))),
      (congrArg Mem.read ((m42).trans ((m41).trans ((m40).trans m39)))).trans mem⟩,
      ((w39).join ((w40).join ((w41).join w42)))⟩

theorem blockTurn (ha : admitted e m a) (_he : Entry m a) :
    ∀ {s h pos}, (backend e m a).turnAt h pos s → ∃ t, (backend e m a).row (h+48) pos t ∧ (backend e m a).segment s t (Lantern.Reference.StateCopySize.turn .x86_64) := by
  intro s43 h pos hs
  obtain ⟨h43,r0,r1,r2,r3,r4,r9,r10,r11,r12,r13,r14,mem⟩ := hs
  obtain ⟨s44,E43⟩ : ∃ t, t = step i43 s43 := ⟨_,rfl⟩
  have w43 := atom ha h43 (op:=i43) rfl (by change 142 ≤ 159;decide) E43 rfl rfl rfl .none rfl
  obtain ⟨T43,U43,k43⟩ := i43Write h43.atPc E43
  obtain ⟨h44,m43⟩ := h43.same T43
  have v43 : s44.regs.get .rcx = addr (a.table+(h+48)) := by rw [U43,r3,show (48 : Val) = addr 48 from rfl,addrPlus,Nat.add_assoc] <;> rfl
  obtain ⟨s3,E44⟩ : ∃ t, t = step i44 s44 := ⟨_,rfl⟩
  have w44 := atom ha h44 (op:=i44) rfl (by change 147 ≤ 159;decide) E44 rfl rfl rfl .none rfl
  obtain ⟨T44,k44⟩ := jump44 ha h44.atPc h44.guard E44
  obtain ⟨h3,m44⟩ := h44.same T44
  exact ⟨s3,⟨h3,
    ((congrArg (fun b => b.get .rdi) k44).trans ((k43 .rdi (by decide)).trans r0)),
    ((congrArg (fun b => b.get .rsi) k44).trans ((k43 .rsi (by decide)).trans r1)),
    ((congrArg (fun b => b.get .rdx) k44).trans ((k43 .rdx (by decide)).trans r2)),
    ((congrArg (fun b => b.get .rcx) k44).trans v43),
    ((congrArg (fun b => b.get .r8) k44).trans ((k43 .r8 (by decide)).trans r4)),
    ((congrArg (fun b => b.get .rbx) k44).trans ((k43 .rbx (by decide)).trans r9)),
    ((congrArg (fun b => b.get .rbp) k44).trans ((k43 .rbp (by decide)).trans r10)),
    ((congrArg (fun b => b.get .r12) k44).trans ((k43 .r12 (by decide)).trans r11)),
    ((congrArg (fun b => b.get .r13) k44).trans ((k43 .r13 (by decide)).trans r12)),
    ((congrArg (fun b => b.get .r14) k44).trans ((k43 .r14 (by decide)).trans r13)),
    ((congrArg (fun b => b.get .r15) k44).trans ((k43 .r15 (by decide)).trans r14)),
    (congrArg Mem.read ((m44).trans m43)).trans mem⟩,
    ((w43).join w44)⟩

theorem blockReport (ha : admitted e m a) (he : Entry m a) :
    ∀ {s h pos}, Cursor m a h [] → pos < cap → (backend e m a).row h pos s →
    ∃ t, (backend e m a).done Status.OK t ∧ Output m a pos ((backend e m a).mem t) ∧
      (backend e m a).segment s t (Lantern.Reference.StateCopySize.fetch a h .x86_64 ++ Lantern.Reference.StateCopySize.publish a .x86_64 ++ ok .x86_64) := by
  intro s3 h pos cur hp hs
  obtain ⟨h3,r0,r1,r2,r3,r4,r9,r10,r11,r12,r13,r14,mem⟩ := hs
  obtain ⟨s4,E3⟩ : ∃ t, t = step i3 s3 := ⟨_,rfl⟩
  have G3 := cur.firstWord he
  have L3 : (s3.regs.get .rcx) = addr (a.table+h) := by rw [r3]
  have A3 : accessOf i3 s3 = [⟨false,addr (a.table+h),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i3,Ea.addr,Ea.offset]
    simpa [addr,BitVec.add_assoc] using L3
  have w3 := atom ha h3 (op:=i3) rfl (by change 17 ≤ 159;decide) E3 rfl rfl rfl (.read (a.table+h)) A3
  obtain ⟨T3,U3,k3⟩ := i3Write h3.atPc E3
  obtain ⟨h4,m3⟩ := h3.same T3
  have v3 : s4.regs.get .rax = addr 0 := by rw [U3,L3,h3.read ha he G3 cur.stop]
  obtain ⟨s5,E4⟩ : ∃ t, t = step i4 s4 := ⟨_,rfl⟩
  have w4 := atom ha h4 (op:=i4) rfl (by change 20 ≤ 159;decide) E4 rfl rfl rfl .none rfl
  obtain ⟨T4,F4,k4⟩ := i4Write h4.atPc E4
  obtain ⟨h5,m4⟩ := h4.same T4
  obtain ⟨s45,E5⟩ : ∃ t, t = step i5 s5 := ⟨_,rfl⟩
  have w5 := atom ha h5 (op:=i5) rfl (by change 22 ≤ 159;decide) E5 rfl rfl rfl .none rfl
  have flag5 : Cc.eval .e s5.flags = true := by rw [F4,testZero,v3,decide_eq_true (show addr 0 = 0 from rfl)]
  obtain ⟨T5,k5,_⟩ := jump5 ha h5.atPc h5.guard E5 true flag5
  obtain ⟨h45,m5⟩ := h5.same T5
  obtain ⟨s46,E45⟩ : ∃ t, t = step i45 s45 := ⟨_,rfl⟩
  have G45 := he.sizeWord
  have L45 : (s45.regs.get .rdx) = addr a.size := by rw [((congrArg (fun b => b.get .rdx) k5).trans ((congrArg (fun b => b.get .rdx) k4).trans ((k3 .rdx (by decide)).trans r2)))]
  have A45 : accessOf i45 s45 = [⟨true,addr a.size,8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i45,Ea.addr,Ea.offset]
    simpa [addr,BitVec.add_assoc] using L45
  have w45 := atom ha h45 (op:=i45) rfl (by change 150 ≤ 159;decide) E45 rfl rfl rfl (.write a.size) A45
  obtain ⟨T45,k45⟩ := i45Write h45.atPc E45
  have S45 : s45.regs.get .r8 = addr pos := ((congrArg (fun b => b.get .r8) k5).trans ((congrArg (fun b => b.get .r8) k4).trans ((k3 .r8 (by decide)).trans r4)))
  rw [L45,S45] at T45
  obtain ⟨h46,put45⟩ := h45.store G45 (hp) T45
  obtain ⟨s47,E46⟩ : ∃ t, t = step i46 s46 := ⟨_,rfl⟩
  have w46 := atom ha h46 (op:=i46) rfl (by change 152 ≤ 159;decide) E46 rfl rfl rfl .none rfl
  obtain ⟨T46,U46,k46⟩ := i46Write h46.atPc E46
  obtain ⟨h47,m46⟩ := h46.same T46
  have v46 : s47.regs.get .rax = addr 0 := by rw [U46] <;> rfl
  have published : HoldsU64 s47.mem.read a.size pos := by rw [m46];exact put45
  have out : Output m a pos s47.mem.read := by
    rw [Output,ite_eq_left hp]
    exact ⟨published,fun q hw => (h47.guard.outside q hw).trans (ha.2.memory q)⟩
  exact ⟨s47,⟨h47,
    v46,
    ((k46 .rbx (by decide)).trans ((congrArg (fun b => b.get .rbx) k45).trans ((congrArg (fun b => b.get .rbx) k5).trans ((congrArg (fun b => b.get .rbx) k4).trans ((k3 .rbx (by decide)).trans r9))))),
    ((k46 .rbp (by decide)).trans ((congrArg (fun b => b.get .rbp) k45).trans ((congrArg (fun b => b.get .rbp) k5).trans ((congrArg (fun b => b.get .rbp) k4).trans ((k3 .rbp (by decide)).trans r10))))),
    ((k46 .r12 (by decide)).trans ((congrArg (fun b => b.get .r12) k45).trans ((congrArg (fun b => b.get .r12) k5).trans ((congrArg (fun b => b.get .r12) k4).trans ((k3 .r12 (by decide)).trans r11))))),
    ((k46 .r13 (by decide)).trans ((congrArg (fun b => b.get .r13) k45).trans ((congrArg (fun b => b.get .r13) k5).trans ((congrArg (fun b => b.get .r13) k4).trans ((k3 .r13 (by decide)).trans r12))))),
    ((k46 .r14 (by decide)).trans ((congrArg (fun b => b.get .r14) k45).trans ((congrArg (fun b => b.get .r14) k5).trans ((congrArg (fun b => b.get .r14) k4).trans ((k3 .r14 (by decide)).trans r13))))),
    ((k46 .r15 (by decide)).trans ((congrArg (fun b => b.get .r15) k45).trans ((congrArg (fun b => b.get .r15) k5).trans ((congrArg (fun b => b.get .r15) k4).trans ((k3 .r15 (by decide)).trans r14)))))⟩,
    out,((w3).join ((w4).join ((w5).join ((w45).join w46))))⟩

theorem blockError (ha : admitted e m a) (_he : Entry m a) :
    ∀ {s}, (backend e m a).failed s → ∃ t, (backend e m a).done Status.INVALID_OVERFLOW t ∧ (backend e m a).mem t = m ∧ (backend e m a).segment s t (overflow .x86_64) := by
  intro s48 hs
  obtain ⟨h48,r9,r10,r11,r12,r13,r14,mem⟩ := hs
  obtain ⟨s49,E48⟩ : ∃ t, t = step i48 s48 := ⟨_,rfl⟩
  have w48 := atom ha h48 (op:=i48) rfl (by change 158 ≤ 159;decide) E48 rfl rfl rfl .none rfl
  obtain ⟨T48,U48,k48⟩ := i48Write h48.atPc E48
  obtain ⟨h49,m48⟩ := h48.same T48
  have v48 : s49.regs.get .rax = addr 4 := by rw [U48] <;> rfl
  exact ⟨s49,⟨h49,
    v48,
    ((k48 .rbx (by decide)).trans r9),
    ((k48 .rbp (by decide)).trans r10),
    ((k48 .r12 (by decide)).trans r11),
    ((k48 .r13 (by decide)).trans r12),
    ((k48 .r14 (by decide)).trans r13),
    ((k48 .r15 (by decide)).trans r14)⟩,
    (congrArg Mem.read m48).trans mem,w48⟩

theorem blocks (ha : admitted e m a) (he : Entry m a) :
    Steps m a .x86_64 (backend e m a) :=
  ⟨blockInit ha he,
    blockLoad ha he,
    blockSimple ha he,
    blockBeginscan ha he,
    blockMore ha he,
    blockLast ha he,
    blockQuery ha he,
    blockMultiply ha he,
    blockMinimum ha he,
    blockAdd ha he,
    blockTurn ha he,
    blockReport ha he,
    blockError ha he⟩

end Lantern.X86_64.StateCopySize
