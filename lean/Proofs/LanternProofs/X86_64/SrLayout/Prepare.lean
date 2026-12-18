import LanternProofs.X86_64.SrLayout.Start
namespace Lantern.X86_64.SrLayout

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.SrLayout Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 9600000
set_option maxRecDepth 8192

open Lantern.Proofs.X86_64.lantern_node_eth1_check
  (slot sp retAddr push pop subSp addSp moveSp pushState popState pushStep popStep subStep addStep
    savedWords frameMemory frameWord frameReturnWord stackHeight addrSlot writeOutside)

variable {e : Env} {m : Memory} {a : Args} {s b : Cpu} {i : Nat}

variable {z : Row} {rs : List Row} {h pos n x y : Nat}

def roundedAt (e : Env) (a : Args) (h pos : Nat) (z : Row) (s : Cpu) :=
    Ready e a 63 s ∧
    s.regs.get .rbx = addr a.count ∧
    s.regs.get .r12 = addr (a.table+h) ∧
    s.regs.get .r15 = addr a.size ∧
    s.regs.get .rbp = addr (a.dest h) ∧
    s.regs.get .r13 = addr pos ∧
    s.regs.get .r14 = addr (a.table+header a.rows) ∧
    s.regs.get .r9 = addr a.trees - 24 ∧
    s.regs.get .rdi = addr (z.leaves a.count)

theorem loadLeaves (ha : admitted e m a) (he : Entry m a)
    (cur : Cursor m a h pos (z::rs)) (hs : (backend e m a).row h pos s) :
    ∃ t, roundedAt e a h pos z t ∧ t.mem.read = s.mem.read ∧
      Prefix e m a s t (Lantern.Reference.SrLayout.fetch a h .x86_64 ++ if z.fixed = 0 then rounding a h .x86_64 else []) := by
  let s14 := s
  obtain ⟨h14,r0,r1,r2,r3,r4,r5,r6⟩ := hs
  obtain ⟨s15,E14⟩ : ∃ t, t = step i14 s14 := ⟨_,rfl⟩
  have G14 := cur.tableWord (i:=16) he (by decide) (by decide)
  have L14 : (s14.regs.get .r12 + 16) = addr (a.table+h+16) := by rw [r1]; exact addrPlus (a.table+h) 16
  have A14 : accessOf i14 s14 = [⟨false,addr (a.table+h+16),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i14,Ea.addr,Ea.offset]
    simpa [addr,BitVec.add_assoc] using L14
  have w14 := atom ha h14 (op:=i14) rfl (by change 43 ≤ 261;decide) E14 rfl rfl rfl (.read (a.table+h+16)) A14
  obtain ⟨T14,U14,k14⟩ := i14Write h14.atPc E14
  obtain ⟨h15,m14⟩ := h14.same T14
  have v14 : s15.regs.get .rdi = addr z.fixed := by rw [U14,L14,h14.read ha he G14 cur.head.2.2.1]
  obtain ⟨s16,E15⟩ : ∃ t, t = step i15 s15 := ⟨_,rfl⟩
  have w15 := atom ha h15 (op:=i15) rfl (by change 46 ≤ 261;decide) E15 rfl rfl rfl .none rfl
  obtain ⟨T15,F15,k15⟩ := i15Write h15.atPc E15
  obtain ⟨h16,m15⟩ := h15.same T15
  by_cases hz : z.fixed = 0
  · rw [ite_eq_left hz]
    obtain ⟨s17,E16⟩ : ∃ t, t = step i16 s16 := ⟨_,rfl⟩
    have w16 := atom ha h16 (op:=i16) rfl (by change 48 ≤ 261;decide) E16 rfl rfl rfl .none rfl
    have flag16 : Cc.eval .ne s16.flags = false := by rw [F15,testNe,v14,hz];decide
    obtain ⟨T16,k16,_⟩ := jump16 ha h16.atPc h16.guard E16 false flag16
    obtain ⟨h17,m16⟩ := h16.same T16
    obtain ⟨s18,E17⟩ : ∃ t, t = step i17 s17 := ⟨_,rfl⟩
    have G17 := cur.tableWord (i:=0) he (by decide) (by decide)
    have L17 : (s17.regs.get .r12) = addr (a.table+h+0) := by rw [((congrArg (fun b => b.get .r12) k16).trans ((congrArg (fun b => b.get .r12) k15).trans ((k14 .r12 (by decide)).trans r1)))]; rfl
    have A17 : accessOf i17 s17 = [⟨false,addr (a.table+h+0),8⟩] := by
      simp [accessOf,dataAccesses,operandAccess,i17,Ea.addr,Ea.offset]
      simpa [addr,BitVec.add_assoc] using L17
    have w17 := atom ha h17 (op:=i17) rfl (by change 52 ≤ 261;decide) E17 rfl rfl rfl (.read (a.table+h+0)) A17
    obtain ⟨T17,U17,k17⟩ := i17Write h17.atPc E17
    obtain ⟨h18,m17⟩ := h17.same T17
    have v17 : s18.regs.get .rdi = addr z.bias := by rw [U17,L17,h17.read ha he G17 cur.head.1]
    obtain ⟨s19,E18⟩ : ∃ t, t = step i18 s18 := ⟨_,rfl⟩
    have w18 := atom ha h18 (op:=i18) rfl (by change 55 ≤ 261;decide) E18 rfl rfl rfl .none rfl
    obtain ⟨T18,U18,k18⟩ := i18Write h18.atPc E18
    obtain ⟨h19,m18⟩ := h18.same T18
    have v18 : s19.regs.get .rdi = addr a.count + addr z.bias := by rw [U18,v17,((k17 .rbx (by decide)).trans ((congrArg (fun b => b.get .rbx) k16).trans ((congrArg (fun b => b.get .rbx) k15).trans ((k14 .rbx (by decide)).trans r0)))),BitVec.add_comm] <;> rfl
    obtain ⟨s20,E19⟩ : ∃ t, t = step i19 s19 := ⟨_,rfl⟩
    have G19 := cur.tableWord (i:=8) he (by decide) (by decide)
    have L19 : (s19.regs.get .r12 + 8) = addr (a.table+h+8) := by rw [((k18 .r12 (by decide)).trans ((k17 .r12 (by decide)).trans ((congrArg (fun b => b.get .r12) k16).trans ((congrArg (fun b => b.get .r12) k15).trans ((k14 .r12 (by decide)).trans r1)))))]; exact addrPlus (a.table+h) 8
    have A19 : accessOf i19 s19 = [⟨false,addr (a.table+h+8),8⟩] := by
      simp [accessOf,dataAccesses,operandAccess,i19,Ea.addr,Ea.offset]
      simpa [addr,BitVec.add_assoc] using L19
    have w19 := atom ha h19 (op:=i19) rfl (by change 60 ≤ 261;decide) E19 rfl rfl rfl (.read (a.table+h+8)) A19
    obtain ⟨T19,U19,k19⟩ := i19Write h19.atPc E19
    obtain ⟨h20,m19⟩ := h19.same T19
    have v19 : s20.regs.get .rcx = addr z.shift := by rw [U19,L19,h19.read ha he G19 cur.head.2.1]
    have shift := cur.good.1
    have shiftVal : (addr z.shift).toNat % 64 = z.shift := by rw [addrNat (by omega),Nat.mod_eq_of_lt (by omega)]
    obtain ⟨s21,E20⟩ : ∃ t, t = step i20 s20 := ⟨_,rfl⟩
    have w20 := atom ha h20 (op:=i20) rfl (by change 63 ≤ 261;decide) E20 rfl rfl rfl .none rfl
    obtain ⟨T20,U20,k20⟩ := i20Write h20.atPc E20
    obtain ⟨h21,m20⟩ := h20.same T20
    have v20 : s21.regs.get .rdi = addr (z.leaves a.count) := by rw [U20,((k19 .rdi (by decide)).trans v18),v19,shiftVal,rounded cur.good he hz] <;> rfl
    exact ⟨s21,⟨h21,
      ((k20 .rbx (by decide)).trans ((k19 .rbx (by decide)).trans ((k18 .rbx (by decide)).trans ((k17 .rbx (by decide)).trans ((congrArg (fun b => b.get .rbx) k16).trans ((congrArg (fun b => b.get .rbx) k15).trans ((k14 .rbx (by decide)).trans r0))))))),
      ((k20 .r12 (by decide)).trans ((k19 .r12 (by decide)).trans ((k18 .r12 (by decide)).trans ((k17 .r12 (by decide)).trans ((congrArg (fun b => b.get .r12) k16).trans ((congrArg (fun b => b.get .r12) k15).trans ((k14 .r12 (by decide)).trans r1))))))),
      ((k20 .r15 (by decide)).trans ((k19 .r15 (by decide)).trans ((k18 .r15 (by decide)).trans ((k17 .r15 (by decide)).trans ((congrArg (fun b => b.get .r15) k16).trans ((congrArg (fun b => b.get .r15) k15).trans ((k14 .r15 (by decide)).trans r2))))))),
      ((k20 .rbp (by decide)).trans ((k19 .rbp (by decide)).trans ((k18 .rbp (by decide)).trans ((k17 .rbp (by decide)).trans ((congrArg (fun b => b.get .rbp) k16).trans ((congrArg (fun b => b.get .rbp) k15).trans ((k14 .rbp (by decide)).trans r3))))))),
      ((k20 .r13 (by decide)).trans ((k19 .r13 (by decide)).trans ((k18 .r13 (by decide)).trans ((k17 .r13 (by decide)).trans ((congrArg (fun b => b.get .r13) k16).trans ((congrArg (fun b => b.get .r13) k15).trans ((k14 .r13 (by decide)).trans r4))))))),
      ((k20 .r14 (by decide)).trans ((k19 .r14 (by decide)).trans ((k18 .r14 (by decide)).trans ((k17 .r14 (by decide)).trans ((congrArg (fun b => b.get .r14) k16).trans ((congrArg (fun b => b.get .r14) k15).trans ((k14 .r14 (by decide)).trans r5))))))),
      ((k20 .r9 (by decide)).trans ((k19 .r9 (by decide)).trans ((k18 .r9 (by decide)).trans ((k17 .r9 (by decide)).trans ((congrArg (fun b => b.get .r9) k16).trans ((congrArg (fun b => b.get .r9) k15).trans ((k14 .r9 (by decide)).trans r6))))))),
      v20⟩,
      congrArg Mem.read ((m20).trans ((m19).trans ((m18).trans ((m17).trans ((m16).trans ((m15).trans m14)))))),
      ((w14).join ((w15).join ((w16).join ((w17).join ((w18).join ((w19).join w20))))))⟩
  · rw [ite_eq_right hz]
    have hn : addr z.fixed ≠ 0 := notZero (by omega) (Nat.lt_of_le_of_lt cur.good.2.1 (by decide))
    obtain ⟨s21,E16⟩ : ∃ t, t = step i16 s16 := ⟨_,rfl⟩
    have w16 := atom ha h16 (op:=i16) rfl (by change 48 ≤ 261;decide) E16 rfl rfl rfl .none rfl
    have flag16 : Cc.eval .ne s16.flags = true := by rw [F15,testNe,v14,decide_eq_true hn]
    obtain ⟨T16,k16,_⟩ := jump16 ha h16.atPc h16.guard E16 true flag16
    obtain ⟨h21,m16⟩ := h16.same T16
    exact ⟨s21,⟨h21,
      ((congrArg (fun b => b.get .rbx) k16).trans ((congrArg (fun b => b.get .rbx) k15).trans ((k14 .rbx (by decide)).trans r0))),
      ((congrArg (fun b => b.get .r12) k16).trans ((congrArg (fun b => b.get .r12) k15).trans ((k14 .r12 (by decide)).trans r1))),
      ((congrArg (fun b => b.get .r15) k16).trans ((congrArg (fun b => b.get .r15) k15).trans ((k14 .r15 (by decide)).trans r2))),
      ((congrArg (fun b => b.get .rbp) k16).trans ((congrArg (fun b => b.get .rbp) k15).trans ((k14 .rbp (by decide)).trans r3))),
      ((congrArg (fun b => b.get .r13) k16).trans ((congrArg (fun b => b.get .r13) k15).trans ((k14 .r13 (by decide)).trans r4))),
      ((congrArg (fun b => b.get .r14) k16).trans ((congrArg (fun b => b.get .r14) k15).trans ((k14 .r14 (by decide)).trans r5))),
      ((congrArg (fun b => b.get .r9) k16).trans ((congrArg (fun b => b.get .r9) k15).trans ((k14 .r9 (by decide)).trans r6))),
      (((congrArg (fun b => b.get .rdi) k16).trans ((congrArg (fun b => b.get .rdi) k15).trans v14))).trans (fixedLeaves _ hz)⟩,
      congrArg Mem.read ((m16).trans ((m15).trans m14)),
      ((w14).join ((w15).join w16))⟩

theorem clip (ha : admitted e m a) (he : Entry m a)
    (cur : Cursor m a h pos (z::rs)) (hs : roundedAt e a h pos z s) :
    ∃ t, (backend e m a).level h pos z (z.cap a.count) 0 0 t ∧ t.mem.read = s.mem.read ∧
      Prefix e m a s t (clipping a h z .x86_64) := by
  let s21 := s
  obtain ⟨h21,r0,r1,r2,r3,r4,r5,r6,r7⟩ := hs
  obtain ⟨s22,E21⟩ : ∃ t, t = step i21 s21 := ⟨_,rfl⟩
  have G21 := cur.tableWord (i:=32) he (by decide) (by decide)
  have L21 : (s21.regs.get .r12 + 32) = addr (a.table+h+32) := by rw [r1]; exact addrPlus (a.table+h) 32
  have A21 : accessOf i21 s21 = [⟨false,addr (a.table+h+32),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i21,Ea.addr,Ea.offset]
    simpa [addr,BitVec.add_assoc] using L21
  have w21 := atom ha h21 (op:=i21) rfl (by change 68 ≤ 261;decide) E21 rfl rfl rfl (.read (a.table+h+32)) A21
  obtain ⟨T21,U21,k21⟩ := i21Write h21.atPc E21
  obtain ⟨h22,m21⟩ := h21.same T21
  have v21 : s22.regs.get .rcx = addr z.prior := by rw [U21,L21,h21.read ha he G21 cur.head.2.2.2.2.1]
  obtain ⟨s23,E22⟩ : ∃ t, t = step i22 s22 := ⟨_,rfl⟩
  have w22 := atom ha h22 (op:=i22) rfl (by change 70 ≤ 261;decide) E22 rfl rfl rfl .none rfl
  obtain ⟨T22,U22,k22⟩ := i22Write h22.atPc E22
  obtain ⟨h23,m22⟩ := h22.same T22
  have v22 : s23.regs.get .rax = addr 0 := by rw [U22] <;> rfl
  obtain ⟨s24,E23⟩ : ∃ t, t = step i23 s23 := ⟨_,rfl⟩
  have w23 := atom ha h23 (op:=i23) rfl (by change 73 ≤ 261;decide) E23 rfl rfl rfl .none rfl
  obtain ⟨T23,F23,U23,k23⟩ := i23Write h23.atPc E23
  obtain ⟨h24,m23⟩ := h23.same T23
  have v23 : s24.regs.get .rdi = addr (z.leaves a.count) - addr z.prior := by rw [U23,((k22 .rdi (by decide)).trans ((k21 .rdi (by decide)).trans r7)),((k22 .rcx (by decide)).trans v21)] <;> rfl
  obtain ⟨s25,E24⟩ : ∃ t, t = step i24 s24 := ⟨_,rfl⟩
  have w24 := atom ha h24 (op:=i24) rfl (by change 77 ≤ 261;decide) E24 rfl rfl rfl .none rfl
  obtain ⟨T24,U24,k24⟩ := i24Write h24.atPc E24
  obtain ⟨h25,m24⟩ := h24.same T24
  have v24 : s25.regs.get .rdi = addr (z.leaves a.count-z.prior) := by rw [U24,F23,ccBelow,((k22 .rdi (by decide)).trans ((k21 .rdi (by decide)).trans r7)),((k22 .rcx (by decide)).trans v21),((k23 .rax (by decide)).trans v22),v23]; exact (selectLow _ _).trans (clipFirst cur.good he)
  obtain ⟨s26,E25⟩ : ∃ t, t = step i25 s25 := ⟨_,rfl⟩
  have G25 := cur.tableWord (i:=40) he (by decide) (by decide)
  have L25 : (s25.regs.get .r12 + 40) = addr (a.table+h+40) := by rw [((k24 .r12 (by decide)).trans ((k23 .r12 (by decide)).trans ((k22 .r12 (by decide)).trans ((k21 .r12 (by decide)).trans r1))))]; exact addrPlus (a.table+h) 40
  have A25 : accessOf i25 s25 = [⟨false,addr (a.table+h+40),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i25,Ea.addr,Ea.offset]
    simpa [addr,BitVec.add_assoc] using L25
  have w25 := atom ha h25 (op:=i25) rfl (by change 82 ≤ 261;decide) E25 rfl rfl rfl (.read (a.table+h+40)) A25
  obtain ⟨T25,U25,k25⟩ := i25Write h25.atPc E25
  obtain ⟨h26,m25⟩ := h25.same T25
  have v25 : s26.regs.get .rcx = addr z.limit := by rw [U25,L25,h25.read ha he G25 cur.head.2.2.2.2.2]
  obtain ⟨s27,E26⟩ : ∃ t, t = step i26 s26 := ⟨_,rfl⟩
  have w26 := atom ha h26 (op:=i26) rfl (by change 85 ≤ 261;decide) E26 rfl rfl rfl .none rfl
  obtain ⟨T26,F26,k26⟩ := i26Write h26.atPc E26
  obtain ⟨h27,m26⟩ := h26.same T26
  obtain ⟨s28,E27⟩ : ∃ t, t = step i27 s27 := ⟨_,rfl⟩
  have w27 := atom ha h27 (op:=i27) rfl (by change 89 ≤ 261;decide) E27 rfl rfl rfl .none rfl
  obtain ⟨T27,U27,k27⟩ := i27Write h27.atPc E27
  obtain ⟨h28,m27⟩ := h27.same T27
  have v27 : s28.regs.get .rdi = addr (z.cap a.count) := by rw [U27,F26,above,((congrArg (fun b => b.get .rcx) k26).trans v25),((congrArg (fun b => b.get .rdi) k26).trans ((k25 .rdi (by decide)).trans v24)),((k25 .rdi (by decide)).trans v24),v25];exact (selectHigh _ _).trans (clipLast cur.good he)
  obtain ⟨s29,E28⟩ : ∃ t, t = step i28 s28 := ⟨_,rfl⟩
  have G28 := cur.tableWord (i:=24) he (by decide) (by decide)
  have L28 : (s28.regs.get .r12 + 24) = addr (a.table+h+24) := by rw [((k27 .r12 (by decide)).trans ((congrArg (fun b => b.get .r12) k26).trans ((k25 .r12 (by decide)).trans ((k24 .r12 (by decide)).trans ((k23 .r12 (by decide)).trans ((k22 .r12 (by decide)).trans ((k21 .r12 (by decide)).trans r1)))))))]; exact addrPlus (a.table+h) 24
  have A28 : accessOf i28 s28 = [⟨false,addr (a.table+h+24),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i28,Ea.addr,Ea.offset]
    simpa [addr,BitVec.add_assoc] using L28
  have w28 := atom ha h28 (op:=i28) rfl (by change 94 ≤ 261;decide) E28 rfl rfl rfl (.read (a.table+h+24)) A28
  obtain ⟨T28,U28,k28⟩ := i28Write h28.atPc E28
  obtain ⟨h29,m28⟩ := h28.same T28
  have v28 : s29.regs.get .rsi = addr z.width := by rw [U28,L28,h28.read ha he G28 cur.head.2.2.2.1]
  obtain ⟨s30,E29⟩ : ∃ t, t = step i29 s29 := ⟨_,rfl⟩
  have w29 := atom ha h29 (op:=i29) rfl (by change 97 ≤ 261;decide) E29 rfl rfl rfl .none rfl
  obtain ⟨T29,U29,k29⟩ := i29Write h29.atPc E29
  obtain ⟨h30,m29⟩ := h29.same T29
  have v29 : s30.regs.get .rcx = addr (z.cap a.count) := by rw [U29,((k28 .rdi (by decide)).trans v27)] <;> rfl
  obtain ⟨s31,E30⟩ : ∃ t, t = step i30 s30 := ⟨_,rfl⟩
  have w30 := atom ha h30 (op:=i30) rfl (by change 99 ≤ 261;decide) E30 rfl rfl rfl .none rfl
  obtain ⟨T30,U30,k30⟩ := i30Write h30.atPc E30
  obtain ⟨h31,m30⟩ := h30.same T30
  have v30 : s31.regs.get .rdx = addr 0 := by rw [U30] <;> rfl
  obtain ⟨s32,E31⟩ : ∃ t, t = step i31 s31 := ⟨_,rfl⟩
  have w31 := atom ha h31 (op:=i31) rfl (by change 102 ≤ 261;decide) E31 rfl rfl rfl .none rfl
  obtain ⟨T31,U31,k31⟩ := i31Write h31.atPc E31
  obtain ⟨h32,m31⟩ := h31.same T31
  have v31 : s32.regs.get .r8 = addr 0 := by rw [U31] <;> rfl
  exact ⟨s32,⟨h32,
    ((k31 .rbx (by decide)).trans ((k30 .rbx (by decide)).trans ((k29 .rbx (by decide)).trans ((k28 .rbx (by decide)).trans ((k27 .rbx (by decide)).trans ((congrArg (fun b => b.get .rbx) k26).trans ((k25 .rbx (by decide)).trans ((k24 .rbx (by decide)).trans ((k23 .rbx (by decide)).trans ((k22 .rbx (by decide)).trans ((k21 .rbx (by decide)).trans r0))))))))))),
    ((k31 .r12 (by decide)).trans ((k30 .r12 (by decide)).trans ((k29 .r12 (by decide)).trans ((k28 .r12 (by decide)).trans ((k27 .r12 (by decide)).trans ((congrArg (fun b => b.get .r12) k26).trans ((k25 .r12 (by decide)).trans ((k24 .r12 (by decide)).trans ((k23 .r12 (by decide)).trans ((k22 .r12 (by decide)).trans ((k21 .r12 (by decide)).trans r1))))))))))),
    ((k31 .r15 (by decide)).trans ((k30 .r15 (by decide)).trans ((k29 .r15 (by decide)).trans ((k28 .r15 (by decide)).trans ((k27 .r15 (by decide)).trans ((congrArg (fun b => b.get .r15) k26).trans ((k25 .r15 (by decide)).trans ((k24 .r15 (by decide)).trans ((k23 .r15 (by decide)).trans ((k22 .r15 (by decide)).trans ((k21 .r15 (by decide)).trans r2))))))))))),
    ((k31 .rbp (by decide)).trans ((k30 .rbp (by decide)).trans ((k29 .rbp (by decide)).trans ((k28 .rbp (by decide)).trans ((k27 .rbp (by decide)).trans ((congrArg (fun b => b.get .rbp) k26).trans ((k25 .rbp (by decide)).trans ((k24 .rbp (by decide)).trans ((k23 .rbp (by decide)).trans ((k22 .rbp (by decide)).trans ((k21 .rbp (by decide)).trans r3))))))))))),
    ((k31 .r13 (by decide)).trans ((k30 .r13 (by decide)).trans ((k29 .r13 (by decide)).trans ((k28 .r13 (by decide)).trans ((k27 .r13 (by decide)).trans ((congrArg (fun b => b.get .r13) k26).trans ((k25 .r13 (by decide)).trans ((k24 .r13 (by decide)).trans ((k23 .r13 (by decide)).trans ((k22 .r13 (by decide)).trans ((k21 .r13 (by decide)).trans r4))))))))))),
    ((k31 .r14 (by decide)).trans ((k30 .r14 (by decide)).trans ((k29 .r14 (by decide)).trans ((k28 .r14 (by decide)).trans ((k27 .r14 (by decide)).trans ((congrArg (fun b => b.get .r14) k26).trans ((k25 .r14 (by decide)).trans ((k24 .r14 (by decide)).trans ((k23 .r14 (by decide)).trans ((k22 .r14 (by decide)).trans ((k21 .r14 (by decide)).trans r5))))))))))),
    ((k31 .r9 (by decide)).trans ((k30 .r9 (by decide)).trans ((k29 .r9 (by decide)).trans ((k28 .r9 (by decide)).trans ((k27 .r9 (by decide)).trans ((congrArg (fun b => b.get .r9) k26).trans ((k25 .r9 (by decide)).trans ((k24 .r9 (by decide)).trans ((k23 .r9 (by decide)).trans ((k22 .r9 (by decide)).trans ((k21 .r9 (by decide)).trans r6))))))))))),
    ((k31 .rdi (by decide)).trans ((k30 .rdi (by decide)).trans ((k29 .rdi (by decide)).trans ((k28 .rdi (by decide)).trans v27)))),
    ((k31 .rsi (by decide)).trans ((k30 .rsi (by decide)).trans ((k29 .rsi (by decide)).trans v28))),
    ((k31 .rcx (by decide)).trans ((k30 .rcx (by decide)).trans v29)),
    ((k31 .rdx (by decide)).trans v30),
    v31⟩,
    congrArg Mem.read ((m31).trans ((m30).trans ((m29).trans ((m28).trans ((m27).trans ((m26).trans ((m25).trans ((m24).trans ((m23).trans ((m22).trans m21)))))))))),
    ((w21).join ((w22).join ((w23).join ((w24).join ((w25).join ((w26).join ((w27).join ((w28).join ((w29).join ((w30).join w31))))))))))⟩

theorem blockPrepare (ha : admitted e m a) (he : Entry m a) :
    ∀ {s h pos z rs}, Cursor m a h pos (z::rs) → (backend e m a).row h pos s →
    ∃ t, (backend e m a).level h pos z (z.cap a.count) 0 0 t ∧ (backend e m a).mem t = (backend e m a).mem s ∧
      (backend e m a).segment s t (prepare a h z .x86_64) := by
  intro s h pos z rs cur hs
  obtain ⟨u,hu,mu,wu⟩ := loadLeaves ha he cur hs
  obtain ⟨t,ht,mt,wt⟩ := clip ha he cur hu
  exact ⟨t,ht,mt.trans mu,wu.join wt⟩

end Lantern.X86_64.SrLayout
