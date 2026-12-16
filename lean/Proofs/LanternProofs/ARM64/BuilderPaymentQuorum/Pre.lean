import LanternProofs.ARM64.BuilderPaymentQuorum.Frame

namespace Lantern.Proofs.ARM64.BuilderPaymentQuorum

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.BuilderPaymentQuorum Lantern.Contract
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem



theorem add8 (sp : BitVec 64) : sp - 112#64 + 8#64 = sp - 104#64 := by bv_omega

set_option maxHeartbeats 1200000 in
theorem beginCall {k : Preset} {e : Contract.Env} {m : Lantern.Reference.Memory} {a : Args} {l : Site}
    (h : Layout k e a l) (hadm : Valid k e m a) : ∃ s, Pre e a l s := by
  have hText := h.text
  have hEntry := h.entry
  have hMkEv := h.events
  let cBase := l.callee
  have hProg := h.code
  have hReach : e.base + 36#64 + ((callImm (e.base + 36#64) cBase).signExtend 64 <<< 2) = cBase := by
    unfold cBase; rw [h.reach]; bv_omega
  have hfetchAt := caller_fetchAt hProg
  have hsp112 : 112 ≤ e.state.sp.toNat := Nat.le_trans (by decide : 112 ≤ 176) hadm.stackRoom
  have hspAligned_chk : checkRegSPAligned e.state .sp = true := by
    unfold checkRegSPAligned
    apply beq_iff_eq.mpr; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (15#64 : BitVec 64).toNat = 2 ^ 4 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, hadm.spAligned]; rfl
  have hsp112_aligned : ((e.state.sp - 112#64) &&& 15#64 == 0#64) = true :=
    bv64_sub112_aligned e.state.sp hsp112 hadm.spAligned
  have hstackBytes : e.stackBytes = 176 := hadm.stackBytes
  have hstackIn : ∀ j < 112, stack e (e.state.sp - 112#64 + BitVec.ofNat 64 j) := by
    intro j hj; unfold stack; rw [hstackBytes]
    rw [bv64_sub112_add_j_toNat e.state.sp hsp112 j hj]; omega
  let s0 := e.state
  have hpc0 : s0.pc = e.base := by simpa [hEntry] using hadm.pc
  have hx0_0 : s0.readReg64 (argReg 0) = addr a.state := by
    simpa [argsList] using hadm.argRegs 0 (by simp [argsList])

  have hx1_0 : s0.readReg64 (argReg 1) = addr a.scratch := hadm.argRegs 1 (by simp [argsList])
  have hx2_0 : s0.readReg64 (argReg 2) = addr a.out := hadm.argRegs 2 (by simp [argsList])
  -- Step 0: stp x29, x30, [sp, #-112]!
  have hf0 : e.prog.fetchMem s0.mem s0.pc = some i0 := by
    rw [hpc0, ← BitVec.add_zero e.base]; exact hfetchAt ⟨0, by omega⟩ s0.mem (hProg ▸ hadm.loaded) i0 (dec0 k _ _)
  have hcw0_a : s0.mem.canWrite (s0.sp - 112#64) 8 = true :=
    canWrite8_of_canWrite1 s0.mem (s0.sp - 112#64) fun j hj => by
      have ha : s0.sp - 112#64 + BitVec.ofNat 64 j = s0.sp - 112#64 + BitVec.ofNat 64 (0 + j) := by simp
      rw [ha]; exact (hadm.stackPerm _ (hstackIn (0 + j) (by omega))).2
  have hcw0_b : s0.mem.canWrite (s0.sp - 104#64) 8 = true :=
    canWrite8_of_canWrite1 s0.mem (s0.sp - 104#64) fun j hj => by
      have ha : s0.sp - 104#64 + BitVec.ofNat 64 j = s0.sp - 112#64 + BitVec.ofNat 64 (8 + j) := bv64_sub_add_j s0.sp 112 104 8 j rfl
      rw [ha]; exact (hadm.stackPerm _ (hstackIn (8 + j) (by omega))).2
  obtain ⟨s1, hs1_def⟩ : ∃ s1, s1 = e.prog.evalInst i0 s0 := ⟨_, rfl⟩
  have hs1_eq : s1 = (((s0.setMem ((s0.mem.write64 (s0.sp - 112#64) (s0.readReg64 (argReg 29))).write64
      (s0.sp - 104#64) (s0.readReg64 (argReg 30)))).writeReg64 .sp (s0.sp - 112#64)).advancePC) := by
    rw [hs1_def]; dsimp only [Arm64.Program.evalInst, execInstWithSvc, i0, execStp]
    have hspA : checkAddrSPAligned s0 (.PreIndex .sp (-112#64)) = true := hspAligned_chk
    have hea : evalAddrMode s0 (.PreIndex .sp (-112#64)) = (s0.sp - 112#64, some (.sp, s0.sp - 112#64)) := by
      dsimp only [evalAddrMode, State.readReg64]; rw [show s0.sp + -112#64 = s0.sp - 112#64 from by bv_omega]
    simp only [hspA, hea, Bool.not_true, Bool.false_eq_true, ↓reduceIte, MemWidth.bytes,
      add8, hcw0_a, hcw0_b, Arm64.Memory.writeSized]
    rfl
  have hs1_run : s1.status = .Running := by rw [hs1_eq]; exact hadm.running
  have hs1_pc : s1.pc = e.base + 4#64 := by rw [hs1_eq]; simp [State.advancePC, State.writeReg64, State.setMem, hpc0]
  have hs1_sp : s1.sp = s0.sp - 112#64 := by rw [hs1_eq]; rfl
  have hs1_mem_eq : s1.mem = (s0.mem.write64 (s0.sp - 112#64) (s0.readReg64 (argReg 29))).write64
      (s0.sp - 104#64) (s0.readReg64 (argReg 30)) := by rw [hs1_eq]; rfl

  have empty : Frame e s0.mem 0 :=
    ⟨by intro i hi;omega,fun _ => rfl,fun _ h => h,fun _ _ => rfl⟩
  have fr1 : Frame e s1.mem 2 := by
    rw [hs1_mem_eq]
    have H := Frame.push hadm (Frame.push hadm empty (by decide)) (by decide)
    rw [show cell e 0 = s0.sp - 112#64 from rfl,show cell e (0+1) = s0.sp - 104#64 from rfl,
      show savedReg 0 = 29 from rfl,show savedReg (0+1) = 30 from rfl] at H
    exact H
  have hs1_load := Frame.loaded h hadm fr1
  have hf1 : e.prog.fetchMem s1.mem s1.pc = some i1 := by
    rw [hs1_pc]; exact hfetchAt ⟨1, by omega⟩ s1.mem (hProg ▸ hs1_load) i1 (dec1 k _ _)
  obtain ⟨s2, hs2_def⟩ : ∃ s2, s2 = e.prog.evalInst i1 s1 := ⟨_, rfl⟩
  have hs2_eq : s2 = (s1.writeReg64 (.gpr 29#5) s1.sp).advancePC := by
    rw [hs2_def]; dsimp only [Arm64.Program.evalInst, execInstWithSvc, i1, execAddSubImm]
    simp [State.readReg, State.readReg64, evalAddSub, addWithCarry64_false_res, State.writeReg]
  have hs2_run : s2.status = .Running := by rw [hs2_eq]; exact hs1_run
  have hs2_pc : s2.pc = e.base + 8#64 := by
    rw [hs2_eq]; simp only [State.advancePC, State.writeReg64, hs1_pc]; exact bv64_add_add e.base 4#64 4#64 8#64 rfl
  have hs2_sp : s2.sp = s0.sp - 112#64 := by rw [hs2_eq]; exact hs1_sp
  have hs2_mem : s2.mem = s1.mem := by rw [hs2_eq]; rfl

  have fr2 : Frame e s2.mem 2 := hs2_mem.symm ▸ fr1
  have regs2 (r : Nat) (hr : r ≤ 28) : s2.readReg64 (argReg r) = e.state.readReg64 (argReg r) := by
    rw [hs2_eq,readReg64_advancePC]
    have ne : BitVec.ofNat 5 r ≠ 29#5 := by
      intro eq
      have val := congrArg BitVec.toNat eq
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at val
      change r = 29 at val
      omega
    change (s1.writeReg64 (.gpr 29#5) s1.sp).readReg64 (.gpr (BitVec.ofNat 5 r)) = _
    rw [writeReg64_readReg64_diff _ 29#5 _ _ (by exact ne),hs1_eq]
    rfl

  have hf2 : e.prog.fetchMem s2.mem s2.pc = some i2 := by
    rw [hs2_pc]
    exact hfetchAt ⟨2,by decide⟩ _ (hProg ▸ Frame.loaded h hadm fr2) _ (dec2 k _ _)
  obtain ⟨s3,hs3_def⟩ : ∃ t, t = e.prog.evalInst i2 s2 := ⟨_,rfl⟩
  have loc2 : s2.sp + 16#64 = cell e 2 := by
    rw [hs2_sp];change e.state.sp - 112#64 + 16#64 = e.state.sp - 96#64;bv_omega
  have nxt2 : cell e 2 + 8#64 = cell e 3 := by
    change e.state.sp - 96#64 + 8#64 = e.state.sp - 88#64;bv_omega
  have hs3_eq : s3 = (s2.setMem ((s2.mem.write64 (cell e 2)
      (e.state.readReg64 (argReg 19))).write64 (cell e 3) (e.state.readReg64 (argReg 20)))).advancePC := by
    rw [hs3_def]
    dsimp only [Program.evalInst,execInstWithSvc,i2,execStp]
    have al : checkAddrSPAligned s2 (.Offset .sp 16#64) = true := by
      change s2.spAligned = true
      unfold State.spAligned;rw [hs2_sp];exact hsp112_aligned
    have hea : evalAddrMode s2 (.Offset .sp 16#64) = (cell e 2,none) := by
      simp only [evalAddrMode,State.readReg64,loc2]
    have x : s2.readReg64 (.gpr 19#5) = e.state.readReg64 (argReg 19) := regs2 _ (by decide)
    have y : s2.readReg64 (.gpr 20#5) = e.state.readReg64 (argReg 20) := regs2 _ (by decide)
    simp only [al,hea,Bool.not_true,Bool.false_eq_true,↓reduceIte,MemWidth.bytes,nxt2,x,y,
      Frame.write hadm fr2 2 (by decide),Frame.write hadm fr2 3 (by decide),Arm64.Memory.writeSized]
    rfl
  have fr3 : Frame e s3.mem 4 := by
    rw [hs3_eq]
    have H := Frame.push hadm (Frame.push hadm fr2 (by decide)) (by decide)
    rw [show savedReg 2 = 19 from rfl,show savedReg (2+1) = 20 from rfl,
      show 2+1 = 3 from rfl] at H
    exact H
  have regs3 (r : Nat) (hr : r ≤ 28) : s3.readReg64 (argReg r) = e.state.readReg64 (argReg r) := by
    rw [hs3_eq];exact regs2 r hr
  have hs3_run : s3.status = .Running := by rw [hs3_eq];exact hs2_run
  have hs3_sp : s3.sp = s0.sp - 112#64 := by rw [hs3_eq];exact hs2_sp
  have hs3_pc : s3.pc = e.base + 12#64 := by
    rw [hs3_eq];simp only [State.advancePC,State.setMem,hs2_pc,BitVec.add_assoc];rfl

  have hf3 : e.prog.fetchMem s3.mem s3.pc = some i3 := by
    rw [hs3_pc]
    exact hfetchAt ⟨3,by decide⟩ _ (hProg ▸ Frame.loaded h hadm fr3) _ (dec3 k _ _)
  obtain ⟨s4,hs4_def⟩ : ∃ t, t = e.prog.evalInst i3 s3 := ⟨_,rfl⟩
  have loc3 : s3.sp + 32#64 = cell e 4 := by
    rw [hs3_sp];change e.state.sp - 112#64 + 32#64 = e.state.sp - 80#64;bv_omega
  have nxt3 : cell e 4 + 8#64 = cell e 5 := by
    change e.state.sp - 80#64 + 8#64 = e.state.sp - 72#64;bv_omega
  have hs4_eq : s4 = (s3.setMem ((s3.mem.write64 (cell e 4)
      (e.state.readReg64 (argReg 21))).write64 (cell e 5) (e.state.readReg64 (argReg 22)))).advancePC := by
    rw [hs4_def]
    dsimp only [Program.evalInst,execInstWithSvc,i3,execStp]
    have al : checkAddrSPAligned s3 (.Offset .sp 32#64) = true := by
      change s3.spAligned = true
      unfold State.spAligned;rw [hs3_sp];exact hsp112_aligned
    have hea : evalAddrMode s3 (.Offset .sp 32#64) = (cell e 4,none) := by
      simp only [evalAddrMode,State.readReg64,loc3]
    have x : s3.readReg64 (.gpr 21#5) = e.state.readReg64 (argReg 21) := regs3 _ (by decide)
    have y : s3.readReg64 (.gpr 22#5) = e.state.readReg64 (argReg 22) := regs3 _ (by decide)
    simp only [al,hea,Bool.not_true,Bool.false_eq_true,↓reduceIte,MemWidth.bytes,nxt3,x,y,
      Frame.write hadm fr3 4 (by decide),Frame.write hadm fr3 5 (by decide),Arm64.Memory.writeSized]
    rfl
  have fr4 : Frame e s4.mem 6 := by
    rw [hs4_eq]
    have H := Frame.push hadm (Frame.push hadm fr3 (by decide)) (by decide)
    rw [show savedReg 4 = 21 from rfl,show savedReg (4+1) = 22 from rfl,
      show 4+1 = 5 from rfl] at H
    exact H
  have regs4 (r : Nat) (hr : r ≤ 28) : s4.readReg64 (argReg r) = e.state.readReg64 (argReg r) := by
    rw [hs4_eq];exact regs3 r hr
  have hs4_run : s4.status = .Running := by rw [hs4_eq];exact hs3_run
  have hs4_sp : s4.sp = s0.sp - 112#64 := by rw [hs4_eq];exact hs3_sp
  have hs4_pc : s4.pc = e.base + 16#64 := by
    rw [hs4_eq];simp only [State.advancePC,State.setMem,hs3_pc,BitVec.add_assoc];rfl

  have hf4 : e.prog.fetchMem s4.mem s4.pc = some i4 := by
    rw [hs4_pc]
    exact hfetchAt ⟨4,by decide⟩ _ (hProg ▸ Frame.loaded h hadm fr4) _ (dec4 k _ _)
  obtain ⟨s5,hs5_def⟩ : ∃ t, t = e.prog.evalInst i4 s4 := ⟨_,rfl⟩
  have loc4 : s4.sp + 48#64 = cell e 6 := by
    rw [hs4_sp];change e.state.sp - 112#64 + 48#64 = e.state.sp - 64#64;bv_omega
  have nxt4 : cell e 6 + 8#64 = cell e 7 := by
    change e.state.sp - 64#64 + 8#64 = e.state.sp - 56#64;bv_omega
  have hs5_eq : s5 = (s4.setMem ((s4.mem.write64 (cell e 6)
      (e.state.readReg64 (argReg 23))).write64 (cell e 7) (e.state.readReg64 (argReg 24)))).advancePC := by
    rw [hs5_def]
    dsimp only [Program.evalInst,execInstWithSvc,i4,execStp]
    have al : checkAddrSPAligned s4 (.Offset .sp 48#64) = true := by
      change s4.spAligned = true
      unfold State.spAligned;rw [hs4_sp];exact hsp112_aligned
    have hea : evalAddrMode s4 (.Offset .sp 48#64) = (cell e 6,none) := by
      simp only [evalAddrMode,State.readReg64,loc4]
    have x : s4.readReg64 (.gpr 23#5) = e.state.readReg64 (argReg 23) := regs4 _ (by decide)
    have y : s4.readReg64 (.gpr 24#5) = e.state.readReg64 (argReg 24) := regs4 _ (by decide)
    simp only [al,hea,Bool.not_true,Bool.false_eq_true,↓reduceIte,MemWidth.bytes,nxt4,x,y,
      Frame.write hadm fr4 6 (by decide),Frame.write hadm fr4 7 (by decide),Arm64.Memory.writeSized]
    rfl
  have fr5 : Frame e s5.mem 8 := by
    rw [hs5_eq]
    have H := Frame.push hadm (Frame.push hadm fr4 (by decide)) (by decide)
    rw [show savedReg 6 = 23 from rfl,show savedReg (6+1) = 24 from rfl,
      show 6+1 = 7 from rfl] at H
    exact H
  have regs5 (r : Nat) (hr : r ≤ 28) : s5.readReg64 (argReg r) = e.state.readReg64 (argReg r) := by
    rw [hs5_eq];exact regs4 r hr
  have hs5_run : s5.status = .Running := by rw [hs5_eq];exact hs4_run
  have hs5_sp : s5.sp = s0.sp - 112#64 := by rw [hs5_eq];exact hs4_sp
  have hs5_pc : s5.pc = e.base + 20#64 := by
    rw [hs5_eq];simp only [State.advancePC,State.setMem,hs4_pc,BitVec.add_assoc];rfl

  have hf5 : e.prog.fetchMem s5.mem s5.pc = some i5 := by
    rw [hs5_pc]
    exact hfetchAt ⟨5,by decide⟩ _ (hProg ▸ Frame.loaded h hadm fr5) _ (dec5 k _ _)
  obtain ⟨s6,hs6_def⟩ : ∃ t, t = e.prog.evalInst i5 s5 := ⟨_,rfl⟩
  have loc5 : s5.sp + 64#64 = cell e 8 := by
    rw [hs5_sp];change e.state.sp - 112#64 + 64#64 = e.state.sp - 48#64;bv_omega
  have nxt5 : cell e 8 + 8#64 = cell e 9 := by
    change e.state.sp - 48#64 + 8#64 = e.state.sp - 40#64;bv_omega
  have hs6_eq : s6 = (s5.setMem ((s5.mem.write64 (cell e 8)
      (e.state.readReg64 (argReg 25))).write64 (cell e 9) (e.state.readReg64 (argReg 26)))).advancePC := by
    rw [hs6_def]
    dsimp only [Program.evalInst,execInstWithSvc,i5,execStp]
    have al : checkAddrSPAligned s5 (.Offset .sp 64#64) = true := by
      change s5.spAligned = true
      unfold State.spAligned;rw [hs5_sp];exact hsp112_aligned
    have hea : evalAddrMode s5 (.Offset .sp 64#64) = (cell e 8,none) := by
      simp only [evalAddrMode,State.readReg64,loc5]
    have x : s5.readReg64 (.gpr 25#5) = e.state.readReg64 (argReg 25) := regs5 _ (by decide)
    have y : s5.readReg64 (.gpr 26#5) = e.state.readReg64 (argReg 26) := regs5 _ (by decide)
    simp only [al,hea,Bool.not_true,Bool.false_eq_true,↓reduceIte,MemWidth.bytes,nxt5,x,y,
      Frame.write hadm fr5 8 (by decide),Frame.write hadm fr5 9 (by decide),Arm64.Memory.writeSized]
    rfl
  have fr6 : Frame e s6.mem 10 := by
    rw [hs6_eq]
    have H := Frame.push hadm (Frame.push hadm fr5 (by decide)) (by decide)
    rw [show savedReg 8 = 25 from rfl,show savedReg (8+1) = 26 from rfl,
      show 8+1 = 9 from rfl] at H
    exact H
  have regs6 (r : Nat) (hr : r ≤ 28) : s6.readReg64 (argReg r) = e.state.readReg64 (argReg r) := by
    rw [hs6_eq];exact regs5 r hr
  have hs6_run : s6.status = .Running := by rw [hs6_eq];exact hs5_run
  have hs6_sp : s6.sp = s0.sp - 112#64 := by rw [hs6_eq];exact hs5_sp
  have hs6_pc : s6.pc = e.base + 24#64 := by
    rw [hs6_eq];simp only [State.advancePC,State.setMem,hs5_pc,BitVec.add_assoc];rfl

  have hf6 : e.prog.fetchMem s6.mem s6.pc = some i6 := by
    rw [hs6_pc]
    exact hfetchAt ⟨6,by decide⟩ _ (hProg ▸ Frame.loaded h hadm fr6) _ (dec6 k _ _)
  obtain ⟨s7,hs7_def⟩ : ∃ t, t = e.prog.evalInst i6 s6 := ⟨_,rfl⟩
  have loc6 : s6.sp + 80#64 = cell e 10 := by
    rw [hs6_sp];change e.state.sp - 112#64 + 80#64 = e.state.sp - 32#64;bv_omega
  have nxt6 : cell e 10 + 8#64 = cell e 11 := by
    change e.state.sp - 32#64 + 8#64 = e.state.sp - 24#64;bv_omega
  have hs7_eq : s7 = (s6.setMem ((s6.mem.write64 (cell e 10)
      (e.state.readReg64 (argReg 27))).write64 (cell e 11) (e.state.readReg64 (argReg 28)))).advancePC := by
    rw [hs7_def]
    dsimp only [Program.evalInst,execInstWithSvc,i6,execStp]
    have al : checkAddrSPAligned s6 (.Offset .sp 80#64) = true := by
      change s6.spAligned = true
      unfold State.spAligned;rw [hs6_sp];exact hsp112_aligned
    have hea : evalAddrMode s6 (.Offset .sp 80#64) = (cell e 10,none) := by
      simp only [evalAddrMode,State.readReg64,loc6]
    have x : s6.readReg64 (.gpr 27#5) = e.state.readReg64 (argReg 27) := regs6 _ (by decide)
    have y : s6.readReg64 (.gpr 28#5) = e.state.readReg64 (argReg 28) := regs6 _ (by decide)
    simp only [al,hea,Bool.not_true,Bool.false_eq_true,↓reduceIte,MemWidth.bytes,nxt6,x,y,
      Frame.write hadm fr6 10 (by decide),Frame.write hadm fr6 11 (by decide),Arm64.Memory.writeSized]
    rfl
  have fr7 : Frame e s7.mem 12 := by
    rw [hs7_eq]
    have H := Frame.push hadm (Frame.push hadm fr6 (by decide)) (by decide)
    rw [show savedReg 10 = 27 from rfl,show savedReg (10+1) = 28 from rfl,
      show 10+1 = 11 from rfl] at H
    exact H
  have regs7 (r : Nat) (hr : r ≤ 28) : s7.readReg64 (argReg r) = e.state.readReg64 (argReg r) := by
    rw [hs7_eq];exact regs6 r hr
  have hs7_run : s7.status = .Running := by rw [hs7_eq];exact hs6_run
  have hs7_sp : s7.sp = s0.sp - 112#64 := by rw [hs7_eq];exact hs6_sp
  have hs7_pc : s7.pc = e.base + 28#64 := by
    rw [hs7_eq];simp only [State.advancePC,State.setMem,hs6_pc,BitVec.add_assoc];rfl

  have hf7 : e.prog.fetchMem s7.mem s7.pc = some i7 := by
    rw [hs7_pc];exact hfetchAt ⟨7,by decide⟩ _ (hProg ▸ Frame.loaded h hadm fr7) _ (dec7 k _ _)
  obtain ⟨s8,hs8_def⟩ : ∃ t, t = e.prog.evalInst i7 s7 := ⟨_,rfl⟩
  have hs8_eq : s8 = (s7.writeReg64 (.gpr 19#5) (addr a.out)).advancePC := by
    have h2 : s7.readReg64 (.gpr 2#5) = addr a.out := (regs7 2 (by decide)).trans hx2_0
    rw [hs8_def,← h2]
    simp [Program.evalInst,execInstWithSvc,shiftVal,shift64,evalLogical,State.readReg,
      State.writeReg,State.readReg64]
  have hs8_pc : s8.pc = e.base + 32#64 := by
    rw [hs8_eq];simp only [State.advancePC,State.writeReg64,hs7_pc,BitVec.add_assoc];rfl
  have hs8_sp : s8.sp = s0.sp - 112#64 := by rw [hs8_eq];exact hs7_sp
  have hs8_run : s8.status = .Running := by rw [hs8_eq];exact hs7_run
  have fr8 : Frame e s8.mem 12 := by rw [hs8_eq];exact fr7
  have hf8 : e.prog.fetchMem s8.mem s8.pc = some i8 := by
    rw [hs8_pc];exact hfetchAt ⟨8,by decide⟩ _ (hProg ▸ Frame.loaded h hadm fr8) _ (dec8 k _ _)
  obtain ⟨s9,hs9_def⟩ : ∃ t, t = e.prog.evalInst i8 s8 := ⟨_,rfl⟩
  have hs9_eq : s9 = (s8.writeReg64 (.gpr 2#5) (s0.sp - 16#64)).advancePC := by
    rw [hs9_def];dsimp only [Arm64.Program.evalInst,execInstWithSvc,i8,execAddSubImm]
    have hadd : s8.sp + 96#64 = s0.sp - 16#64 := by rw [hs8_sp];bv_omega
    simp [State.readReg,State.readReg64,evalAddSub,addWithCarry64_false_res,
      State.writeReg,State.writeReg64,State.advancePC,
      show BitVec.zeroExtend 64 (96#12 : BitVec 12) = 96#64 from rfl,hadd]
  have hs9_run : s9.status = .Running := by rw [hs9_eq];exact hs8_run
  have hs9_pc : s9.pc = e.base + 36#64 := by
    rw [hs9_eq];simp only [State.advancePC,State.writeReg64,hs8_pc,BitVec.add_assoc];rfl
  have hs9_sp : s9.sp = s0.sp - 112#64 := by rw [hs9_eq];exact hs8_sp
  have hs9_load : e.prog.CodeLoaded s9.mem := by rw [hs9_eq];exact Frame.loaded h hadm fr8
  let i9 : Arm64.Instr := .bl ((callImm (e.base + 36#64) cBase).signExtend 64 <<< 2)
  have hf9 : e.prog.fetchMem s9.mem s9.pc = some i9 := by
    rw [hs9_pc]
    exact hfetchAt ⟨9, by omega⟩ s9.mem (hProg ▸ hs9_load) _ (dec9 k _ _)
  obtain ⟨s10, hs10_def⟩ : ∃ s10, s10 = e.prog.evalInst i9 s9 := ⟨_, rfl⟩
  have hs10_eq : s10 = (s9.writeReg64 (.gpr 30#5) (e.base + 40#64)).setPC cBase := by
    rw [hs10_def]; dsimp only [i9, Arm64.Program.evalInst, execInstWithSvc]
    have hpc_off : e.base + 36#64 + ((callImm (e.base + 36#64) cBase).signExtend 64 <<< 2) = cBase := hReach
    have hret_off : e.base + 36#64 + 4#64 = e.base + 40#64 := bv64_add_add e.base 36#64 4#64 40#64 rfl
    rw [hs9_pc, hpc_off, hret_off]
  have hs10_run : s10.status = .Running := by rw [hs10_eq]; exact hs9_run
  have hs10_pc : s10.pc = cBase := by rw [hs10_eq]; rfl
  have hs10_sp : s10.sp = s0.sp - 112#64 := by rw [hs10_eq]; exact hs9_sp

  have fr10 : Frame e s10.mem 12 := by rw [hs10_eq,hs9_eq];exact fr8
  refine ⟨s10,hs10_run,hs10_pc,hs10_sp,?_,?_,?_,?_,?_,?_,fr10.saved,fr10.perm,fr10.lazy,fr10.outside,?_⟩
  · rw [hs10_eq,hs9_eq,hs8_eq];exact (regs7 0 (by decide)).trans hx0_0
  · rw [hs10_eq,hs9_eq,hs8_eq];exact (regs7 1 (by decide)).trans hx1_0
  · rw [hs10_eq,hs9_eq];rfl
  · rw [hs10_eq];rfl
  · rw [hs10_eq,hs9_eq,hs8_eq];exact regs7 18 (by decide)
  · rw [hs10_eq,hs9_eq,hs8_eq];rfl
  intro f ev walk
  have hev0 : e.mkEvent i0 s0 = ⟨s0.pc, s0.sp, [⟨true, s0.sp - 112#64, 8⟩, ⟨true, s0.sp - 104#64, 8⟩], none⟩ := by
    rw [hMkEv]; dsimp only [mkEvent, lantern_get_total_active_balance.mkEvent, dataAccesses, evalAddrMode, State.readReg64, i0]
    rw [show s0.sp + -112#64 = s0.sp - 112#64 from by bv_omega, add8]
  have hev1 : e.mkEvent i1 s1 = ⟨s1.pc, s0.sp - 112#64, [], none⟩ := by
    rw [hMkEv]; dsimp only [mkEvent, lantern_get_total_active_balance.mkEvent, dataAccesses, i1]; rw [hs1_sp]
  have hev2 : e.mkEvent i2 s2 = ⟨s2.pc,s0.sp - 112#64,[⟨true,s0.sp - 96#64,8⟩,⟨true,s0.sp - 88#64,8⟩],none⟩ := by
    rw [hMkEv]
    dsimp only [mkEvent,lantern_get_total_active_balance.mkEvent,dataAccesses,evalAddrMode,State.readReg64,i2]
    rw [loc2,nxt2,hs2_sp]
  have hev3 : e.mkEvent i3 s3 = ⟨s3.pc,s0.sp - 112#64,[⟨true,s0.sp - 80#64,8⟩,⟨true,s0.sp - 72#64,8⟩],none⟩ := by
    rw [hMkEv]
    dsimp only [mkEvent,lantern_get_total_active_balance.mkEvent,dataAccesses,evalAddrMode,State.readReg64,i3]
    rw [loc3,nxt3,hs3_sp]
  have hev4 : e.mkEvent i4 s4 = ⟨s4.pc,s0.sp - 112#64,[⟨true,s0.sp - 64#64,8⟩,⟨true,s0.sp - 56#64,8⟩],none⟩ := by
    rw [hMkEv]
    dsimp only [mkEvent,lantern_get_total_active_balance.mkEvent,dataAccesses,evalAddrMode,State.readReg64,i4]
    rw [loc4,nxt4,hs4_sp]
  have hev5 : e.mkEvent i5 s5 = ⟨s5.pc,s0.sp - 112#64,[⟨true,s0.sp - 48#64,8⟩,⟨true,s0.sp - 40#64,8⟩],none⟩ := by
    rw [hMkEv]
    dsimp only [mkEvent,lantern_get_total_active_balance.mkEvent,dataAccesses,evalAddrMode,State.readReg64,i5]
    rw [loc5,nxt5,hs5_sp]
  have hev6 : e.mkEvent i6 s6 = ⟨s6.pc,s0.sp - 112#64,[⟨true,s0.sp - 32#64,8⟩,⟨true,s0.sp - 24#64,8⟩],none⟩ := by
    rw [hMkEv]
    dsimp only [mkEvent,lantern_get_total_active_balance.mkEvent,dataAccesses,evalAddrMode,State.readReg64,i6]
    rw [loc6,nxt6,hs6_sp]
  have hev7 : e.mkEvent i7 s7 = ⟨s7.pc,s0.sp - 112#64,[],none⟩ := by
    rw [hMkEv]
    dsimp only [mkEvent,lantern_get_total_active_balance.mkEvent,dataAccesses,evalAddrMode,State.readReg64,i7]
    rw [hs7_sp]
  have hev8 : e.mkEvent i8 s8 = ⟨s8.pc,s0.sp - 112#64,[],none⟩ := by
    rw [hMkEv]
    dsimp only [mkEvent,lantern_get_total_active_balance.mkEvent,dataAccesses,evalAddrMode,State.readReg64,i8]
    rw [hs8_sp]
  have hev9 : e.mkEvent i9 s9 = ⟨s9.pc,s0.sp - 112#64,[],some cBase⟩ := by
    rw [hMkEv]
    dsimp only [mkEvent,lantern_get_total_active_balance.mkEvent,dataAccesses,evalAddrMode,State.readReg64,i9]
    rw [hs9_sp,hs9_pc,hReach]

  have hw9 : DWalk e.prog e.mkEvent 0 s9 f (e.mkEvent i9 s9 :: ev) :=
    .step hs9_run hf9 (by simp [i9,isReturn]) (by rw [depthAfter_call 0 (by simp [i9,isCall]),← hs10_def];exact walk)
  have hw8 := dwalk_flat_step_state hs8_run hf8 rfl rfl hs9_def hw9
  have hw7 := dwalk_flat_step_state hs7_run hf7 rfl rfl hs8_def hw8
  have hw6 := dwalk_flat_step_state hs6_run hf6 rfl rfl hs7_def hw7
  have hw5 := dwalk_flat_step_state hs5_run hf5 rfl rfl hs6_def hw6
  have hw4 := dwalk_flat_step_state hs4_run hf4 rfl rfl hs5_def hw5
  have hw3 := dwalk_flat_step_state hs3_run hf3 rfl rfl hs4_def hw4
  have hw2 := dwalk_flat_step_state hs2_run hf2 rfl rfl hs3_def hw3
  have hw1 := dwalk_flat_step_state hs1_run hf1 rfl rfl hs2_def hw2
  have hw0 := dwalk_flat_step_state hadm.running hf0 rfl rfl hs1_def hw1
  rw [hev0,hev1,hev2,hev3,hev4,hev5,hev6,hev7,hev8,hev9,hpc0,hs1_pc,hs2_pc,hs3_pc,hs4_pc,hs5_pc,hs6_pc,hs7_pc,hs8_pc,hs9_pc] at hw0
  exact hw0

end Lantern.Proofs.ARM64.BuilderPaymentQuorum
