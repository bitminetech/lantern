import LanternProofs.ARM64.EarlierConsolidation.Setup

namespace Lantern.Proofs.ARM64.EarlierConsolidation

open Lantern.Proofs.ARM64.BalanceChurn (bv64_add_add bv64_sub32_add8 bv64_sub48_add16 bv64_sub48_add32 bv64_sub48_add8 bv64_sub48_add_j_toNat bv64_sub48_aligned bv64_sub_add_j bv64_sub_slot_disj canWrite_of_perm_eq codeLoaded_of_mem_eq dwalk_flat_step_state read64_write64 read64_write64_disjoint read8_write64_ne_of_forall readReg64_advancePC readReg64_setPC)
open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.EarlierConsolidation Lantern.Contract
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem


open BalanceCode

set_option maxHeartbeats 1800000 in
theorem beginCall {e : Contract.Env} {m : Lantern.Reference.Memory} {a : Args} {l : Site}
    (h : Layout e a l) (hadm : Valid e m a) : ∃ s, Pre e a l s := by
  have hText := h.text
  have hEntry := h.entry
  have hMkEv := h.events
  let cBase := l.target
  have hProg := h.code
  have call : CallReach (e.base + 20#64) l.target := h.call
  have hReach : e.base + 20#64 + ((callImm (e.base + 20#64) cBase).signExtend 64 <<< 2) = cBase := by
    unfold cBase; rw [call]; bv_omega
  have hfetchAt := caller_fetchAt hProg
  have hsp48 : 48 ≤ e.state.sp.toNat := Nat.le_trans (by decide : 48 ≤ 160) hadm.stackRoom
  have hspAligned_chk : checkRegSPAligned e.state .sp = true := by
    unfold checkRegSPAligned
    apply beq_iff_eq.mpr; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (15#64 : BitVec 64).toNat = 2 ^ 4 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, hadm.spAligned]; rfl
  have hsp48_aligned : ((e.state.sp - 48#64) &&& 15#64 == 0#64) = true :=
    bv64_sub48_aligned e.state.sp hsp48 hadm.spAligned
  have hstackBytes : e.stackBytes = 160 := hadm.stackBytes
  have hstackIn : ∀ j < 48, stack e (e.state.sp - 48#64 + BitVec.ofNat 64 j) := by
    intro j hj; unfold stack; rw [hstackBytes]
    rw [bv64_sub48_add_j_toNat e.state.sp hsp48 j hj]; omega
  let s0 := e.state
  have hpc0 : s0.pc = e.base := by simpa [hEntry] using hadm.pc
  have hx0_0 : s0.readReg64 (argReg 0) = addr a.state := by
    simpa [argsList,BalanceChurn.argsList,Lantern.Reference.BalanceChurn.argsList] using hadm.argRegs 0 (by simp [argsList,BalanceChurn.argsList,Lantern.Reference.BalanceChurn.argsList])
  have hx1_0 : s0.readReg64 (argReg 1) = addr a.config := by
    simpa [argsList,BalanceChurn.argsList,Lantern.Reference.BalanceChurn.argsList] using hadm.argRegs 1 (by simp [argsList,BalanceChurn.argsList,Lantern.Reference.BalanceChurn.argsList])

  have hx2_0 : s0.readReg64 (argReg 2) = addr a.scratch := hadm.argRegs 2 (by simp [argsList,BalanceChurn.argsList,Lantern.Reference.BalanceChurn.argsList])
  have hx3_0 : s0.readReg64 (argReg 3) = addr a.out := hadm.argRegs 3 (by simp [argsList,BalanceChurn.argsList,Lantern.Reference.BalanceChurn.argsList])
  -- Step 0: stp x29, x30, [sp, #-48]!
  have hf0 : e.prog.fetchMem s0.mem s0.pc = some i0 := by
    rw [hpc0, ← BitVec.add_zero e.base]; exact hfetchAt ⟨0, by decide⟩ s0.mem (hProg ▸ hadm.loaded) i0 (dec0 _ _)
  have hcw0_a : s0.mem.canWrite (s0.sp - 48#64) 8 = true :=
    canWrite8_of_canWrite1 s0.mem (s0.sp - 48#64) fun j hj => by
      have ha : s0.sp - 48#64 + BitVec.ofNat 64 j = s0.sp - 48#64 + BitVec.ofNat 64 (0 + j) := by simp
      rw [ha]; exact (hadm.stackPerm _ (hstackIn (0 + j) (by omega))).2
  have hcw0_b : s0.mem.canWrite (s0.sp - 40#64) 8 = true :=
    canWrite8_of_canWrite1 s0.mem (s0.sp - 40#64) fun j hj => by
      have ha : s0.sp - 40#64 + BitVec.ofNat 64 j = s0.sp - 48#64 + BitVec.ofNat 64 (8 + j) := bv64_sub_add_j s0.sp 48 40 8 j rfl
      rw [ha]; exact (hadm.stackPerm _ (hstackIn (8 + j) (by omega))).2
  obtain ⟨s1, hs1_def⟩ : ∃ s1, s1 = e.prog.evalInst i0 s0 := ⟨_, rfl⟩
  have hs1_eq : s1 = (((s0.setMem ((s0.mem.write64 (s0.sp - 48#64) (s0.readReg64 (argReg 29))).write64
      (s0.sp - 40#64) (s0.readReg64 (argReg 30)))).writeReg64 .sp (s0.sp - 48#64)).advancePC) := by
    rw [hs1_def]; dsimp only [Arm64.Program.evalInst, execInstWithSvc, i0, execStp]
    have hspA : checkAddrSPAligned s0 (.PreIndex .sp (-48#64)) = true := hspAligned_chk
    have hea : evalAddrMode s0 (.PreIndex .sp (-48#64)) = (s0.sp - 48#64, some (.sp, s0.sp - 48#64)) := by
      dsimp only [evalAddrMode, State.readReg64]; rw [show s0.sp + -48#64 = s0.sp - 48#64 from by bv_omega]
    simp only [hspA, hea, Bool.not_true, Bool.false_eq_true, ↓reduceIte, MemWidth.bytes,
      bv64_sub48_add8, hcw0_a, hcw0_b, Arm64.Memory.writeSized]
    rfl
  have hs1_run : s1.status = .Running := by rw [hs1_eq]; exact hadm.running
  have hs1_pc : s1.pc = e.base + 4#64 := by rw [hs1_eq]; simp [State.advancePC, State.writeReg64, State.setMem, hpc0]
  have hs1_sp : s1.sp = s0.sp - 48#64 := by rw [hs1_eq]; rfl
  have hs1_mem_eq : s1.mem = (s0.mem.write64 (s0.sp - 48#64) (s0.readReg64 (argReg 29))).write64
      (s0.sp - 40#64) (s0.readReg64 (argReg 30)) := by rw [hs1_eq]; rfl
  have hs1_perm : ∀ p, s1.mem.perm p = s0.mem.perm p := by
    intro p; rw [hs1_mem_eq, perm_write64, perm_write64]
  have hs1_lazy : ∀ p, s0.mem.isLazyFree p = false → s1.mem.isLazyFree p = false := by
    intro p hp; rw [hs1_mem_eq]; exact isLazyFree_write64_false _ _ _ _ (isLazyFree_write64_false _ _ _ _ hp)
  have hs1_mem_outside : ∀ p, ¬stack e p → s1.mem.read8 p = s0.mem.read8 p := by
    intro p hp
    have hne1 : ∀ k < 8, p ≠ s0.sp - 48#64 + BitVec.ofNat 64 k := by
      intro k hk heq; exact hp (by rw [heq]; exact hstackIn k (by omega))
    have hne2 : ∀ k < 8, p ≠ s0.sp - 40#64 + BitVec.ofNat 64 k := by
      intro k hk heq; exact hp (by
        have ha : s0.sp - 40#64 + BitVec.ofNat 64 k = s0.sp - 48#64 + BitVec.ofNat 64 (8 + k) := bv64_sub_add_j s0.sp 48 40 8 k rfl
        rw [heq, ha]; exact hstackIn (8 + k) (by omega))
    rw [hs1_mem_eq, read8_write64_ne_of_forall _ _ _ _ hne2, read8_write64_ne_of_forall _ _ _ _ hne1]
  have hs1_load : e.prog.CodeLoaded s1.mem := by
    refine codeLoaded_of_mem_eq hadm.loaded (fun i hi => ?_) hs1_perm hs1_lazy
    apply hs1_mem_outside
    have himg : image e (e.prog.base + BitVec.ofNat 64 i) := by
      have hb : e.prog.base = e.base := by rw [hProg]; rfl
      have hlen : e.prog.code.length = 4 * count := by rw [hProg, ofWords_code_length]; rfl
      unfold image Within; rw [hb]
      have htoNat : (e.base + BitVec.ofNat 64 i).toNat = e.base.toNat + i := by
        have hpl := hadm.placed; rw [hText] at hpl
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
          Nat.mod_eq_of_lt (by rw [hlen] at hi; omega)]
      rw [htoNat, hText]; rw [hlen] at hi; omega
    exact fun hst => (hadm.stackApart _ hst).1 himg
  -- Step 1: mov x29, sp
  have hf1 : e.prog.fetchMem s1.mem s1.pc = some i1 := by
    rw [hs1_pc]; exact hfetchAt ⟨1, by decide⟩ s1.mem (hProg ▸ hs1_load) i1 (dec1 _ _)
  obtain ⟨s2, hs2_def⟩ : ∃ s2, s2 = e.prog.evalInst i1 s1 := ⟨_, rfl⟩
  have hs2_eq : s2 = (s1.writeReg64 (.gpr 29#5) s1.sp).advancePC := by
    rw [hs2_def]; dsimp only [Arm64.Program.evalInst, execInstWithSvc, i1, execAddSubImm]
    simp [State.readReg, State.readReg64, evalAddSub, addWithCarry64_false_res, State.writeReg]
  have hs2_run : s2.status = .Running := by rw [hs2_eq]; exact hs1_run
  have hs2_pc : s2.pc = e.base + 8#64 := by
    rw [hs2_eq]; simp only [State.advancePC, State.writeReg64, hs1_pc]; exact bv64_add_add e.base 4#64 4#64 8#64 rfl
  have hs2_sp : s2.sp = s0.sp - 48#64 := by rw [hs2_eq]; exact hs1_sp
  have hs2_mem : s2.mem = s1.mem := by rw [hs2_eq]; rfl
  -- Step 2: stp x1, x2, [sp, #16]
  have hf2 : e.prog.fetchMem s2.mem s2.pc = some i2 := by
    rw [hs2_pc]; exact hfetchAt ⟨2, by decide⟩ s2.mem (hProg ▸ (hs2_mem ▸ hs1_load)) i2 (dec2 _ _)
  have hs2_sp_aligned : checkAddrSPAligned s2 (.Offset .sp 16#64) = true := by
    unfold checkAddrSPAligned AddrMode.baseReg; change s2.spAligned = true
    unfold Arm64.State.spAligned; rw [hs2_sp]; exact hsp48_aligned
  have hcw2_a : s2.mem.canWrite (s0.sp - 32#64) 8 = true := by
    rw [hs2_mem, canWrite_of_perm_eq hs1_perm]
    exact canWrite8_of_canWrite1 s0.mem (s0.sp - 32#64) fun j hj => by
      have ha : s0.sp - 32#64 + BitVec.ofNat 64 j = s0.sp - 48#64 + BitVec.ofNat 64 (16 + j) := bv64_sub_add_j s0.sp 48 32 16 j rfl
      rw [ha]; exact (hadm.stackPerm _ (hstackIn (16 + j) (by omega))).2
  have hcw2_b : s2.mem.canWrite (s0.sp - 24#64) 8 = true := by
    rw [hs2_mem, canWrite_of_perm_eq hs1_perm]
    exact canWrite8_of_canWrite1 s0.mem (s0.sp - 24#64) fun j hj => by
      have ha : s0.sp - 24#64 + BitVec.ofNat 64 j = s0.sp - 48#64 + BitVec.ofNat 64 (24 + j) := bv64_sub_add_j s0.sp 48 24 24 j rfl
      rw [ha]; exact (hadm.stackPerm _ (hstackIn (24 + j) (by omega))).2
  have hs2_x0 : s2.readReg64 (argReg 0) = addr a.state := by
    rw [hs2_eq, readReg64_advancePC]
    change (s1.writeReg64 (.gpr 29#5) s1.sp).readReg64 (.gpr 0#5) = _
    rw [writeReg64_readReg64_diff _ 29#5 0#5 _ (by decide), hs1_eq, readReg64_advancePC]
    simpa [State.setMem, State.writeReg64, State.writeReg, State.readReg64, argReg] using hx0_0
  have hs2_x1 : s2.readReg64 (argReg 1) = addr a.config := by
    rw [hs2_eq, readReg64_advancePC]
    change (s1.writeReg64 (.gpr 29#5) s1.sp).readReg64 (.gpr 1#5) = _
    rw [writeReg64_readReg64_diff _ 29#5 1#5 _ (by decide), hs1_eq, readReg64_advancePC]
    simpa [State.setMem, State.writeReg64, State.writeReg, State.readReg64, argReg] using hx1_0
  have hs2_x2 : s2.readReg64 (argReg 2) = addr a.scratch := by
    rw [hs2_eq, readReg64_advancePC]
    change (s1.writeReg64 (.gpr 29#5) s1.sp).readReg64 (.gpr 2#5) = _
    rw [writeReg64_readReg64_diff _ 29#5 2#5 _ (by decide), hs1_eq, readReg64_advancePC]
    simpa [State.setMem, State.writeReg64, State.writeReg, State.readReg64, argReg] using hx2_0
  have hs2_x3 : s2.readReg64 (argReg 3) = addr a.out := by
    rw [hs2_eq, readReg64_advancePC]
    change (s1.writeReg64 (.gpr 29#5) s1.sp).readReg64 (.gpr 3#5) = _
    rw [writeReg64_readReg64_diff _ 29#5 3#5 _ (by decide), hs1_eq, readReg64_advancePC]
    simpa [State.setMem, State.writeReg64, State.writeReg, State.readReg64, argReg] using hx3_0
  obtain ⟨s3, hs3_def⟩ : ∃ s3, s3 = e.prog.evalInst i2 s2 := ⟨_, rfl⟩
  have hs3_eq : s3 = (s2.setMem ((s2.mem.write64 (s0.sp - 32#64) (addr a.state)).write64
      (s0.sp - 24#64) (addr a.config))).advancePC := by
    rw [hs3_def]; dsimp only [Arm64.Program.evalInst, execInstWithSvc, i2, execStp]
    have hea : evalAddrMode s2 (.Offset .sp 16#64) = (s0.sp - 32#64, none) := by
      simp only [evalAddrMode, State.readReg64, hs2_sp, bv64_sub48_add16]
    have hx1' : s2.readReg64 (.gpr 1#5) = addr a.config := hs2_x1
    have hx0' : s2.readReg64 (.gpr 0#5) = addr a.state := hs2_x0
    simp only [hs2_sp_aligned, hea, Bool.not_true, Bool.false_eq_true, ↓reduceIte, MemWidth.bytes,
      bv64_sub32_add8, hx0', hx1', hcw2_a, hcw2_b, Arm64.Memory.writeSized]
    rfl
  have hs3_run : s3.status = .Running := by rw [hs3_eq]; exact hs2_run
  have hs3_pc : s3.pc = e.base + 12#64 := by
    rw [hs3_eq]; simp only [State.advancePC, State.setMem, hs2_pc]; exact bv64_add_add e.base 8#64 4#64 12#64 rfl
  have hs3_sp : s3.sp = s0.sp - 48#64 := by rw [hs3_eq]; exact hs2_sp
  have hs3_mem_eq : s3.mem = (s2.mem.write64 (s0.sp - 32#64) (addr a.state)).write64
      (s0.sp - 24#64) (addr a.config) := by rw [hs3_eq]; rfl
  have hs3_perm : ∀ p, s3.mem.perm p = s0.mem.perm p := by
    intro p; rw [hs3_mem_eq, perm_write64, perm_write64, hs2_mem, hs1_perm]
  have hs3_lazy : ∀ p, s0.mem.isLazyFree p = false → s3.mem.isLazyFree p = false := by
    intro p hp; rw [hs3_mem_eq]
    exact isLazyFree_write64_false _ _ _ _ (isLazyFree_write64_false _ _ _ _ (hs2_mem ▸ hs1_lazy p hp))
  have hs3_mem_outside : ∀ p, ¬stack e p → s3.mem.read8 p = s0.mem.read8 p := by
    intro p hp
    have hne1 : ∀ k < 8, p ≠ s0.sp - 32#64 + BitVec.ofNat 64 k := by
      intro k hk heq; exact hp (by
        have ha : s0.sp - 32#64 + BitVec.ofNat 64 k = s0.sp - 48#64 + BitVec.ofNat 64 (16 + k) := bv64_sub_add_j s0.sp 48 32 16 k rfl
        rw [heq, ha]; exact hstackIn (16 + k) (by omega))
    have hne2 : ∀ k < 8, p ≠ s0.sp - 24#64 + BitVec.ofNat 64 k := by
      intro k hk heq; exact hp (by
        have ha : s0.sp - 24#64 + BitVec.ofNat 64 k = s0.sp - 48#64 + BitVec.ofNat 64 (24 + k) := bv64_sub_add_j s0.sp 48 24 24 k rfl
        rw [heq, ha]; exact hstackIn (24 + k) (by omega))
    rw [hs3_mem_eq, read8_write64_ne_of_forall _ _ _ _ hne2,
      read8_write64_ne_of_forall _ _ _ _ hne1, hs2_mem, hs1_mem_outside p hp]
  have hs3_load : e.prog.CodeLoaded s3.mem := by
    refine codeLoaded_of_mem_eq hadm.loaded (fun i hi => ?_) hs3_perm hs3_lazy
    apply hs3_mem_outside
    have himg : image e (e.prog.base + BitVec.ofNat 64 i) := by
      have hb : e.prog.base = e.base := by rw [hProg]; rfl
      have hlen : e.prog.code.length = 4 * count := by rw [hProg, ofWords_code_length]; rfl
      unfold image Within; rw [hb]
      have htoNat : (e.base + BitVec.ofNat 64 i).toNat = e.base.toNat + i := by
        have hpl := hadm.placed; rw [hText] at hpl
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
          Nat.mod_eq_of_lt (by rw [hlen] at hi; omega)]
      rw [htoNat, hText]; rw [hlen] at hi; omega
    exact fun hst => (hadm.stackApart _ hst).1 himg

  have hf3 : e.prog.fetchMem s3.mem s3.pc = some i3 := by
    rw [hs3_pc]; exact hfetchAt ⟨3,by decide⟩ s3.mem (hProg ▸ hs3_load) i3 (dec3 _ _)
  have can3 : s3.mem.canWrite (s0.sp - 16#64) 8 = true := by
    rw [canWrite_of_perm_eq hs3_perm]
    exact canWrite8_of_canWrite1 s0.mem _ fun j hj => by
      rw [bv64_sub_add_j s0.sp 48 16 32 j rfl]
      exact (hadm.stackPerm _ (hstackIn (32 + j) (by omega))).2
  obtain ⟨s4,hs4_def⟩ : ∃ s4, s4 = e.prog.evalInst i3 s3 := ⟨_,rfl⟩
  have hs4_eq : s4 = (s3.setMem (s3.mem.write64 (s0.sp - 16#64) (addr a.out))).advancePC := by
    have ha : checkAddrSPAligned s3 (.Offset .sp 32#64) = true := by
      change s3.spAligned = true
      unfold Arm64.State.spAligned; rw [hs3_sp]; exact hsp48_aligned
    have ea : evalAddrMode s3 (.Offset .sp 32#64) = (s0.sp - 16#64, none) := by
      simp only [evalAddrMode,State.readReg64,hs3_sp,bv64_sub48_add32]
    have reg : s3.readReg64 (.gpr 3#5) = addr a.out := by rw [hs3_eq]; exact hs2_x3
    rw [hs4_def]
    simp only [Arm64.Program.evalInst,execInstWithSvc,execStr,ha,ea,reg,can3,MemWidth.bytes,
      Arm64.Memory.writeSized,Bool.not_true,Bool.false_eq_true,↓reduceIte]
  have hs4_run : s4.status = .Running := by rw [hs4_eq]; exact hs3_run
  have hs4_pc : s4.pc = e.base + 16#64 := by
    rw [hs4_eq]; simp only [State.advancePC,State.setMem,hs3_pc]; exact bv64_add_add e.base _ _ _ rfl
  have hs4_sp : s4.sp = s0.sp - 48#64 := by rw [hs4_eq]; exact hs3_sp
  have hs4_mem : s4.mem = s3.mem.write64 (s0.sp - 16#64) (addr a.out) := by rw [hs4_eq]; rfl
  have hs4_perm : ∀ p, s4.mem.perm p = s0.mem.perm p := by
    intro p; rw [hs4_mem,perm_write64,hs3_perm]
  have hs4_lazy : ∀ p, s0.mem.isLazyFree p = false → s4.mem.isLazyFree p = false := by
    intro p hp; rw [hs4_mem]; exact isLazyFree_write64_false _ _ _ _ (hs3_lazy _ hp)
  have hs4_mem_outside : ∀ p, ¬stack e p → s4.mem.read8 p = s0.mem.read8 p := by
    intro p hp
    rw [hs4_mem,read8_write64_ne_of_forall,hs3_mem_outside p hp]
    intro j hj eq
    apply hp
    rw [eq,bv64_sub_add_j s0.sp 48 16 32 j rfl]
    exact hstackIn _ (by omega)
  have hs4_load : e.prog.CodeLoaded s4.mem := by
    refine codeLoaded_of_mem_eq hadm.loaded (fun i hi => ?_) hs4_perm hs4_lazy
    apply hs4_mem_outside
    have himg : image e (e.prog.base + BitVec.ofNat 64 i) := by
      have hb : e.prog.base = e.base := by rw [hProg]; rfl
      have hlen : e.prog.code.length = 4 * count := by rw [hProg, ofWords_code_length]; rfl
      unfold image Within; rw [hb]
      have htoNat : (e.base + BitVec.ofNat 64 i).toNat = e.base.toNat + i := by
        have hpl := hadm.placed; rw [hText] at hpl
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
          Nat.mod_eq_of_lt (by rw [hlen] at hi; omega)]
      rw [htoNat, hText]; rw [hlen] at hi; omega
    exact fun hst => (hadm.stackApart _ hst).1 himg
  have hf4 : e.prog.fetchMem s4.mem s4.pc = some i4 := by
    rw [hs4_pc]; exact hfetchAt ⟨4, by decide⟩ s4.mem (hProg ▸ hs4_load) i4 (dec4 _ _)
  obtain ⟨s5, hs5_def⟩ : ∃ s5, s5 = e.prog.evalInst i4 s4 := ⟨_, rfl⟩
  have hs5_eq : s5 = (s4.writeReg64 (.gpr 3#5) (s0.sp - 8#64)).advancePC := by
    rw [hs5_def]; dsimp only [Arm64.Program.evalInst, execInstWithSvc, i4, execAddSubImm]
    have hadd : s4.sp + 40#64 = s0.sp - 8#64 := by rw [hs4_sp]; bv_omega
    simp [State.readReg, State.readReg64, evalAddSub, addWithCarry64_false_res,
      State.writeReg, State.writeReg64, State.advancePC,
      show BitVec.zeroExtend 64 (40#12 : BitVec 12) = 40#64 from rfl, hadd]
  have hs5_run : s5.status = .Running := by rw [hs5_eq]; exact hs4_run
  have hs5_pc : s5.pc = e.base + 20#64 := by
    rw [hs5_eq]; simp only [State.advancePC, State.writeReg64, hs4_pc]; exact bv64_add_add e.base 16#64 4#64 20#64 rfl
  have hs5_sp : s5.sp = s0.sp - 48#64 := by rw [hs5_eq]; exact hs4_sp
  have hs5_mem : s5.mem = s4.mem := by rw [hs5_eq]; rfl
  have hs5_load : e.prog.CodeLoaded s5.mem := hs5_mem ▸ hs4_load
  -- Step 5: bl cBase
  let i5 : Arm64.Instr := .bl ((callImm (e.base + 20#64) cBase).signExtend 64 <<< 2)
  have hf5 : e.prog.fetchMem s5.mem s5.pc = some i5 := by
    rw [hs5_pc]
    exact hfetchAt ⟨5, by decide⟩ s5.mem (hProg ▸ hs5_load) _ (dec5 _ _)
  obtain ⟨s6, hs6_def⟩ : ∃ s6, s6 = e.prog.evalInst i5 s5 := ⟨_, rfl⟩
  have hs6_eq : s6 = (s5.writeReg64 (.gpr 30#5) (e.base + 24#64)).setPC cBase := by
    rw [hs6_def]; dsimp only [i5, Arm64.Program.evalInst, execInstWithSvc]
    have hpc_off : e.base + 20#64 + ((callImm (e.base + 20#64) cBase).signExtend 64 <<< 2) = cBase := hReach
    have hret_off : e.base + 20#64 + 4#64 = e.base + 24#64 := bv64_add_add e.base 20#64 4#64 24#64 rfl
    rw [hs5_pc, hpc_off, hret_off]
  have hs6_run : s6.status = .Running := by rw [hs6_eq]; exact hs5_run
  have hs6_pc : s6.pc = cBase := by rw [hs6_eq]; rfl
  have hs6_sp : s6.sp = s0.sp - 48#64 := by rw [hs6_eq]; exact hs5_sp
  have hs6_mem : s6.mem = s4.mem := by rw [hs6_eq]; exact hs5_mem

  have hx0 : s6.readReg64 (argReg 0) = addr a.state := by
    rw [hs6_eq,readReg64_setPC,hs5_eq,hs4_eq,hs3_eq]; exact hs2_x0
  have hx1 : s6.readReg64 (argReg 1) = addr a.config := by
    rw [hs6_eq,readReg64_setPC,hs5_eq,hs4_eq,hs3_eq]; exact hs2_x1
  have hx2 : s6.readReg64 (argReg 2) = addr a.scratch := by
    rw [hs6_eq,readReg64_setPC,hs5_eq,hs4_eq,hs3_eq]; exact hs2_x2
  have hx3 : s6.readReg64 (argReg 3) = s0.sp - 8#64 := by
    rw [hs6_eq,readReg64_setPC,hs5_eq]; rfl
  have hx30 : s6.readReg64 (argReg 30) = e.base + 24#64 := by
    rw [hs6_eq]; rfl
  have rest : ∀ i, 4 ≤ i → i ≤ 28 → s6.readReg64 (argReg i) = s0.readReg64 (argReg i) := by
    intro i hi hu
    have hlt : (BitVec.ofNat 5 i).toNat = i := Nat.mod_eq_of_lt (by omega)
    have ne (j : BitVec 5) (hj : j.toNat < 4 ∨ 28 < j.toNat) : BitVec.ofNat 5 i ≠ j :=
      fun eq => by rw [eq] at hlt; omega
    rw [hs6_eq,readReg64_setPC]
    unfold argReg
    rw [writeReg64_readReg64_diff _ _ _ _ (ne 30#5 (by decide)),hs5_eq,readReg64_advancePC,
      writeReg64_readReg64_diff _ _ _ _ (ne 3#5 (by decide)),hs4_eq,readReg64_advancePC,
      hs3_eq]
    change s2.readReg64 (.gpr (BitVec.ofNat 5 i)) = s0.readReg64 (.gpr (BitVec.ofNat 5 i))
    rw [hs2_eq,readReg64_advancePC,writeReg64_readReg64_diff _ _ _ _ (ne 29#5 (by decide)),hs1_eq]
    rfl
  have hfc_read_x29 : s6.mem.read64 (s0.sp - 48#64) = s0.readReg64 (argReg 29) := by
    rw [hs6_mem,hs4_mem,hs3_mem_eq,hs2_mem,hs1_mem_eq]
    rw [read64_write64_disjoint _ _ _ _ (bv64_sub_slot_disj s0.sp hsp48 48 16 (by omega) (by omega) (by omega) (by omega) (by omega)),
        read64_write64_disjoint _ _ _ _ (bv64_sub_slot_disj s0.sp hsp48 48 24 (by omega) (by omega) (by omega) (by omega) (by omega)),
        read64_write64_disjoint _ _ _ _ (bv64_sub_slot_disj s0.sp hsp48 48 32 (by omega) (by omega) (by omega) (by omega) (by omega)),
        read64_write64_disjoint _ _ _ _ (bv64_sub_slot_disj s0.sp hsp48 48 40 (by omega) (by omega) (by omega) (by omega) (by omega)),
        read64_write64]
  have hfc_read_x30 : s6.mem.read64 (s0.sp - 40#64) = s0.readReg64 (argReg 30) := by
    rw [hs6_mem,hs4_mem,hs3_mem_eq,hs2_mem,hs1_mem_eq]
    rw [read64_write64_disjoint _ _ _ _ (bv64_sub_slot_disj s0.sp hsp48 40 16 (by omega) (by omega) (by omega) (by omega) (by omega)),
        read64_write64_disjoint _ _ _ _ (bv64_sub_slot_disj s0.sp hsp48 40 24 (by omega) (by omega) (by omega) (by omega) (by omega)),
        read64_write64_disjoint _ _ _ _ (bv64_sub_slot_disj s0.sp hsp48 40 32 (by omega) (by omega) (by omega) (by omega) (by omega)),
        read64_write64]
  have hfc_read_cfg : s6.mem.read64 (s0.sp - 24#64) = addr a.config := by
    rw [hs6_mem,hs4_mem,hs3_mem_eq]
    rw [read64_write64_disjoint _ _ _ _ (bv64_sub_slot_disj s0.sp hsp48 24 16 (by omega) (by omega) (by omega) (by omega) (by omega)),
        read64_write64]
  have hfc_read_out : s6.mem.read64 (s0.sp - 16#64) = addr a.out := by
    rw [hs6_mem,hs4_mem,hs3_mem_eq]
    rw [read64_write64]
  refine ⟨s6,hs6_run,hs6_pc,hs6_sp,hx0,hx1,hx2,hx3,hx30,rest,
    ⟨hfc_read_x29,hfc_read_x30,hfc_read_cfg,hfc_read_out⟩,by rw [hs6_mem]; exact hs4_perm,
    by rw [hs6_mem]; exact hs4_lazy,by rw [hs6_mem]; exact hs4_mem_outside,?_⟩
  intro f ev walk
  have hev0 : e.mkEvent i0 s0 = ⟨s0.pc, s0.sp, [⟨true, s0.sp - 48#64, 8⟩, ⟨true, s0.sp - 40#64, 8⟩], none⟩ := by
    rw [hMkEv]; dsimp only [mkEvent, lantern_get_total_active_balance.mkEvent, dataAccesses, evalAddrMode, State.readReg64, i0]
    rw [show s0.sp + -48#64 = s0.sp - 48#64 from by bv_omega, bv64_sub48_add8]
  have hev1 : e.mkEvent i1 s1 = ⟨s1.pc, s0.sp - 48#64, [], none⟩ := by
    rw [hMkEv]; dsimp only [mkEvent, lantern_get_total_active_balance.mkEvent, dataAccesses, i1]; rw [hs1_sp]
  have hev2 : e.mkEvent i2 s2 = ⟨s2.pc, s0.sp - 48#64, [⟨true, s0.sp - 32#64, 8⟩, ⟨true, s0.sp - 24#64, 8⟩], none⟩ := by
    rw [hMkEv]; dsimp only [mkEvent, lantern_get_total_active_balance.mkEvent, dataAccesses, evalAddrMode, State.readReg64, i2]
    rw [hs2_sp, bv64_sub48_add16, bv64_sub32_add8]
  have hev3 : e.mkEvent i3 s3 = ⟨s3.pc, s0.sp - 48#64, [⟨true,s0.sp - 16#64,8⟩], none⟩ := by
    rw [hMkEv]; dsimp only [mkEvent, lantern_get_total_active_balance.mkEvent, dataAccesses,evalAddrMode,State.readReg64,i3]; rw [hs3_sp,bv64_sub48_add32]

  have hev4 : e.mkEvent i4 s4 = ⟨s4.pc,s0.sp - 48#64,[],none⟩ := by
    rw [hMkEv]; dsimp only [mkEvent,lantern_get_total_active_balance.mkEvent,dataAccesses,i4]; rw [hs4_sp]
  have hev5 : e.mkEvent i5 s5 = ⟨s5.pc,s0.sp - 48#64,[],some cBase⟩ := by
    rw [hMkEv]; dsimp only [mkEvent,lantern_get_total_active_balance.mkEvent,dataAccesses,i5]
    rw [hs5_sp, hs5_pc, hReach]
  have hw5 : DWalk e.prog e.mkEvent 0 s5 f (e.mkEvent i5 s5 :: ev) :=
    .step hs5_run hf5 (by simp [i5,isReturn]) (by rw [depthAfter_call 0 (by simp [i5,isCall]), ← hs6_def]; exact walk)
  have hw4 := dwalk_flat_step_state hs4_run hf4 rfl rfl hs5_def hw5
  have hw3 := dwalk_flat_step_state hs3_run hf3 rfl rfl hs4_def hw4
  have hw2 := dwalk_flat_step_state hs2_run hf2 rfl rfl hs3_def hw3
  have hw1 := dwalk_flat_step_state hs1_run hf1 rfl rfl hs2_def hw2
  have hw0 := dwalk_flat_step_state hadm.running hf0 rfl rfl hs1_def hw1

  rw [hev0,hev1,hev2,hev3,hev4,hev5,hpc0,hs1_pc,hs2_pc,hs3_pc,hs4_pc,hs5_pc] at hw0
  exact hw0



end Lantern.Proofs.ARM64.EarlierConsolidation
