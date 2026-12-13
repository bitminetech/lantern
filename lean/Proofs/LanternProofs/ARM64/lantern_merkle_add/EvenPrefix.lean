import LanternProofs.ARM64.lantern_merkle_add.Prologue
import LanternProofs.ARM64.lantern_merkle_add.Epilogue

/-! An even carry loads the selected branch and sets up the physical SHA call. -/
noncomputable section
namespace Lantern.Proofs.ARM64.lantern_merkle_add

open Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.MerkleAdd
open Lantern.Contract
open Lantern.Proofs.ARM64.Contract
open Lantern.Proofs.ARM64.Helpers
open Lantern.Proofs.ARM64.Helpers.Mem

private theorem bv_addr_tree_level (tree level : Nat) (hl : level < 40) (hf : Fits tree TREE_BYTES) :
    (addr tree + 8#64) + (BitVec.ofNat 64 level <<< 5) = addr (tree + 8 + 32 * level) := by
  unfold Fits TREE_BYTES MERKLE_DEPTH at hf
  apply BitVec.eq_of_toNat_eq
  have hshift : (BitVec.ofNat 64 level <<< 5).toNat = 32 * level := by
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : level < 2 ^ 64),
      Nat.shiftLeft_eq]
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  rw [BitVec.toNat_add, addr_add_nat_toNat tree 8 (by omega), hshift,
    Nat.mod_eq_of_lt (by omega), addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

private theorem exec_addSubShift_lsl5 (rd rn rm : Arm64.Reg) (s : Arm64.State) :
    Arm64.execInstWithSvc (Arm64.evalSvc Arm64.noSyscalls) (.addSubShift .W64 .ADD rd rn rm .LSL 5) s =
      (s.writeReg64 rd (s.readReg64 rn + (s.readReg64 rm <<< 5))).advancePC := by
  simp [Arm64.execInstWithSvc, Arm64.execAddSubShift, Arm64.evalAddSub, addWithCarry64_false_res,
    Arm64.shiftVal, Arm64.shift64, Arm64.State.writeReg, Arm64.State.readReg]

private theorem exec_tbz_w32_nz_bit0 (rt : BitVec 5) (off : BitVec 64) (s : Arm64.State) :
    Arm64.execInstWithSvc (Arm64.evalSvc Arm64.noSyscalls) (.tbz .W32 true (.gpr rt) 0 off) s =
      if (s.readReg64 (.gpr rt)).getLsbD 0 then s.setPC (s.pc + off) else s.advancePC := by
  simp [Arm64.execInstWithSvc]

private theorem getLsbD_ofNat_0 (n : Nat) :
    (BitVec.ofNat 64 n).getLsbD 0 = decide (n % 2 = 1) := by
  simp [BitVec.getLsbD, Nat.testBit_zero]

private theorem bv_sub208_add96 (sp : BitVec 64) : (sp - 208#64) + 96#64 = sp - 112#64 := by bv_omega

private def i17 : Arm64.Instr := .tbz .W32 true (.gpr 20#5) 0 0x5c#64
private def i18 : Arm64.Instr := .addSubImm .W64 .ADD (.gpr 9#5) .sp 0x60#12 false
private def i19 : Arm64.Instr := .addSubImm .W64 .ADD (.gpr 10#5) (.gpr 19#5) 8#12 false
private def i20 : Arm64.Instr := .addSubShift .W64 .ADD (.gpr 10#5) (.gpr 10#5) (.gpr 21#5) .LSL 5
private def i21 : Arm64.Instr := .ldp .W64 false (.gpr 16#5) (.gpr 17#5) (.Offset (.gpr 10#5) 0#64)
private def i22 : Arm64.Instr := .stp .W64 (.gpr 16#5) (.gpr 17#5) (.Offset (.gpr 9#5) 0#64)
private def i23 : Arm64.Instr := .ldp .W64 false (.gpr 16#5) (.gpr 17#5) (.Offset (.gpr 10#5) 16#64)
private def i24 : Arm64.Instr := .stp .W64 (.gpr 16#5) (.gpr 17#5) (.Offset (.gpr 9#5) 16#64)

def preHashEvents (base sp0 : BitVec 64) (a : Args) (level : Nat) : List Event :=
  let sp1 := sp0 - 208#64
  [evNoMem base 19 sp1, evNoMem base 20 sp1, evNoMem base 21 sp1, evNoMem base 22 sp1] ++
    copy32Events base sp0 (addr (sp0.toNat - 112)) (addr (a.tree + 8 + 32 * level)) 23

set_option maxHeartbeats 650000 in
theorem runPreHash
    (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (branch : Vector Root MERKLE_DEPTH) (size level rem : Nat) (node : Root) (s17 : Arm64.State)
    (layout : HasLinkedCode e) (hent : entry m a)
    (hadm : Admissible (argsList a) 768 (spec.readable m a) (spec.writable m a) e m)
    (hl : LoopInv e m a branch size level rem node s17)
    (hlevel : level < MERKLE_DEPTH) (heven : size % 2 = 0) :
    ∃ f, DWalkSeg e.prog e.mkEvent 0 0 s17 f (preHashEvents (caller e) e.state.sp a level) ∧
      f.status = .Running ∧ f.pc = caller e + 108#64 ∧
      f.sp = e.state.sp - 208#64 ∧
      (∀ r : BitVec 5, r ≠ 9#5 → r ≠ 10#5 → r ≠ 16#5 → r ≠ 17#5 →
        f.readReg64 (.gpr r) = s17.readReg64 (.gpr r)) ∧
      (∀ p, f.mem.perm p = s17.mem.perm p ∧ (s17.mem.isLazyFree p = false → f.mem.isLazyFree p = false)) ∧
      (∀ p, ¬Within (e.state.sp.toNat - 112) 32 p → f.mem.cells p = s17.mem.cells p) ∧
      HoldsRoot (fun p => f.mem.read8 p) (e.state.sp.toNat - 112) branch[level] ∧
      e.prog.CodeLoaded f.mem ∧ (shortProg e).CodeLoaded f.mem ∧
      (Crypto.ARM64.Imported.program (lantern_sha256_short.shaAddress e)).CodeLoaded f.mem := by
  have hlevel40 : level < 40 := hlevel
  let sp0 := e.state.sp
  have hspEq : e.state.sp = sp0 := rfl
  have hsb := hadm.stackBytes
  have hroom : 768 ≤ sp0.toNat := hadm.stackRoom
  have hplaced := hadm.placed
  have htree_fit : Fits a.tree TREE_BYTES := hent.2.1
  have htree_nat : a.tree + 1288 ≤ 2 ^ 64 := by unfold Fits TREE_BYTES MERKLE_DEPTH at htree_fit; exact htree_fit
  have hstkNotImg : ∀ p, stack e p → ¬image e p := fun p hp => (hadm.stackApart p hp).1
  -- i17: tbnz w20, #0, +0x44 (not taken)
  have hf17 : e.prog.fetchMem s17.mem s17.pc = some i17 := by
    rw [hl.pc]; exact ((fetchCaller layout s17 hl.cl ⟨19, by decide⟩).trans (by change Arm64.decode 0x370002f4#32 = _; rfl))
  obtain ⟨s18, hs18_def⟩ : ∃ s18, s18 = e.prog.evalInst i17 s17 := ⟨_, rfl⟩
  have hs18_eq : s18 = s17.advancePC := by
    rw [hs18_def, layout.program, linkedProg, evalInst_ofWords]
    change Arm64.execInstWithSvc (Arm64.evalSvc Arm64.noSyscalls) (.tbz .W32 true (.gpr 20#5) 0 0x5c#64) s17 = _
    rw [exec_tbz_w32_nz_bit0 20#5 0x5c#64 s17, hl.x20, getLsbD_ofNat_0 size, heven]
    simp only [Nat.zero_ne_one, decide_false, Bool.false_eq_true, ↓reduceIte]
  have h18_run : s18.status = .Running := by rw [hs18_eq]; exact hl.run
  have h18_pc : s18.pc = (caller e) + BitVec.ofNat 64 (4 * 20) := by
    rw [hs18_eq]; change s17.pc + 4#64 = _; rw [hl.pc]; exact bv_caller_pc_step (caller e) 19
  have h18_sp : s18.sp = sp0 - 208#64 := by rw [hs18_eq]; exact hl.sp
  have h18_mem : s18.mem = s17.mem := by rw [hs18_eq]; rfl
  have h18_r : ∀ r : BitVec 5, s18.readReg64 (.gpr r) = s17.readReg64 (.gpr r) := fun r => by rw [hs18_eq]; rfl
  -- i18: add x9, sp, #0x60
  have hf18 : e.prog.fetchMem s18.mem s18.pc = some i18 := by
    rw [h18_mem, h18_pc]; exact ((fetchCaller layout s17 hl.cl ⟨20, by decide⟩).trans (by change Arm64.decode 0x910183e9#32 = _; rfl))
  obtain ⟨s19, hs19_def⟩ : ∃ s19, s19 = e.prog.evalInst i18 s18 := ⟨_, rfl⟩
  have hs19_eq : s19 = (s18.writeReg64 (.gpr 9#5) (addr (sp0.toNat - 112))).advancePC := by
    rw [hs19_def, layout.program, linkedProg, evalInst_ofWords]
    change Arm64.execInstWithSvc (Arm64.evalSvc Arm64.noSyscalls) (.addSubImm .W64 .ADD (.gpr 9#5) .sp 0x60#12 false) s18 = _
    rw [exec_addSub_add_noflags (.gpr 9#5) .sp 0x60#12 s18, show s18.readReg64 .sp = s18.sp from rfl, h18_sp,
      show (0x60#12 : BitVec 12).zeroExtend 64 = 96#64 from rfl, bv_sub208_add96,
      show sp0 - 112#64 = addr (sp0.toNat - 112) from by
        apply BitVec.eq_of_toNat_eq; rw [bv_sub_toNat (by omega), addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]]
  have h19_run : s19.status = .Running := by rw [hs19_eq]; exact h18_run
  have h19_pc : s19.pc = (caller e) + BitVec.ofNat 64 (4 * 21) := by
    rw [hs19_eq]; change s18.pc + 4#64 = _; rw [h18_pc]; exact bv_caller_pc_step (caller e) 20
  have h19_sp : s19.sp = sp0 - 208#64 := by rw [hs19_eq]; exact h18_sp
  have h19_mem : s19.mem = s17.mem := by rw [hs19_eq]; exact h18_mem
  have h19_r : ∀ r : BitVec 5, r ≠ 9#5 → s19.readReg64 (.gpr r) = s17.readReg64 (.gpr r) := fun r hr => by
    rw [hs19_eq, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ hr]; exact h18_r r
  have h19_x9 : s19.readReg64 (.gpr 9#5) = addr (sp0.toNat - 112) := by
    rw [hs19_eq, readReg64_advancePC, writeReg64_readReg64_same _ _ (by decide)]
  -- i19: add x10, x19, #8
  have hf19 : e.prog.fetchMem s19.mem s19.pc = some i19 := by
    rw [h19_mem, h19_pc]; exact ((fetchCaller layout s17 hl.cl ⟨21, by decide⟩).trans (by change Arm64.decode 0x9100226a#32 = _; rfl))
  obtain ⟨s20, hs20_def⟩ : ∃ s20, s20 = e.prog.evalInst i19 s19 := ⟨_, rfl⟩
  have hs20_eq : s20 = (s19.writeReg64 (.gpr 10#5) (addr a.tree + 8#64)).advancePC := by
    rw [hs20_def, layout.program, linkedProg, evalInst_ofWords]
    change Arm64.execInstWithSvc (Arm64.evalSvc Arm64.noSyscalls) (.addSubImm .W64 .ADD (.gpr 10#5) (.gpr 19#5) 8#12 false) s19 = _
    rw [exec_addSub_add_noflags (.gpr 10#5) (.gpr 19#5) 8#12 s19, h19_r 19#5 (by decide), hl.x19]; rfl
  have h20_run : s20.status = .Running := by rw [hs20_eq]; exact h19_run
  have h20_pc : s20.pc = (caller e) + BitVec.ofNat 64 (4 * 22) := by
    rw [hs20_eq]; change s19.pc + 4#64 = _; rw [h19_pc]; exact bv_caller_pc_step (caller e) 21
  have h20_sp : s20.sp = sp0 - 208#64 := by rw [hs20_eq]; exact h19_sp
  have h20_mem : s20.mem = s17.mem := by rw [hs20_eq]; exact h19_mem
  have h20_r : ∀ r : BitVec 5, r ≠ 10#5 → r ≠ 9#5 → s20.readReg64 (.gpr r) = s17.readReg64 (.gpr r) := fun r h10 h9 => by
    rw [hs20_eq, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ h10]; exact h19_r r h9
  have h20_x9 : s20.readReg64 (.gpr 9#5) = addr (sp0.toNat - 112) := by
    rw [hs20_eq, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ (by decide)]; exact h19_x9
  have h20_x10 : s20.readReg64 (.gpr 10#5) = addr a.tree + 8#64 := by
    rw [hs20_eq, readReg64_advancePC, writeReg64_readReg64_same _ _ (by decide)]
  -- i20: add x10, x10, x21, lsl #5
  have hf20 : e.prog.fetchMem s20.mem s20.pc = some i20 := by
    rw [h20_mem, h20_pc]; exact ((fetchCaller layout s17 hl.cl ⟨22, by decide⟩).trans (by change Arm64.decode 0x8b15154a#32 = _; rfl))
  obtain ⟨s21, hs21_def⟩ : ∃ s21, s21 = e.prog.evalInst i20 s20 := ⟨_, rfl⟩
  have hs21_eq : s21 = (s20.writeReg64 (.gpr 10#5) (addr (a.tree + 8 + 32 * level))).advancePC := by
    rw [hs21_def, layout.program, linkedProg, evalInst_ofWords]
    change Arm64.execInstWithSvc (Arm64.evalSvc Arm64.noSyscalls) (.addSubShift .W64 .ADD (.gpr 10#5) (.gpr 10#5) (.gpr 21#5) .LSL 5) s20 = _
    rw [exec_addSubShift_lsl5 (.gpr 10#5) (.gpr 10#5) (.gpr 21#5) s20, h20_x10, h20_r 21#5 (by decide) (by decide), hl.x21,
      bv_addr_tree_level a.tree level (by omega) htree_fit]
  have h21_run : s21.status = .Running := by rw [hs21_eq]; exact h20_run
  have h21_pc : s21.pc = (caller e) + BitVec.ofNat 64 (4 * 23) := by
    rw [hs21_eq]; change s20.pc + 4#64 = _; rw [h20_pc]; exact bv_caller_pc_step (caller e) 22
  have h21_sp : s21.sp = sp0 - 208#64 := by rw [hs21_eq]; exact h20_sp
  have h21_mem : s21.mem = s17.mem := by rw [hs21_eq]; exact h20_mem
  have h21_r : ∀ r : BitVec 5, r ≠ 10#5 → r ≠ 9#5 → s21.readReg64 (.gpr r) = s17.readReg64 (.gpr r) := fun r h10 h9 => by
    rw [hs21_eq, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ h10]; exact h20_r r h10 h9
  have h21_x9 : s21.readReg64 (.gpr 9#5) = addr (sp0.toNat - 112) := by
    rw [hs21_eq, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ (by decide)]; exact h20_x9
  have h21_x10 : s21.readReg64 (.gpr 10#5) = addr (a.tree + 8 + 32 * level) := by
    rw [hs21_eq, readReg64_advancePC, writeReg64_readReg64_same _ _ (by decide)]
  -- i21..i24: copy32 from a.tree + 8 + 32 * level to sp0 - 64
  have hcr_src : ∀ off : Nat, off ≤ 24 → s21.mem.canRead (addr (a.tree + 8 + 32 * level + off)) 8 = true := fun off hoff =>
    canRead8_of_perm_eq _ (fun j hj => by rw [h21_mem]; exact (hl.perm _).1) (fun j hj => by rw [h21_mem]; exact (hl.perm _).2)
      (Mem.canRead8_of_canRead1 _ _ (fun j hj => (hadm.writePerm _ (by
        unfold spec writable Within TREE_BYTES MERKLE_DEPTH; simp only
        rw [addr_add_nat_toNat (a.tree + 8 + 32 * level + off) j (by omega)]; omega)).1))
  have hcw_dst : ∀ off : Nat, off ≤ 24 → s21.mem.canWrite (addr (sp0.toNat - 112 + off)) 8 = true := fun off hoff =>
    canWrite8_of_perm_eq _ (fun j hj => by rw [h21_mem]; exact (hl.perm _).1)
      (Mem.canWrite8_of_canWrite1 _ _ (fun j hj => (hadm.stackPerm _ (stack_of_sub_range e hsb _
        (by rw [hspEq, addr_add_nat_toNat (sp0.toNat - 112 + off) j (by omega)]; omega)
        (by rw [hspEq, addr_add_nat_toNat (sp0.toNat - 112 + off) j (by omega)]; omega))).2))
  have hdisj_copy : sp0.toNat - 112 + 32 ≤ a.tree + 8 + 32 * level ∨ a.tree + 8 + 32 * level + 32 ≤ sp0.toNat - 112 := by
    by_contra hcon
    have hq_stk : stack e (addr (max (sp0.toNat - 112) (a.tree + 8 + 32 * level))) :=
      stack_of_sub_range e hsb _
        (by rw [hspEq, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
        (by rw [hspEq, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
    have hq_wr : spec.writable m a (addr (max (sp0.toNat - 112) (a.tree + 8 + 32 * level))) := by
      unfold spec writable Within TREE_BYTES MERKLE_DEPTH addr; simp only [BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    exact (hadm.stackApart _ hq_stk).2.2 hq_wr
  have hdstNotImg : ∀ p, Within (sp0.toNat - 112) 32 p → ¬image e p := fun p hp =>
    hstkNotImg p (stack_of_sub_range e hsb p (by rw [hspEq]; have := hp.1; omega) (by rw [hspEq]; have := hp.2; omega))
  obtain ⟨s22, s23, s24, s25, hw21_25, hs22_sp, hs23_sp, hs24_sp, h25_run, h25_pc, h25_sp, _, h25_r,
      h25_perm, h25_out, h25_cop, h25_cl, h25_short, h25_cr, hs22_10, hs22_9, hs23_10, hs23_9, hs24_10, hs24_9,
      hs22_pc, hs23_pc, hs24_pc⟩ :=
    exec_copy32 e layout s21 (by rw [h21_mem]; exact hl.cl) hplaced
      (by rw [h21_mem]; exact hl.short) (by rw [h21_mem]; exact hl.cr)
      (sp0.toNat - 112) (a.tree + 8 + 32 * level) hdstNotImg ⟨23, by decide⟩ (by decide) 9#5 10#5
      (by decide) (by decide) (by decide) (by decide) h21_x9 h21_x10
      (by change Arm64.decode 0xa9404550#32 = _; rfl)
      (by change Arm64.decode 0xa9004530#32 = _; rfl)
      (by change Arm64.decode 0xa9414550#32 = _; rfl)
      (by change Arm64.decode 0xa9014530#32 = _; rfl)
      h21_run h21_pc
      (by simpa using hcr_src 0 (by omega)) (hcr_src 8 (by omega)) (hcr_src 16 (by omega)) (hcr_src 24 (by omega))
      (by simpa using hcw_dst 0 (by omega)) (hcw_dst 8 (by omega)) (hcw_dst 16 (by omega)) (hcw_dst 24 (by omega))
      (by unfold Fits; omega) (by unfold Fits; omega) hdisj_copy

  have hevsCopy : [e.mkEvent i21 s21, e.mkEvent i22 s22, e.mkEvent i23 s23, e.mkEvent i24 s24] =
      copy32Events (caller e) sp0 (addr (sp0.toNat - 112)) (addr (a.tree + 8 + 32 * level)) 23 := by
    rw [layout.event]
    simp only [copy32Events, evPairOff, lantern_sha256_short.mkEvent,
      i21, i22, i23, i24, dataAccesses, Arm64.evalAddrMode, h21_pc, h21_sp, h21_x10,
      hs22_pc, hs22_sp, hs22_9, hs23_pc, hs23_sp, hs23_10, hs24_pc, hs24_sp, hs24_9,
      Arm64.MemWidth.bytes, Bool.false_eq_true, ↓reduceIte]
  change DWalkSeg e.prog e.mkEvent 0 0 s21 s25 [e.mkEvent i21 s21, e.mkEvent i22 s22,
    e.mkEvent i23 s23, e.mkEvent i24 s24] at hw21_25
  rw [hevsCopy] at hw21_25
  have hw17_25 : DWalkSeg e.prog e.mkEvent 0 0 s17 s25
      ([e.mkEvent i17 s17, e.mkEvent i18 s18, e.mkEvent i19 s19, e.mkEvent i20 s20] ++
       copy32Events (caller e) sp0 (addr (sp0.toNat - 112)) (addr (a.tree + 8 + 32 * level)) 23) :=
    .step hl.run hf17 (by simp [i17, Lantern.Models.ARM64.isReturn])
      (by rw [← hs18_def, depthAfter_not_call_ret i17 0 rfl rfl]
          exact .step h18_run hf18 (by simp [i18, Lantern.Models.ARM64.isReturn])
            (by rw [← hs19_def, depthAfter_not_call_ret i18 0 rfl rfl]
                exact .step h19_run hf19 (by simp [i19, Lantern.Models.ARM64.isReturn])
                  (by rw [← hs20_def, depthAfter_not_call_ret i19 0 rfl rfl]
                      exact .step h20_run hf20 (by simp [i20, Lantern.Models.ARM64.isReturn])
                        (by rw [← hs21_def, depthAfter_not_call_ret i20 0 rfl rfl]; exact hw21_25))))
  have hevsPre : [e.mkEvent i17 s17, e.mkEvent i18 s18, e.mkEvent i19 s19, e.mkEvent i20 s20] =
      [evNoMem (caller e) 19 (sp0 - 208#64), evNoMem (caller e) 20 (sp0 - 208#64),
       evNoMem (caller e) 21 (sp0 - 208#64), evNoMem (caller e) 22 (sp0 - 208#64)] := by
    rw [layout.event]
    simp only [evNoMem, lantern_sha256_short.mkEvent, i17, i18, i19, i20, dataAccesses,
      hl.pc, hl.sp, hspEq, h18_pc, h18_sp, h19_pc, h19_sp, h20_pc, h20_sp]
  rw [hevsPre] at hw17_25
  refine ⟨s25, hw17_25, h25_run, h25_pc, h25_sp.trans h21_sp, ?_, ?_, ?_, ?_, h25_cl, h25_short, h25_cr⟩
  · intro r h9 h10 h16 h17; exact (h25_r r h16 h17).trans (h21_r r h10 h9)
  · intro p; simpa [h21_mem] using h25_perm p
  · intro p hp; simpa [h21_mem] using h25_out p hp
  · intro j
    have hj : j.val < 32 := by simpa [ByteArray.size] using j.isLt
    have hb := hl.branchHolds ⟨level, hlevel⟩ j
    have hc := (h25_cop j.val hj).trans (by rw [h21_mem])
    unfold byteAt at hb ⊢
    exact (congrArg UInt8.ofBitVec hc).trans hb

end Lantern.Proofs.ARM64.lantern_merkle_add
