import LanternProofs.ARM64.lantern_merkle_add.Prologue
import LanternProofs.ARM64.lantern_merkle_add.Epilogue

/-! The odd Merkle branch copies the accumulated node into the selected slot. -/
noncomputable section
namespace Lantern.Proofs.ARM64.lantern_merkle_add

open Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.MerkleAdd
open Lantern.Contract
open Lantern.Proofs.ARM64.Contract
open Lantern.Proofs.ARM64.Helpers
open Lantern.Proofs.ARM64.Helpers.Mem

def oddPreEvents (base sp0 : BitVec 64) (a : Args) (level : Nat) : List Event :=
  let sp1 := sp0 - 208#64
  [ evNoMem base 19 sp1,
    evNoMem base 42 sp1,
    evNoMem base 43 sp1,
    evNoMem base 44 sp1 ] ++
  copy32Events base sp0 (addr (a.tree + 8 + 32 * level)) (addr (sp0.toNat - 80)) 45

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

private theorem holdsU64_congr {m₁ m₂ : Lantern.Reference.Memory} {a v : Nat}
    (hm : ∀ i < 8, m₁ (addr (a + i)) = m₂ (addr (a + i))) :
    HoldsU64 m₁ a v → HoldsU64 m₂ a v := fun h =>
  ⟨h.1, (readLE_congr m₁ m₂ a 8 hm).symm.trans h.2⟩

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

private theorem bv_sub208_add128 (sp : BitVec 64) : (sp - 208#64) + 128#64 = sp - 80#64 := by bv_omega

private theorem bv_caller_17_to_34 (base : BitVec 64) :
    (base + BitVec.ofNat 64 (4 * 19)) + 0x5c#64 = base + BitVec.ofNat 64 (4 * 42) := by bv_omega

private def i17 : Arm64.Instr := .tbz .W32 true (.gpr 20#5) 0 0x5c#64

private def i34 : Arm64.Instr := .addSubImm .W64 .ADD (.gpr 9#5) (.gpr 19#5) 8#12 false

private def i35 : Arm64.Instr := .addSubShift .W64 .ADD (.gpr 9#5) (.gpr 9#5) (.gpr 21#5) .LSL 5

private def i36 : Arm64.Instr := .addSubImm .W64 .ADD (.gpr 10#5) .sp 0x80#12 false

private def i37 : Arm64.Instr := .ldp .W64 false (.gpr 16#5) (.gpr 17#5) (.Offset (.gpr 10#5) 0#64)

private def i38 : Arm64.Instr := .stp .W64 (.gpr 16#5) (.gpr 17#5) (.Offset (.gpr 9#5) 0#64)

private def i39 : Arm64.Instr := .ldp .W64 false (.gpr 16#5) (.gpr 17#5) (.Offset (.gpr 10#5) 16#64)

private def i40 : Arm64.Instr := .stp .W64 (.gpr 16#5) (.gpr 17#5) (.Offset (.gpr 9#5) 16#64)

set_option maxHeartbeats 650000 in
theorem stepOdd
    (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (branch : Vector Root MERKLE_DEPTH) (size level rem : Nat) (node : Root) (s17 : Arm64.State)
    (layout : HasLinkedCode e) (hent : entry m a)
    (hadm : Admissible (argsList a) 768 (spec.readable m a) (spec.writable m a) e m)
    (hl : LoopInv e m a branch size level rem node s17)
    (hrem1 : 1 ≤ rem) (hlr : level + rem = 40) (hodd : size % 2 = 1) :
    ∃ sRet evs,
      DWalk e.prog e.mkEvent 0 s17 sRet evs ∧
      evs = oddPreEvents (caller e) e.state.sp a level ++ epilogueEvents (caller e) e.state.sp ∧
      evs.length ≤ 16 ∧
      (∀ ev ∈ evs, callerEvAllowed e m a e.state.sp ev) ∧
      sRet.status = .Running ∧
      Returned e sRet ∧
      sRet.readReg64 (.gpr 0#5) = 0#64 ∧
      (HoldsU64 (fun p => sRet.mem.read8 p) a.tree (expectedSize m a.tree) ∧
        ∀ i : Fin MERKLE_DEPTH, HoldsRoot (fun p => sRet.mem.read8 p) (a.tree + 8 + 32 * i.val)
          (climbLoop branch level rem size node)[i]) ∧
      (∀ p, ¬spec.writable m a p → ¬stack e p → sRet.mem.read8 p = m p) := by
  let sp0 := e.state.sp
  have hspEq : e.state.sp = sp0 := rfl
  have hsb := hadm.stackBytes
  have hroom : 768 ≤ sp0.toNat := hadm.stackRoom
  have hspAlign : sp0.toNat % 16 = 0 := hadm.spAligned
  have hplaced := hadm.placed
  have htree_fit : Fits a.tree TREE_BYTES := hent.2.1
  have htree_nat : a.tree + 1288 ≤ 2 ^ 64 := by unfold Fits TREE_BYTES MERKLE_DEPTH at htree_fit; exact htree_fit
  have hstkNotImg : ∀ p, stack e p → ¬image e p := fun p hp => (hadm.stackApart p hp).1
  have hlow_val : (sp0 - (sp0 - 208#64)).toNat ≤ 768 := by rw [bv_sub_sub_208 sp0]; decide
  -- i17: tbnz w20, #0, +0x5c -> i34
  have hf17 : e.prog.fetchMem s17.mem s17.pc = some i17 := by
    rw [hl.pc]; exact ((fetchCaller layout s17 hl.cl ⟨19, by decide⟩).trans (by change Arm64.decode 0x370002f4#32 = _; rfl))
  obtain ⟨s34, hs34_def⟩ : ∃ s34, s34 = e.prog.evalInst i17 s17 := ⟨_, rfl⟩
  have hs34_eq : s34 = s17.setPC ((caller e) + BitVec.ofNat 64 (4 * 42)) := by
    rw [hs34_def, layout.program, linkedProg, evalInst_ofWords]
    change Arm64.execInstWithSvc (Arm64.evalSvc Arm64.noSyscalls) (.tbz .W32 true (.gpr 20#5) 0 0x5c#64) s17 = _
    rw [exec_tbz_w32_nz_bit0 20#5 0x5c#64 s17, hl.x20, getLsbD_ofNat_0 size, hodd]
    simp only [decide_true, ↓reduceIte, hl.pc, bv_caller_17_to_34]
  have h34_run : s34.status = .Running := by rw [hs34_eq]; exact hl.run
  have h34_pc : s34.pc = (caller e) + BitVec.ofNat 64 (4 * 42) := by rw [hs34_eq]; rfl
  have h34_sp : s34.sp = sp0 - 208#64 := by rw [hs34_eq]; exact hl.sp
  have h34_mem : s34.mem = s17.mem := by rw [hs34_eq]; rfl
  have h34_r : ∀ r : BitVec 5, s34.readReg64 (.gpr r) = s17.readReg64 (.gpr r) := fun r => by rw [hs34_eq]; rfl
  -- i34: add x9, x19, #8
  have hf34 : e.prog.fetchMem s34.mem s34.pc = some i34 := by
    rw [h34_mem, h34_pc]; exact ((fetchCaller layout s17 hl.cl ⟨42, by decide⟩).trans (by change Arm64.decode 0x91002269#32 = _; rfl))
  obtain ⟨s35, hs35_def⟩ : ∃ s35, s35 = e.prog.evalInst i34 s34 := ⟨_, rfl⟩
  have hs35_eq : s35 = (s34.writeReg64 (.gpr 9#5) (addr a.tree + 8#64)).advancePC := by
    rw [hs35_def, layout.program, linkedProg, evalInst_ofWords]
    change Arm64.execInstWithSvc (Arm64.evalSvc Arm64.noSyscalls) (.addSubImm .W64 .ADD (.gpr 9#5) (.gpr 19#5) 8#12 false) s34 = _
    rw [exec_addSub_add_noflags (.gpr 9#5) (.gpr 19#5) 8#12 s34, h34_r 19#5, hl.x19]; rfl
  have h35_run : s35.status = .Running := by rw [hs35_eq]; exact h34_run
  have h35_pc : s35.pc = (caller e) + BitVec.ofNat 64 (4 * 43) := by
    rw [hs35_eq]; change s34.pc + 4#64 = _; rw [h34_pc]; exact bv_caller_pc_step (caller e) 42
  have h35_sp : s35.sp = sp0 - 208#64 := by rw [hs35_eq]; exact h34_sp
  have h35_mem : s35.mem = s17.mem := by rw [hs35_eq]; exact h34_mem
  have h35_r : ∀ r : BitVec 5, r ≠ 9#5 → s35.readReg64 (.gpr r) = s17.readReg64 (.gpr r) := fun r hr => by
    rw [hs35_eq, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ hr]; exact h34_r r
  have h35_x9 : s35.readReg64 (.gpr 9#5) = addr a.tree + 8#64 := by
    rw [hs35_eq, readReg64_advancePC, writeReg64_readReg64_same _ _ (by decide)]
  -- i35: add x9, x9, x21, lsl #5
  have hf35 : e.prog.fetchMem s35.mem s35.pc = some i35 := by
    rw [h35_mem, h35_pc]; exact ((fetchCaller layout s17 hl.cl ⟨43, by decide⟩).trans (by change Arm64.decode 0x8b151529#32 = _; rfl))
  obtain ⟨s36, hs36_def⟩ : ∃ s36, s36 = e.prog.evalInst i35 s35 := ⟨_, rfl⟩
  have hs36_eq : s36 = (s35.writeReg64 (.gpr 9#5) (addr (a.tree + 8 + 32 * level))).advancePC := by
    rw [hs36_def, layout.program, linkedProg, evalInst_ofWords]
    change Arm64.execInstWithSvc (Arm64.evalSvc Arm64.noSyscalls) (.addSubShift .W64 .ADD (.gpr 9#5) (.gpr 9#5) (.gpr 21#5) .LSL 5) s35 = _
    rw [exec_addSubShift_lsl5 (.gpr 9#5) (.gpr 9#5) (.gpr 21#5) s35, h35_x9, h35_r 21#5 (by decide), hl.x21,
      bv_addr_tree_level a.tree level (by omega) htree_fit]
  have h36_run : s36.status = .Running := by rw [hs36_eq]; exact h35_run
  have h36_pc : s36.pc = (caller e) + BitVec.ofNat 64 (4 * 44) := by
    rw [hs36_eq]; change s35.pc + 4#64 = _; rw [h35_pc]; exact bv_caller_pc_step (caller e) 43
  have h36_sp : s36.sp = sp0 - 208#64 := by rw [hs36_eq]; exact h35_sp
  have h36_mem : s36.mem = s17.mem := by rw [hs36_eq]; exact h35_mem
  have h36_r : ∀ r : BitVec 5, r ≠ 9#5 → s36.readReg64 (.gpr r) = s17.readReg64 (.gpr r) := fun r hr => by
    rw [hs36_eq, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ hr]; exact h35_r r hr
  have h36_x9 : s36.readReg64 (.gpr 9#5) = addr (a.tree + 8 + 32 * level) := by
    rw [hs36_eq, readReg64_advancePC, writeReg64_readReg64_same _ _ (by decide)]
  -- i36: add x10, sp, #0x80
  have hf36 : e.prog.fetchMem s36.mem s36.pc = some i36 := by
    rw [h36_mem, h36_pc]; exact ((fetchCaller layout s17 hl.cl ⟨44, by decide⟩).trans (by change Arm64.decode 0x910203ea#32 = _; rfl))
  obtain ⟨s37, hs37_def⟩ : ∃ s37, s37 = e.prog.evalInst i36 s36 := ⟨_, rfl⟩
  have hs37_eq : s37 = (s36.writeReg64 (.gpr 10#5) (addr (sp0.toNat - 80))).advancePC := by
    rw [hs37_def, layout.program, linkedProg, evalInst_ofWords]
    change Arm64.execInstWithSvc (Arm64.evalSvc Arm64.noSyscalls) (.addSubImm .W64 .ADD (.gpr 10#5) .sp 0x80#12 false) s36 = _
    rw [exec_addSub_add_noflags (.gpr 10#5) .sp 0x80#12 s36, show s36.readReg64 .sp = s36.sp from rfl, h36_sp,
      show (0x80#12 : BitVec 12).zeroExtend 64 = 128#64 from rfl, bv_sub208_add128,
      show sp0 - 80#64 = addr (sp0.toNat - 80) from by
        apply BitVec.eq_of_toNat_eq; rw [bv_sub_toNat (by omega), addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]]
  have h37_run : s37.status = .Running := by rw [hs37_eq]; exact h36_run
  have h37_pc : s37.pc = (caller e) + BitVec.ofNat 64 (4 * 45) := by
    rw [hs37_eq]; change s36.pc + 4#64 = _; rw [h36_pc]; exact bv_caller_pc_step (caller e) 44
  have h37_sp : s37.sp = sp0 - 208#64 := by rw [hs37_eq]; exact h36_sp
  have h37_mem : s37.mem = s17.mem := by rw [hs37_eq]; exact h36_mem
  have h37_r : ∀ r : BitVec 5, r ≠ 10#5 → r ≠ 9#5 → s37.readReg64 (.gpr r) = s17.readReg64 (.gpr r) := fun r h10 h9 => by
    rw [hs37_eq, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ h10]; exact h36_r r h9
  have h37_x9 : s37.readReg64 (.gpr 9#5) = addr (a.tree + 8 + 32 * level) := by
    rw [hs37_eq, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ (by decide)]; exact h36_x9
  have h37_x10 : s37.readReg64 (.gpr 10#5) = addr (sp0.toNat - 80) := by
    rw [hs37_eq, readReg64_advancePC, writeReg64_readReg64_same _ _ (by decide)]
  -- i37..i40: copy32 from sp0 - 80 to a.tree + 8 + 32 * level
  have hcr_src : ∀ off : Nat, off ≤ 24 → s37.mem.canRead (addr (sp0.toNat - 80 + off)) 8 = true := fun off hoff =>
    canRead8_of_perm_eq _ (fun j hj => by rw [h37_mem]; exact (hl.perm _).1) (fun j hj => by rw [h37_mem]; exact (hl.perm _).2)
      (Mem.canRead8_of_canRead1 _ _ (fun j hj => (hadm.stackPerm _ (stack_of_sub_range e hsb _
        (by rw [hspEq, addr_add_nat_toNat (sp0.toNat - 80 + off) j (by omega)]; omega)
        (by rw [hspEq, addr_add_nat_toNat (sp0.toNat - 80 + off) j (by omega)]; omega))).1))
  have hcw_dst : ∀ off : Nat, off ≤ 24 → s37.mem.canWrite (addr (a.tree + 8 + 32 * level + off)) 8 = true := fun off hoff =>
    canWrite8_of_perm_eq _ (fun j hj => by rw [h37_mem]; exact (hl.perm _).1)
      (Mem.canWrite8_of_canWrite1 _ _ (fun j hj => (hadm.writePerm _ (by
        unfold spec writable Within TREE_BYTES MERKLE_DEPTH; simp only
        rw [addr_add_nat_toNat (a.tree + 8 + 32 * level + off) j (by omega)]; omega)).2))
  have hdisj_copy : a.tree + 8 + 32 * level + 32 ≤ sp0.toNat - 80 ∨ sp0.toNat - 80 + 32 ≤ a.tree + 8 + 32 * level := by
    by_contra hcon
    have hq_stk : stack e (addr (max (sp0.toNat - 80) (a.tree + 8 + 32 * level))) :=
      stack_of_sub_range e hsb _
        (by rw [hspEq, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
        (by rw [hspEq, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
    have hq_wr : spec.writable m a (addr (max (sp0.toNat - 80) (a.tree + 8 + 32 * level))) := by
      unfold spec writable Within TREE_BYTES MERKLE_DEPTH addr; simp only [BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    exact (hadm.stackApart _ hq_stk).2.2 hq_wr
  have hdstNotImg : ∀ p, Within (a.tree + 8 + 32 * level) 32 p → ¬image e p := fun p hp =>
    hadm.dataApart p (by unfold spec writable Within TREE_BYTES MERKLE_DEPTH; simp only; unfold Within at hp; omega)
  obtain ⟨s38, s39, s40, s41, hw37_41, hs38_sp, hs39_sp, hs40_sp, h41_run, h41_pc, h41_sp, _, h41_r,
      h41_perm, h41_out, h41_cop, h41_cl, _, _, hs38_10, hs38_9, hs39_10, hs39_9, hs40_10, hs40_9,
      hs38_pc, hs39_pc, hs40_pc⟩ :=
    exec_copy32 e layout s37 (by rw [h37_mem]; exact hl.cl) hplaced
      (by rw [h37_mem]; exact hl.short) (by rw [h37_mem]; exact hl.cr)
      (a.tree + 8 + 32 * level) (sp0.toNat - 80) hdstNotImg ⟨45, by decide⟩ (by decide) 9#5 10#5
      (by decide) (by decide) (by decide) (by decide) h37_x9 h37_x10
      (by change Arm64.decode 0xa9404550#32 = _; rfl)
      (by change Arm64.decode 0xa9004530#32 = _; rfl)
      (by change Arm64.decode 0xa9414550#32 = _; rfl)
      (by change Arm64.decode 0xa9014530#32 = _; rfl)
      h37_run h37_pc
      (by simpa using hcr_src 0 (by omega)) (hcr_src 8 (by omega)) (hcr_src 16 (by omega)) (hcr_src 24 (by omega))
      (by simpa using hcw_dst 0 (by omega)) (hcw_dst 8 (by omega)) (hcw_dst 16 (by omega)) (hcw_dst 24 (by omega))
      (by unfold Fits; omega) (by unfold Fits; omega) hdisj_copy
  have h41_pc' : s41.pc = (caller e) + BitVec.ofNat 64 (4 * 49) := h41_pc
  have h41_perm_full : ∀ p, s41.mem.perm p = e.state.mem.perm p ∧
      (e.state.mem.isLazyFree p = false → s41.mem.isLazyFree p = false) := fun p =>
    ⟨(h41_perm p).1.trans (by rw [h37_mem]; exact (hl.perm p).1),
     fun hlf => (h41_perm p).2 (by rw [h37_mem]; exact (hl.perm p).2 hlf)⟩
  have h41_sav_eq : ∀ p, Within (sp0.toNat - 208) 96 p → s41.mem.cells p = s17.mem.cells p := by
    intro p hp; unfold Within at hp
    rw [← h37_mem]; apply h41_out p
    intro hw
    have hp_stk := stack_of_sub_range e hsb p (by rw [hspEq]; omega) (by rw [hspEq]; omega)
    exact (hadm.stackApart p hp_stk).2.2 (by unfold spec writable Within TREE_BYTES MERKLE_DEPTH; simp only; unfold Within at hw; omega)
  obtain ⟨sRet, evsEpi, hw41_ret, hevsEpi_eq, hlenEpi, hallEpi, hRet_run, hRet_mem, hRet, hstatus⟩ :=
    runEpilogue e layout sp0 s41 hspEq hsb hspAlign hroom hadm.stackPerm h41_cl h41_run
      h41_pc' (h41_sp.trans h37_sp)
      (by exact ((h41_r 18#5 (by decide) (by decide)).trans (h37_r 18#5 (by decide) (by decide))).trans hl.x18)
      h41_perm_full
      (by rw [← hl.saved29]; apply read64_of_cells_eq; intro j hj; apply h41_sav_eq
          unfold Within; rw [bv_add_toNat (by rw [bv_sub_toNat (by omega)]; omega), bv_sub_toNat (by omega)]; omega)
      (by rw [← hl.saved30]; apply read64_of_cells_eq; intro j hj; apply h41_sav_eq
          unfold Within; rw [bv_add_toNat (by rw [bv_sub_toNat (by omega)]; omega), bv_sub_toNat (by omega)]; omega)
      (fun k hk1 hk2 => by
        rw [← hl.saved k hk1 hk2]; apply read64_of_cells_eq; intro j hj; apply h41_sav_eq
        unfold Within; rw [bv_add_toNat (by rw [bv_sub_toNat (by omega)]; omega), bv_sub_toNat (by omega)]; omega)
  have hevsOdd_copy : [e.mkEvent i37 s37, e.mkEvent i38 s38, e.mkEvent i39 s39, e.mkEvent i40 s40] =
      copy32Events (caller e) sp0 (addr (a.tree + 8 + 32 * level)) (addr (sp0.toNat - 80)) 45 := by
    rw [layout.event]
    simp only [copy32Events, evPairOff, lantern_sha256_short.mkEvent, i37, i38, i39, i40, dataAccesses, Arm64.evalAddrMode,
      h37_pc, h37_sp, h37_x10, hs38_pc, hs38_sp, hs38_9,
      hs39_pc, hs39_sp, hs39_10, hs40_pc, hs40_sp, hs40_9, Arm64.MemWidth.bytes,
      Bool.false_eq_true, ↓reduceIte]
  change DWalkSeg e.prog e.mkEvent 0 0 s37 s41
    [e.mkEvent i37 s37, e.mkEvent i38 s38, e.mkEvent i39 s39, e.mkEvent i40 s40] at hw37_41
  rw [hevsOdd_copy] at hw37_41
  have hw36 : DWalkSeg e.prog e.mkEvent 0 0 s36 s41 (e.mkEvent i36 s36 :: _) :=
    .step h36_run hf36 (by simp [i36, Lantern.Models.ARM64.isReturn])
      (by rw [← hs37_def, depthAfter_not_call_ret i36 0 rfl rfl]; exact hw37_41)
  have hw35 : DWalkSeg e.prog e.mkEvent 0 0 s35 s41 (e.mkEvent i35 s35 :: _) :=
    .step h35_run hf35 (by simp [i35, Lantern.Models.ARM64.isReturn])
      (by rw [← hs36_def, depthAfter_not_call_ret i35 0 rfl rfl]; exact hw36)
  have hw34 : DWalkSeg e.prog e.mkEvent 0 0 s34 s41 (e.mkEvent i34 s34 :: _) :=
    .step h34_run hf34 (by simp [i34, Lantern.Models.ARM64.isReturn])
      (by rw [← hs35_def, depthAfter_not_call_ret i34 0 rfl rfl]; exact hw35)
  have hw17_41 : DWalkSeg e.prog e.mkEvent 0 0 s17 s41
      ([e.mkEvent i17 s17, e.mkEvent i34 s34, e.mkEvent i35 s35, e.mkEvent i36 s36] ++ _) :=
    .step hl.run hf17 (by simp [i17, Lantern.Models.ARM64.isReturn])
      (by rw [← hs34_def, depthAfter_not_call_ret i17 0 rfl rfl]; exact hw34)
  have hevsOdd_pre : [e.mkEvent i17 s17, e.mkEvent i34 s34, e.mkEvent i35 s35, e.mkEvent i36 s36] =
      [ evNoMem (caller e) 19 (sp0 - 208#64), evNoMem (caller e) 42 (sp0 - 208#64),
        evNoMem (caller e) 43 (sp0 - 208#64), evNoMem (caller e) 44 (sp0 - 208#64) ] := by
    rw [layout.event]
    simp only [evNoMem, lantern_sha256_short.mkEvent, i17, i34, i35, i36, dataAccesses, hl.pc, hl.sp, hspEq,
      h34_pc, h34_sp, h35_pc, h35_sp, h36_pc, h36_sp]
  rw [hevsOdd_pre] at hw17_41
  rw [hevsEpi_eq] at hw41_ret
  have hwAll0 := hw17_41.toDWalk hw41_ret
  have hwAll : DWalk e.prog e.mkEvent 0 s17 sRet
      (oddPreEvents (caller e) e.state.sp a level ++ epilogueEvents (caller e) e.state.sp) := by
    rw [← hspEq] at hwAll0; exact hwAll0
  refine ⟨sRet, oddPreEvents (caller e) e.state.sp a level ++ epilogueEvents (caller e) e.state.sp, hwAll, rfl,
    by simp [oddPreEvents, copy32Events], ?_, hRet_run, hRet, hstatus, ?_, ?_⟩
  · intro ev hev
    rw [List.mem_append] at hev
    rcases hev with hevOdd | hevEpi
    · simp only [oddPreEvents, copy32Events, evPairOff, evNoMem, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hevOdd
      rcases hevOdd with (rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl)
      · exact ⟨Or.inl rfl, by simp, hlow_val⟩
      · exact ⟨Or.inl rfl, by simp, hlow_val⟩
      · exact ⟨Or.inl rfl, by simp, hlow_val⟩
      · exact ⟨Or.inl rfl, by simp, hlow_val⟩
      · refine ⟨Or.inl rfl, ?_, hlow_val⟩
        intro acc hacc i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
        rcases hacc with rfl | rfl <;> dsimp only at hi ⊢
        · exact Or.inl (stack_of_sub_range e hsb _ (by rw [hspEq, BitVec.add_zero, addr_add_nat_toNat (sp0.toNat - 80) i (by omega)]; omega) (by rw [hspEq, BitVec.add_zero, addr_add_nat_toNat (sp0.toNat - 80) i (by omega)]; omega))
        · exact Or.inl (stack_of_sub_range e hsb _ (by rw [hspEq, BitVec.add_zero, addr_add2_nat_toNat (sp0.toNat - 80) 8 i (by omega)]; omega) (by rw [hspEq, BitVec.add_zero, addr_add2_nat_toNat (sp0.toNat - 80) 8 i (by omega)]; omega))
      · refine ⟨Or.inl rfl, ?_, hlow_val⟩
        intro acc hacc i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
        rcases hacc with rfl | rfl <;> dsimp only at hi ⊢
        · exact Or.inr (Or.inr (Or.inr (by unfold spec writable Within TREE_BYTES MERKLE_DEPTH; simp only; rw [BitVec.add_zero, addr_add_nat_toNat (a.tree + 8 + 32 * level) i (by omega)]; omega)))
        · exact Or.inr (Or.inr (Or.inr (by unfold spec writable Within TREE_BYTES MERKLE_DEPTH; simp only; rw [BitVec.add_zero, addr_add2_nat_toNat (a.tree + 8 + 32 * level) 8 i (by omega)]; omega)))
      · refine ⟨Or.inl rfl, ?_, hlow_val⟩
        intro acc hacc i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
        rcases hacc with rfl | rfl <;> dsimp only at hi ⊢
        · exact Or.inl (stack_of_sub_range e hsb _ (by rw [hspEq, addr_add2_nat_toNat (sp0.toNat - 80) 16 i (by omega)]; omega) (by rw [hspEq, addr_add2_nat_toNat (sp0.toNat - 80) 16 i (by omega)]; omega))
        · exact Or.inl (stack_of_sub_range e hsb _ (by rw [hspEq, addr_add3_nat_toNat (sp0.toNat - 80) 16 8 i (by omega)]; omega) (by rw [hspEq, addr_add3_nat_toNat (sp0.toNat - 80) 16 8 i (by omega)]; omega))
      · refine ⟨Or.inl rfl, ?_, hlow_val⟩
        intro acc hacc i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
        rcases hacc with rfl | rfl <;> dsimp only at hi ⊢
        · exact Or.inr (Or.inr (Or.inr (by unfold spec writable Within TREE_BYTES MERKLE_DEPTH; simp only; rw [addr_add2_nat_toNat (a.tree + 8 + 32 * level) 16 i (by omega)]; omega)))
        · exact Or.inr (Or.inr (Or.inr (by unfold spec writable Within TREE_BYTES MERKLE_DEPTH; simp only; rw [addr_add3_nat_toNat (a.tree + 8 + 32 * level) 16 8 i (by omega)]; omega)))
    · rw [← hevsEpi_eq] at hevEpi
      obtain ⟨ht, hacc, hlo⟩ := hallEpi ev hevEpi
      exact ⟨Or.inl ht, fun acc hacc' i hi => Or.inl (hacc acc hacc' i hi), by rw [hspEq]; omega⟩
  · -- spec.result
    rw [hRet_mem]
    refine ⟨?_, ?_⟩
    · refine holdsU64_congr (fun i hi => ?_) hl.sizeHolds
      have hc := h41_out (addr (a.tree + i)) (fun hw => by
        unfold Within addr at hw; simp only [BitVec.toNat_ofNat] at hw; rw [Nat.mod_eq_of_lt (by omega)] at hw; omega)
      rw [h37_mem] at hc; exact (read8_of_cells_eq _ _ _ hc).symm
    · intro i
      have hi40 : i.val < 40 := by have := i.isLt; unfold MERKLE_DEPTH at this; exact this
      have hlv : level < MERKLE_DEPTH := by unfold MERKLE_DEPTH; omega
      rw [show rem = (rem - 1) + 1 from by omega,
        climbLoop_step_odd branch level (rem - 1) size node hlv hodd]
      have hvec_get : (branch.set level node hlv)[i] = if level = i.val then node else branch[i] :=
        @Vector.getElem_set Root MERKLE_DEPTH branch level node hlv i.val i.isLt
      by_cases hil : i.val = level
      · have heq : (branch.set level node hlv)[i] = node := by
          rw [hvec_get]; simp [hil]
        refine Eq.mpr (congrArg (HoldsRoot (fun p => s41.mem.read8 p) (a.tree + 8 + 32 * i.val)) heq) ?_
        intro k
        have hk := hl.nodeHolds k
        have hk32 : k.val < 32 := by have := k.isLt; simpa [ByteArray.size] using this
        have hread : s41.mem.read8 (addr (a.tree + 8 + 32 * i.val + k.val)) = s17.mem.read8 (addr (e.state.sp.toNat - 80 + k.val)) := by
          rw [hil, hspEq, ← h37_mem]; exact h41_cop k.val hk32
        unfold byteAt at hk ⊢; exact (congrArg UInt8.ofBitVec hread).trans hk
      · have heq : (branch.set level node hlv)[i] = branch[i] := by
          rw [hvec_get]; simp [Ne.symm hil]
        refine Eq.mpr (congrArg (HoldsRoot (fun p => s41.mem.read8 p) (a.tree + 8 + 32 * i.val)) heq) ?_
        refine holdsRoot_congr (fun j hj => ?_) (hl.branchHolds i)
        have hc := h41_out (addr (a.tree + 8 + 32 * i.val + j)) (fun hw => by
          unfold Within addr at hw; simp only [BitVec.toNat_ofNat] at hw
          rw [Nat.mod_eq_of_lt (by omega)] at hw
          by_cases hlt : i.val < level <;> omega)
        rw [h37_mem] at hc; exact (read8_of_cells_eq _ _ _ hc).symm
  · intro p hnw hns
    rw [hRet_mem]
    have hc41 : s41.mem.cells p = s17.mem.cells p := by
      rw [← h37_mem]; apply h41_out p
      intro hw; exact hnw (by unfold spec writable Within TREE_BYTES MERKLE_DEPTH; simp only; unfold Within at hw; omega)
    exact (read8_of_cells_eq _ _ _ hc41).trans ((read8_of_cells_eq _ _ _ (hl.out p hns (by simpa [spec, writable] using hnw))).trans (hadm.memory p))

end Lantern.Proofs.ARM64.lantern_merkle_add
