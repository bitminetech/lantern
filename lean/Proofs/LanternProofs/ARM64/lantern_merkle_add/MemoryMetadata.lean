import LanternProofs.ARM64.lantern_merkle_add.Linked
import LanternProofs.ARM64.Helpers

/-! Preservation of memory permission metadata along a hook-free physical
execution. The one-step argument follows the instruction cases used in
the ARM64 seed proof and is independent of the SHA result and byte frame. -/
namespace Lantern.Proofs.ARM64.lantern_merkle_add

open Arm64
open Lantern.Models.ARM64
open Lantern.Proofs.ARM64.Contract
open Lantern.Proofs.ARM64.Helpers
open Lantern.Proofs.ARM64.Helpers.Mem

private theorem perm_write32 (m : Arm64.Memory) (a p : BitVec 64) (v : BitVec 32) :
    (m.write32 a v).perm p = m.perm p := by
  simp only [Arm64.Memory.write32, perm_write8]

private theorem isLazyFree_write32_false (m : Arm64.Memory) (a p : BitVec 64) (v : BitVec 32)
    (h : m.isLazyFree p = false) : (m.write32 a v).isLazyFree p = false := by
  simp only [Arm64.Memory.write32]
  exact isLazyFree_write8_false _ _ _ _ (isLazyFree_write8_false _ _ _ _
    (isLazyFree_write8_false _ _ _ _ (isLazyFree_write8_false _ _ _ _ h)))

private theorem perm_write16 (m : Arm64.Memory) (a p : BitVec 64) (v : BitVec 16) :
    (m.write16 a v).perm p = m.perm p := by
  simp only [Arm64.Memory.write16, perm_write8]

private theorem isLazyFree_write16_false (m : Arm64.Memory) (a p : BitVec 64) (v : BitVec 16)
    (h : m.isLazyFree p = false) : (m.write16 a v).isLazyFree p = false := by
  simp only [Arm64.Memory.write16]; exact isLazyFree_write8_false _ _ _ _ (isLazyFree_write8_false _ _ _ _ h)

private theorem perm_write128 (m : Arm64.Memory) (a p : BitVec 64) (v : BitVec 128) :
    (m.write128 a v).perm p = m.perm p := by
  simp only [Arm64.Memory.write128, perm_write64]

private theorem isLazyFree_write128_false (m : Arm64.Memory) (a p : BitVec 64) (v : BitVec 128)
    (h : m.isLazyFree p = false) : (m.write128 a v).isLazyFree p = false := by
  simp only [Arm64.Memory.write128]; exact isLazyFree_write64_false _ _ _ _ (isLazyFree_write64_false _ _ _ _ h)

private theorem perm_writeSized (m : Arm64.Memory) (sz : Arm64.MemWidth) (a p : BitVec 64) (v : BitVec 64) :
    (m.writeSized sz a v).perm p = m.perm p := by
  cases sz
  · exact perm_write8 _ _ _ _
  · exact perm_write16 _ _ _ _
  · exact perm_write32 _ _ _ _
  · exact perm_write64 _ _ _ _

private theorem isLazyFree_writeSized_false (m : Arm64.Memory) (sz : Arm64.MemWidth) (a p : BitVec 64)
    (v : BitVec 64) (h : m.isLazyFree p = false) : (m.writeSized sz a v).isLazyFree p = false := by
  cases sz
  · exact isLazyFree_write8_false _ _ _ _ h
  · exact isLazyFree_write16_false _ _ _ _ h
  · exact isLazyFree_write32_false _ _ _ _ h
  · exact isLazyFree_write64_false _ _ _ _ h

private theorem perm_writeSimdSized (m : Arm64.Memory) (sz : Arm64.SimdMemSize) (a p : BitVec 64) (v : BitVec 128) :
    (m.writeSimdSized sz a v).perm p = m.perm p := by
  cases sz
  · exact perm_write8 _ _ _ _
  · exact perm_write16 _ _ _ _
  · exact perm_write32 _ _ _ _
  · exact perm_write64 _ _ _ _
  · exact perm_write128 _ _ _ _

private theorem isLazyFree_writeSimdSized_false (m : Arm64.Memory) (sz : Arm64.SimdMemSize) (a p : BitVec 64)
    (v : BitVec 128) (h : m.isLazyFree p = false) : (m.writeSimdSized sz a v).isLazyFree p = false := by
  cases sz
  · exact isLazyFree_write8_false _ _ _ _ h
  · exact isLazyFree_write16_false _ _ _ _ h
  · exact isLazyFree_write32_false _ _ _ _ h
  · exact isLazyFree_write64_false _ _ _ _ h
  · exact isLazyFree_write128_false _ _ _ _ h

private theorem perm_simdStoreRegs (sz : Arm64.SimdMemSize) (rd : BitVec 5 → BitVec 128)
    (n : Nat) (vt : BitVec 5) (ea p : BitVec 64) (m : Arm64.Memory) :
    (Arm64.simdStoreRegs sz rd n vt ea m).perm p = m.perm p := by
  induction n generalizing vt ea m with
  | zero => rfl
  | succ k ih =>
    simp only [Arm64.simdStoreRegs]
    rw [ih, perm_writeSimdSized]

private theorem isLazyFree_simdStoreRegs_false (sz : Arm64.SimdMemSize) (rd : BitVec 5 → BitVec 128)
    (n : Nat) (vt : BitVec 5) (ea p : BitVec 64) (m : Arm64.Memory)
    (h : m.isLazyFree p = false) :
    (Arm64.simdStoreRegs sz rd n vt ea m).isLazyFree p = false := by
  induction n generalizing vt ea m with
  | zero => exact h
  | succ k ih =>
    simp only [Arm64.simdStoreRegs]
    exact ih _ _ _ (isLazyFree_writeSimdSized_false _ _ _ _ _ h)

private theorem mem_evalSvc_noSyscalls (s : Arm64.State) :
    (Arm64.evalSvc Arm64.noSyscalls s).mem = s.mem := by
  simp only [Arm64.evalSvc, Arm64.noSyscalls, Arm64.State.setStatus, ite_self]

private theorem mem_optPState (s : Arm64.State) (optPs : Option Arm64.PState) :
    (match optPs with | some ps => s.setPState ps | none => s).mem = s.mem := by
  cases optPs <;> rfl

private theorem mem_addSubImm (w op rd rn imm12 s12 s) :
    (Arm64.execAddSubImm w op rd rn imm12 s12 s).mem = s.mem := by
  simp only [Arm64.execAddSubImm, Arm64.State.advancePC, Arm64.State.writeReg,
    Arm64.State.writeReg64, Arm64.State.setPState]
  rcases Arm64.evalAddSub w op (s.readReg w rn) _ none with ⟨_, _ | _⟩ <;> rfl
private theorem mem_logicalImm (w op rd rn mask s) :
    (Arm64.execLogicalImm w op rd rn mask s).mem = s.mem := by
  simp only [Arm64.execLogicalImm, Arm64.State.advancePC, Arm64.State.writeReg,
    Arm64.State.writeReg64, Arm64.State.setPState]
  rcases Arm64.evalLogical w op (s.readReg w rn) mask s.pstate with ⟨_, _ | _⟩ <;> rfl
private theorem mem_moveWide (w op rd imm16 hw s) :
    (Arm64.execMoveWide w op rd imm16 hw s).mem = s.mem := by
  unfold Arm64.execMoveWide; cases op <;> rfl
private theorem mem_bitfield (w op rd rn immr imms s) :
    (Arm64.execBitfield w op rd rn immr imms s).mem = s.mem := by
  simp only [Arm64.execBitfield, Arm64.State.advancePC]; rfl
private theorem mem_logicalShift (w op rd rn rm sh amt s) :
    (Arm64.execLogicalShift w op rd rn rm sh amt s).mem = s.mem := by
  simp only [Arm64.execLogicalShift, Arm64.State.advancePC]
  rcases Arm64.evalLogical w op _ _ s.pstate with ⟨_, _ | _⟩ <;> rfl
private theorem mem_addSubShift (w op rd rn rm sh amt s) :
    (Arm64.execAddSubShift w op rd rn rm sh amt s).mem = s.mem := by
  simp only [Arm64.execAddSubShift, Arm64.State.advancePC]
  rcases Arm64.evalAddSub w op _ _ none with ⟨_, _ | _⟩ <;> rfl
private theorem mem_addSubExt (w op rd rn rm ext amt s) :
    (Arm64.execAddSubExt w op rd rn rm ext amt s).mem = s.mem := by
  simp only [Arm64.execAddSubExt, Arm64.State.advancePC]
  rcases Arm64.evalAddSub w op _ _ none with ⟨_, _ | _⟩ <;> rfl
private theorem mem_addSubCarry (w op rd rn rm s) :
    (Arm64.execAddSubCarry w op rd rn rm s).mem = s.mem := by
  simp only [Arm64.execAddSubCarry, Arm64.State.advancePC]
  rcases Arm64.evalAddSub w op _ _ (some s.pstate.c) with ⟨_, _ | _⟩ <;> rfl
private theorem mem_condCompare (w isSub isImm rn iv rm nzcv cond s) :
    (Arm64.execCondCompare w isSub isImm rn iv rm nzcv cond s).mem = s.mem := by
  unfold Arm64.execCondCompare
  by_cases hc : Arm64.ConditionHolds cond s.pstate = true
  · simp only [hc, ↓reduceIte, Arm64.State.advancePC]
    rcases Arm64.evalAddSub w _ _ _ none with ⟨_, _ | _⟩ <;> rfl
  · simp only [hc, Bool.false_eq_true, ↓reduceIte]; rfl
private theorem mem_condSelect (w op rd rn rm cond s) :
    (Arm64.execCondSelect w op rd rn rm cond s).mem = s.mem := rfl
private theorem mem_dataProc1 (w op rd rn s) :
    (Arm64.execDataProc1 w op rd rn s).mem = s.mem := by
  unfold Arm64.execDataProc1; cases op <;> simp only [Arm64.State.advancePC]
  all_goals rfl
private theorem mem_dataProc2 (w op rd rn rm s) :
    (Arm64.execDataProc2 w op rd rn rm s).mem = s.mem := rfl
private theorem mem_dataProc3 (w op rd rn rm ra s) :
    (Arm64.execDataProc3 w op rd rn rm ra s).mem = s.mem := rfl
private theorem mem_applySimdResult (s rd res) :
    (Arm64.applySimdResult s rd res).mem = s.mem := by
  unfold Arm64.applySimdResult; cases res <;> rfl
private theorem mem_ldr (w sz sg rt addr s) :
    (Arm64.execLdr w sz sg rt addr s).mem = s.mem := by
  unfold Arm64.execLdr
  by_cases h1 : (!Arm64.checkAddrSPAligned s addr) = true
  · simp only [h1, ↓reduceIte]; rfl
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : (!s.mem.canRead (Arm64.evalAddrMode s addr).1 sz.bytes) = true
    · simp only [h2, ↓reduceIte]; rfl
    · simp only [h2, Bool.false_eq_true, ↓reduceIte, Arm64.State.advancePC]
      rcases (Arm64.evalAddrMode s addr).2 with _ | ⟨_, _⟩ <;> rfl
private theorem mem_ldrLit (w sz sg rt off s) :
    (Arm64.execLdrLit w sz sg rt off s).mem = s.mem := by
  unfold Arm64.execLdrLit
  by_cases h : (!s.mem.canRead (s.pc + off) sz.bytes) = true
  · simp only [h, ↓reduceIte]; rfl
  · simp only [h, Bool.false_eq_true, ↓reduceIte]; rfl
private theorem mem_writeReg64 (s : Arm64.State) (r : Arm64.Reg) (v : BitVec 64) :
    (s.writeReg64 r v).mem = s.mem := by
  cases r <;> rfl

private theorem mem_writeReg32 (s : Arm64.State) (r : Arm64.Reg) (v : BitVec 32) :
    (s.writeReg32 r v).mem = s.mem := by
  cases r <;> rfl

private theorem mem_ite {c : Bool} {t e : Arm64.State} {m : Arm64.Memory}
    (ht : t.mem = m) (he : e.mem = m) : (if c = true then t else e).mem = m := by
  cases c <;> simp [ht, he]

private theorem mem_writeReg (s : Arm64.State) (w : Arm64.Width) (r : Arm64.Reg) (v : BitVec 64) :
    (s.writeReg w r v).mem = s.mem := by
  cases w <;> cases r <;> rfl

private theorem mem_ldp (w sg rt1 rt2 addr s) :
    (Arm64.execLdp w sg rt1 rt2 addr s).mem = s.mem := by
  unfold Arm64.execLdp
  by_cases h1 : (!Arm64.checkAddrSPAligned s addr) = true
  · simp only [h1, ↓reduceIte]; rfl
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    cases w <;> cases sg <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> split <;>
      first
      | rfl
      | (rcases (Arm64.evalAddrMode s addr).2 with _ | ⟨_, _⟩ <;>
          simp only [Arm64.State.advancePC, mem_writeReg, mem_writeReg64])

private theorem perm_lazy_of_mem_eq {s' s : Arm64.State} (h : s'.mem = s.mem) :
    (∀ p, s'.mem.perm p = s.mem.perm p) ∧ (∀ p, s.mem.isLazyFree p = false → s'.mem.isLazyFree p = false) :=
  ⟨fun p => by rw [h], fun p hp => by rw [h]; exact hp⟩

private theorem mem_applySimdSatResult (s rd res sat) :
    (Arm64.applySimdSatResult s rd res sat).mem = s.mem := by
  unfold Arm64.applySimdSatResult; cases res <;> cases sat <;> rfl

private theorem mem_simdLoadRegs (sz : Arm64.SimdMemSize) (m : Arm64.Memory)
    (n : Nat) (vt : BitVec 5) (ea : BitVec 64) (s : Arm64.State) :
    (Arm64.simdLoadRegs sz m n vt ea s).mem = s.mem := by
  induction n generalizing vt ea s with
  | zero => rfl
  | succ k ih => simp only [Arm64.simdLoadRegs]; rw [ih]; rfl

private theorem perm_execStr (sz rt addr s p) :
    (Arm64.execStr sz rt addr s).mem.perm p = s.mem.perm p := by
  unfold Arm64.execStr
  by_cases h1 : (!Arm64.checkAddrSPAligned s addr) = true
  · simp only [h1, ↓reduceIte]; rfl
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : (!s.mem.canWrite (Arm64.evalAddrMode s addr).1 sz.bytes) = true
    · simp only [h2, ↓reduceIte]; rfl
    · simp only [h2, Bool.false_eq_true, ↓reduceIte]
      cases (Arm64.evalAddrMode s addr).2 <;>
        simp only [Arm64.State.advancePC, Arm64.State.setMem, Arm64.State.writeReg64, perm_writeSized]

private theorem lazy_execStr (sz rt addr s p) (hp : s.mem.isLazyFree p = false) :
    (Arm64.execStr sz rt addr s).mem.isLazyFree p = false := by
  unfold Arm64.execStr
  by_cases h1 : (!Arm64.checkAddrSPAligned s addr) = true
  · simp only [h1, ↓reduceIte]; exact hp
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : (!s.mem.canWrite (Arm64.evalAddrMode s addr).1 sz.bytes) = true
    · simp only [h2, ↓reduceIte]; exact hp
    · simp only [h2, Bool.false_eq_true, ↓reduceIte]
      cases (Arm64.evalAddrMode s addr).2 <;>
        simp only [Arm64.State.advancePC, Arm64.State.setMem, Arm64.State.writeReg64]
      · exact isLazyFree_writeSized_false _ _ _ _ _ hp
      · exact isLazyFree_writeSized_false _ _ _ _ _ hp

private theorem perm_execStp (w rt1 rt2 addr s p) :
    (Arm64.execStp w rt1 rt2 addr s).mem.perm p = s.mem.perm p := by
  unfold Arm64.execStp
  by_cases h1 : (!Arm64.checkAddrSPAligned s addr) = true
  · simp only [h1, ↓reduceIte]; rfl
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    cases w <;> dsimp only <;> split <;>
      first | rfl | (cases (Arm64.evalAddrMode s addr).2 <;>
        simp only [Arm64.State.advancePC, Arm64.State.setMem, Arm64.State.writeReg64, perm_writeSized])

private theorem lazy_execStp (w rt1 rt2 addr s p) (hp : s.mem.isLazyFree p = false) :
    (Arm64.execStp w rt1 rt2 addr s).mem.isLazyFree p = false := by
  unfold Arm64.execStp
  by_cases h1 : (!Arm64.checkAddrSPAligned s addr) = true
  · simp only [h1, ↓reduceIte]; exact hp
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    cases w <;> dsimp only <;> split <;>
      first | exact hp | (cases (Arm64.evalAddrMode s addr).2 <;>
        simp only [Arm64.State.advancePC, Arm64.State.setMem, Arm64.State.writeReg64] <;>
        exact isLazyFree_writeSized_false _ _ _ _ _ (isLazyFree_writeSized_false _ _ _ _ _ hp))

private theorem execInst_noSyscalls_perm_lazy (inst : Arm64.Instr) (s : Arm64.State) :
    (∀ p, (Arm64.execInstWithSvc (Arm64.evalSvc Arm64.noSyscalls) inst s).mem.perm p = s.mem.perm p) ∧
    (∀ p, s.mem.isLazyFree p = false →
      (Arm64.execInstWithSvc (Arm64.evalSvc Arm64.noSyscalls) inst s).mem.isLazyFree p = false) := by
  have hmem_core : ∀ (f : Arm64.State), f.mem = s.mem →
      (∀ p, f.mem.perm p = s.mem.perm p) ∧ (∀ p, s.mem.isLazyFree p = false → f.mem.isLazyFree p = false) :=
    fun _ => perm_lazy_of_mem_eq
  cases inst with
  | ldr w sz sg rt a => exact perm_lazy_of_mem_eq (mem_ldr w sz sg rt a s)
  | ldrLit w sg rt off => exact perm_lazy_of_mem_eq (mem_ldrLit w _ sg rt off s)
  | str sz rt a => exact ⟨fun p => perm_execStr sz rt a s p, fun p hp => lazy_execStr sz rt a s p hp⟩
  | ldp w sg rt1 rt2 a => exact perm_lazy_of_mem_eq (mem_ldp w sg rt1 rt2 a s)
  | stp w rt1 rt2 a => exact ⟨fun p => perm_execStp w rt1 rt2 a s p, fun p hp => lazy_execStp w rt1 rt2 a s p hp⟩
  | ldnp sz rn rt rt2 off => exact perm_lazy_of_mem_eq (mem_ldp _ false rt rt2 (.Offset rn off) s)
  | stnp sz rn rt rt2 off => exact ⟨fun p => perm_execStp _ rt rt2 (.Offset rn off) s p,
      fun p hp => lazy_execStp _ rt rt2 (.Offset rn off) s p hp⟩
  | addSubImm w op rd rn i12 s12 => exact perm_lazy_of_mem_eq (mem_addSubImm w op rd rn i12 s12 s)
  | logicalImm w op rd rn m => exact perm_lazy_of_mem_eq (mem_logicalImm w op rd rn m s)
  | moveWide w op rd i16 hw => exact perm_lazy_of_mem_eq (mem_moveWide w op rd i16 hw s)
  | bitfield w op rd rn ir is => exact perm_lazy_of_mem_eq (mem_bitfield w op rd rn ir is s)
  | logicalShift w op rd rn rm sh a => exact perm_lazy_of_mem_eq (mem_logicalShift w op rd rn rm sh a s)
  | addSubShift w op rd rn rm sh a => exact perm_lazy_of_mem_eq (mem_addSubShift w op rd rn rm sh a s)
  | addSubExt w op rd rn rm ex a => exact perm_lazy_of_mem_eq (mem_addSubExt w op rd rn rm ex a s)
  | addSubCarry w op rd rn rm => exact perm_lazy_of_mem_eq (mem_addSubCarry w op rd rn rm s)
  | condCompareReg w b rn rm nz c => exact perm_lazy_of_mem_eq (mem_condCompare w b false rn 0#64 rm nz c s)
  | condCompareImm w b rn i5 nz c => exact perm_lazy_of_mem_eq (mem_condCompare w b true rn _ .xzr nz c s)
  | condSelect w op rd rn rm c => exact perm_lazy_of_mem_eq (mem_condSelect w op rd rn rm c s)
  | dataProc1 w op rd rn => exact perm_lazy_of_mem_eq (mem_dataProc1 w op rd rn s)
  | dataProc2 w op rd rn rm => exact perm_lazy_of_mem_eq (mem_dataProc2 w op rd rn rm s)
  | dataProc3 w op rd rn rm ra => exact perm_lazy_of_mem_eq (mem_dataProc3 w op rd rn rm ra s)
  | cryptoSha2Reg op rn rd => exact perm_lazy_of_mem_eq (mem_applySimdResult s rd _)
  | cryptoSha3Reg op rm rn rd => exact perm_lazy_of_mem_eq (mem_applySimdResult s rd _)
  | system isHalt imm =>
    apply hmem_core; dsimp only [Arm64.execInstWithSvc]
    split; · split <;> rfl
    · split; · exact mem_evalSvc_noSyscalls s
      · rfl
  | ldarStlr sz isLoad rn rt =>
    simp only [Arm64.execInstWithSvc]
    split; · exact hmem_core _ rfl
    · split; · exact hmem_core _ rfl
      · cases isLoad <;> simp only [Bool.false_eq_true, ↓reduceIte]
        · split; · exact hmem_core _ rfl
          · constructor
            · intro p; exact perm_writeSized _ _ _ _ _
            · intro p hp; exact isLazyFree_writeSized_false _ _ _ _ _ hp
        · split; · exact hmem_core _ rfl
          · apply hmem_core; simp only [Arm64.State.advancePC, mem_writeReg]
  | stxr sz _rel rs rn rt =>
    simp only [Arm64.execInstWithSvc]
    split; · exact hmem_core _ rfl
    · split; · exact hmem_core _ rfl
      · split; · exact hmem_core _ rfl
        · split; · exact hmem_core _ rfl
          · constructor
            · intro p; exact perm_writeSized _ _ _ _ _
            · intro p hp; exact isLazyFree_writeSized_false _ _ _ _ _ hp
  | stpSimd sz vt1 vt2 a =>
    simp only [Arm64.execInstWithSvc]
    split; · exact hmem_core _ rfl
    · cases sz <;> dsimp only <;> split <;>
        first
        | exact hmem_core _ rfl
        | (rcases (Arm64.evalAddrMode s a).2 with _ | ⟨_, _⟩
           · exact ⟨fun p => by simp only [Arm64.State.advancePC, Arm64.State.setMem, perm_writeSimdSized],
                    fun p hp => by simp only [Arm64.State.advancePC, Arm64.State.setMem]
                                   exact isLazyFree_writeSimdSized_false _ _ _ _ _ (isLazyFree_writeSimdSized_false _ _ _ _ _ hp)⟩
           · exact ⟨fun p => by simp only [Arm64.State.advancePC, mem_writeReg64, Arm64.State.setMem, perm_writeSimdSized],
                    fun p hp => by simp only [Arm64.State.advancePC, mem_writeReg64, Arm64.State.setMem]
                                   exact isLazyFree_writeSimdSized_false _ _ _ _ _ (isLazyFree_writeSimdSized_false _ _ _ _ _ hp)⟩)
  | strSimd sz vt a =>
    simp only [Arm64.execInstWithSvc]
    split; · exact hmem_core _ rfl
    · split; · exact hmem_core _ rfl
      · cases (Arm64.evalAddrMode s a).2 <;> constructor
        · intro p; exact perm_writeSimdSized _ _ _ _ _
        · intro p hp; exact isLazyFree_writeSimdSized_false _ _ _ _ _ hp
        · intro p; exact perm_writeSimdSized _ _ _ _ _
        · intro p hp; exact isLazyFree_writeSimdSized_false _ _ _ _ _ hp
  | st1SinglePost q rm opc sB sz rn vt =>
    simp only [Arm64.execInstWithSvc]
    split; · exact hmem_core _ rfl
    · split; · exact hmem_core _ rfl
      · by_cases hc0 : (opc.extractLsb' 1 2 == 0#2) = true
        · simp only [hc0, ↓reduceIte]
          split; · exact hmem_core _ rfl
          · constructor
            · intro p; exact perm_write8 _ _ _ _
            · intro p hp; exact isLazyFree_write8_false _ _ _ _ hp
        · simp only [hc0, Bool.false_eq_true, ↓reduceIte]
          by_cases hc1 : (opc.extractLsb' 1 2 == 1#2) = true
          · simp only [hc1, ↓reduceIte]
            split; · exact hmem_core _ rfl
            · constructor
              · intro p; exact perm_write16 _ _ _ _
              · intro p hp; exact isLazyFree_write16_false _ _ _ _ hp
          · simp only [hc1, Bool.false_eq_true, ↓reduceIte]
            by_cases hc2 : (sz.extractLsb' 0 1 == 0#1) = true
            · simp only [hc2, ↓reduceIte]
              split; · exact hmem_core _ rfl
              · constructor
                · intro p; exact perm_write32 _ _ _ _
                · intro p hp; exact isLazyFree_write32_false _ _ _ _ hp
            · simp only [hc2, Bool.false_eq_true, ↓reduceIte]
              split; · exact hmem_core _ rfl
              · constructor
                · intro p; exact perm_write64 _ _ _ _
                · intro p hp; exact isLazyFree_write64_false _ _ _ _ hp
  | stxp sz _rel rs rn rt rt2 =>
    simp only [Arm64.execInstWithSvc]
    split; · exact hmem_core _ rfl
    · split; · exact hmem_core _ rfl
      · split; · exact hmem_core _ rfl
        · split; · exact hmem_core _ rfl
          · constructor
            · intro p; simp only [Arm64.State.advancePC, mem_writeReg, Arm64.State.setMem]
              rw [perm_writeSized, perm_writeSized]
            · intro p hp; simp only [Arm64.State.advancePC, mem_writeReg, Arm64.State.setMem]
              exact isLazyFree_writeSized_false _ _ _ _ _ (isLazyFree_writeSized_false _ _ _ _ _ hp)
  | cas sz _a _r rs rn rt =>
    simp only [Arm64.execInstWithSvc]
    split; · exact hmem_core _ rfl
    · split; · exact hmem_core _ rfl
      · split; · exact hmem_core _ rfl
        · cases sz <;> dsimp only <;> split <;>
            first
            | exact ⟨fun p => by simp only [Arm64.State.advancePC, mem_writeReg, Arm64.State.setMem]; rw [perm_writeSized],
                     fun p hp => by simp only [Arm64.State.advancePC, mem_writeReg, Arm64.State.setMem]
                                    exact isLazyFree_writeSized_false _ _ _ _ _ hp⟩
            | (apply hmem_core; simp only [Arm64.State.advancePC, mem_writeReg])
  | casp sz _a _r rs rs2 rn rt rt2 =>
    simp only [Arm64.execInstWithSvc]
    split; · exact hmem_core _ rfl
    · split; · exact hmem_core _ rfl
      · split; · exact hmem_core _ rfl
        · cases sz <;> dsimp only <;> split <;>
            first
            | exact ⟨fun p => by simp only [Arm64.State.advancePC, mem_writeReg, Arm64.State.setMem]; rw [perm_writeSized, perm_writeSized],
                     fun p hp => by simp only [Arm64.State.advancePC, mem_writeReg, Arm64.State.setMem]
                                    exact isLazyFree_writeSized_false _ _ _ _ _ (isLazyFree_writeSized_false _ _ _ _ _ hp)⟩
            | (apply hmem_core; simp only [Arm64.State.advancePC, mem_writeReg])
  | atomicRmw op sz _a _r rs rn rt =>
    simp only [Arm64.execInstWithSvc]
    split; · exact hmem_core _ rfl
    · split; · exact hmem_core _ rfl
      · split; · exact hmem_core _ rfl
        · constructor
          · intro p; simp only [Arm64.State.advancePC, mem_writeReg, Arm64.State.setMem]
            exact perm_writeSized _ _ _ _ _
          · intro p hp; simp only [Arm64.State.advancePC, mem_writeReg, Arm64.State.setMem]
            exact isLazyFree_writeSized_false _ _ _ _ _ hp
  | ldapurStlur sz opc rn rt off =>
    simp only [Arm64.execInstWithSvc]
    split; · exact hmem_core _ rfl
    · split; · exact hmem_core _ rfl
      · split
        · split; · exact hmem_core _ rfl
          · constructor
            · intro p; exact perm_writeSized _ _ _ _ _
            · intro p hp; exact isLazyFree_writeSized_false _ _ _ _ _ hp
        · split; · exact hmem_core _ rfl
          · split
            · exact hmem_core _ rfl
            · split <;> exact hmem_core _ rfl
  | stnpSimd sz vt1 vt2 rn off =>
    simp only [Arm64.execInstWithSvc]
    split; · exact hmem_core _ rfl
    · split; · exact hmem_core _ rfl
      · constructor
        · intro p; simp only [Arm64.State.advancePC, Arm64.State.setMem, perm_writeSimdSized]
        · intro p hp; exact isLazyFree_writeSimdSized_false _ _ _ _ _ (isLazyFree_writeSimdSized_false _ _ _ _ _ hp)
  | simdLdSt1Single isLoad q postIdx rm opc sB sz rn vt =>
    dsimp only [Arm64.execInstWithSvc]
    by_cases hv : (!Arm64.validSimdLdSt1Single opc sB sz) = true
    · simp only [hv, ↓reduceIte]; exact ⟨fun _ => trivial, fun _ hp => hp⟩
    · simp only [hv, Bool.false_eq_true, ↓reduceIte]
      by_cases hsp : (!Arm64.checkRegSPAligned s rn) = true
      · simp only [hsp, ↓reduceIte]; exact hmem_core _ rfl
      · simp only [hsp, Bool.false_eq_true, ↓reduceIte]
        by_cases hc1 : (opc.extractLsb' 1 2 == 0#2) = true
        · simp only [hc1, ↓reduceIte]
          cases isLoad <;> cases postIdx <;> simp only [Bool.false_eq_true, ↓reduceIte]
          · split; · exact hmem_core _ rfl
            · constructor
              · intro p; simp only [Arm64.State.advancePC, Arm64.State.setMem]; exact perm_writeSized _ _ _ _ _
              · intro p hp; simp only [Arm64.State.advancePC, Arm64.State.setMem]
                exact isLazyFree_writeSized_false _ _ _ _ _ hp
          · split; · exact hmem_core _ rfl
            · constructor
              · intro p; simp only [Arm64.State.advancePC, mem_writeReg64, Arm64.State.setMem]
                exact perm_writeSized _ _ _ _ _
              · intro p hp; simp only [Arm64.State.advancePC, mem_writeReg64, Arm64.State.setMem]
                exact isLazyFree_writeSized_false _ _ _ _ _ hp
          · split; · exact hmem_core _ rfl
            · exact hmem_core _ rfl
          · split; · exact hmem_core _ rfl
            · apply hmem_core; simp only [Arm64.State.advancePC, mem_writeReg64]; rfl
        · simp only [hc1, Bool.false_eq_true, ↓reduceIte]
          by_cases hc2 : (opc.extractLsb' 1 2 == 1#2) = true
          · simp only [hc2, ↓reduceIte]
            cases isLoad <;> cases postIdx <;> simp only [Bool.false_eq_true, ↓reduceIte]
            · split; · exact hmem_core _ rfl
              · constructor
                · intro p; simp only [Arm64.State.advancePC, Arm64.State.setMem]; exact perm_writeSized _ _ _ _ _
                · intro p hp; simp only [Arm64.State.advancePC, Arm64.State.setMem]
                  exact isLazyFree_writeSized_false _ _ _ _ _ hp
            · split; · exact hmem_core _ rfl
              · constructor
                · intro p; simp only [Arm64.State.advancePC, mem_writeReg64, Arm64.State.setMem]
                  exact perm_writeSized _ _ _ _ _
                · intro p hp; simp only [Arm64.State.advancePC, mem_writeReg64, Arm64.State.setMem]
                  exact isLazyFree_writeSized_false _ _ _ _ _ hp
            · split; · exact hmem_core _ rfl
              · exact hmem_core _ rfl
            · split; · exact hmem_core _ rfl
              · apply hmem_core; simp only [Arm64.State.advancePC, mem_writeReg64]; rfl
          · simp only [hc2, Bool.false_eq_true, ↓reduceIte]
            by_cases hc3 : (sz.extractLsb' 0 1 == 0#1) = true
            · simp only [hc3, ↓reduceIte]
              cases isLoad <;> cases postIdx <;> simp only [Bool.false_eq_true, ↓reduceIte]
              · split; · exact hmem_core _ rfl
                · constructor
                  · intro p; simp only [Arm64.State.advancePC, Arm64.State.setMem]; exact perm_writeSized _ _ _ _ _
                  · intro p hp; simp only [Arm64.State.advancePC, Arm64.State.setMem]
                    exact isLazyFree_writeSized_false _ _ _ _ _ hp
              · split; · exact hmem_core _ rfl
                · constructor
                  · intro p; simp only [Arm64.State.advancePC, mem_writeReg64, Arm64.State.setMem]
                    exact perm_writeSized _ _ _ _ _
                  · intro p hp; simp only [Arm64.State.advancePC, mem_writeReg64, Arm64.State.setMem]
                    exact isLazyFree_writeSized_false _ _ _ _ _ hp
              · split; · exact hmem_core _ rfl
                · exact hmem_core _ rfl
              · split; · exact hmem_core _ rfl
                · apply hmem_core; simp only [Arm64.State.advancePC, mem_writeReg64]; rfl
            · simp only [hc3, Bool.false_eq_true, ↓reduceIte]
              cases isLoad <;> cases postIdx <;> simp only [Bool.false_eq_true, ↓reduceIte]
              · split; · exact hmem_core _ rfl
                · constructor
                  · intro p; simp only [Arm64.State.advancePC, Arm64.State.setMem]; exact perm_writeSized _ _ _ _ _
                  · intro p hp; simp only [Arm64.State.advancePC, Arm64.State.setMem]
                    exact isLazyFree_writeSized_false _ _ _ _ _ hp
              · split; · exact hmem_core _ rfl
                · constructor
                  · intro p; simp only [Arm64.State.advancePC, mem_writeReg64, Arm64.State.setMem]
                    exact perm_writeSized _ _ _ _ _
                  · intro p hp; simp only [Arm64.State.advancePC, mem_writeReg64, Arm64.State.setMem]
                    exact isLazyFree_writeSized_false _ _ _ _ _ hp
              · split; · exact hmem_core _ rfl
                · exact hmem_core _ rfl
              · split; · exact hmem_core _ rfl
                · apply hmem_core; simp only [Arm64.State.advancePC, mem_writeReg64]; rfl
  | simdLdSt1Multi isLoad q _sz nregs rn postIdx rm vt =>
    dsimp only [Arm64.execInstWithSvc]
    by_cases hsp : (!Arm64.checkRegSPAligned s rn) = true
    · simp only [hsp, ↓reduceIte]; exact hmem_core _ rfl
    · simp only [hsp, Bool.false_eq_true, ↓reduceIte]
      cases isLoad <;> cases postIdx <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · split; · exact hmem_core _ rfl
        · constructor
          · intro p; exact perm_simdStoreRegs _ _ _ _ _ _ _
          · intro p hp; exact isLazyFree_simdStoreRegs_false _ _ _ _ _ _ _ hp
      · split; · exact hmem_core _ rfl
        · constructor
          · intro p; simp only [Arm64.State.advancePC, mem_writeReg64, Arm64.State.setMem]
            exact perm_simdStoreRegs _ _ _ _ _ _ _
          · intro p hp; simp only [Arm64.State.advancePC, mem_writeReg64, Arm64.State.setMem]
            exact isLazyFree_simdStoreRegs_false _ _ _ _ _ _ _ hp
      · split; · exact hmem_core _ rfl
        · apply hmem_core; simp only [Arm64.State.advancePC, mem_simdLoadRegs]
      · split; · exact hmem_core _ rfl
        · apply hmem_core; simp only [Arm64.State.advancePC, mem_writeReg64, mem_simdLoadRegs]
  | simdLdStMulti isLoad q sz selem rn postIdx rm vt =>
    dsimp only [Arm64.execInstWithSvc]
    by_cases hv : ((sz == 3#2 && !q) || !(selem == 2 || selem == 3 || selem == 4)) = true
    · simp only [hv, ↓reduceIte]; exact ⟨fun _ => trivial, fun _ hp => hp⟩
    · simp only [hv, Bool.false_eq_true, ↓reduceIte]
      by_cases hsp : (!Arm64.checkRegSPAligned s rn) = true
      · simp only [hsp, ↓reduceIte]; exact hmem_core _ rfl
      · simp only [hsp, Bool.false_eq_true, ↓reduceIte]
        cases isLoad <;> cases postIdx <;> simp only [Bool.false_eq_true, ↓reduceIte]
        · split; · exact hmem_core _ rfl
          · constructor
            · intro p; exact perm_simdStoreRegs _ _ _ _ _ _ _
            · intro p hp; exact isLazyFree_simdStoreRegs_false _ _ _ _ _ _ _ hp
        · split; · exact hmem_core _ rfl
          · constructor
            · intro p; simp only [Arm64.State.advancePC, mem_writeReg64, Arm64.State.setMem]
              exact perm_simdStoreRegs _ _ _ _ _ _ _
            · intro p hp; simp only [Arm64.State.advancePC, mem_writeReg64, Arm64.State.setMem]
              exact isLazyFree_simdStoreRegs_false _ _ _ _ _ _ _ hp
        · split; · exact hmem_core _ rfl
          · apply hmem_core; simp only [Arm64.State.advancePC]; repeat (first | rfl | split)
        · split; · exact hmem_core _ rfl
          · apply hmem_core; simp only [Arm64.State.advancePC, mem_writeReg64]; repeat (first | rfl | split)
  | dcZva rt =>
    simp only [Arm64.execInstWithSvc]
    split; · exact hmem_core _ rfl
    · constructor
      · intro p; exact perm_simdStoreRegs _ _ _ _ _ _ _
      · intro p hp; exact isLazyFree_simdStoreRegs_false _ _ _ _ _ _ _ hp
  | _ =>
    apply hmem_core; dsimp only [Arm64.execInstWithSvc]
    repeat (first
      | rfl
      | apply mem_ite
      | rw [Arm64.State.advancePC]
      | rw [mem_applySimdSatResult]
      | rw [mem_applySimdResult]
      | split)

theorem dwalk_noSyscalls_perm_lazy {base : BitVec 64} {words : List (BitVec 32)}
    {mkEv : Arm64.Instr → Arm64.State → Event} {d : Nat} {s t : Arm64.State} {evs : List Event}
    (hw : DWalk (Arm64.Program.ofWords base words [] Arm64.noSyscalls) mkEv d s t evs) :
    (∀ p, t.mem.perm p = s.mem.perm p) ∧
    (∀ p, s.mem.isLazyFree p = false → t.mem.isLazyFree p = false) := by
  induction hw with
  | @last s i _ _ _ _ =>
    exact execInst_noSyscalls_perm_lazy i s
  | @step _ s _ i _ _ _ _ _ ih =>
    have hstep := execInst_noSyscalls_perm_lazy i s
    exact ⟨fun p => (ih.1 p).trans (hstep.1 p), fun p hp => ih.2 p (hstep.2 p hp)⟩


end Lantern.Proofs.ARM64.lantern_merkle_add
