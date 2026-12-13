import LanternProofs.ARM64.lantern_is_merge_transition_complete.Frame

/-! Retire the five pointer-ABI setup instructions before each linked BL. -/
namespace Lantern.Proofs.ARM64.lantern_is_merge_transition_complete

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.IsMergeTransitionComplete
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option maxRecDepth 12000
set_option maxHeartbeats 3500000

def scanOffset (p : Preset) (sc : Scan) : Nat :=
  (match sc with
    | .packed => 0x34
    | .words => 0x54
    | .feeAndHash => 0x80
    | .transactions => 0xa0) - (if p = .minimal then 8 else 0)

def wrapperPC (e : Env) (off : Nat) : Lantern.Reference.Address := e.base + 64#64 + addr off

def row (e : Env) (off : Nat) (ac : List DataAccess := []) (target : Option (BitVec 64) := none) : Event :=
  ⟨wrapperPC e off, addr (frameBase e), ac, target⟩

def setupTrace (e : Env) (p : Preset) (sc : Scan) : List Event :=
  let k := scanOffset p sc
  [row e k, row e (k+4), row e (k+8) [⟨true, addr (lenSlot e), 8⟩], row e (k+12), row e (k+16)]

theorem scanCallSite (p : Preset) (sc : Scan) : scanOffset p sc + 20 ∈ callSites p := by
  cases p <;> cases sc <;> decide

def spanInstr (sc : Scan) : Instr := .addSubImm .W64 .ADD (.gpr 0) (.gpr 19)
  (BitVec.ofNat 12 sc.offset) false

def countInstr (sc : Scan) : Instr := .moveWide .W64 .MOVZ (.gpr 1) (BitVec.ofNat 16 sc.length) 0

def saveCount : Instr := .str .X64 (.gpr 1) (.Offset .sp 104#64)
def countPtr : Instr := .addSubImm .W64 .ADD (.gpr 1) .sp 104 false
def flagPtr : Instr := .addSubImm .W64 .ADD (.gpr 2) .sp 112 false

def setupInstr (sc : Scan) : Fin 5 → Instr
  | 0 => spanInstr sc
  | 1 => countInstr sc
  | 2 => saveCount
  | 3 => countPtr
  | 4 => flagPtr

theorem setupDecoded (p : Preset) (sc : Scan) (i : Fin 5) :
    let o := scanOffset p sc + 4 * i.val
    o % 4 = 0 ∧ o / 4 < (linkedWords p).size ∧ Arm64.decode (linkedWords p)[o / 4]! = some (setupInstr sc i) := by
  cases p <;> cases sc <;> decide +revert

structure InFrame (e : Env) (m : Lantern.Reference.Memory) (a : Args) (s : State) : Prop where
  sp : s.sp = addr (frameBase e)
  header : s.readReg64 (.gpr 19) = addr (headerBase m a)
  running : s.status = .Running
  preserved : ∀ p, ¬stack e p → s.mem.read8 p = m p
  readPerm : ∀ p, e.state.mem.canRead p 1 = true → s.mem.canRead p 1 = true
  writePerm : ∀ p, e.state.mem.canWrite p 1 = true → s.mem.canWrite p 1 = true
  loaded : e.prog.CodeLoaded s.mem
  reserved : s.readReg64 (.gpr 18#5) = e.state.readReg64 (.gpr 18#5)
  floating : lantern_all_zero.floatingState s = lantern_all_zero.floatingState e.state

theorem writePerm64 (mem : Arm64.Memory) (a v : Lantern.Reference.Address) (p : Lantern.Reference.Address) :
    (mem.write64 a v).canWrite p 1 = mem.canWrite p 1 := by
  simp only [Arm64.Memory.canWrite, Arm64.Memory.allPerm, perm_write64]

theorem readPerm64 (mem : Arm64.Memory) (a v : Lantern.Reference.Address) (p : Lantern.Reference.Address)
    (h : mem.canRead p 1 = true) : (mem.write64 a v).canRead p 1 = true := by
  simp only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree, perm_write64,
    Bool.and_true, Bool.and_eq_true] at h ⊢
  have hfree : mem.isLazyFree p = false := by
    cases hs : mem.isLazyFree p
    · rfl
    · rw [hs] at h
      cases h.2
  rw [isLazyFree_write64_false _ _ _ _ hfree]
  exact ⟨h.1, rfl⟩

theorem slotByte (e : Env) {m : Lantern.Reference.Memory} {a : Args} (ha : Admit e m a)
    {k j : Nat} (hk : k + 8 ≤ 128) (hj : j < 8) :
    stack e (addr (frameBase e + k) + addr j) := by
  have hf := slotFits ha hk
  have he : addr (frameBase e + k) + addr j = addr (frameBase e + k + j) := by
    exact (BitVec.ofNat_add _ _).symm
  rw [he]
  exact slotInside ha hk _ (within_addr hf hj)

theorem storeKeepsCode {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s : State}
    (ha : Admit e m a) (hc : e.prog.CodeLoaded s.mem)
    {k : Nat} (hk : k + 8 ≤ 128) (value : Lantern.Reference.Address) :
    e.prog.CodeLoaded (s.mem.write64 (addr (frameBase e + k)) value) := by
  obtain ⟨gap, hg⟩ := ha.matching.words
  have hbase : e.prog.base = e.base := by rw [hg]; rfl
  rw [Arm64.Program.CodeLoaded] at hc ⊢
  refine ⟨hc.1, hc.2.1, fun i hi => ?_⟩
  have h := hc.2.2 i hi
  have hp : image e (e.prog.base + addr i) := by
    rw [hbase]
    have hf := ha.entry.placed
    unfold image Within
    have hsum : e.base.toNat + i < 2^64 := by rw [ha.codeSize] at hf; omega
    have hu : (e.base + addr i).toNat = e.base.toNat + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
        Nat.mod_eq_of_lt hsum]
    rw [hu, ha.codeSize]
    omega
  have ho : ¬Within (frameBase e + k) 8 (e.prog.base + addr i) :=
    fun hs => (ha.entry.stackApart _ (slotInside ha hk _ hs)).1 hp
  exact ⟨(read8_write64_outside _ _ (slotFits ha hk) _ _ ho).trans h.1,
    (perm_write64 ..).trans h.2.1, isLazyFree_write64_false _ _ _ _ h.2.2⟩

theorem advancePc (e : Env) (n : Nat) :
    wrapperPC e n + 4#64 = wrapperPC e (n + 4) := by
  unfold wrapperPC addr
  rw [BitVec.add_assoc, BitVec.ofNat_add]

theorem evalAdd (prog : Program) (s : State) (rd rn : Reg) (v : BitVec 12) :
    prog.evalInst (.addSubImm .W64 .ADD rd rn v false) s =
      (s.writeReg64 rd (s.readReg64 rn + v.setWidth 64)).advancePC := by
  simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execAddSubImm, evalAddSub,
    Bool.false_eq_true, ite_false, BitVec.zeroExtend, addWithCarry64_false_res,
    Arm64.State.readReg, Arm64.State.readReg64, Arm64.State.writeReg]

theorem evalMovez (prog : Program) (s : State) (rd : Reg) (v : BitVec 16) :
    prog.evalInst (.moveWide .W64 .MOVZ rd v 0) s =
      (s.writeReg64 rd (v.setWidth 64)).advancePC := by
  simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execMoveWide,
    Arm64.State.writeReg, BitVec.shiftLeft_zero]

theorem evalStoreSp (prog : Program) (s : State) (rt : Reg) (off : Lantern.Reference.Address)
    (hal : s.spAligned = true) (hp : s.mem.canWrite (s.sp + off) 8 = true) :
    prog.evalInst (.str .X64 rt (.Offset .sp off)) s =
      ({ s with mem := s.mem.write64 (s.sp + off) (s.readReg64 rt) }).advancePC := by
  dsimp only [Arm64.Program.evalInst, execInstWithSvc, execStr]
  rw [show checkAddrSPAligned s (.Offset .sp off) = true from hal]
  dsimp only [evalAddrMode, State.readReg64, MemWidth.bytes]
  simp only [hp, Bool.not_true, Bool.false_eq_true, ite_false]
  rfl

theorem stageScan {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s : State}
    (ha : Admit e m a) (hf : InFrame e m a s) (sc : Scan)
    (hs : s.pc = wrapperPC e (scanOffset a.preset sc)) :
    ∃ t ev, (∀ final tail, DWalk e.prog e.mkEvent 0 t final tail →
      DWalk e.prog e.mkEvent 0 s final (ev ++ tail)) ∧ ev.length = 5 ∧
      t.pc = wrapperPC e (scanOffset a.preset sc + 20) ∧ Prepared e m a sc t ∧
      t.mem = s.mem.write64 (addr (lenSlot e)) (addr sc.length) ∧
      (∀ j : BitVec 5, j ≠ 0#5 → j ≠ 1#5 → j ≠ 2#5 →
        t.readReg64 (.gpr j) = s.readReg64 (.gpr j)) ∧
      lantern_all_zero.floatingState t = lantern_all_zero.floatingState s ∧ ev = setupTrace e a.preset sc := by
  let k := scanOffset a.preset sc
  let s₀ := (s.writeReg64 (.gpr 0) (addr (sc.base m a))).advancePC
  let s₁ := (s₀.writeReg64 (.gpr 1) (addr sc.length)).advancePC
  let s₂ := ({ s₁ with mem := s.mem.write64 (addr (lenSlot e)) (addr sc.length) }).advancePC
  let s₃ := (s₂.writeReg64 (.gpr 1) (addr (lenSlot e))).advancePC
  let t := (s₃.writeReg64 (.gpr 2) (addr (flagSlot e))).advancePC
  have hlen : s.sp + 104#64 = addr (lenSlot e) := by
    rw [hf.sp]
    exact (BitVec.ofNat_add _ _).symm
  have hflag : s.sp + 112#64 = addr (flagSlot e) := by
    rw [hf.sp]
    exact (BitVec.ofNat_add _ _).symm
  have hcount : s₁.readReg64 (.gpr 1) = addr sc.length := by
    change (s₀.writeReg64 (.gpr 1) _).readReg64 (.gpr 1) = _
    exact writeReg64_readReg64_same _ _ (by decide) _
  have hsp : s₁.sp = addr (frameBase e) := hf.sp
  have hal : s₁.spAligned = true := by
    unfold State.spAligned
    rw [hsp]
    apply beq_iff_eq.mpr
    apply BitVec.eq_of_toNat_eq
    have hf := slotFits ha (by decide : 0 + 8 ≤ 128)
    unfold Fits at hf
    have hn : (addr (frameBase e)).toNat = frameBase e := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.toNat_and, show (15#64 : BitVec 64).toNat = 2 ^ 4 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, hn, (frameAlign ha).1]
    rfl
  have hw : s₁.mem.canWrite (s₁.sp + 104#64) 8 = true := by
    rw [show s₁.sp + 104#64 = addr (lenSlot e) from hlen]
    apply canWrite8_of_canWrite1
    intro j hj
    exact hf.writePerm _ (ha.entry.stackPerm _ (slotByte e ha (by decide : 104 + 8 ≤ 128) hj)).2
  have ev₀ : e.prog.evalInst (spanInstr sc) s = s₀ := by
    rw [spanInstr, evalAdd, hf.header]
    have hn : (BitVec.ofNat 12 sc.offset).setWidth 64 = addr sc.offset := by cases sc <;> decide
    rw [hn, ← BitVec.ofNat_add]
    rfl
  have ev₁ : e.prog.evalInst (countInstr sc) s₀ = s₁ := by
    rw [countInstr, evalMovez]
    have hn : (BitVec.ofNat 16 sc.length).setWidth 64 = addr sc.length := by cases sc <;> decide
    rw [hn]
  have ev₂ : e.prog.evalInst saveCount s₁ = s₂ := by
    rw [saveCount, evalStoreSp _ _ _ _ hal hw, hcount]
    change ({ s₁ with mem := s.mem.write64 (s.sp + 104#64) (addr sc.length) }).advancePC = _
    rw [hlen]
  have ev₃ : e.prog.evalInst countPtr s₂ = s₃ := by
    rw [countPtr, evalAdd]
    change (s₂.writeReg64 (.gpr 1) (s.sp + 104#64)).advancePC = _
    rw [hlen]
  have ev₄ : e.prog.evalInst flagPtr s₃ = t := by
    rw [flagPtr, evalAdd]
    change (s₃.writeReg64 (.gpr 2) (s.sp + 112#64)).advancePC = _
    rw [hflag]
  have p₀ : s₀.pc = wrapperPC e (k + 4) := by change s.pc + 4#64 = _; rw [hs, advancePc]
  have p₁ : s₁.pc = wrapperPC e (k + 8) := by change s₀.pc + 4#64 = _; rw [p₀, advancePc]
  have p₂ : s₂.pc = wrapperPC e (k + 12) := by change s₁.pc + 4#64 = _; rw [p₁, advancePc]
  have p₃ : s₃.pc = wrapperPC e (k + 16) := by change s₂.pc + 4#64 = _; rw [p₂, advancePc]
  have pt : t.pc = wrapperPC e (k + 20) := by change s₃.pc + 4#64 = _; rw [p₃, advancePc]
  have hc : e.prog.CodeLoaded s₂.mem := storeKeepsCode ha hf.loaded (by decide : 104 + 8 ≤ 128) _
  have fetch (i : Fin 5) (u : State) (hm : e.prog.CodeLoaded u.mem)
      (hp : u.pc = wrapperPC e (k + 4 * i.val)) : e.prog.fetchMem u.mem u.pc = some (setupInstr sc i) := by
    obtain ⟨hal, hsz, hd⟩ := setupDecoded a.preset sc i
    rw [wrapperFetch ha.matching hm hal hsz hp]
    exact hd
  refine ⟨t, [e.mkEvent (spanInstr sc) s, e.mkEvent (countInstr sc) s₀, e.mkEvent saveCount s₁,
    e.mkEvent countPtr s₂, e.mkEvent flagPtr s₃], ?_, rfl, pt, ?_, rfl, ?_, rfl, ?_⟩
  · intro final tail hw
    apply dwalk_flat_step hf.running (fetch 0 s hf.loaded hs) rfl rfl
    rw [show setupInstr sc 0 = spanInstr sc from rfl, ev₀]
    apply dwalk_flat_step (show s₀.status = .Running from hf.running) (fetch 1 s₀ hf.loaded p₀) rfl rfl
    rw [show setupInstr sc 1 = countInstr sc from rfl, ev₁]
    apply dwalk_flat_step (show s₁.status = .Running from hf.running) (fetch 2 s₁ hf.loaded p₁) rfl rfl
    rw [show setupInstr sc 2 = saveCount from rfl, ev₂]
    apply dwalk_flat_step (show s₂.status = .Running from hf.running) (fetch 3 s₂ hc p₂) rfl rfl
    rw [show setupInstr sc 3 = countPtr from rfl, ev₃]
    apply dwalk_flat_step (show s₃.status = .Running from hf.running) (fetch 4 s₃ hc p₃) rfl rfl
    rwa [show setupInstr sc 4 = flagPtr from rfl, ev₄]
  · refine ⟨hf.sp, ?_, ?_, ?_, ?_, hf.running, ?_, ?_, ?_, hc⟩
    · change (((s.writeReg64 (.gpr 0) _).writeReg64 (.gpr 1) _).writeReg64
        (.gpr 1) _ |>.writeReg64 (.gpr 2) _).readReg64 (.gpr 0) = _
      rw [writeReg64_readReg64_diff _ _ _ _ (by decide), writeReg64_readReg64_diff _ _ _ _ (by decide),
        writeReg64_readReg64_diff _ _ _ _ (by decide), writeReg64_readReg64_same _ _ (by decide)]
    · change ((s₂.writeReg64 (.gpr 1) _).writeReg64 (.gpr 2) _).readReg64 (.gpr 1) = _
      rw [writeReg64_readReg64_diff _ _ _ _ (by decide), writeReg64_readReg64_same _ _ (by decide)]
    · change (s₃.writeReg64 (.gpr 2) _).readReg64 (.gpr 2) = _
      exact writeReg64_readReg64_same _ _ (by decide) _
    · have h := readLE_write64 s.mem (lenSlot e) (addr sc.length)
        (slotFits ha (by decide : 104 + 8 ≤ 128))
      exact h.trans (by cases sc <;> decide)
    · intro p hp
      exact (read8_write64_outside _ _ (slotFits ha (by decide : 104 + 8 ≤ 128)) _ _
        (fun hs => hp (slotInside ha (by decide : 104 + 8 ≤ 128) _ hs))).trans (hf.preserved p hp)
    · intro p hp
      exact readPerm64 _ _ _ _ (hf.readPerm p hp)
    · intro p hp
      exact (writePerm64 _ _ _ _).trans (hf.writePerm p hp)
  · intro j h₀ h₁ h₂
    change (((s.writeReg64 (.gpr 0#5) _).writeReg64 (.gpr 1#5) _).writeReg64
      (.gpr 1#5) _ |>.writeReg64 (.gpr 2#5) _).readReg64 (.gpr j) = _
    rw [writeReg64_readReg64_diff _ _ _ _ h₂, writeReg64_readReg64_diff _ _ _ _ h₁,
      writeReg64_readReg64_diff _ _ _ _ h₁, writeReg64_readReg64_diff _ _ _ _ h₀]
  · rw [ha.matching.mkEvent]
    have hSave : (evalAddrMode s₁ (.Offset .sp 104#64)).1 = addr (lenSlot e) := hlen
    have h₀ : s₀.sp = addr (frameBase e) := hf.sp
    have h₂ : s₂.sp = addr (frameBase e) := hf.sp
    have h₃ : s₃.sp = addr (frameBase e) := hf.sp
    simp only [setupTrace, row, lantern_all_zero.event, spanInstr, countInstr, countPtr, flagPtr, saveCount,
      dataAccesses, MemWidth.bytes, hs, p₀, p₁, p₂, p₃, hf.sp, h₀, hsp, h₂, h₃, hSave] <;> rfl

end Lantern.Proofs.ARM64.lantern_is_merge_transition_complete
