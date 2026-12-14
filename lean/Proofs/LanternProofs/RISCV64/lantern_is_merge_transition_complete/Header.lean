import LanternProofs.RISCV64.lantern_is_merge_transition_complete.Stack
import LanternProofs.RISCV64.lantern_is_merge_transition_complete.Branch

/-! Retire the preset-specific PartRef load address and the actual header pointer. -/
namespace Lantern.Proofs.RISCV64.lantern_is_merge_transition_complete

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.IsMergeTransitionComplete
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem
open Lantern.RISCV64.lantern_get_builder_bid_limit (cpuStep Retires retireLui retireClui retireAddi retireCadd retireMove retireLoad)

open Lantern.RISCV64.lantern_get_builder_bid_limit.Ins

set_option maxRecDepth 18000
set_option maxHeartbeats 3200000
set_option linter.unusedSimpArgs false

abbrev loadImm (p : Preset) : BitVec 12 := if p = .mainnet then 0x258#12 else 0x858#12

theorem presetInstructions (p : Preset) :
    (if p = .mainnet then wordAt p 0x1a = 0x0029c8b7#32 else halfAt p 0x1a = 0x688d#16) ∧
      wordAt p (atMain p 0x1e) = (loadImm p).append 0x88893#20 ∧
      halfAt p (atMain p 0x22) = 0x98aa#16 ∧ wordAt p (atMain p 0x24) = 0x0008b283#32 ∧
      halfAt p (atMain p 0x28) = 0x9516#16 ∧ halfAt p (atMain p 0x2a) = 0x84aa#16 := by
  cases p <;> decide

private theorem registerNotZero (n : Reg) : ((.Regidx n : regidx) != zreg) = (n != 0#5) := rfl
private theorem registerNotSp (n : Reg) : ((.Regidx n : regidx) != sp) = (n != 2#5) := rfl

theorem offset32Decode (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0029c8b7#32).run m = .ok (lui 0x29c#20 17#5) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

theorem offset16Decode (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x688d#16).run m = .ok clui m := by
  change (encdec_compressed_backwards _).run m = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, registerNotZero, registerNotSp,
    bne_regidx, zreg, zero_extend, Sail.BitVec.zeroExtend, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_creg_backwards, run_zca_ok m b.bare]

theorem offsetAddDecode (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode ((loadImm p).append 0x88893#20)).run m = .ok (addi (loadImm p) 17#5 17#5) m := by
  cases p <;> unfold loadImm ext_decode encdec_backwards <;>
    simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
      run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true] <;> rfl

theorem partLoadDecode (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0008b283#32).run m = .ok (load 0#12 17#5 5#5) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

theorem addPart (m : SailMachine) (b : ScalarBoard m) (afterLoad : Bool) :
    (ext_decode_compressed (if afterLoad then 0x9516#16 else 0x98aa#16)).run m =
      .ok (if afterLoad then cadd 10#5 5#5 else cadd 17#5 10#5) m := by
  change (encdec_compressed_backwards _).run m = _
  cases afterLoad <;> unfold encdec_compressed_backwards <;>
    simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, registerNotZero, registerNotSp, bne_regidx,
      zreg, zero_extend, Sail.BitVec.zeroExtend, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb,
      encdec_creg_backwards, run_zca_ok m b.bare]

theorem movePartDecode (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x84aa#16).run m = .ok (mv 9#5 10#5) m := by
  change (encdec_compressed_backwards _).run m = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, registerNotZero, registerNotSp, bne_regidx,
    zreg, zero_extend, Sail.BitVec.zeroExtend, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb,
    encdec_creg_backwards, run_zca_ok m b.bare]

theorem spanRAM {pos n : Nat} (hf : Fits pos n) (hn : 0 < n)
    (h : ∀ q, Within pos n q → ramWindowPred q 1 = true) : RAMWindow (addr pos) n := by
  have h₀ : RAMWindow (addr pos) 1 := of_decide_eq_true
    (h _ (by simpa using within_addr hf (j := 0) hn))
  have h₁ : RAMWindow (addr (pos+(n-1))) 1 := of_decide_eq_true
    (h _ (within_addr hf (by omega)))
  unfold Fits at hf
  have ha : (addr pos).toNat = pos := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hb : (addr (pos+(n-1))).toNat = pos+(n-1) := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine ⟨h₀.1, ?_⟩
  have hx := h₁.2
  rw [hb] at hx
  rw [ha]
  omega

theorem offsetRun {base p sm s} (h : Active base p sm s) (hp : s.pc = base+addr 0x1a) :
    ∃ u f i, stepScalar.run sm = .ok (some i) u ∧ Active base p u f ∧
      f.pc = base+addr (atMain p 0x1e) ∧ f.mem = s.mem ∧
      (∀ r, r ≠ 17#5 → f.reg r = s.reg r) ∧
      f.reg 17#5 = (if p = .mainnet then 0x29c000#64 else 0x3000#64) ∧
    Observed sm u [row base (s.reg 2#5) 0x1a] := by
  cases p
  · let i := lui 0x29c#20 17#5
    obtain ⟨u, hstep, hact, hsys⟩ := h.step32 hp (v := 0x0029c8b7#32) (i := i) (by decide)
      (by decide) (by decide) (by decide) (offset32Decode sm h.board)
      (retireLui sm s h.board h.view 0x29c#20 17#5) h.loaded
    refine ⟨u, cpuStep s i, i, hstep, hact, ?_, rfl, ?_, ?_, ?_⟩
    · simp only [i, lui, cpuStep, cpuPut_pc, cpuAdvance_pc, hp, pcAdvance]
      rfl
    · intro r hr
      change (cpuPut (cpuAdvance s 4) 17#5 _).reg r = _
      rw [cpuPut_reg]
      by_cases hz : r = 0
      · subst r; rfl
      · rw [ite_eq_right hz, ite_eq_right hr, cpuAdvance_reg]
    · simp [i, lui, cpuStep, cpuPut_reg]
    · exact .nextAt hstep hsys h.view.regs
        (by simp only [i, lui, cpuObservation, instructionAccesses, instructionCall, row, hp]) (.done _)
  · let i := clui
    obtain ⟨u, hstep, hact, hsys⟩ := h.step16 hp (v := 0x688d#16) (i := i) (by decide)
      (by decide) (by decide) (by decide) (offset16Decode sm h.board)
      (retireClui sm s h.board h.view) h.loaded
    refine ⟨u, cpuStep s i, i, hstep, hact, ?_, rfl, ?_, ?_, ?_⟩
    · simp only [i, clui, cpuStep, cpuPut_pc, cpuAdvance_pc, hp, pcAdvance]
      rfl
    · intro r hr
      change (cpuPut (cpuAdvance s 2) 17#5 _).reg r = _
      rw [cpuPut_reg]
      by_cases hz : r = 0
      · subst r; rfl
      · rw [ite_eq_right hz, ite_eq_right hr, cpuAdvance_reg]
    · simp [i, clui, cpuStep, cpuPut_reg]
    · exact .nextAt hstep hsys h.view.regs
        (by simp only [i, clui, cpuObservation, instructionAccesses, instructionCall, row, hp]) (.done _)

private theorem unchangedReg {s : CPU} {d r : Reg} {v : Addr} {n : Nat} (h : r ≠ d) :
    (cpuPut (cpuAdvance s n) d v).reg r = s.reg r := by
  rw [cpuPut_reg]
  by_cases hz : r = 0
  · subst r; rfl
  · rw [ite_eq_right hz, ite_eq_right h, cpuAdvance_reg]

def headerEvents (base : Addr) (a : Args) (frame : Nat) : List Event :=
  let p := a.preset
  [row base (addr frame) (atMain p 0x1e), row base (addr frame) (atMain p 0x22),
   row base (addr frame) (atMain p 0x24) [⟨false, addr (a.state+headerPart p), 8⟩],
   row base (addr frame) (atMain p 0x28), row base (addr frame) (atMain p 0x2a)]

theorem headerTail {base m a frame start sm s} (he : Entry m a) (ha : FrameEntry base m a frame start)
    (h : Active base a.preset sm s) (hp : s.pc = base+addr (atMain a.preset 0x1e))
    (hs : s.reg 10#5 = addr a.state) (hsp : s.reg 2#5 = addr frame)
    (hoff : s.reg 17#5 = if a.preset = .mainnet then 0x29c000#64 else 0x3000#64)
    (hFixed : ∀ q, ¬Within frame 128 q → s.mem q = m q) :
    ∃ u f is, RetireList sm u is ∧ is.length = 5 ∧ Active base a.preset u f ∧
      f.pc = base+addr (stageAt a.preset .packed) ∧ f.mem = s.mem ∧
      f.reg 9#5 = addr (headerBase m a) ∧ (∀ r, r ≠ 5#5 → r ≠ 9#5 → r ≠ 10#5 → r ≠ 17#5 → f.reg r = s.reg r) ∧
      Observed sm u (headerEvents base a frame) := by
  let off := loadImm a.preset
  let i₁ := addi off 17#5 17#5
  let i₂ := cadd 17#5 10#5
  let i₃ := load 0#12 17#5 5#5
  let i₄ := cadd 10#5 5#5
  let i₅ := mv 9#5 10#5
  let s₁ := cpuStep s i₁
  let s₂ := cpuStep s₁ i₂
  let s₃ := cpuStep s₂ i₃
  let s₄ := cpuStep s₃ i₄
  let s₅ := cpuStep s₄ i₅
  obtain ⟨_, w₁, w₂, w₃, w₄, w₅⟩ := presetInstructions a.preset
  obtain ⟨m₁, r₁, h₁, sy₁⟩ := h.step32 hp (by cases a.preset <;> decide) (by cases a.preset <;> decide)
    w₁ (by cases a.preset <;> decide) (offsetAddDecode a.preset sm h.board) (retireAddi sm s h.board h.view off 17#5 17#5) h.loaded
  have p₁ : s₁.pc = base + addr (atMain a.preset 0x22) := by
    simp only [s₁, i₁, cpuStep, cpuPut_pc, cpuAdvance_pc, hp, pcAdvance]
    cases a.preset <;> rfl
  obtain ⟨m₂, r₂, h₂, sy₂⟩ := h₁.step16 p₁ (by cases a.preset <;> decide) (by cases a.preset <;> decide) w₂ (by decide)
    (addPart m₁ h₁.board false) (retireCadd m₁ s₁ h₁.board h₁.view 17#5 10#5) h₁.loaded
  have p₂ : s₂.pc = base + addr (atMain a.preset 0x24) := by
    simp only [s₂, i₂, cadd, cpuStep, cpuPut_pc, cpuAdvance_pc, p₁, pcAdvance]
    cases a.preset <;> rfl
  have hi₁ : s₁.reg 17#5 = addr (headerPart a.preset) := by
    change (cpuPut (cpuAdvance s 4) 17#5 (s.reg 17#5 + off.signExtend 64)).reg 17#5 = _
    rw [cpuPut_reg, ite_eq_right (by decide), ite_eq_left rfl, hoff]
    unfold off
    cases a.preset <;> decide
  have hs₁ : s₁.reg 10#5 = addr a.state := (unchangedReg (by decide)).trans hs
  let pos := a.state + headerPart a.preset
  have haddr : s₂.reg 17#5 + (0#12 : BitVec 12).signExtend 64 = addr pos := by
    change (cpuPut (cpuAdvance s₁ 2) 17#5 (s₁.reg 17#5 + s₁.reg 10#5)).reg 17#5 + 0#64 = _
    rw [cpuPut_reg, ite_eq_right (by decide), ite_eq_left rfl, BitVec.add_zero, hi₁, hs₁, BitVec.add_comm, frameAddr]
  have hram : RAMWindow (addr pos) 8 :=
    spanRAM he.offsetFits (by decide) (fun q hq => ha.readPerm q (he.offsetReadable q hq))
  have hal : (addr pos).toNat % 8 = 0 := by
    have hfit : pos < 2^64 := by have hh := he.offsetFits; unfold Fits at hh; change pos + 8 ≤ _ at hh; omega
    have hh := he.stateAligned
    have hp' : headerPart a.preset % 8 = 0 := by cases a.preset <;> decide
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfit]
    unfold pos
    rw [Nat.add_mod, hh, hp']
  obtain ⟨m₃, r₃, h₃, sy₃⟩ := h₂.step32 p₂ (by cases a.preset <;> decide) (by cases a.preset <;> decide) w₃
    (by cases a.preset <;> decide) (partLoadDecode m₂ h₂.board)
    (retireLoad m₂ s₂ h₂.board h₂.view 0#12 17#5 5#5 (haddr ▸ hram) (haddr ▸ hal)) h₂.loaded
  have p₃ : s₃.pc = base + addr (atMain a.preset 0x28) := by
    simp only [s₃, i₃, load, cpuStep, cpuPut_pc, cpuAdvance_pc, p₂, pcAdvance]
    cases a.preset <;> rfl
  obtain ⟨m₄, r₄, h₄, sy₄⟩ := h₃.step16 p₃ (by cases a.preset <;> decide) (by cases a.preset <;> decide) w₄ (by decide)
    (addPart m₃ h₃.board true) (retireCadd m₃ s₃ h₃.board h₃.view 10#5 5#5) h₃.loaded
  have p₄ : s₄.pc = base + addr (atMain a.preset 0x2a) := by
    simp only [s₄, i₄, cadd, cpuStep, cpuPut_pc, cpuAdvance_pc, p₃, pcAdvance]
    cases a.preset <;> rfl
  obtain ⟨m₅, r₅, h₅, sy₅⟩ := h₄.step16 p₄ (by cases a.preset <;> decide) (by cases a.preset <;> decide) w₅ (by decide)
    (movePartDecode m₄ h₄.board) (retireMove m₄ s₄ h₄.board h₄.view 9#5 10#5) h₄.loaded
  have hword : u64At s.mem pos = headerOffset m a := by
    apply AllZero.readLE_agree
    intro j hj
    exact hFixed _ (fun hq => (ha.frameApart _ hq).1 (he.offsetReadable _ (within_addr he.offsetFits hj)))
  have hval : s₃.reg 5#5 = addr (headerOffset m a) := by
    change (cpuPut (cpuAdvance s₂ 4) 5#5 (read64Mem s₂.mem
      (s₂.reg 17#5 + (0#12 : BitVec 12).signExtend 64))).reg 5#5 = _
    rw [cpuPut_reg, ite_eq_right (by decide), ite_eq_left rfl, haddr]
    change read64Mem s.mem (addr pos) = _
    rw [read64Mem_eq_ofNat_u64At _ _ he.offsetFits, hword]
  have hs₃ : s₃.reg 10#5 = addr a.state :=
    (unchangedReg (by decide)).trans ((unchangedReg (by decide)).trans hs₁)
  have hs₄ : s₄.reg 10#5 = addr (headerBase m a) := by
    change (cpuPut (cpuAdvance s₃ 2) 10#5 (s₃.reg 10#5+s₃.reg 5#5)).reg 10#5 = _
    rw [cpuPut_reg, ite_eq_right (by decide), ite_eq_left rfl, hs₃, hval, frameAddr]
    rfl
  refine ⟨m₅, s₅, [i₁, i₂, i₃, i₄, i₅], .next r₁ (.next r₂ (.next r₃ (.next r₄ (.next r₅ (.done _))))),
    rfl, h₅, ?_, rfl, ?_, ?_, ?_⟩
  · simp only [s₅, i₅, mv, cpuStep, cpuPut_pc, cpuAdvance_pc, p₄, pcAdvance]
    cases a.preset <;> rfl
  · change (cpuPut (cpuAdvance s₄ 2) 9#5 (s₄.reg 10#5)).reg 9#5 = _
    rw [cpuPut_reg, ite_eq_right (by decide), ite_eq_left rfl, hs₄]
  · intro r h₅ h₉ h₁₀ h₁₇
    exact (unchangedReg h₉).trans ((unchangedReg h₁₀).trans
      ((unchangedReg h₅).trans ((unchangedReg h₁₇).trans (unchangedReg h₁₇))))

  · have sp₁ : s₁.reg 2#5 = addr frame := (unchangedReg (by decide)).trans hsp
    have sp₂ : s₂.reg 2#5 = addr frame := (unchangedReg (by decide)).trans sp₁
    have sp₃ : s₃.reg 2#5 = addr frame := (unchangedReg (by decide)).trans sp₂
    have sp₄ : s₄.reg 2#5 = addr frame := (unchangedReg (by decide)).trans sp₃
    exact .nextAt (s := s) r₁ sy₁ h.view.regs
      (by simp only [i₁, addi, cpuObservation, instructionAccesses, instructionCall, row, hp, hsp])
      (.nextAt (s := s₁) r₂ sy₂ h₁.view.regs
        (by simp only [i₂, cadd, cpuObservation, instructionAccesses, instructionCall, row, p₁, sp₁, Bool.false_eq_true, ite_false])
        (.nextAt (s := s₂) r₃ sy₃ h₂.view.regs
          (by simp only [i₃, load, cpuObservation, instructionAccesses, instructionCall, row, p₂, sp₂, haddr, pos]; rfl)
          (.nextAt (s := s₃) r₄ sy₄ h₃.view.regs
            (by simp only [i₄, cadd, cpuObservation, instructionAccesses, instructionCall, row, p₃, sp₃, Bool.true_eq, ite_true])
            (.nextAt (s := s₄) r₅ sy₅ h₄.view.regs
              (by simp only [i₅, mv, cpuObservation, instructionAccesses, instructionCall, row, p₄, sp₄]) (.done _)))))


end Lantern.Proofs.RISCV64.lantern_is_merge_transition_complete
