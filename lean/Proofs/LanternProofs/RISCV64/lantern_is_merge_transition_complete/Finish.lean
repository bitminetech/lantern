import LanternProofs.RISCV64.lantern_is_merge_transition_complete.Enter
import LanternProofs.RISCV64.lantern_is_merge_transition_complete.Restore
import LanternProofs.RISCV64.lantern_can_builder_cover_bid.System

/-! Invert the zero flag, store the result through the original out pointer, and return. -/
namespace Lantern.Proofs.RISCV64.lantern_is_merge_transition_complete

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.IsMergeTransitionComplete
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem
open Lantern.RISCV64.lantern_get_builder_bid_limit (cpuStep Retires retireLoadSlot retireLi)
open Lantern.RISCV64.lantern_get_builder_bid_limit.Ins (li)

set_option maxRecDepth 18000
set_option maxHeartbeats 4500000
set_option linter.unusedSimpArgs false

abbrev invert : instruction := .Make_instruction_I (.ITYPE (1#12, .Regidx 10#5, .Regidx 10#5, .XORI))
abbrev outputStore : instruction := .Make_instruction_C (.C_SD (0#5, .Cregidx 3#3, .Cregidx 2#3))
abbrev outputPtr : instruction := stackLoad 0#6 11#5
abbrev returnZero : instruction := li 0#6 10#5

private theorem registerNotZero (n : Reg) : ((.Regidx n : regidx) != zreg) = (n != 0#5) := rfl
private theorem registerNotSp (n : Reg) : ((.Regidx n : regidx) != sp) = (n != 2#5) := rfl

theorem decodeInvert (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00154513#32).run m = .ok invert m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

theorem decodeOutputPtr (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x6582#16).run m = .ok outputPtr m := by
  change (encdec_compressed_backwards _).run m = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, registerNotZero, registerNotSp,
    bne_regidx, zreg, zero_extend, Sail.BitVec.zeroExtend, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_creg_backwards, run_zca_ok m b.bare]

theorem decodeOutputStore (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0xe188#16).run m = .ok outputStore m := by
  change (encdec_compressed_backwards _).run m = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, registerNotZero, registerNotSp,
    bne_regidx, zreg, zero_extend, Sail.BitVec.zeroExtend, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_creg_backwards, run_zca_ok m b.bare]

theorem retireInvert (sm : SailMachine) (s : CPU) (h : StateAgrees ramWindowPred sm s) (b : ScalarBoard sm) :
    Retires 4 invert sm s :=
  lantern_can_builder_cover_bid.retireGpr sm s h b 4 invert 10#5 _
    (exec_ITYPE (setNextPC sm (cpuAdvance s 4).pc) s (h.regs.next _) 1#12 10#5 10#5 .XORI)

def storedOutput (s : CPU) : CPU :=
  { cpuAdvance s 2 with mem := store64Mem s.mem (s.reg 11#5) (s.reg 10#5) }

theorem retireOutput (sm : SailMachine) (s : CPU) (h : StateAgrees ramWindowPred sm s) (b : ScalarBoard sm)
    (hw : RAMWindow (s.reg 11#5) 8) (ha : (s.reg 11#5).toNat % 8 = 0) :
    ∃ u, (retireScalar 2 outputStore).run sm = .ok true u ∧ ScalarBoard u ∧
      StateAgrees ramWindowPred u (storedOutput s) ∧ SystemRegistersAgree sm u := by
  let i := instruction.Make_instruction_S (.STORE (0#12, .Regidx 10#5, .Regidx 11#5, 8))
  let pc := (cpuAdvance s 2).pc
  let next := setNextPC sm pc
  have he : (executeSupported outputStore).run next = .ok (.ExecuteAs i) next := by
    simp only [executeSupported, executeScalar, outputStore, i]
    rfl
  have hs : s.reg 11#5 + (0#12 : BitVec 12).signExtend 64 = s.reg 11#5 := by simp
  have hb := b.of_system (SystemRegistersAgree.setNextPC sm pc)
  have hf := h.regs.next pc
  have hw' : RAMWindow (s.reg 11#5 + (0#12 : BitVec 12).signExtend 64) 8 := by rwa [hs]
  have ha' : (s.reg 11#5 + (0#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by rwa [hs]
  obtain ⟨written, hexec, hr, hram⟩ := execute_STORE8_RAM next s 10#5 11#5 0#12 hb hf
    (h.ram.of_mem_eq rfl) hw' ha'
  have hsys : SystemRegistersAgree sm (setPC written pc) := by
    apply (SystemRegistersAgree.setNextPC sm pc).trans
    intro reg hreg
    exact (SystemRegistersAgree.setPC written pc reg hreg).trans (congrArg (fun rs => rs.get? reg) hr)
  refine ⟨setPC written pc, ?_, b.of_system hsys, ?_, hsys⟩
  · have hz : (executeSupported i).run next = .ok (.Retire_Success ()) written := hexec
    dsimp only [next, pc] at hz he
    simp only [retireScalar, run_bind, run_get_arch_pc sm s h.regs, run_set_next_pc, ← cpuAdvance_pc,
      he, hz, run_pure]
    rw [run_tick_pc _ (cpuAdvance s 2).pc (by rw [hr]; exact lookup_setNextPC sm _)]
  · refine ⟨⟨((RegistersAgree.of_regs_eq hf hr).setPC pc).pc,
      ((RegistersAgree.of_regs_eq hf hr).setPC pc).gprs⟩, ?_⟩
    change RAMAgrees ramWindowPred (store64Mem s.mem (s.reg 11#5 + (0#12 : BitVec 12).signExtend 64)
      (s.reg 10#5)) written at hram
    rw [hs] at hram
    exact hram.of_mem_eq (after := setPC written pc) rfl

theorem finishWords (p : Preset) :
    atMain p 0x9c+4 = atMain p 0xa0 ∧ atMain p 0xa0+2 = atMain p 0xa2 ∧
      atMain p 0xa2+2 = atMain p 0xa4 ∧ atMain p 0xa4+2 = atMain p 0xa6 ∧
      wordAt p (atMain p 0x9c) = 0x00154513#32 ∧ halfAt p (atMain p 0xa0) = 0x6582#16 ∧
      halfAt p (atMain p 0xa2) = 0xe188#16 ∧ halfAt p (atMain p 0xa4) = 0x4501#16 := by
  cases p <;> decide

def finishEvents (base : Addr) (a : Args) (frame : Nat) : List Event :=
  [row base (addr frame) (atMain a.preset 0x9c), stackRow base frame (atMain a.preset 0xa0) 0 false,
    row base (addr frame) (atMain a.preset 0xa2) [⟨true, addr a.out, 8⟩],
    row base (addr frame) (atMain a.preset 0xa4)]

open Classical in
theorem writeResult {base m a frame orig sm s} (he : Entry m a) (ha : FrameEntry base m a frame orig)
    (h : Active base a.preset sm s) (hsp : s.reg 2#5 = addr frame) (hsv : SavedFrame orig frame 12 s)
    (hp : s.pc = base+addr (finishAt a.preset))
    (hv : s.reg 10#5 = addr (if headerZero m a then 1 else 0)) :
    ∃ u f, RetireList sm u [invert, outputPtr, outputStore, returnZero] ∧ Active base a.preset u f ∧
      f.pc = base+addr (atMain a.preset 0xa6) ∧ f.reg 2#5 = addr frame ∧ f.reg 10#5 = 0#64 ∧
      SavedFrame orig frame 12 f ∧ f.mem = store64Mem s.mem (addr a.out) (addr (flag m a)) ∧
      Observed sm u (finishEvents base a frame) ∧ StableRegs s f := by
  let s₁ := cpuStep s invert
  let s₂ := cpuStep s₁ outputPtr
  let s₃ := storedOutput s₂
  let f := cpuStep s₃ returnZero
  obtain ⟨e₁,e₂,e₃,e₄,w₁,w₂,w₃,w₄⟩ := finishWords a.preset
  obtain ⟨u, r₁, h₁, sy₁⟩ := h.step32 hp (by cases a.preset <;> decide)
    (by cases a.preset <;> decide) w₁ (by cases a.preset <;> decide) (decodeInvert sm h.board)
    (retireInvert sm s h.view h.board) h.loaded
  have hpc₁ : s₁.pc = base+addr (atMain a.preset 0xa0) := by
    simp only [s₁, invert, cpuStep, cpuPut_pc, cpuAdvance_pc, hp, finishAt, pcAdvance, e₁]
  have hs₁ : s₁.reg 2#5 = addr frame := by
    simp [s₁, invert, cpuStep, cpuPut_reg, hsp]
  have hr : s₁.reg 2#5 + (0#6 +++ 0#3).zeroExtend 64 = addr frame := by simpa using hs₁
  have hal : (addr frame).toNat % 8 = 0 := by
    have ht := ha.fits
    unfold Fits at ht
    have hz := ha.aligned
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : frame < 2^64)]
    omega
  have hw : RAMWindow (addr frame) 8 := ⟨ha.room.1, by have := ha.room.2; omega⟩
  obtain ⟨v, r₂, h₂, sy₂⟩ := h₁.step16 hpc₁ (by cases a.preset <;> decide)
    (by cases a.preset <;> decide) w₂ (by decide) (decodeOutputPtr u h₁.board)
    (retireLoadSlot u s₁ h₁.board h₁.view 0#6 11#5 (hr ▸ hw) (hr ▸ hal)) h₁.loaded
  have hpc₂ : s₂.pc = base+addr (atMain a.preset 0xa2) := by
    simp only [s₂, outputPtr, stackLoad, cpuStep, cpuPut_pc, cpuAdvance_pc, hpc₁, pcAdvance, e₂]
  have hf₂ : s₂.reg 11#5 = addr a.out := by
    change (cpuPut (cpuAdvance s₁ 2) 11#5 (read64Mem s₁.mem (s₁.reg 2#5+(0#6+++0#3).zeroExtend 64))).reg 11#5 = _
    rw [cpuPut_reg, ite_eq_right (by decide), ite_eq_left rfl, hr]
    exact (hsv 11 (by decide)).trans ha.outArg
  have hf₁ : s₂.reg 10#5 = addr (flag m a) := by
    change (cpuPut (cpuAdvance s₁ 2) 11#5 _).reg 10#5 = _
    rw [cpuPut_reg, ite_eq_right (by decide), ite_eq_right (by decide), cpuAdvance_reg]
    change (cpuPut (cpuAdvance s 4) 10#5 (s.reg 10#5 ^^^ 1#64)).reg 10#5 = _
    rw [cpuPut_reg, ite_eq_right (by decide), ite_eq_left rfl, hv]
    rw [flag_eq he]
    split <;> decide
  have hf₃ : s₃.mem = store64Mem s.mem (addr a.out) (addr (flag m a)) := by
    change store64Mem s.mem (s₂.reg 11#5) (s₂.reg 10#5) = _
    rw [hf₁, hf₂]
  have hout : (addr a.out).toNat % 8 = 0 := by
    have hfit := he.outFits
    unfold Fits at hfit
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a.out < 2^64)]
    exact he.outAligned
  obtain ⟨w, hret, hboard, hview, sy₃⟩ := retireOutput v s₂ h₂.view h₂.board (hf₂ ▸ ha.outPerm) (hf₂ ▸ hout)
  have r₃ := step16At h₂.window h₂.aligned h₂.board h₂.view h₂.loaded _ (by cases a.preset <;> decide)
    (by cases a.preset <;> decide) hpc₂ _ _ w₃ (by decide) (decodeOutputStore v h₂.board) hret
  have hl : wrapperLoaded a.preset base s₃ := by
    intro j hj
    rw [hf₃, store64Mem_outside _ _ _ he.outFits]
    · exact h.loaded j hj
    · exact fun hz => ha.codeApart _ hz (imageOffset h.windowCode hj)
  have h₃ : Active base a.preset w s₃ := ⟨h.window, h.aligned, hboard, hview, hl⟩
  have hpc₃ : s₃.pc = base+addr (atMain a.preset 0xa4) := by
    simp only [s₃, storedOutput, cpuAdvance_pc, hpc₂, pcAdvance, e₃]
  obtain ⟨x, r₄, hx, sy₄⟩ := h₃.step16 hpc₃ (by cases a.preset <;> decide)
    (by cases a.preset <;> decide) w₄ (by decide) (decodeClearResult w h₃.board)
    (retireLi w s₃ h₃.board h₃.view 0#6 10#5) h₃.loaded
  refine ⟨x, f, .next r₁ (.next r₂ (.next r₃ (.next r₄ (.done _)))), hx, ?_, ?_, ?_, ?_, hf₃, ?_, ?_⟩
  · simp only [f, returnZero, li, cpuStep, cpuPut_pc, cpuAdvance_pc, hpc₃, pcAdvance, e₄]
  · change (cpuPut (cpuAdvance s₃ 2) 10#5 0#64).reg 2#5 = _
    rw [cpuPut_reg, ite_eq_right (by decide), ite_eq_right (by decide), cpuAdvance_reg]
    change (cpuPut (cpuAdvance s₁ 2) 11#5 (read64Mem s₁.mem (s₁.reg 2#5+(0#6+++0#3).zeroExtend 64))).reg 2#5 = _
    rw [cpuPut_reg, ite_eq_right (by decide), ite_eq_right (by decide), cpuAdvance_reg, hs₁]
  · simp [f, returnZero, li, cpuStep, cpuPut_reg]
  · intro j hj
    have hfit := stepSlotFits ha.fits (saveWordAt a.preset j).2.2.2.2.1
    have hslot := (saveWordAt a.preset j).2.2.2.2.1
    rw [show f.mem = s₃.mem from rfl, hf₃, read64Mem_eq_ofNat_u64At _ _ hfit]
    rw [show u64At (store64Mem s.mem (addr a.out) (addr (flag m a))) (frame+8*savedIndex j) =
      u64At s.mem (frame+8*savedIndex j) by
        apply AllZero.readLE_agree
        intro k hk
        exact store64Mem_outside _ _ _ he.outFits _
          (ha.frameApart _ (stepSlotInside hslot (within_addr hfit hk))).2]
    rw [← read64Mem_eq_ofNat_u64At _ _ hfit, hsv _ hj]

  · have hs₂ : s₂.reg 2#5 = addr frame := by
      change (cpuPut (cpuAdvance s₁ 2) 11#5 (read64Mem s₁.mem (s₁.reg 2#5+(0#6+++0#3).zeroExtend 64))).reg 2#5 = _
      rw [cpuPut_reg, ite_eq_right (by decide), ite_eq_right (by decide), cpuAdvance_reg, hs₁]
    have hs₃ : s₃.reg 2#5 = addr frame := hs₂
    exact .nextAt r₁ sy₁ h.view.regs
      (by simp only [cpuObservation, instructionAccesses, instructionCall, row, invert, hsp, hp, finishAt])
      (.nextAt (s := s₁) r₂ sy₂ h₁.view.regs
        (by simp only [cpuObservation, instructionAccesses, instructionCall, row, stackRow, outputPtr, stackLoad,
            hpc₁, hs₁, show (0#6 +++ 0#3).zeroExtend 64 = 0#64 from rfl, BitVec.add_zero, Nat.add_zero])
        (.nextAt (s := s₂) r₃ sy₃ h₂.view.regs
          (by simp only [cpuObservation, instructionAccesses, instructionCall, row, outputStore,
            hpc₂, hs₂, show (3#3 : BitVec 3).zeroExtend 5 + 8#5 = 11#5 from rfl, hf₂,
            show (0#5 +++ 0#3).zeroExtend 64 = 0#64 from rfl, BitVec.add_zero])
          (.nextAt (s := s₃) r₄ sy₄ h₃.view.regs
            (by simp only [cpuObservation, instructionAccesses, instructionCall, row, returnZero, li, hpc₃, hs₃]) (.done _))))
  · have ha₁ : StableRegs s s₁ := cpuPut_stable _ _ _ _ (by decide)
    have ha₂ : StableRegs s₁ s₂ := cpuPut_stable _ _ _ _ (by decide)
    have ha₃ : StableRegs s₂ s₃ := fun _ _ => rfl
    have ha₄ : StableRegs s₃ f := cpuPut_stable _ _ _ _ (by decide)
    exact ((ha₁.trans ha₂).trans ha₃).trans ha₄

end Lantern.Proofs.RISCV64.lantern_is_merge_transition_complete
