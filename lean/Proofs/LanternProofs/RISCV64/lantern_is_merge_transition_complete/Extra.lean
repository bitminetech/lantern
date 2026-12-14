import LanternProofs.RISCV64.lantern_is_merge_transition_complete.Header

/-! The untouched ExtraData count drives the actual RV64 BNE continuation. -/
namespace Lantern.Proofs.RISCV64.lantern_is_merge_transition_complete

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.IsMergeTransitionComplete
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem
open Lantern.RISCV64.lantern_get_builder_bid_limit (cpuStep Retires retireLi retireLoad)

open Lantern.RISCV64.lantern_get_builder_bid_limit.Ins

set_option maxRecDepth 18000
set_option maxHeartbeats 2800000
set_option linter.unusedSimpArgs false

private theorem registerNotZero (n : Reg) : ((.Regidx n : regidx) != zreg) = (n != 0#5) := rfl
private theorem registerNotSp (n : Reg) : ((.Regidx n : regidx) != sp) = (n != 2#5) := rfl

theorem decodeExtraCount (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x1c84b283#32).run m = .ok (load 0x1c8#12 9#5 5#5) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

theorem decodeClearResult (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x4501#16).run m = .ok (li 0#6 10#5) m := by
  change (encdec_compressed_backwards _).run m = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, registerNotZero, registerNotSp, bne_regidx,
    zreg, zero_extend, Sail.BitVec.zeroExtend, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb,
    encdec_creg_backwards, run_zca_ok m b.bare]

theorem decodeExtraBranch (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00029e63#32).run m = .ok (branch .BNE 28#13 5#5 0#5) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

theorem runExtraBranch {base p sm s} (h : Active base p sm s)
    (hp : s.pc = base+addr (atMain p 0x66)) :
    ∃ u f, stepScalar.run sm = .ok (some (branch .BNE 28#13 5#5 0#5)) u ∧
      Active base p u f ∧ f.mem = s.mem ∧ (∀ r, f.reg r = s.reg r) ∧
      f.pc = base + addr (if s.reg 5#5 = 0#64 then stageAt p .feeAndHash else gateAt p .shared) ∧ SystemRegistersAgree sm u := by
  let i := branch .BNE 28#13 5#5 0#5
  let pc := (cpuAdvance s 4).pc
  let next := setNextPC sm pc
  let t := decide (s.reg 5#5 ≠ 0#64)
  let dst := s.pc + 28#64
  have halt : (atMain p 0x66)%2 = 0 := by cases p <;> decide
  have hsz : atMain p 0x66 + 4 ≤ (linkedBytes p).size := by cases p <;> decide
  have he : (executeSupported i).run next =
      .ok (.Retire_Success ()) (if t then setNextPC next dst else next) := by
    simpa only [i, branch, t, dst, decide_eq_true_eq, show s.reg 0#5 = 0#64 from rfl,
      show (28#13 : BitVec 13).signExtend 64 = 28#64 from rfl] using
      run_BTYPE_BNE next s (h.view.regs.next pc)
        (h.board.of_system (SystemRegistersAgree.setNextPC sm pc)) 5#5 0#5 28#13
        (by decide) (h.pcEven hp (by omega) halt)
  obtain ⟨u, hr, hb, hav⟩ := retire_branch sm s h.view h.board 4 i t dst he
  have hx : readValue s.mem s.pc 4 = 0x00029e63#32 := by
    rw [hp, readValue_code_4 s base _ _ _ hsz h.loaded]
    cases p <;> decide
  have hrc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hp, readValue_code_2 s base _ _ _ (by omega) h.loaded]
    cases p <;> decide
  have hnr : (if t then setNextPC next dst else next).regs.get? .nextPC =
      some (if t then dst else pc) := by cases t <;> simp [next, lookup_setNextPC]
  have hmid : SystemRegistersAgree sm (if t then setNextPC next dst else next) := by
    cases t
    · exact SystemRegistersAgree.setNextPC sm pc
    · exact (SystemRegistersAgree.setNextPC sm pc).trans (SystemRegistersAgree.setNextPC next dst)
  have hsys := lantern_can_builder_cover_bid.retireKeepsSystem h.view he hnr hr hmid
  refine ⟨u, { s with pc := if t then dst else pc },
    step32At h.windowCode h.aligned h.board h.view _ hsz halt hp _ _ hx hrc (decodeExtraBranch sm h.board) hr,
    ⟨h.window, h.aligned, hb, hav, h.loaded⟩, rfl, fun _ => rfl, ?_, hsys⟩
  change (if t then dst else pc) = _
  have h₁ : atMain p 0x66+4 = stageAt p .feeAndHash := by cases p <;> decide
  have h₂ : atMain p 0x66+28 = gateAt p .shared := by cases p <;> decide
  by_cases hz : s.reg 5#5 = 0#64
  · simp [t, hz, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false, ite_true,
      pc, cpuAdvance_pc, hp, pcAdvance, h₁]
  · simp [t, hz, not_false_eq_true, decide_true, Bool.true_eq, ite_true, ite_false,
      dst, hp, show 28#64 = addr 28 from rfl, pcAdvance, h₂]

theorem ScanFrame.withRegs {base m a frame s t} (h : ScanFrame base m a frame s) (hmem : t.mem = s.mem)
    (hr : t.reg 9#5 = s.reg 9#5) (hs : t.reg 2#5 = s.reg 2#5) : ScanFrame base m a frame t :=
  ⟨hr.trans h.header, hs.trans h.sp, h.aligned, h.room, h.fits, h.frameApart, h.imageApart, h.readPerm,
    hmem.symm ▸ h.leafPlaced, fun q hq => hmem.symm ▸ h.fixed q hq⟩

def extraEvents (base : Addr) (m : Memory) (a : Args) (frame : Nat) : List Event :=
  [row base (addr frame) (atMain a.preset 0x60) [⟨false, addr (headerBase m a+0x1c8), 8⟩],
   row base (addr frame) (atMain a.preset 0x64), row base (addr frame) (atMain a.preset 0x66)]

theorem extraRun {base m a frame sm s} (he : Entry m a) (hf : ScanFrame base m a frame s)
    (h : Active base a.preset sm s) (hp : s.pc = base + addr (atMain a.preset 0x60)) :
    ∃ u f is, RetireList sm u is ∧ is.length = 3 ∧ Active base a.preset u f ∧
      ScanFrame base m a frame f ∧ f.mem = s.mem ∧ f.reg 10#5 = 0#64 ∧
      f.pc = base + addr (if extraCount m a = 0 then stageAt a.preset .feeAndHash else gateAt a.preset .shared) ∧
      Observed sm u (extraEvents base m a frame) ∧ StableRegs s f := by
  let i₁ := load 0x1c8#12 9#5 5#5
  let i₂ := li 0#6 10#5
  let i₃ := branch .BNE 28#13 5#5 0#5
  let s₁ := cpuStep s i₁
  let s₂ := cpuStep s₁ i₂
  let pos := headerBase m a+0x1c8
  have hfit : Fits pos 8 := he.subHeaderFits (by decide : 0x1c8+8 ≤ headerFixed)
  have ha : s.reg 9#5 + (0x1c8#12 : BitVec 12).signExtend 64 = addr pos := by
    rw [hf.header]
    exact frameAddr _ _
  have hram := spanRAM hfit (by decide) (fun q hq => hf.readPerm q
    (he.headerReadable (by decide : 0x1c8+8 ≤ headerFixed) q hq))
  have hal : (addr pos).toNat % 8 = 0 := by
    have hx : pos < 2^64 := by unfold Fits at hfit; omega
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx]
    unfold pos
    rw [Nat.add_mod, he.headerBaseAligned]
  obtain ⟨m₁, r₁, h₁, sy₁⟩ := h.step32 hp (v := 0x1c84b283#32) (i := i₁)
    (by cases a.preset <;> decide) (by cases a.preset <;> decide) (by cases a.preset <;> decide)
    (by cases a.preset <;> decide) (decodeExtraCount sm h.board)
    (retireLoad sm s h.board h.view 0x1c8#12 9#5 5#5 (ha ▸ hram) (ha ▸ hal)) h.loaded
  have p₁ : s₁.pc = base+addr (atMain a.preset 0x64) := by
    simp only [s₁, i₁, load, cpuStep, cpuPut_pc, cpuAdvance_pc, hp, pcAdvance]
    cases a.preset <;> rfl
  obtain ⟨m₂, r₂, h₂, sy₂⟩ := h₁.step16 p₁ (v := 0x4501#16) (i := i₂)
    (by cases a.preset <;> decide) (by cases a.preset <;> decide) (by cases a.preset <;> decide)
    (by decide) (decodeClearResult m₁ h₁.board) (retireLi m₁ s₁ h₁.board h₁.view 0#6 10#5) h₁.loaded
  have p₂ : s₂.pc = base+addr (atMain a.preset 0x66) := by
    simp only [s₂, i₂, li, cpuStep, cpuPut_pc, cpuAdvance_pc, p₁, pcAdvance]
    cases a.preset <;> rfl
  obtain ⟨u, f, r₃, h₃, hm, hr, hp₃, sy₃⟩ := runExtraBranch h₂ p₂
  have hCount : u64At s.mem pos = extraCount m a := by
    apply AllZero.readLE_agree
    intro j hj
    have hread := he.headerReadable (by decide : 0x1c8+8 ≤ headerFixed) _ (within_addr hfit hj)
    exact hf.fixed _ (fun h => (hf.frameApart _ h).1 hread)
  have hw : s₂.reg 5#5 = addr (extraCount m a) := by
    change (cpuPut (cpuAdvance s₁ 2) 10#5 0#64).reg 5#5 = _
    rw [cpuPut_reg, ite_eq_right (by decide), ite_eq_right (by decide), cpuAdvance_reg]
    change (cpuPut (cpuAdvance s 4) 5#5 (read64Mem s.mem _)).reg 5#5 = _
    rw [cpuPut_reg, ite_eq_right (by decide), ite_eq_left rfl, ha, read64Mem_eq_ofNat_u64At _ _ hfit, hCount]
  have hzero : s₂.reg 5#5 = 0#64 ↔ extraCount m a = 0 := by
    rw [hw]
    constructor
    · intro h
      have hu : extraCount m a < 2^64 := u64At_lt m pos
      have hf := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hu] at hf
      exact hf
    · intro h
      rw [h]
  have hReg (r : Reg) (h₅ : r ≠ 5#5) (h₁₀ : r ≠ 10#5) : f.reg r = s.reg r := by
    rw [hr]
    change (cpuPut (cpuAdvance s₁ 2) 10#5 0#64).reg r = _
    rw [cpuPut_reg]
    by_cases hz : r = 0
    · subst r; rfl
    · rw [ite_eq_right hz, ite_eq_right h₁₀, cpuAdvance_reg]
      change (cpuPut (cpuAdvance s 4) 5#5 _).reg r = _
      rw [cpuPut_reg, ite_eq_right hz, ite_eq_right h₅, cpuAdvance_reg]
  have hm' : f.mem = s.mem := hm
  refine ⟨u, f, [i₁,i₂,i₃], .next r₁ (.next r₂ (.next r₃ (.done _))), rfl, h₃,
    hf.withRegs hm' (hReg _ (by decide) (by decide)) (hReg _ (by decide) (by decide)), hm', ?_, ?_, ?_, ?_⟩
  · rw [hr]
    change (cpuPut (cpuAdvance s₁ 2) 10#5 0#64).reg 10#5 = _
    rw [cpuPut_reg, ite_eq_right (by decide), ite_eq_left rfl]
  · rw [hp₃]
    by_cases hz : extraCount m a = 0
    · rw [ite_eq_left hz, ite_eq_left (hzero.mpr hz)]
    · rw [ite_eq_right hz, ite_eq_right (fun hh => hz (hzero.mp hh))]
  · have hs₁ : s₁.reg 2#5 = addr frame := by
      change (cpuPut (cpuAdvance s 4) 5#5 (read64Mem s.mem _)).reg 2#5 = _
      rw [cpuPut_reg, ite_eq_right (by decide), ite_eq_right (by decide), cpuAdvance_reg, hf.sp]
    have hs₂ : s₂.reg 2#5 = addr frame := by
      change (cpuPut (cpuAdvance s₁ 2) 10#5 (0#64)).reg 2#5 = _
      rw [cpuPut_reg, ite_eq_right (by decide), ite_eq_right (by decide), cpuAdvance_reg, hs₁]
    exact .nextAt r₁ sy₁ h.view.regs
      (by simp only [cpuObservation, instructionAccesses, instructionCall, row, i₁, load, hp, hf.sp, ha]; rfl)
      (.nextAt (s := s₁) r₂ sy₂ h₁.view.regs
        (by simp only [cpuObservation, instructionAccesses, instructionCall, row, i₂, li, p₁, hs₁])
        (.nextAt (s := s₂) r₃ sy₃ h₂.view.regs
          (by simp only [cpuObservation, instructionAccesses, instructionCall, row, branch, p₂, hs₂]) (.done _)))
  · exact fun r hr => hReg r (stableNot hr (by decide)) (stableNot hr (by decide))

end Lantern.Proofs.RISCV64.lantern_is_merge_transition_complete
