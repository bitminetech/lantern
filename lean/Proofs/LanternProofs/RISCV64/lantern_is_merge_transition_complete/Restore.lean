import LanternProofs.RISCV64.lantern_is_merge_transition_complete.Core

/-! Restore each real LP64D stack save and perform the exact compressed RET. -/
namespace Lantern.Proofs.RISCV64.lantern_is_merge_transition_complete

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.IsMergeTransitionComplete
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem
open Lantern.RISCV64.lantern_get_builder_bid_limit (cpuStep Retires adjustFrame retireAdjustFrame retireLoadSlot retireFrameReturn)

set_option maxRecDepth 18000
set_option maxHeartbeats 3200000
set_option linter.unusedSimpArgs false

def restoreWord (j : Fin 11) : BitVec 16 :=
  #[0x7082, 0x74a2, 0x7942, 0x79e2, 0x6a06, 0x6aa6, 0x6b46, 0x6be6, 0x7c06, 0x7ca6, 0x7d46][j.val]!

def restoreInstr (j : Fin 11) : instruction :=
  stackLoad (BitVec.ofNat 6 (4+j.val)) (savedRegister ⟨j.val, by have := j.isLt; omega⟩)

private theorem registerNotZero (n : Reg) : ((.Regidx n : regidx) != zreg) = (n != 0#5) := rfl
private theorem registerNotSp (n : Reg) : ((.Regidx n : regidx) != sp) = (n != 2#5) := rfl

theorem restoreDecoded (m : SailMachine) (b : ScalarBoard m) (j : Fin 11) :
    (ext_decode_compressed (restoreWord j)).run m = .ok (restoreInstr j) m := by
  have hh : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨
      j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 := by revert j; decide
  rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    first
    | change (encdec_compressed_backwards 0x7082#16).run m = .ok (stackLoad 4#6 1#5) m
    | change (encdec_compressed_backwards 0x74a2#16).run m = .ok (stackLoad 5#6 9#5) m
    | change (encdec_compressed_backwards 0x7942#16).run m = .ok (stackLoad 6#6 18#5) m
    | change (encdec_compressed_backwards 0x79e2#16).run m = .ok (stackLoad 7#6 19#5) m
    | change (encdec_compressed_backwards 0x6a06#16).run m = .ok (stackLoad 8#6 20#5) m
    | change (encdec_compressed_backwards 0x6aa6#16).run m = .ok (stackLoad 9#6 21#5) m
    | change (encdec_compressed_backwards 0x6b46#16).run m = .ok (stackLoad 10#6 22#5) m
    | change (encdec_compressed_backwards 0x6be6#16).run m = .ok (stackLoad 11#6 23#5) m
    | change (encdec_compressed_backwards 0x7c06#16).run m = .ok (stackLoad 12#6 24#5) m
    | change (encdec_compressed_backwards 0x7ca6#16).run m = .ok (stackLoad 13#6 25#5) m
    | change (encdec_compressed_backwards 0x7d46#16).run m = .ok (stackLoad 14#6 26#5) m
    unfold encdec_compressed_backwards
    simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, registerNotZero, registerNotSp,
      bne_regidx, zreg, zero_extend, Sail.BitVec.zeroExtend, Functions.xlen,
      Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_creg_backwards, run_zca_ok m b.bare]

theorem restoreWords (p : Preset) (j : Fin 11) :
    let o := atMain p 0xa6 + 2*j.val
    halfAt p o = restoreWord j ∧ isRVC (restoreWord j) = true ∧
      o+2 ≤ (linkedBytes p).size ∧ o%2 = 0 ∧ 8*(4+j.val)+8 ≤ 128 ∧
      ((BitVec.ofNat 6 (4+j.val) +++ 0#3).zeroExtend 64 : Addr) = addr (8*(4+j.val)) := by
  cases p <;> decide +revert

theorem restoreOnce {base m a frame orig sm s} (h : Active base a.preset sm s)
    (ha : FrameEntry base m a frame orig) (hs : s.reg 2#5 = addr frame)
    (hsv : SavedFrame orig frame 12 s) (j : Fin 11)
    (hp : s.pc = base + addr (atMain a.preset 0xa6+2*j.val)) :
    ∃ u f, stepScalar.run sm = .ok (some (restoreInstr j)) u ∧ Active base a.preset u f ∧
      f.pc = base + addr (atMain a.preset 0xa6+2*(j.val+1)) ∧ f.mem = s.mem ∧
      (∀ r, f.reg r = if r = savedRegister ⟨j.val, by have := j.isLt; omega⟩ then orig.reg r else s.reg r) ∧
      Observed sm u [stackRow base frame (atMain a.preset 0xa6+2*j.val) (8*(4+j.val)) false] := by
  let k := 8*(4+j.val)
  let j' : Fin 12 := ⟨j.val, by have := j.isLt; omega⟩
  let i := restoreInstr j
  let f := cpuStep s i
  obtain ⟨hw, hc, hz, hal, hfit, him⟩ := restoreWords a.preset j
  have hb : s.reg 2#5 + (BitVec.ofNat 6 (4+j.val) +++ 0#3).zeroExtend 64 = addr (frame+k) := by
    rw [him, hs, frameAddr]
  have hwin := ha.room.offset hfit
  rw [frameAddr] at hwin
  have ha₈ : (addr (frame+k)).toNat % 8 = 0 := by
    have ht := stepSlotFits ha.fits hfit
    have hn : frame+k < 2^64 := by unfold Fits at ht; omega
    have hh := ha.aligned
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]; unfold k; omega
  have hm : f.mem = s.mem := by simp only [f, i, restoreInstr, stackLoad, cpuStep, cpuPut_mem, cpuAdvance_mem]
  have hload : wrapperLoaded a.preset base f := fun x hx => by rw [hm]; exact h.loaded x hx
  obtain ⟨u, hr, hu, hsys⟩ := h.step16 hp hz hal hw hc (restoreDecoded sm h.board j)
    (retireLoadSlot sm s h.board h.view _ (savedRegister j') (hb ▸ hwin) (hb ▸ ha₈)) hload
  refine ⟨u, f, hr, hu, ?_, hm, ?_, ?_⟩
  · change (cpuPut (cpuAdvance s 2) _ _).pc = _
    rw [cpuPut_pc, cpuAdvance_pc, hp, pcAdvance]
    congr 1
  · have hval : read64Mem s.mem (addr (frame+k)) = orig.reg (savedRegister j') := by
      have h := hsv j' (by have := j.isLt; exact Nat.lt_trans this (by decide))
      have hk : savedIndex j' = 4+j.val := by
        unfold savedIndex
        rw [ite_eq_right (by dsimp [j']; have := j.isLt; omega)]
      rw [hk] at h
      exact h
    intro r
    change (cpuPut (cpuAdvance s 2) (savedRegister j')
      (read64Mem s.mem (s.reg 2#5 + (BitVec.ofNat 6 (4+j.val) +++ 0#3).zeroExtend 64))).reg r = _
    rw [cpuPut_reg, hb, hval]
    by_cases hz : r = 0
    · subst r
      have hn : (0 : Reg) ≠ savedRegister j' := by
        have hh : ∀ j : Fin 12, (0 : Reg) ≠ savedRegister j := by decide
        exact hh j'
      rw [ite_eq_left rfl, ite_eq_right hn]
      rfl
    · rw [ite_eq_right hz]
      by_cases hr : r = savedRegister j'
      · rw [ite_eq_left hr, ite_eq_left hr, hr]
      · rw [ite_eq_right hr, ite_eq_right hr, cpuAdvance_reg]

  · exact .nextAt hr hsys h.view.regs
      (by simp only [cpuObservation, instructionAccesses, instructionCall, row, stackRow, restoreInstr, stackLoad,
        hp, hs, hb, him, frameAddr, k]) (.done _)

def restoreEvents (base : Addr) (frame : Nat) (p : Preset) : Nat → List Event
  | 0 => []
  | n+1 => restoreEvents base frame p n ++ [stackRow base frame (atMain p 0xa6+2*n) (8*(4+n)) false]

theorem restoreFrame {base m a frame orig sm s} (ha : FrameEntry base m a frame orig)
    (h : Active base a.preset sm s) (hsp : s.reg 2#5 = addr frame) (hsv : SavedFrame orig frame 12 s)
    (hp : s.pc = base+addr (atMain a.preset 0xa6)) (n : Nat) (hn : n ≤ 11) :
    ∃ u f is, RetireList sm u is ∧ is.length = n ∧ Active base a.preset u f ∧
      f.pc = base+addr (atMain a.preset 0xa6+2*n) ∧ f.mem = s.mem ∧
      (∀ r, f.reg r = if ∃ j : Fin 11, j.val < n ∧ r = savedRegister ⟨j.val, by have := j.isLt; omega⟩
        then orig.reg r else s.reg r) ∧ Observed sm u (restoreEvents base frame a.preset n) := by
  classical
  induction n with
  | zero =>
    refine ⟨sm, s, [], .done _, rfl, h, by simpa using hp, rfl, ?_, .done _⟩
    intro r
    rw [ite_eq_right (fun ⟨j,hj,_⟩ => (Nat.not_lt_zero _ hj).elim)]
  | succ n ih =>
    obtain ⟨v, t, is, hr, hl, ht, hpc, hm, hg, ho⟩ := ih (by omega)
    have hsp' : t.reg 2#5 = addr frame := by
      rw [hg, ite_eq_right, hsp]
      rintro ⟨j, _, hj⟩
      have hh : ∀ j : Fin 12, (2#5 : Reg) ≠ savedRegister j := by decide
      exact hh _ hj
    have hsv' : SavedFrame orig frame 12 t := fun j h => by rw [hm]; exact hsv _ h
    let j : Fin 11 := ⟨n, by omega⟩
    obtain ⟨u, f, hstep, hu, hpf, hmf, hgf, hof⟩ := restoreOnce ht ha hsp' hsv' j hpc
    refine ⟨u, f, is++[restoreInstr j], hr.append (.next hstep (.done _)), by simp [hl], hu, hpf,
      hmf.trans hm, ?_, ho.append hof⟩
    intro r
    rw [hgf]
    by_cases h₁ : r = savedRegister ⟨j.val, by have := j.isLt; omega⟩
    · rw [ite_eq_left h₁, ite_eq_left]
      exact ⟨j, by dsimp [j]; omega, h₁⟩
    · rw [ite_eq_right h₁, hg]
      by_cases h₂ : ∃ k : Fin 11, k.val < n ∧ r = savedRegister ⟨k.val, by have := k.isLt; omega⟩
      · rw [ite_eq_left h₂, ite_eq_left (by obtain ⟨k,hk,hh⟩ := h₂; exact ⟨k, by omega, hh⟩)]
      · rw [ite_eq_right h₂, ite_eq_right]
        rintro ⟨k,hk,hh⟩
        by_cases hk' : k.val < n
        · exact h₂ ⟨k,hk',hh⟩
        · have hh' : k = j := Fin.ext (by dsimp [j]; omega)
          subst k
          exact h₁ hh

abbrev retInstr : instruction := .Make_instruction_C (.C_JR (.Regidx 1#5))

theorem returnDecoded (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x8082#16).run m = .ok retInstr m := by
  change (encdec_compressed_backwards _).run m = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, registerNotZero, registerNotSp,
    bne_regidx, zreg, zero_extend, Sail.BitVec.zeroExtend, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_creg_backwards, run_zca_ok m b.bare]

def returnEvents (base : Addr) (frame : Nat) (p : Preset) : List Event :=
  [row base (addr frame) (atMain p 0xbc), row base (addr (frame+128)) (atMain p 0xbe)]

theorem closeAndReturn {base p frame sm s} (h : Active base p sm s)
    (hpc : s.pc = base+addr (atMain p 0xbc))
    (hsp : s.reg 2#5 = addr frame) (hra : (s.reg 1#5).toNat%2 = 0) :
    ∃ u f, RetireList sm u [adjustFrame 8#6, retInstr] ∧ Active base p u f ∧
      f.pc = s.reg 1#5 ∧ f.mem = s.mem ∧ f.reg 2#5 = addr (frame+128) ∧
      (∀ r, r ≠ 2#5 → f.reg r = s.reg r) ∧ Observed sm u (returnEvents base frame p) := by
  let t := cpuStep s (adjustFrame 8#6)
  obtain ⟨v, hr, ht, hsys⟩ := h.step16 hpc (v := 0x6109#16) (i := adjustFrame 8#6)
    (by cases p <;> decide) (by cases p <;> decide) (by cases p <;> decide) (by decide)
    (adjustDecoded sm h.board true) (retireAdjustFrame sm s h.board h.view 8#6) h.loaded
  have hp : t.pc = base+addr (atMain p 0xbe) := by
    simp only [t, adjustFrame, cpuStep, cpuPut_pc, cpuAdvance_pc, hpc, pcAdvance]
    cases p <;> rfl
  have hh (r : Reg) (h : r ≠ 2#5) : t.reg r = s.reg r := by
    change (cpuPut (cpuAdvance s 2) 2#5 _).reg r = _
    rw [cpuPut_reg]
    by_cases hz : r = 0
    · subst r; rfl
    · rw [ite_eq_right hz, ite_eq_right h, cpuAdvance_reg]
  have hra' : (t.reg 1#5).toNat%2 = 0 := by rw [hh _ (by decide)]; exact hra
  obtain ⟨u, he, hu, hrecep⟩ := ht.step16 hp (v := 0x8082#16) (i := retInstr)
    (by cases p <;> decide) (by cases p <;> decide) (by cases p <;> decide) (by decide)
    (returnDecoded v ht.board) (retireFrameReturn v t ht.board ht.view hra') ht.loaded
  refine ⟨u, cpuStep t retInstr, .next hr (.next he (.done _)), hu, ?_, rfl, ?_, hh, ?_⟩
  · change t.reg 1#5 &&& ~~~(1 : Addr) = _
    rw [hh _ (by decide)]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not]
    by_cases hz : i = 0
    · subst i
      have h0 : (s.reg 1#5)[0] = false := by
        simpa [BitVec.getElem_eq_testBit_toNat] using Nat.mod_two_eq_zero_iff_testBit_zero.mp hra
      simp [h0]
    · simp [hz, hi]
  · change (cpuPut (cpuAdvance s 2) 2#5 (s.reg 2#5 + 128#64)).reg 2#5 = _
    rw [cpuPut_reg, ite_eq_right (by decide), ite_eq_left rfl, hsp, frameAddr]

  · have hst : t.reg 2#5 = addr (frame+128) := by
      change (cpuPut (cpuAdvance s 2) 2#5 (s.reg 2#5 + 128#64)).reg 2#5 = _
      rw [cpuPut_reg, ite_eq_right (by decide), ite_eq_left rfl, hsp, frameAddr]
    exact .nextAt hr hsys h.view.regs
      (by simp only [cpuObservation, instructionAccesses, instructionCall, row, adjustFrame, hpc, hsp])
      (.nextAt (s := t) he hrecep ht.view.regs
        (by simp only [cpuObservation, instructionAccesses, instructionCall, row, retInstr, hp, hst]) (.done _))

end Lantern.Proofs.RISCV64.lantern_is_merge_transition_complete
