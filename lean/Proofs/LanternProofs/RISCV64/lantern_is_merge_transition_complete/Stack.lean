import LanternProofs.RISCV64.lantern_is_merge_transition_complete.Fetch

/-! The real 128-byte RV64 caller frame and its eleven saved integer words. -/
namespace Lantern.Proofs.RISCV64.lantern_is_merge_transition_complete

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.IsMergeTransitionComplete
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem
open Lantern.RISCV64.lantern_get_builder_bid_limit (cpuStep Retires adjustFrame retireAdjustFrame retireSaveSlot
  retireLoadSlot retireFrameReturn)

set_option maxRecDepth 18000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

private theorem registerNotZero (n : Reg) : ((.Regidx n : regidx) != zreg) = (n != 0#5) := rfl
private theorem registerNotSp (n : Reg) : ((.Regidx n : regidx) != sp) = (n != 2#5) := rfl

structure FrameEntry (base : Addr) (m : Memory) (a : Args) (frame : Nat) (s : CPU) : Prop where
  sp : s.reg 2#5 = addr (frame+128)
  aligned : frame % 16 = 0
  room : RAMWindow (addr frame) 128
  fits : Fits frame 128
  frameApart : ∀ q, Within frame 128 q → ¬readable m a q ∧ ¬writable m a q
  imageApart : ∀ q, Within frame 128 q →
    ¬Within (leafBase base).toNat 52 q ∧ ¬Within base.toNat (linkedBytes a.preset).size q
  readPerm : ∀ q, readable m a q → ramWindowPred q 1 = true
  outPerm : RAMWindow (addr a.out) 8
  codeApart : ∀ q, writable m a q → ¬Within base.toNat (linkedBytes a.preset).size q
  leafPlaced : lantern_all_zero.Placed ramWindowPred (leafBase base) s.mem
  memory : s.mem = m
  stateArg : s.reg 10#5 = addr a.state
  outArg : s.reg 11#5 = addr a.out
  returnAligned : (s.reg 1#5).toNat % 2 = 0

def savedIndex (j : Fin 12) : Nat := if j.val = 11 then 0 else 4+j.val

def savedRegister (j : Fin 12) : Reg :=
  BitVec.ofNat 5 (if j.val = 0 then 1 else if j.val = 1 then 9 else if j.val = 11 then 11 else 16+j.val)

def storeWord (j : Fin 12) : BitVec 16 :=
  #[0xf006, 0xf426, 0xf84a, 0xfc4e, 0xe0d2, 0xe4d6, 0xe8da, 0xecde, 0xf0e2, 0xf4e6, 0xf8ea, 0xe02e][j.val]!

def saveInstr (j : Fin 12) : instruction := stackStore (BitVec.ofNat 6 (savedIndex j)) (savedRegister j)

def SavedFrame (orig : CPU) (f : Nat) (n : Nat) (s : CPU) : Prop :=
  ∀ j : Fin 12, j.val < n →
    read64Mem s.mem (addr (f + 8*savedIndex j)) = orig.reg (savedRegister j)

theorem saveDecoded (m : SailMachine) (b : ScalarBoard m) (j : Fin 12) :
    (ext_decode_compressed (storeWord j)).run m = .ok (saveInstr j) m := by
  change (encdec_compressed_backwards _).run m = _
  have hh : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨
      j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 := by revert j; decide
  rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    first
    | change (encdec_compressed_backwards 0xf006#16).run m = .ok (stackStore 4#6 1#5) m
    | change (encdec_compressed_backwards 0xf426#16).run m = .ok (stackStore 5#6 9#5) m
    | change (encdec_compressed_backwards 0xf84a#16).run m = .ok (stackStore 6#6 18#5) m
    | change (encdec_compressed_backwards 0xfc4e#16).run m = .ok (stackStore 7#6 19#5) m
    | change (encdec_compressed_backwards 0xe0d2#16).run m = .ok (stackStore 8#6 20#5) m
    | change (encdec_compressed_backwards 0xe4d6#16).run m = .ok (stackStore 9#6 21#5) m
    | change (encdec_compressed_backwards 0xe8da#16).run m = .ok (stackStore 10#6 22#5) m
    | change (encdec_compressed_backwards 0xecde#16).run m = .ok (stackStore 11#6 23#5) m
    | change (encdec_compressed_backwards 0xf0e2#16).run m = .ok (stackStore 12#6 24#5) m
    | change (encdec_compressed_backwards 0xf4e6#16).run m = .ok (stackStore 13#6 25#5) m
    | change (encdec_compressed_backwards 0xf8ea#16).run m = .ok (stackStore 14#6 26#5) m
    | change (encdec_compressed_backwards 0xe02e#16).run m = .ok (stackStore 0#6 11#5) m
    unfold encdec_compressed_backwards
    simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, registerNotZero, registerNotSp,
      bne_regidx, zreg, zero_extend, Sail.BitVec.zeroExtend, Functions.xlen,
      Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_creg_backwards, run_zca_ok m b.bare]


theorem adjustDecoded (m : SailMachine) (b : ScalarBoard m) (close : Bool) :
    (ext_decode_compressed (if close then 0x6109#16 else 0x7119#16)).run m =
      .ok (adjustFrame (if close then 8#6 else 56#6)) m := by
  change (encdec_compressed_backwards _).run m = _
  cases close <;> unfold encdec_compressed_backwards <;>
    simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, registerNotZero, registerNotSp,
      bne_regidx, zreg, zero_extend, Sail.BitVec.zeroExtend, Functions.xlen,
      Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_creg_backwards, run_zca_ok m b.bare]

theorem saveWordAt (p : Preset) (j : Fin 12) :
    halfAt p (2+2*j.val) = storeWord j ∧ isRVC (storeWord j) = true ∧
      2+2*j.val+2 ≤ (linkedBytes p).size ∧ (2+2*j.val)%2 = 0 ∧ 8*savedIndex j+8 ≤ 128 ∧
      ((BitVec.ofNat 6 (savedIndex j) +++ 0#3).zeroExtend 64 : Addr) = addr (8*savedIndex j) := by
  cases p <;> decide +revert

theorem savedIndexDistinct (i j : Fin 12) (h : i ≠ j) :
    8*savedIndex i + 8 ≤ 8*savedIndex j ∨ 8*savedIndex j + 8 ≤ 8*savedIndex i := by
  by_cases hi : i.val = 11 <;> by_cases hj : j.val = 11 <;> simp only [savedIndex, hi, hj, ite_false, ite_true]
  · exact (h (Fin.ext (hi.trans hj.symm))).elim
  · omega
  · omega
  · have hn : i.val ≠ j.val := fun h' => h (Fin.ext h')
    omega

theorem openStack {base m a frame sm s} (h : Active base a.preset sm s) (he : FrameEntry base m a frame s)
    (hp : s.pc = base) :
    ∃ u f, stepScalar.run sm = .ok (some (adjustFrame 56#6)) u ∧ Active base a.preset u f ∧
      f.pc = base+2#64 ∧ f.reg 2#5 = addr frame ∧ f.mem = s.mem ∧
      (∀ r, r ≠ 2#5 → f.reg r = s.reg r) ∧
      Observed sm u [row base (addr (frame+128)) 0] := by
  have hp' : s.pc = base + addr 0 := hp.trans (BitVec.add_zero _).symm
  have hstep := h.step16 hp' (i := adjustFrame 56#6) (v := 0x7119#16)
    (by cases a.preset <;> decide) (by decide) (by cases a.preset <;> decide) (by decide)
    (adjustDecoded sm h.board false) (retireAdjustFrame sm s h.board h.view 56#6) h.loaded
  obtain ⟨u, hr, hu, hsys⟩ := hstep
  let f := cpuStep s (adjustFrame 56#6)
  refine ⟨u, f, hr, hu, ?_, ?_, rfl, ?_, ?_⟩
  · simp only [f, adjustFrame, cpuStep, cpuPut_pc, cpuAdvance_pc, hp]
  · have hnum : addr (frame+128) + (-128#64) = addr frame := by
      rw [← frameAddr, BitVec.add_assoc, show addr 128 + (-128#64) = 0#64 by decide, BitVec.add_zero]
    change (cpuPut (cpuAdvance s 2) 2#5 (s.reg 2#5+(-128#64))).reg 2#5 = _
    rw [cpuPut_reg, ite_eq_right (by decide), ite_eq_left rfl, he.sp, hnum]
  · intro r hr
    change (cpuPut (cpuAdvance s 2) 2#5 _).reg r = _
    rw [cpuPut_reg]
    by_cases h₀ : r = 0
    · subst r; rfl
    · rw [ite_eq_right h₀, ite_eq_right hr, cpuAdvance_reg]

  · exact .nextAt hr hsys h.view.regs
      (by simp only [cpuObservation, instructionAccesses, instructionCall, row, adjustFrame, hp, he.sp,
        show addr 0 = 0#64 from rfl, BitVec.add_zero]) (.done _)

def saveEvents (base : Addr) (frame : Nat) : (n : Nat) → n ≤ 12 → List Event
  | 0, _ => []
  | n+1, h => saveEvents base frame n (by omega) ++
      [stackRow base frame (2+2*n) (8*savedIndex ⟨n, by omega⟩) true]

theorem storeAt {base m a frame start sm s} (ha : FrameEntry base m a frame start)
    (h : Active base a.preset sm s) (hf : s.reg 2#5 = addr frame) (j : Fin 12)
    (hp : s.pc = base + addr (2+2*j.val)) :
    ∃ u f, stepScalar.run sm = .ok (some (saveInstr j)) u ∧ Active base a.preset u f ∧
      f.pc = base + addr (2+2*(j.val+1)) ∧ (∀ r, f.reg r = s.reg r) ∧
      f.mem = store64Mem s.mem (addr (frame+8*savedIndex j)) (s.reg (savedRegister j)) ∧
      Observed sm u [stackRow base frame (2+2*j.val) (8*savedIndex j) true] := by
  obtain ⟨hword, hc, hz, hal, hs, him⟩ := saveWordAt a.preset j
  let k := 8*savedIndex j
  let f := cpuStep s (saveInstr j)
  have haddr : s.reg 2#5 + (BitVec.ofNat 6 (savedIndex j) +++ 0#3).zeroExtend 64 = addr (frame+k) := by
    rw [him, hf, frameAddr]
  have hfw : RAMWindow (addr (frame+k)) 8 := by
    have hh := ha.room.offset hs
    rwa [frameAddr] at hh
  have hfa : (addr (frame+k)).toNat % 8 = 0 := by
    have ht : frame+k < 2^64 := by have := ha.fits; unfold Fits at *; omega
    have hh := ha.aligned
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ht]
    unfold k
    omega
  have hmem : f.mem = store64Mem s.mem (addr (frame+k)) (s.reg (savedRegister j)) := by
    change store64Mem s.mem (s.reg 2#5 + (BitVec.ofNat 6 (savedIndex j) +++ 0#3).zeroExtend 64) _ = _
    rw [haddr]
  have hload : wrapperLoaded a.preset base f := by
    intro i hi
    rw [hmem, store64Mem_outside _ _ _ (stepSlotFits ha.fits hs)]
    · exact h.loaded i hi
    · intro hh
      exact (ha.imageApart _ (stepSlotInside hs hh)).2 (imageOffset h.windowCode hi)
  have hr := retireSaveSlot sm s h.board h.view _ (savedRegister j) (haddr ▸ hfw) (haddr ▸ hfa)
  obtain ⟨u, hu, hstate, hsys⟩ := h.step16 hp hz hal hword hc (saveDecoded sm h.board j) hr hload
  refine ⟨u, f, hu, hstate, ?_, fun _ => rfl, hmem, ?_⟩
  · change s.pc + addr 2 = _
    rw [hp, pcAdvance]
    congr 1
  · exact .nextAt hu hsys h.view.regs
      (by simp only [cpuObservation, instructionAccesses, instructionCall, saveInstr, stackStore, stackRow,
        row, hp, hf, him, frameAddr]) (.done _)

theorem readStackWord (m : Memory) (base : Nat) (v : Addr) (hf : Fits base 8) :
    read64Mem (store64Mem m (addr base) v) (addr base) = v := by
  rw [read64Mem_eq_ofNat_u64At _ _ hf, u64At_store64Mem _ _ _ hf]
  exact BitVec.ofNat_toNat 64 v

theorem readOtherWord (m : Memory) (base slot : Nat) (v : Addr) (hf : Fits base 8) (hg : Fits slot 8)
    (hap : Apart base 8 slot 8) :
    read64Mem (store64Mem m (addr slot) v) (addr base) = read64Mem m (addr base) := by
  rw [read64Mem_eq_ofNat_u64At _ _ hf, read64Mem_eq_ofNat_u64At _ _ hf]
  congr 1
  apply AllZero.readLE_agree
  intro j hj
  apply store64Mem_outside _ _ _ hg
  intro h
  have h₁ := within_addr hf hj
  unfold Apart at hap
  unfold Within at h h₁
  omega

theorem saveFrame {base m a frame start sm s} (ha : FrameEntry base m a frame start)
    (h : Active base a.preset sm s) (hf : s.reg 2#5 = addr frame) (n : Nat) (hn : n ≤ 12)
    (hp : s.pc = base+2#64) :
    ∃ u t is, RetireList sm u is ∧ is.length = n ∧ Active base a.preset u t ∧
      t.pc = base + addr (2+2*n) ∧ (∀ r, t.reg r = s.reg r) ∧ SavedFrame s frame n t ∧
      (∀ q, ¬Within frame 128 q → t.mem q = s.mem q) ∧ Observed sm u (saveEvents base frame n hn) := by
  induction n with
  | zero => exact ⟨sm, s, [], .done _, rfl, h, hp, fun _ => rfl, fun _ hh => (Nat.not_lt_zero _ hh).elim,
      fun _ _ => rfl, .done _⟩
  | succ n ih =>
    obtain ⟨u, f, is, hi, hlen, hact, hpc, hreg, hs, hm, ho⟩ := ih (by omega)
    let j : Fin 12 := ⟨n, by omega⟩
    obtain ⟨v, t, ht, hact', hpc', hregs, hmem, hobs⟩ := storeAt ha hact ((hreg _).trans hf) j hpc
    refine ⟨v, t, is ++ [saveInstr j], hi.append (.next ht (.done _)), by simp [hlen], hact', hpc',
      fun r => (hregs r).trans (hreg r), ?_, ?_, ho.append hobs⟩
    · intro k hk
      have hfit := stepSlotFits ha.fits (saveWordAt a.preset j).2.2.2.2.1
      by_cases hkj : k = j
      · subst k
        rw [hmem, readStackWord _ _ _ hfit, hreg]
      · rw [hmem, readOtherWord _ _ _ _ (stepSlotFits ha.fits (saveWordAt a.preset k).2.2.2.2.1) hfit]
        · exact hs k (by have hk' : k.val ≠ n := fun hw => hkj (Fin.ext hw); omega)
        · exact (savedIndexDistinct k j hkj).elim
            (fun h => .inl (by omega)) (fun h => .inr (by omega))
    · intro q hq
      have h := (saveWordAt a.preset j).2.2.2.2.1
      rw [hmem, store64Mem_outside _ _ _ (stepSlotFits ha.fits h)]
      · exact hm q hq
      · exact fun hx => hq (stepSlotInside h hx)

end Lantern.Proofs.RISCV64.lantern_is_merge_transition_complete
