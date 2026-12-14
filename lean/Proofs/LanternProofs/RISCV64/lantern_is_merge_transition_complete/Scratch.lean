import LanternProofs.RISCV64.lantern_is_merge_transition_complete.Prepare

/-! Establish the real callee obligations after the argument/count instructions. -/
namespace Lantern.Proofs.RISCV64.lantern_is_merge_transition_complete

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.IsMergeTransitionComplete
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem
open Lantern.RISCV64.lantern_get_builder_bid_limit (cpuStep retireSaveSlot retireLoadSlot)

set_option maxRecDepth 18000
set_option maxHeartbeats 2300000

structure ScanFrame (base : Addr) (m : Memory) (a : Args) (frame : Nat) (s : CPU) : Prop where
  header : s.reg 9#5 = addr (headerBase m a)
  sp : s.reg 2#5 = addr frame
  aligned : frame % 16 = 0
  room : RAMWindow (addr frame) 128
  fits : Fits frame 128
  frameApart : ∀ q, Within frame 128 q → ¬readable m a q ∧ ¬writable m a q
  imageApart : ∀ q, Within frame 128 q →
    ¬Within (leafBase base).toNat 52 q ∧ ¬Within base.toNat (linkedBytes a.preset).size q
  readPerm : ∀ q, readable m a q → ramWindowPred q 1 = true
  leafPlaced : lantern_all_zero.Placed ramWindowPred (leafBase base) s.mem
  fixed : ∀ q, ¬Within frame 128 q → s.mem q = m q

theorem stepSlotFits {frame k : Nat} (hf : Fits frame 128) (hk : k+8 ≤ 128) : Fits (frame+k) 8 := by
  unfold Fits at *
  omega

theorem stepSlotInside {frame k : Nat} (hk : k+8 ≤ 128) {q : Address} :
    Within (frame+k) 8 q → Within frame 128 q := by
  unfold Within
  omega

theorem frameAddr (b k : Nat) : addr b + addr k = addr (b+k) :=
  (BitVec.ofNat_add _ _).symm

theorem imageOffset {base : Addr} {n k : Nat} (h : RAMWindow base n) (hk : k < n) :
    Within base.toNat n (base + addr k) := by
  have hfit := h.2
  unfold Within
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2^64),
    Nat.mod_eq_of_lt (by omega : base.toNat+k < 2^64)]
  omega

theorem ScanFrame.slot {base m a frame s} (hf : ScanFrame base m a frame s) {k : Nat} (hk : k+8 ≤ 128) (hal : k % 8 = 0) :
    RAMWindow (addr (frame+k)) 8 ∧ (addr (frame+k)).toNat % 8 = 0 := by
  have hb := stepSlotFits hf.fits hk
  have hw := hf.room.offset hk
  rw [frameAddr] at hw
  have ha := hf.aligned
  have hfit : frame + k < 2^64 := by unfold Fits at hb; omega
  refine ⟨hw, ?_⟩
  change (BitVec.ofNat 64 (frame+k)).toNat % 8 = 0
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfit, Nat.add_mod, hal]
  have h : frame % 8 = 0 := by omega
  rw [h]

theorem ScanFrame.keepWrapper {base m a frame s} (hf : ScanFrame base m a frame s)
    (hw : RAMWindow base (linkedBytes a.preset).size) (hl : wrapperLoaded a.preset base s)
    {k : Nat} (hk : k+8 ≤ 128) (v : Addr) :
    wrapperLoaded a.preset base {s with mem := store64Mem s.mem (addr (frame+k)) v} := by
  intro i hi
  change store64Mem s.mem (addr (frame+k)) v (base + addr i) = _
  rw [store64Mem_outside _ _ _ (stepSlotFits hf.fits hk) _]
  · exact hl i hi
  · intro hh
    exact (hf.imageApart _ (stepSlotInside hk hh)).2 (imageOffset hw hi)

theorem ScanFrame.keepLeaf {base m a frame s} (hf : ScanFrame base m a frame s)
    {k : Nat} (hk : k+8 ≤ 128) (v : Addr) :
    lantern_all_zero.Placed ramWindowPred (leafBase base) (store64Mem s.mem (addr (frame+k)) v) := by
  have h := hf.leafPlaced
  refine ⟨h.window, h.aligned, ?_, h.mapped⟩
  intro i hi
  rw [store64Mem_outside _ _ _ (stepSlotFits hf.fits hk) _]
  · exact h.loaded i hi
  · intro hh
    exact (hf.imageApart _ (stepSlotInside hk hh)).1 (imageOffset h.window hi)

theorem pushReg (s : CPU) (r r' : Reg) (off : BitVec 6) :
    (cpuStep s (stackStore off r')).reg r = s.reg r := rfl

theorem stageCountMem {s : CPU} (sc : Scan) (frame : Nat) (hsp : s.reg 2#5 = addr frame) :
    (afterStage sc s).mem = store64Mem s.mem (addr (frame+8)) (addr sc.length) := by
  have hv : (BitVec.ofNat 12 sc.length).signExtend 64 = addr sc.length := by cases sc <;> decide
  let t := afterLength sc (afterSpan sc s)
  change store64Mem t.mem (t.reg 2#5 + 8#64) (t.reg 11#5) = _
  have hzero : (0#5 : Reg) = 0 := rfl
  have htMem : t.mem = s.mem := by simp [t, afterLength, afterSpan]
  have htSP : t.reg 2#5 = s.reg 2#5 := by simp [t, afterLength, afterSpan, cpuPut_reg]
  have htVal : t.reg 11#5 = addr sc.length := by
    have hz : (afterSpan sc s).reg 0#5 = 0#64 := by
      rw [afterSpan, cpuPut_reg, ite_eq_left hzero]
      rfl
    simp [t, afterLength, cpuPut_reg, hz, hv]
  rw [htSP, hsp, htVal, htMem, frameAddr]

theorem stageRegisters {m a s frame base} (hf : ScanFrame base m a frame s) (sc : Scan) :
    (afterStage sc s).reg 10#5 = addr (sc.base m a) ∧
      (afterStage sc s).reg 11#5 = addr (frame+8) ∧
      (afterStage sc s).reg 12#5 = addr (frame+16) ∧
      (afterStage sc s).reg 2#5 = addr frame := by
  have hv : (BitVec.ofNat 12 sc.offset).signExtend 64 = addr sc.offset := by cases sc <;> decide
  let t := afterLength sc (afterSpan sc s)
  let u := cpuStep t (stackStore 1#6 11#5)
  have hsp : u.reg 2#5 = addr frame := by
    rw [show u.reg 2#5 = t.reg 2#5 from rfl]
    simp [t, afterLength, afterSpan, cpuPut_reg, hf.sp]
  have h10 : u.reg 10#5 = addr (sc.base m a) := by
    rw [show u.reg 10#5 = t.reg 10#5 from rfl]
    simp [t, afterLength, afterSpan, cpuPut_reg, hv, hf.header, frameAddr, Scan.base]
  let v := cpuPut (cpuAdvance u 2) 11#5 (u.reg 2#5 + 8#64)
  change (cpuPut (cpuAdvance v 2) 12#5 (v.reg 2#5 + 16#64)).reg 10#5 = _ ∧
    (cpuPut (cpuAdvance v 2) 12#5 (v.reg 2#5 + 16#64)).reg 11#5 = _ ∧
    (cpuPut (cpuAdvance v 2) 12#5 (v.reg 2#5 + 16#64)).reg 12#5 = _ ∧
    (cpuPut (cpuAdvance v 2) 12#5 (v.reg 2#5 + 16#64)).reg 2#5 = _
  simp [v, cpuPut_reg, hsp, h10, frameAddr]

theorem actualArgs {m a s frame base} (hf : ScanFrame base m a frame s) (sc : Scan) :
    Prepared base m a sc frame (afterStage sc s) := by
  obtain ⟨hbytes, hlen, hout, hsp⟩ := stageRegisters hf sc
  have hmem := stageCountMem sc frame hf.sp
  refine ⟨hbytes, hlen, hout, hsp, hf.aligned, hf.room, hf.fits, ?_, hf.frameApart,
    fun q h => (hf.imageApart q h).1, hf.readPerm, ?_, ?_⟩
  · rw [hmem, u64At_store64Mem _ _ _ (stepSlotFits hf.fits (by decide : 8+8 ≤ 128))]
    cases sc <;> decide
  · rw [hmem]
    exact hf.keepLeaf (k := 8) (by decide) _
  · intro q h
    rw [hmem, store64Mem_outside _ _ _ (stepSlotFits hf.fits (by decide : 8+8 ≤ 128))]
    · exact hf.fixed q h
    · exact fun hh => h (stepSlotInside (by decide : 8+8 ≤ 128) hh)

end Lantern.Proofs.RISCV64.lantern_is_merge_transition_complete
