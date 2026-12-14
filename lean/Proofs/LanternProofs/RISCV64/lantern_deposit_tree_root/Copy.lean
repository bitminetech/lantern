import LanternProofs.RISCV64.lantern_deposit_tree_root.E1Call
import LanternReference.Copy

/-!
The two in-line RV64 copies move the E1 digest from its disjoint temporary to
the node or zero-hash slot. Their Sail execution proves exact bytes, frame,
register preservation and the public memory-access trace.
-/

namespace Lantern.RISCV64.lantern_deposit_tree_root

open LeanRV64D LeanRV64D.Functions
open Lantern.Models.RISCV64 Lantern.Reference
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem
open LinkedImage

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

inductive DigestSlot
  | node
  | zero

def DigestSlot.pcOffset : DigestSlot → Nat
  | .node => 84
  | .zero => 114

def DigestSlot.stackOffset : DigestSlot → Nat
  | .node => 0
  | .zero => 32

private def digestReg : Fin 4 → Reg
  | 0 => 5#5
  | 1 => 6#5
  | 2 => 7#5
  | 3 => 28#5

private def loadHalf : Fin 4 → BitVec 16
  | 0 => 0x6286#16
  | 1 => 0x6326#16
  | 2 => 0x63c6#16
  | 3 => 0x6e66#16

private def storeHalf : DigestSlot → Fin 4 → BitVec 16
  | .node, 0 => 0xe016#16
  | .node, 1 => 0xe41a#16
  | .node, 2 => 0xe81e#16
  | .node, 3 => 0xec72#16
  | .zero, 0 => 0xf016#16
  | .zero, 1 => 0xf41a#16
  | .zero, 2 => 0xf81e#16
  | .zero, 3 => 0xfc72#16

private def copyLoadInst (i : Fin 4) : instruction :=
  .Make_instruction_C (.C_LDSP (BitVec.ofNat 6 (8 + i.val), .Regidx (digestReg i)))

private def copyStoreInst (slot : DigestSlot) (i : Fin 4) : instruction :=
  .Make_instruction_C (.C_SDSP (BitVec.ofNat 6 (slot.stackOffset / 8 + i.val), .Regidx (digestReg i)))

def copyEvents (base sp : Addr) (slot : DigestSlot) : List Event :=
  [⟨base + BitVec.ofNat 64 slot.pcOffset, sp, [⟨false, sp + 64#64, 8⟩], none⟩,
   ⟨base + BitVec.ofNat 64 (slot.pcOffset + 2), sp, [⟨false, sp + 72#64, 8⟩], none⟩,
   ⟨base + BitVec.ofNat 64 (slot.pcOffset + 4), sp, [⟨false, sp + 80#64, 8⟩], none⟩,
   ⟨base + BitVec.ofNat 64 (slot.pcOffset + 6), sp, [⟨false, sp + 88#64, 8⟩], none⟩,
   ⟨base + BitVec.ofNat 64 (slot.pcOffset + 8), sp, [⟨true, sp + BitVec.ofNat 64 slot.stackOffset, 8⟩], none⟩,
   ⟨base + BitVec.ofNat 64 (slot.pcOffset + 10), sp,
     [⟨true, sp + BitVec.ofNat 64 (slot.stackOffset + 8), 8⟩], none⟩,
   ⟨base + BitVec.ofNat 64 (slot.pcOffset + 12), sp,
     [⟨true, sp + BitVec.ofNat 64 (slot.stackOffset + 16), 8⟩], none⟩,
   ⟨base + BitVec.ofNat 64 (slot.pcOffset + 14), sp,
     [⟨true, sp + BitVec.ofNat 64 (slot.stackOffset + 24), 8⟩], none⟩]

private theorem fin4Cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  have := i.isLt
  rcases (by omega : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3) with h | h | h | h
  · exact Or.inl (Fin.eq_of_val_eq (j := 0) h)
  · exact Or.inr (Or.inl (Fin.eq_of_val_eq (j := 1) h))
  · exact Or.inr (Or.inr (Or.inl (Fin.eq_of_val_eq (j := 2) h)))
  · exact Or.inr (Or.inr (Or.inr (Fin.eq_of_val_eq (j := 3) h)))

private theorem fetchWidth_le (off : Nat) : fetchWidth off ≤ 4 := by
  unfold fetchWidth
  split <;> decide

private theorem copyHalfFront {shaOffset i : Nat} (h : i + 1 < e1Offset) :
    halfAtFront shaOffset i = patchedCallerBytes[i + 1]! ++ patchedCallerBytes[i]! := by
  unfold halfAtFront
  rw [byteAtFront_caller h, byteAtFront_caller (by omega : i < e1Offset)]

private theorem copyLoadHalf (shaOffset : Nat) (slot : DigestSlot) (i : Fin 4) :
    halfAtFront shaOffset (slot.pcOffset + 2 * i.val) = loadHalf i := by
  rw [copyHalfFront (by cases slot <;> simp only [DigestSlot.pcOffset, e1Offset] <;> omega)]
  rcases fin4Cases i with rfl | rfl | rfl | rfl <;> cases slot <;> decide

private theorem copyStoreHalf (shaOffset : Nat) (slot : DigestSlot) (i : Fin 4) :
    halfAtFront shaOffset (slot.pcOffset + 8 + 2 * i.val) = storeHalf slot i := by
  rw [copyHalfFront (by cases slot <;> simp only [DigestSlot.pcOffset, e1Offset] <;> omega)]
  rcases fin4Cases i with rfl | rfl | rfl | rfl <;> cases slot <;> decide

private theorem decodeCopyLoad (m : SailMachine) (hb : BareMachine m) (i : Fin 4) :
    (ext_decode_compressed (loadHalf i)).run m = .ok (copyLoadInst i) m := by
  have hd := dec16_copy m hb
  rcases fin4Cases i with rfl | rfl | rfl | rfl
  · exact hd.1
  · exact hd.2.1
  · exact hd.2.2.1
  · exact hd.2.2.2.1

private theorem decodeCopyStore (m : SailMachine) (hb : BareMachine m) (slot : DigestSlot) (i : Fin 4) :
    (ext_decode_compressed (storeHalf slot i)).run m = .ok (copyStoreInst slot i) m := by
  have hd := dec16_copy m hb
  rcases fin4Cases i with rfl | rfl | rfl | rfl <;> cases slot
  · exact hd.2.2.2.2.1
  · exact hd.2.2.2.2.2.2.2.2.1
  · exact hd.2.2.2.2.2.1
  · exact hd.2.2.2.2.2.2.2.2.2.1
  · exact hd.2.2.2.2.2.2.1
  · exact hd.2.2.2.2.2.2.2.2.2.2.1
  · exact hd.2.2.2.2.2.2.2.1
  · exact hd.2.2.2.2.2.2.2.2.2.2.2

private theorem copyLoadRVC (i : Fin 4) : isRVC (loadHalf i) = true := by
  rcases fin4Cases i with rfl | rfl | rfl | rfl <;> decide

private theorem copyStoreRVC (slot : DigestSlot) (i : Fin 4) : isRVC (storeHalf slot i) = true := by
  rcases fin4Cases i with rfl | rfl | rfl | rfl <;> cases slot <;> decide

private theorem copyLoadImm (i : Fin 4) :
    (BitVec.ofNat 6 (8 + i.val) ++ 0#3 : BitVec 9).zeroExtend 64 =
      BitVec.ofNat 64 (64 + 8 * i.val) := by
  rcases fin4Cases i with rfl | rfl | rfl | rfl <;> decide

private theorem copyStoreImm (slot : DigestSlot) (i : Fin 4) :
    (BitVec.ofNat 6 (slot.stackOffset / 8 + i.val) ++ 0#3 : BitVec 9).zeroExtend 64 =
      BitVec.ofNat 64 (slot.stackOffset + 8 * i.val) := by
  rcases fin4Cases i with rfl | rfl | rfl | rfl <;> cases slot <;> decide

private theorem copyOffsetRAM {sp : Addr} (hw : RAMWindow sp 96) (ha : sp.toNat % 8 = 0)
    {off : Nat} (hf : off + 8 ≤ 96) (hoff : off % 8 = 0) :
    RAMWindow (sp + BitVec.ofNat 64 off) 8 ∧ (sp + BitVec.ofNat 64 off).toNat % 8 = 0 := by
  refine ⟨hw.offset hf, ?_⟩
  have hn := hw.noWrap
  rw [BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show off < 2^64 by omega),
    Nat.mod_eq_of_lt (show sp.toNat + off < 2^64 by omega)]
  omega

theorem copyLoadStep {base sp : Addr} {shaOffset : Nat} {s : CPU} {m : SailMachine}
    (slot : DigestSlot) (i : Fin 4) (hplaced : CodePlaced base shaOffset)
    (hbase8 : base.toNat % 8 = 0) (hload : CodeLoaded base shaOffset s.mem)
    (hb : ScalarBoard m) (hag : StateAgrees ramWindowPred m s)
    (hpc : s.pc = base + BitVec.ofNat 64 (slot.pcOffset + 2 * i.val))
    (hsp : s.reg 2#5 = sp) (hstack : RAMWindow sp 96) (hal : sp.toNat % 8 = 0) :
    ∃ m', stepScalar.run m = .ok (some (copyLoadInst i)) m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s (copyLoadInst i)) := by
  have hf : slot.pcOffset + 2 * i.val + fetchWidth (slot.pcOffset + 2 * i.val) ≤ e1Offset + e1Size := by
    have := i.isLt
    have hh := fetchWidth_le (slot.pcOffset + 2 * i.val)
    cases slot <;> simp only [DigestSlot.pcOffset, e1Offset, e1Size] at * <;> omega
  have he : (slot.pcOffset + 2 * i.val) % 2 = 0 := by cases slot <;> simp only [DigestSlot.pcOffset] <;> omega
  have hr := copyOffsetRAM hstack hal (off := 64 + 8 * i.val) (by have := i.isLt; omega) (by omega)
  exact step_rvc_ldsp hb hag hplaced hbase8 hload _ hpc hf he (loadHalf i)
    (copyLoadHalf shaOffset slot i) (copyLoadRVC i) _ _ (decodeCopyLoad m hb.bare i)
    (by simpa only [hsp, copyLoadImm] using hr.1) (by simpa only [hsp, copyLoadImm] using hr.2)

theorem copyStoreStep {base sp : Addr} {shaOffset : Nat} {s : CPU} {m : SailMachine}
    (slot : DigestSlot) (i : Fin 4) (hplaced : CodePlaced base shaOffset)
    (hbase8 : base.toNat % 8 = 0) (hload : CodeLoaded base shaOffset s.mem)
    (hb : ScalarBoard m) (hag : StateAgrees ramWindowPred m s)
    (hpc : s.pc = base + BitVec.ofNat 64 (slot.pcOffset + 8 + 2 * i.val))
    (hsp : s.reg 2#5 = sp) (hstack : RAMWindow sp 96) (hal : sp.toNat % 8 = 0) :
    ∃ m', stepScalar.run m = .ok (some (copyStoreInst slot i)) m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s (copyStoreInst slot i)) := by
  have hf : slot.pcOffset + 8 + 2 * i.val + fetchWidth (slot.pcOffset + 8 + 2 * i.val) ≤ e1Offset + e1Size := by
    have := i.isLt
    have hh := fetchWidth_le (slot.pcOffset + 8 + 2 * i.val)
    cases slot <;> simp only [DigestSlot.pcOffset, e1Offset, e1Size] at * <;> omega
  have he : (slot.pcOffset + 8 + 2 * i.val) % 2 = 0 := by cases slot <;> simp only [DigestSlot.pcOffset] <;> omega
  have hbnd : slot.stackOffset + 8 * i.val + 8 ≤ 96 := by
    have := i.isLt
    cases slot <;> simp only [DigestSlot.stackOffset] <;> omega
  have hal8 : (slot.stackOffset + 8 * i.val) % 8 = 0 := by cases slot <;> simp only [DigestSlot.stackOffset] <;> omega
  have hr := copyOffsetRAM hstack hal hbnd hal8
  exact step_rvc_sdsp hb hag hplaced hbase8 hload _ hpc hf he (storeHalf slot i)
    (copyStoreHalf shaOffset slot i) (copyStoreRVC slot i) _ _ (decodeCopyStore m hb.bare slot i)
    (by simpa only [hsp, copyStoreImm] using hr.1) (by simpa only [hsp, copyStoreImm] using hr.2)


private theorem copyLoadState (s : CPU) (i : Fin 4) :
    cpuStep s (copyLoadInst i) =
      cpuPut (cpuAdvance s 2) (digestReg i)
        (read64Mem s.mem (s.reg 2#5 + BitVec.ofNat 64 (64 + 8 * i.val))) := by
  simp only [copyLoadInst, cpuStep, copyLoadImm]

private theorem copyStoreState (s : CPU) (slot : DigestSlot) (i : Fin 4) :
    cpuStep s (copyStoreInst slot i) =
      { s with
        pc := (cpuAdvance s 2).pc
        mem := store64Mem s.mem (s.reg 2#5 + BitVec.ofNat 64 (slot.stackOffset + 8 * i.val))
          (s.reg (digestReg i)) } := by
  simp only [copyStoreInst, cpuStep, copyStoreImm]

private theorem copyLoadReg (s : CPU) (i : Fin 4) {r : Reg} (h : r ≠ digestReg i) :
    (cpuStep s (copyLoadInst i)).reg r = s.reg r := by
  rw [copyLoadState, cpuPut_reg_ne _ h]
  rfl

private theorem copyLoadWord (s : CPU) (i : Fin 4) :
    (cpuStep s (copyLoadInst i)).reg (digestReg i) =
      read64Mem s.mem (s.reg 2#5 + BitVec.ofNat 64 (64 + 8 * i.val)) := by
  rw [copyLoadState, cpuPut_reg_eq _ (by rcases fin4Cases i with rfl | rfl | rfl | rfl <;> decide)]

private theorem copyLoadMem (s : CPU) (i : Fin 4) :
    (cpuStep s (copyLoadInst i)).mem = s.mem := by
  rw [copyLoadState, Lantern.Proofs.RISCV64.SailData.cpuPut_mem, cpuAdvance_mem]

private theorem copyLoadPC (s : CPU) (i : Fin 4) :
    (cpuStep s (copyLoadInst i)).pc = s.pc + 2#64 := by
  rw [copyLoadState, Lantern.Proofs.RISCV64.SailData.cpuPut_pc]
  rfl

private theorem copyStorePC (s : CPU) (slot : DigestSlot) (i : Fin 4) :
    (cpuStep s (copyStoreInst slot i)).pc = s.pc + 2#64 := by rw [copyStoreState]; rfl

private theorem copyStoreReg (s : CPU) (slot : DigestSlot) (i : Fin 4) (r : Reg) :
    (cpuStep s (copyStoreInst slot i)).reg r = s.reg r := by rw [copyStoreState]; rfl

private theorem copyLoadEvent (s : CPU) (i : Fin 4) :
    mkEvent s (copyLoadInst i) =
      ⟨s.pc, s.reg 2#5, [⟨false, s.reg 2#5 + BitVec.ofNat 64 (64 + 8 * i.val), 8⟩], none⟩ := by
  simp only [mkEvent, copyLoadInst, instrAccesses, instrTarget, copyLoadImm]

private theorem copyStoreEvent (s : CPU) (slot : DigestSlot) (i : Fin 4) :
    mkEvent s (copyStoreInst slot i) =
      ⟨s.pc, s.reg 2#5, [⟨true, s.reg 2#5 + BitVec.ofNat 64 (slot.stackOffset + 8 * i.val), 8⟩], none⟩ := by
  simp only [mkEvent, copyStoreInst, instrAccesses, instrTarget, copyStoreImm]

private theorem copyStoreFrame {sp : Addr} (hstack : RAMWindow sp 96) (slot : DigestSlot) (i : Fin 4)
    (s : CPU) (hsp : s.reg 2#5 = sp) (p : Addr)
    (outside : ¬Within (sp.toNat + slot.stackOffset) 32 p) :
    (cpuStep s (copyStoreInst slot i)).mem p = s.mem p := by
  have hi := i.isLt
  have hoff : slot.stackOffset + 8 * i.val + 8 ≤ 96 := by
    cases slot <;> simp only [DigestSlot.stackOffset] <;> omega
  have hspNat := hstack.noWrap
  have hnat : (sp + BitVec.ofNat 64 (slot.stackOffset + 8 * i.val)).toNat =
      sp.toNat + slot.stackOffset + 8 * i.val := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show slot.stackOffset + 8 * i.val < 2^64 by omega),
      Nat.mod_eq_of_lt (show sp.toNat + (slot.stackOffset + 8 * i.val) < 2^64 by omega)]
    omega
  have haddr : sp + BitVec.ofNat 64 (slot.stackOffset + 8 * i.val) =
      addr (sp.toNat + slot.stackOffset + 8 * i.val) := by
    apply BitVec.eq_of_toNat_eq
    rw [hnat]
    unfold addr
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [copyStoreState]
  change store64Mem s.mem (s.reg 2#5 + BitVec.ofNat 64 (slot.stackOffset + 8 * i.val))
    (s.reg (digestReg i)) p = s.mem p
  rw [hsp, haddr]
  apply store64Mem_outside
  · unfold Fits; omega
  · intro hout
    apply outside
    unfold Within at *
    omega

private theorem copyStoreLoaded {base sp : Addr} {shaOffset : Nat}
    (hplaced : CodePlaced base shaOffset) (hstack : RAMWindow sp 96) (slot : DigestSlot) (i : Fin 4)
    {s : CPU} (hsp : s.reg 2#5 = sp)
    (hload : CodeLoaded base shaOffset s.mem)
    (separated : ∀ p, Within (sp.toNat + slot.stackOffset) 32 p →
      ¬Within base.toNat (textSize shaOffset) p) :
    CodeLoaded base shaOffset (cpuStep s (copyStoreInst slot i)).mem := by
  apply CodeLoaded.congr hload _ hplaced.link
  intro j hj
  apply copyStoreFrame hstack slot i s hsp
  intro hout
  have hn := hplaced.full.noWrap
  have hm : (base + BitVec.ofNat 64 j).toNat = base.toNat + j := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show j < 2^64 by omega),
      Nat.mod_eq_of_lt (show base.toNat + j < 2^64 by omega)]
  apply separated _ hout
  unfold Within
  rw [hm]
  omega

private theorem pcMove (base : Addr) (off : Nat) :
    base + BitVec.ofNat 64 off + 2#64 = base + BitVec.ofNat 64 (off + 2) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem copyCallerPC {base : Addr} {shaOffset off : Nat} (hplaced : CodePlaced base shaOffset)
    (hoff : off < 208) :
    base + BitVec.ofNat 64 off ≠ base + 208#64 := by
  have hn := hplaced.full.noWrap
  have hl : 320 ≤ shaOffset := hplaced.link.1
  have ht : textSize shaOffset = shaOffset + 1344 := rfl
  intro h
  have he := congrArg BitVec.toNat h
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_add] at he
  change (base.toNat + off % 2^64) % 2^64 = (base.toNat + 208) % 2^64 at he
  rw [Nat.mod_eq_of_lt (show off < 2^64 by omega), Nat.mod_eq_of_lt (show base.toNat + off < 2^64 by omega),
    Nat.mod_eq_of_lt (show base.toNat + 208 < 2^64 by omega)] at he
  omega

def copyCPU (s : CPU) (slot : DigestSlot) : CPU :=
  ([copyLoadInst 0, copyLoadInst 1, copyLoadInst 2, copyLoadInst 3,
    copyStoreInst slot 0, copyStoreInst slot 1, copyStoreInst slot 2, copyStoreInst slot 3]).foldl cpuStep s

private theorem copyCPU_mem (s : CPU) (slot : DigestSlot) :
    (copyCPU s slot).mem =
      store64Mem
        (store64Mem
          (store64Mem
            (store64Mem s.mem (s.reg 2#5 + BitVec.ofNat 64 slot.stackOffset)
              (read64Mem s.mem (s.reg 2#5 + 64#64)))
            (s.reg 2#5 + BitVec.ofNat 64 (slot.stackOffset + 8))
            (read64Mem s.mem (s.reg 2#5 + 72#64)))
          (s.reg 2#5 + BitVec.ofNat 64 (slot.stackOffset + 16))
          (read64Mem s.mem (s.reg 2#5 + 80#64)))
        (s.reg 2#5 + BitVec.ofNat 64 (slot.stackOffset + 24))
        (read64Mem s.mem (s.reg 2#5 + 88#64)) := by
  simp (discharger := decide) only [copyCPU, List.foldl_cons, List.foldl_nil,
    copyLoadState, copyStoreState, digestReg, Lantern.Proofs.RISCV64.SailData.cpuPut_mem,
    cpuAdvance_mem, cpuAdvance_reg, cpuPut_reg_ne, cpuPut_reg_eq]
  rfl

private theorem readCopyWordByte (mem : Lantern.Reference.Memory) (p : Addr)
    (j : Nat) (hj : j < 8) :
    (read64Mem mem p).extractLsb' (8 * j) 8 = mem (p + BitVec.ofNat 64 j) := by
  apply BitVec.eq_of_getElem_eq
  intro k hk
  change ((((((((mem (p + 7#64) ++ mem (p + 6#64)) ++ mem (p + 5#64)) ++
    mem (p + 4#64)) ++ mem (p + 3#64)) ++ mem (p + 2#64)) ++
    mem (p + 1#64)) ++ mem p).extractLsb' (8 * j) 8)[k] = (mem (p + BitVec.ofNat 64 j))[k]
  simp only [BitVec.getElem_extractLsb']
  rw [BitVec.getLsbD_eq_getElem (by omega)]
  simp only [BitVec.getElem_append]
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  repeat (first | split | (exfalso; omega) | (simp [BitVec.add_zero]; (congr 1; omega)))

theorem copyCPU_bytes {s : CPU} {sp : Addr} (slot : DigestSlot) (hsp : s.reg 2#5 = sp)
    (hstack : RAMWindow sp 96) :
    HoldsBytes (copyCPU s slot).mem (sp.toNat + slot.stackOffset)
      (bytesAt s.mem (sp.toNat + 64) 32) := by
  let dst := sp.toNat + slot.stackOffset
  let src := sp.toNat + 64
  have hstackFits : sp.toNat + 96 ≤ 2^64 := hstack.noWrap
  have hslt : src + 32 ≤ 2^64 := by unfold src; omega
  have hdlt : dst + 32 ≤ 2^64 := by
    unfold dst
    cases slot <;> simp only [DigestSlot.stackOffset] <;> omega
  have haddr (off : Nat) (hoff : sp.toNat + off < 2^64) :
      sp + BitVec.ofNat 64 off = addr (sp.toNat + off) := by
    rw [← addr_add_nat _ _ hoff]
    simp [addr]
  let word (k : Nat) := read64Mem s.mem (addr (src + 8 * k))
  let write (mem : Memory) (k : Nat) := store64Mem mem (addr (dst + 8 * k)) (word k)
  have hmem : (copyCPU s slot).mem = write (write (write (write s.mem 0) 1) 2) 3 := by
    rw [copyCPU_mem, hsp]
    unfold write word dst src
    rw [haddr slot.stackOffset (by unfold dst at hdlt; omega),
      haddr (slot.stackOffset + 8) (by unfold dst at hdlt; omega),
      haddr (slot.stackOffset + 16) (by unfold dst at hdlt; omega),
      haddr (slot.stackOffset + 24) (by unfold dst at hdlt; omega),
      haddr 64 (by unfold src at hslt; omega), haddr 72 (by unfold src at hslt; omega),
      haddr 80 (by unfold src at hslt; omega), haddr 88 (by unfold src at hslt; omega)]
    simp only [Nat.mul_zero, Nat.mul_one, Nat.add_zero]
    simp only [← Nat.add_assoc]
  have haddrNat (a : Nat) (ha : a < 2^64) : (addr a).toNat = a := by
    unfold addr
    exact Nat.mod_eq_of_lt ha
  have hw (k : Nat) (hk : k < 4) : Fits (dst + 8 * k) 8 := by unfold Fits; omega
  have hhit (mem : Memory) (k j : Nat) (hk : k < 4) (hj : j < 8) :
      write mem k (addr (dst + 8 * k + j)) = s.mem (addr (src + 8 * k + j)) := by
    unfold write word
    rw [store64Mem_byte mem (dst + 8 * k) _ (hw k hk) j hj]
    rw [readCopyWordByte _ _ j hj, addr_add_nat _ _ (by omega)]
  have hmiss (mem : Memory) (k l j : Nat) (hk : k < 4) (hl : l < 4)
      (hne : k ≠ l) (hj : j < 8) :
      write mem l (addr (dst + 8 * k + j)) = mem (addr (dst + 8 * k + j)) := by
    unfold write
    apply store64Mem_outside _ _ _ (hw l hl)
    unfold Within
    rw [haddrNat _ (by omega)]
    omega
  apply (Lantern.Reference.Copy.holdsBytes_bytesAt_iff _ _ _ _ _).mpr
  intro i hi
  rw [hmem]
  obtain ⟨k, j, hk, hj, rfl⟩ : ∃ k j, k < 4 ∧ j < 8 ∧ i = 8 * k + j := by
    refine ⟨i / 8, i % 8, by omega, by omega, by omega⟩
  simp only [← Nat.add_assoc]
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl
  · rw [hmiss _ 0 3 j (by decide) (by decide) (by decide) hj,
        hmiss _ 0 2 j (by decide) (by decide) (by decide) hj,
        hmiss _ 0 1 j (by decide) (by decide) (by decide) hj,
        hhit _ 0 j (by decide) hj]
  · rw [hmiss _ 1 3 j (by decide) (by decide) (by decide) hj,
        hmiss _ 1 2 j (by decide) (by decide) (by decide) hj,
        hhit _ 1 j (by decide) hj]
  · rw [hmiss _ 2 3 j (by decide) (by decide) (by decide) hj,
        hhit _ 2 j (by decide) hj]
  · rw [hhit _ 3 j (by decide) hj]

theorem replayCopy {base sp : Addr} {shaOffset : Nat} {s0 : CPU} {m0 : SailMachine}
    (slot : DigestSlot) (hplaced : CodePlaced base shaOffset)
    (hbase8 : base.toNat % 8 = 0) (hload0 : CodeLoaded base shaOffset s0.mem)
    (hb0 : ScalarBoard m0) (hag0 : StateAgrees ramWindowPred m0 s0)
    (hpc0 : s0.pc = base + BitVec.ofNat 64 slot.pcOffset)
    (hsp0 : s0.reg 2#5 = sp) (hstack : RAMWindow sp 96) (hal : sp.toNat % 8 = 0)
    (separated : ∀ p, Within (sp.toNat + slot.stackOffset) 32 p →
      ¬Within base.toNat (textSize shaOffset) p) :
    ∃ m8, ScalarBoard m8 ∧ StateAgrees ramWindowPred m8 (copyCPU s0 slot) ∧
      CodeLoaded base shaOffset (copyCPU s0 slot).mem ∧
      (copyCPU s0 slot).pc = base + BitVec.ofNat 64 (slot.pcOffset + 16) ∧
      (∀ r : Reg, r ≠ 5#5 → r ≠ 6#5 → r ≠ 7#5 → r ≠ 28#5 →
        (copyCPU s0 slot).reg r = s0.reg r) ∧
      (∀ p, ¬Within (sp.toNat + slot.stackOffset) 32 p → (copyCPU s0 slot).mem p = s0.mem p) ∧
      ∀ mf sf evs, SailWalk base (base + 208#64) (base + BitVec.ofNat 64 shaOffset)
        m8 (copyCPU s0 slot) mf sf evs →
      SailWalk base (base + 208#64) (base + BitVec.ofNat 64 shaOffset)
        m0 s0 mf sf (copyEvents base sp slot ++ evs) := by
  obtain ⟨m1, hs1, hb1, hag1⟩ := copyLoadStep slot 0 hplaced hbase8 hload0 hb0 hag0
    hpc0 hsp0 hstack hal
  let s1 := cpuStep s0 (copyLoadInst 0)
  have hpc1 : s1.pc = base + BitVec.ofNat 64 (slot.pcOffset + 2) := by
    rw [show s1.pc = s0.pc + 2#64 by exact copyLoadPC s0 0, hpc0, pcMove]
  have hreg1 {r : Reg} (hr : r ≠ digestReg 0) : s1.reg r = s0.reg r := copyLoadReg s0 0 hr
  have hsp1 : s1.reg 2#5 = sp := (hreg1 (by decide)).trans hsp0
  have hmem1 : s1.mem = s0.mem := copyLoadMem s0 0
  have hload1 : CodeLoaded base shaOffset s1.mem := hmem1.symm ▸ hload0
  have hn0 : s0.pc ≠ base + 208#64 := by
    rw [hpc0]
    apply copyCallerPC hplaced
    cases slot <;> decide
  have hev0 : mkEvent s0 (copyLoadInst 0) = ⟨base + BitVec.ofNat 64 slot.pcOffset, sp, [⟨false, sp + 64#64, 8⟩], none⟩ := by
    rw [copyLoadEvent, hpc0, hsp0]; rfl
  obtain ⟨m2, hs2, hb2, hag2⟩ := copyLoadStep slot 1 hplaced hbase8 hload1 hb1 hag1
    hpc1 hsp1 hstack hal
  let s2 := cpuStep s1 (copyLoadInst 1)
  have hpc2 : s2.pc = base + BitVec.ofNat 64 (slot.pcOffset + 4) := by
    rw [show s2.pc = s1.pc + 2#64 by exact copyLoadPC s1 1, hpc1, pcMove]
  have hreg2 {r : Reg} (hr : r ≠ digestReg 1) : s2.reg r = s1.reg r := copyLoadReg s1 1 hr
  have hsp2 : s2.reg 2#5 = sp := (hreg2 (by decide)).trans hsp1
  have hmem2 : s2.mem = s1.mem := copyLoadMem s1 1
  have hload2 : CodeLoaded base shaOffset s2.mem := hmem2.symm ▸ hload1
  have hn1 : s1.pc ≠ base + 208#64 := by
    rw [hpc1]
    apply copyCallerPC hplaced
    cases slot <;> decide
  have hev1 : mkEvent s1 (copyLoadInst 1) = ⟨base + BitVec.ofNat 64 (slot.pcOffset + 2), sp, [⟨false, sp + 72#64, 8⟩], none⟩ := by
    rw [copyLoadEvent, hpc1, hsp1]; rfl
  obtain ⟨m3, hs3, hb3, hag3⟩ := copyLoadStep slot 2 hplaced hbase8 hload2 hb2 hag2
    hpc2 hsp2 hstack hal
  let s3 := cpuStep s2 (copyLoadInst 2)
  have hpc3 : s3.pc = base + BitVec.ofNat 64 (slot.pcOffset + 6) := by
    rw [show s3.pc = s2.pc + 2#64 by exact copyLoadPC s2 2, hpc2, pcMove]
  have hreg3 {r : Reg} (hr : r ≠ digestReg 2) : s3.reg r = s2.reg r := copyLoadReg s2 2 hr
  have hsp3 : s3.reg 2#5 = sp := (hreg3 (by decide)).trans hsp2
  have hmem3 : s3.mem = s2.mem := copyLoadMem s2 2
  have hload3 : CodeLoaded base shaOffset s3.mem := hmem3.symm ▸ hload2
  have hn2 : s2.pc ≠ base + 208#64 := by
    rw [hpc2]
    apply copyCallerPC hplaced
    cases slot <;> decide
  have hev2 : mkEvent s2 (copyLoadInst 2) = ⟨base + BitVec.ofNat 64 (slot.pcOffset + 4), sp, [⟨false, sp + 80#64, 8⟩], none⟩ := by
    rw [copyLoadEvent, hpc2, hsp2]; rfl
  obtain ⟨m4, hs4, hb4, hag4⟩ := copyLoadStep slot 3 hplaced hbase8 hload3 hb3 hag3
    hpc3 hsp3 hstack hal
  let s4 := cpuStep s3 (copyLoadInst 3)
  have hpc4 : s4.pc = base + BitVec.ofNat 64 (slot.pcOffset + 8) := by
    rw [show s4.pc = s3.pc + 2#64 by exact copyLoadPC s3 3, hpc3, pcMove]
  have hreg4 {r : Reg} (hr : r ≠ digestReg 3) : s4.reg r = s3.reg r := copyLoadReg s3 3 hr
  have hsp4 : s4.reg 2#5 = sp := (hreg4 (by decide)).trans hsp3
  have hmem4 : s4.mem = s3.mem := copyLoadMem s3 3
  have hload4 : CodeLoaded base shaOffset s4.mem := hmem4.symm ▸ hload3
  have hn3 : s3.pc ≠ base + 208#64 := by
    rw [hpc3]
    apply copyCallerPC hplaced
    cases slot <;> decide
  have hev3 : mkEvent s3 (copyLoadInst 3) = ⟨base + BitVec.ofNat 64 (slot.pcOffset + 6), sp, [⟨false, sp + 88#64, 8⟩], none⟩ := by
    rw [copyLoadEvent, hpc3, hsp3]; rfl
  obtain ⟨m5, hs5, hb5, hag5⟩ := copyStoreStep slot 0 hplaced hbase8 hload4 hb4 hag4
    hpc4 hsp4 hstack hal
  let s5 := cpuStep s4 (copyStoreInst slot 0)
  have hpc5 : s5.pc = base + BitVec.ofNat 64 (slot.pcOffset + 10) := by
    rw [show s5.pc = s4.pc + 2#64 by exact copyStorePC s4 slot 0, hpc4, pcMove]
  have hreg5 (r : Reg) : s5.reg r = s4.reg r := copyStoreReg s4 slot 0 r
  have hsp5 : s5.reg 2#5 = sp := (hreg5 _).trans hsp4
  have hload5 : CodeLoaded base shaOffset s5.mem := copyStoreLoaded hplaced hstack slot 0 hsp4 hload4 separated
  have hmem5 (p : Addr) (hp : ¬Within (sp.toNat + slot.stackOffset) 32 p) : s5.mem p = s4.mem p :=
    copyStoreFrame hstack slot 0 s4 hsp4 p hp
  have hn4 : s4.pc ≠ base + 208#64 := by
    rw [hpc4]
    apply copyCallerPC hplaced
    cases slot <;> decide
  have hev4 : mkEvent s4 (copyStoreInst slot 0) = ⟨base + BitVec.ofNat 64 (slot.pcOffset + 8), sp, [⟨true, sp + BitVec.ofNat 64 slot.stackOffset, 8⟩], none⟩ := by
    rw [copyStoreEvent, hpc4, hsp4]; rfl
  obtain ⟨m6, hs6, hb6, hag6⟩ := copyStoreStep slot 1 hplaced hbase8 hload5 hb5 hag5
    hpc5 hsp5 hstack hal
  let s6 := cpuStep s5 (copyStoreInst slot 1)
  have hpc6 : s6.pc = base + BitVec.ofNat 64 (slot.pcOffset + 12) := by
    rw [show s6.pc = s5.pc + 2#64 by exact copyStorePC s5 slot 1, hpc5, pcMove]
  have hreg6 (r : Reg) : s6.reg r = s5.reg r := copyStoreReg s5 slot 1 r
  have hsp6 : s6.reg 2#5 = sp := (hreg6 _).trans hsp5
  have hload6 : CodeLoaded base shaOffset s6.mem := copyStoreLoaded hplaced hstack slot 1 hsp5 hload5 separated
  have hmem6 (p : Addr) (hp : ¬Within (sp.toNat + slot.stackOffset) 32 p) : s6.mem p = s5.mem p :=
    copyStoreFrame hstack slot 1 s5 hsp5 p hp
  have hn5 : s5.pc ≠ base + 208#64 := by
    rw [hpc5]
    apply copyCallerPC hplaced
    cases slot <;> decide
  have hev5 : mkEvent s5 (copyStoreInst slot 1) = ⟨base + BitVec.ofNat 64 (slot.pcOffset + 10), sp, [⟨true, sp + BitVec.ofNat 64 (slot.stackOffset + 8), 8⟩], none⟩ := by
    rw [copyStoreEvent, hpc5, hsp5]; rfl
  obtain ⟨m7, hs7, hb7, hag7⟩ := copyStoreStep slot 2 hplaced hbase8 hload6 hb6 hag6
    hpc6 hsp6 hstack hal
  let s7 := cpuStep s6 (copyStoreInst slot 2)
  have hpc7 : s7.pc = base + BitVec.ofNat 64 (slot.pcOffset + 14) := by
    rw [show s7.pc = s6.pc + 2#64 by exact copyStorePC s6 slot 2, hpc6, pcMove]
  have hreg7 (r : Reg) : s7.reg r = s6.reg r := copyStoreReg s6 slot 2 r
  have hsp7 : s7.reg 2#5 = sp := (hreg7 _).trans hsp6
  have hload7 : CodeLoaded base shaOffset s7.mem := copyStoreLoaded hplaced hstack slot 2 hsp6 hload6 separated
  have hmem7 (p : Addr) (hp : ¬Within (sp.toNat + slot.stackOffset) 32 p) : s7.mem p = s6.mem p :=
    copyStoreFrame hstack slot 2 s6 hsp6 p hp
  have hn6 : s6.pc ≠ base + 208#64 := by
    rw [hpc6]
    apply copyCallerPC hplaced
    cases slot <;> decide
  have hev6 : mkEvent s6 (copyStoreInst slot 2) = ⟨base + BitVec.ofNat 64 (slot.pcOffset + 12), sp, [⟨true, sp + BitVec.ofNat 64 (slot.stackOffset + 16), 8⟩], none⟩ := by
    rw [copyStoreEvent, hpc6, hsp6]; rfl
  obtain ⟨m8, hs8, hb8, hag8⟩ := copyStoreStep slot 3 hplaced hbase8 hload7 hb7 hag7
    hpc7 hsp7 hstack hal
  let s8 := cpuStep s7 (copyStoreInst slot 3)
  have hpc8 : s8.pc = base + BitVec.ofNat 64 (slot.pcOffset + 16) := by
    rw [show s8.pc = s7.pc + 2#64 by exact copyStorePC s7 slot 3, hpc7, pcMove]
  have hreg8 (r : Reg) : s8.reg r = s7.reg r := copyStoreReg s7 slot 3 r
  have hsp8 : s8.reg 2#5 = sp := (hreg8 _).trans hsp7
  have hload8 : CodeLoaded base shaOffset s8.mem := copyStoreLoaded hplaced hstack slot 3 hsp7 hload7 separated
  have hmem8 (p : Addr) (hp : ¬Within (sp.toNat + slot.stackOffset) 32 p) : s8.mem p = s7.mem p :=
    copyStoreFrame hstack slot 3 s7 hsp7 p hp
  have hn7 : s7.pc ≠ base + 208#64 := by
    rw [hpc7]
    apply copyCallerPC hplaced
    cases slot <;> decide
  have hev7 : mkEvent s7 (copyStoreInst slot 3) = ⟨base + BitVec.ofNat 64 (slot.pcOffset + 14), sp, [⟨true, sp + BitVec.ofNat 64 (slot.stackOffset + 24), 8⟩], none⟩ := by
    rw [copyStoreEvent, hpc7, hsp7]; rfl
  have hcpu : copyCPU s0 slot = s8 := rfl
  rw [hcpu]
  refine ⟨m8, hb8, hag8, hload8, hpc8, ?_, ?_, ?_⟩
  · intro r h5 h6 h7 h28
    rw [hreg8, hreg7, hreg6, hreg5, hreg4 h28, hreg3 h7, hreg2 h6, hreg1 h5]
  · intro p hp
    rw [hmem8 p hp, hmem7 p hp, hmem6 p hp, hmem5 p hp, hmem4, hmem3, hmem2, hmem1]
  · intro mf sf evs tail
    unfold copyEvents
    simp only [List.cons_append, List.nil_append]
    rw [← hev0, ← hev1, ← hev2, ← hev3, ← hev4, ← hev5, ← hev6, ← hev7]
    exact .step hn0 hs1 rfl hag1 (.step hn1 hs2 rfl hag2 (.step hn2 hs3 rfl hag3
      (.step hn3 hs4 rfl hag4 (.step hn4 hs5 rfl hag5 (.step hn5 hs6 rfl hag6
      (.step hn6 hs7 rfl hag7 (.step hn7 hs8 rfl hag8 tail)))))))

end Lantern.RISCV64.lantern_deposit_tree_root
