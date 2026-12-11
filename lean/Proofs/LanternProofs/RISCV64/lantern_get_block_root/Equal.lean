import LanternReference.GetBlockRoot
import LanternModels.RISCV64
import LanternModels.RISCV64.lantern_get_block_rootImage
import LanternModels.RISCV64.lantern_compute_start_slot_at_epochImage
import LanternModels.RISCV64.lantern_get_block_root_at_slotImage
import LanternProofs.RISCV64.Contract
import LanternProofs.RISCV64.Helpers
import LanternProofs.RISCV64.SailDataHelpers
import LanternProofs.RISCV64.lantern_compute_start_slot_at_epoch.Equal
import LanternProofs.RISCV64.lantern_get_block_root_at_slot.Equal

/-!
RV64GC / LP64D formal equivalence, public-trace non-interference, and non-vacuity proofs
for `lantern_get_block_root` (`<fork>.o`, phase0..gloas × 2 presets), executing on the pinned
`LeanRV64D` Sail model (`stepScalar`) over the linked code image and composing with
already-verified `lantern_compute_start_slot_at_epoch` and `lantern_get_block_root_at_slot`.
-/
noncomputable section

section C1StepsSection
namespace Lantern.Proofs.RISCV64.lantern_get_block_root.C1Steps

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Lantern.Models
open Lantern.Models.RISCV64
open Lantern.Models.RISCV64.lantern_compute_start_slot_at_epoch
open Lantern.Proofs.RISCV64
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData
open Lantern.Reference
open Lantern.Reference.ComputeStartSlotAtEpoch
open Lantern.Contract
open Lantern.Proofs.RISCV64.lantern_compute_start_slot_at_epoch

theorem presetBytes_size (p : Preset) : (presetBytes p).size = 20 := by
  cases p <;> decide

/-- Linked RV64GC code byte at offset `i`, resolving `⟨0x6, ".local+0x10", "R_RISCV_RVC_JUMP"⟩`
(`c.bnez a3, 0` `0xe281` -> `c.bnez a3, +10` `0xe689`, bytes `0x89, 0xe6`). -/
def linkedByte (p : Preset) (i : Nat) : BitVec 8 :=
  let bs := presetBytes p
  let rels := presetRelocs p
  let raw : UInt8 := if h : i < bs.size then bs[i] else 0
  let patched : UInt8 :=
    if rels == [⟨0x6, ".local+0x10", "R_RISCV_RVC_JUMP"⟩] then
      if i == 0x6 then 0x89
      else if i == 0x7 then 0xe6
      else raw
    else raw
  BitVec.ofNat 8 patched.toNat

abbrev lHalf (p : Preset) (off : Nat) : BitVec 16 := halfAt (linkedByte p) off
abbrev lWord (p : Preset) (off : Nat) : BitVec 32 := wordAt (linkedByte p) off

theorem lh_00 (p : Preset) : lHalf p 0 = 0x6110#16 := by cases p <;> decide
theorem lw_02_0 : lWord .mainnet 2 = 0x03b65693#32 := by decide
theorem lw_02_1 : lWord .minimal 2 = 0x03d65693#32 := by decide
theorem lh_06 (p : Preset) : lHalf p 6 = 0xe689#16 := by cases p <;> decide
theorem lh_08_0 : lHalf .mainnet 8 = 0x0616#16 := by decide
theorem lh_08_1 : lHalf .minimal 8 = 0x060e#16 := by decide
theorem lh_0a (p : Preset) : lHalf p 10 = 0xe190#16 := by cases p <;> decide
theorem lh_0c (p : Preset) : lHalf p 12 = 0x4501#16 := by cases p <;> decide
theorem lh_0e (p : Preset) : lHalf p 14 = 0x8082#16 := by cases p <;> decide
theorem lh_10 (p : Preset) : lHalf p 16 = 0x4511#16 := by cases p <;> decide
theorem lh_12 (p : Preset) : lHalf p 18 = 0x8082#16 := by cases p <;> decide

abbrev i0  : instruction := .Make_instruction_C (.C_LD (0#5, .Cregidx 2#3, .Cregidx 4#3))
abbrev i2 (p : Preset) : instruction :=
  .Make_instruction_S (.SHIFTIOP (BitVec.ofNat 6 (shiftLimit p), .Regidx 12#5, .Regidx 13#5, .SRLI))
abbrev i6  : instruction := .Make_instruction_C (.C_BNEZ (5#8, .Cregidx 5#3))
abbrev i8 (p : Preset) : instruction :=
  .Make_instruction_C (.C_SLLI (BitVec.ofNat 6 (log2SlotsPerEpoch p), .Regidx 12#5))
abbrev i10 : instruction := .Make_instruction_C (.C_SD (0#5, .Cregidx 3#3, .Cregidx 4#3))
abbrev i12 : instruction := .Make_instruction_C (.C_LI (0#6, .Regidx 10#5))
abbrev i14 : instruction := .Make_instruction_C (.C_JR (.Regidx 1#5))
abbrev i16 : instruction := .Make_instruction_C (.C_LI (4#6, .Regidx 10#5))

/-! ### Exact Instruction Decodes -/

theorem dec_00 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x6110#16).run m = .ok i0 m := by
  unfold ext_decode_compressed encdec_compressed_backwards i0
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
theorem dec_02 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode (lWord p 2)).run m = .ok (i2 p) m := by
  cases p
  · rw [lw_02_0]
    unfold ext_decode encdec_backwards i2 shiftLimit log2SlotsPerEpoch
    simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
      run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
    rfl
  · rw [lw_02_1]
    unfold ext_decode encdec_backwards i2 shiftLimit log2SlotsPerEpoch
    simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
      run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
    rfl

theorem dec_06 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0xe689#16).run m = .ok i6 m := by
  unfold ext_decode_compressed encdec_compressed_backwards i6
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

theorem dec_08 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed (lHalf p 8)).run m = .ok (i8 p) m := by
  cases p
  · rw [lh_08_0]
    unfold ext_decode_compressed encdec_compressed_backwards i8 log2SlotsPerEpoch
    simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
      Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]
  · rw [lh_08_1]
    unfold ext_decode_compressed encdec_compressed_backwards i8 log2SlotsPerEpoch
    simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
      Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

theorem dec_0a (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0xe190#16).run m = .ok i10 m := by
  unfold ext_decode_compressed encdec_compressed_backwards i10
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

theorem dec_0c (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x4501#16).run m = .ok i12 m := by
  unfold ext_decode_compressed encdec_compressed_backwards i12
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

theorem dec_0e (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x8082#16).run m = .ok i14 m := by
  unfold ext_decode_compressed encdec_compressed_backwards i14
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg, zero_extend,
    Sail.BitVec.zeroExtend, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb,
    run_zca_ok m b.bare]

theorem dec_10 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x4511#16).run m = .ok i16 m := by
  unfold ext_decode_compressed encdec_compressed_backwards i16
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

/-! ### Symbolic CPU Step & Contract Relation -/

theorem cpuStep_i0 (s : CPU) :
    cpuStep s i0 = cpuPut (cpuAdvance s 2) 12#5 (read64Mem s.mem (s.reg 10#5)) := rfl
theorem cpuStep_i2 (p : Preset) (s : CPU) :
    cpuStep s (i2 p) = cpuPut (cpuAdvance s 4) 13#5 (s.reg 12#5 >>> shiftLimit p) := by
  cases p <;> rfl
theorem cpuStep_i6 (s : CPU) :
    cpuStep s i6 = if s.reg 13#5 ≠ 0#64 then { s with pc := s.pc + 10#64 } else cpuAdvance s 2 := rfl
theorem cpuStep_i8 (p : Preset) (s : CPU) :
    cpuStep s (i8 p) = cpuPut (cpuAdvance s 2) 12#5 (s.reg 12#5 <<< log2SlotsPerEpoch p) := by
  cases p <;> rfl
theorem cpuStep_i10 (s : CPU) :
    cpuStep s i10 = { cpuAdvance s 2 with mem := store64Mem s.mem (s.reg 11#5) (s.reg 12#5) } := rfl
theorem cpuStep_i10_reg (s : CPU) (r : Reg) : (cpuStep s i10).reg r = s.reg r := rfl
theorem cpuStep_i12 (s : CPU) :
    cpuStep s i12 = cpuPut (cpuAdvance s 2) 10#5 0#64 := rfl
theorem cpuStep_i16 (s : CPU) :
    cpuStep s i16 = cpuPut (cpuAdvance s 2) 10#5 4#64 := rfl
theorem cpuStep_i14 (s : CPU) :
    cpuStep s i14 = { s with pc := s.reg 1#5 } := rfl

theorem addr_add_nat (a b : Nat) :
    addr a + BitVec.ofNat 64 b = addr (a + b) := by
  apply BitVec.eq_of_toNat_eq
  simp [addr, BitVec.toNat_add, Nat.mod_add_mod]

theorem within_of_add {a n j : Nat} (hfit : Fits a n) (hj : j < n) :
    Within a n (addr a + BitVec.ofNat 64 j) := by
  rw [addr_add_nat]
  unfold Within
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit; omega)]
  omega

theorem canReadSpan_of {canRead : Addr → Nat → Bool} {a : Addr} :
    ∀ k, (∀ j < k, canRead (a + BitVec.ofNat 64 j) 1 = true) →
      canReadSpan canRead a k = true
  | 0, _ => rfl
  | k + 1, hb => by
    simp only [canReadSpan, Bool.and_eq_true]
    refine ⟨by simpa using hb 0 (by omega), canReadSpan_of k (fun j hj => ?_)⟩
    rw [BitVec.add_assoc, show (1#64 + BitVec.ofNat 64 j) = BitVec.ofNat 64 (j + 1) by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega]
    exact hb (j + 1) (by omega)

theorem ramWindow8_of {canRead : Addr → Nat → Bool} {a : Addr}
    (hfit : a.toNat + 8 ≤ 2 ^ 64)
    (hrw : ∀ p, canRead p 1 = true → RAMWindow p 1)
    (hc : ∀ j < 8, canRead (a + BitVec.ofNat 64 j) 1 = true) :
    RAMWindow a 8 := by
  have w0 := hrw (a + 0#64) (hc 0 (by omega))
  have w7 := hrw (a + 7#64) (hc 7 (by omega))
  rw [BitVec.add_zero] at w0
  have h7 : (a + 7#64).toNat = a.toNat + 7 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  unfold RAMWindow at w0 w7 ⊢
  rw [h7] at w7
  omega

private theorem img_read2 {p : Preset} {mem : Lantern.Reference.Memory} {base : Addr}
    (himg : ∀ i < (presetBytes p).size, mem (base + BitVec.ofNat 64 i) = linkedByte p i)
    (off : Nat) (hoff : off + 2 ≤ (presetBytes p).size) :
    readValue mem (base + BitVec.ofNat 64 off) 2 = lHalf p off := by
  simp only [readValue, lHalf, halfAt]
  rw [BitVec.add_assoc, show BitVec.ofNat 64 off + 1#64 = BitVec.ofNat 64 (off + 1) from by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]]
  rw [himg (off + 1) (by omega), himg off (by omega)]

private theorem img_read4 {p : Preset} {mem : Lantern.Reference.Memory} {base : Addr}
    (himg : ∀ i < (presetBytes p).size, mem (base + BitVec.ofNat 64 i) = linkedByte p i)
    (off : Nat) (hoff : off + 4 ≤ (presetBytes p).size) :
    readValue mem (base + BitVec.ofNat 64 off) 4 = lWord p off := by
  rw [readValue_four]
  simp only [read32Mem, lWord, wordAt]
  have h1 : base + BitVec.ofNat 64 off + 1#64 = base + BitVec.ofNat 64 (off + 1) := by
    rw [BitVec.add_assoc, show BitVec.ofNat 64 off + 1#64 = BitVec.ofNat 64 (off + 1) from by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]]
  have h2 : base + BitVec.ofNat 64 off + 2#64 = base + BitVec.ofNat 64 (off + 2) := by
    rw [BitVec.add_assoc, show BitVec.ofNat 64 off + 2#64 = BitVec.ofNat 64 (off + 2) from by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]]
  have h3 : base + BitVec.ofNat 64 off + 3#64 = base + BitVec.ofNat 64 (off + 3) := by
    rw [BitVec.add_assoc, show BitVec.ofNat 64 off + 3#64 = BitVec.ofNat 64 (off + 3) from by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]]
  rw [h3, h2, h1, himg (off + 3) (by omega), himg (off + 2) (by omega),
    himg (off + 1) (by omega), himg off (by omega)]

private theorem fetch_map {canRead : Addr → Nat → Bool} {p : Preset}
    (base : Addr) (himgRead : ∀ q, Within base.toNat (presetBytes p).size q → canRead q 1 = true)
    (hwin : RAMWindow base (presetBytes p).size) (off k : Nat) (hk : off + k ≤ (presetBytes p).size) :
    canReadSpan canRead (base + BitVec.ofNat 64 off) k = true := by
  apply canReadSpan_of
  intro j hj
  apply himgRead
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  unfold Within
  have hno := hwin.noWrap
  have hnat : (base + BitVec.ofNat 64 (off + j)).toNat = base.toNat + (off + j) := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off + j < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : base.toNat + (off + j) < 2 ^ 64)]
  rw [hnat]
  omega

private theorem pc_mod2 {p : Preset} (base : Addr) (hba : base.toNat % 4 = 0)
    (hwin : RAMWindow base (presetBytes p).size)
    (off : Nat) (hoff : off < (presetBytes p).size) (heven : off % 2 = 0) :
    (base + BitVec.ofNat 64 off).toNat % 2 = 0 := by
  have hno := hwin.noWrap
  rw [BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : base.toNat + off < 2 ^ 64)]
  omega

/-! ### Opaque Per-Instruction Step Lemmas -/

theorem step_00 {canRead : Addr → Nat → Bool}
    (p : Preset) (m0 : SailMachine) (s0 : CPU) (base : Addr) (a : Args)
    (hfit_ep : Fits a.epoch 8) (hep_al : a.epoch % 8 = 0)
    (hagree : StateAgrees canRead m0 s0) (hboard : ScalarBoard m0)
    (hwin : RAMWindow base (presetBytes p).size) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < (presetBytes p).size, s0.mem (base + BitVec.ofNat 64 i) = linkedByte p i)
    (himgRead : ∀ q, Within base.toNat (presetBytes p).size q → canRead q 1 = true)
    (hrw : ∀ q, canRead q 1 = true → RAMWindow q 1)
    (hpc : s0.pc = base + BitVec.ofNat 64 0)
    (ha0 : s0.reg 10#5 = addr a.epoch)
    (hperm_ep : ∀ j < 8, canRead (addr a.epoch + BitVec.ofNat 64 j) 1 = true) :
    ∃ m1, stepScalar.run m0 = .ok (some i0) m1 ∧
      ScalarBoard m1 ∧ StateAgrees canRead m1 (cpuStep s0 i0) := by
  have hsz := presetBytes_size p
  have hpc_m2 : s0.pc.toNat % 2 = 0 := by
    rw [hpc]; exact pc_mod2 base hba hwin 0 (by omega) (by decide)
  have hwin2 : RAMWindow s0.pc 2 := by
    rw [hpc]; exact hwin.offset (k := 0) (size := 2) (by omega)
  have hwin4 : is_aligned_vaddr (.Virtaddr s0.pc) 4 = true → RAMWindow s0.pc 4 := by
    intro _; rw [hpc]; exact hwin.offset (k := 0) (size := 4) (by omega)
  have hmap2 : is_aligned_vaddr (.Virtaddr s0.pc) 4 = false → canReadSpan canRead s0.pc 2 = true := by
    intro _; rw [hpc]; exact fetch_map base himgRead hwin 0 2 (by omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s0.pc) 4 = true → canReadSpan canRead s0.pc 4 = true := by
    intro _; rw [hpc]; exact fetch_map base himgRead hwin 0 4 (by omega)
  have hread2 : readValue s0.mem s0.pc 2 = 0x6110#16 := by
    rw [hpc, img_read2 himg 0 (by omega), lh_00]
  have hrvc : isRVC 0x6110#16 = true := by decide
  have hdec := dec_00 m0 hboard
  have hwin_ep : RAMWindow (s0.reg 10#5 + (0#12 : BitVec 12).signExtend 64) 8 := by
    rw [ha0]; simp only [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]
    exact ramWindow8_of (by unfold Fits at hfit_ep; simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a.epoch < 2 ^ 64)]; omega)
      hrw hperm_ep
  have hal_ep : (s0.reg 10#5 + (0#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
    rw [ha0]; simp only [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]
    simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit_ep; omega : a.epoch < 2 ^ 64), hep_al]
  have hspan_ep : canReadSpan canRead (s0.reg 10#5 + (0#12 : BitVec 12).signExtend 64) 8 = true := by
    rw [ha0]; simp only [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]
    exact canReadSpan_of 8 hperm_ep
  let exp : instruction := .Make_instruction_L (.LOAD (0#12, .Regidx 10#5, .Regidx 12#5, false, 8))
  have hret := retire_gpr_expanded m0 s0 hagree hboard 2 i0 exp 12#5 (read64Mem s0.mem (s0.reg 10#5))
    (by
      dsimp only [executeSupported, executeScalar, exp]
      simp [creg2reg_idx, zero_extend, Sail.BitVec.zeroExtend])
    (by
      have hbd := hboard.of_system (SystemRegistersAgree.setNextPC m0 (cpuAdvance s0 2).pc)
      have hrg := hagree.regs.next (cpuAdvance s0 2).pc
      have hrm := hagree.ram.of_mem_eq (after := setNextPC m0 (cpuAdvance s0 2).pc) rfl
      have hexec := execute_LOAD8_RAM (setNextPC m0 (cpuAdvance s0 2).pc) s0 10#5 12#5 0#12
        hbd hrg hrm hwin_ep hal_ep hspan_ep
      simpa [exp, show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero] using hexec)
  obtain ⟨m1, hm1, hb1, hag1⟩ := hret
  refine ⟨m1, stepScalar_rvc m0 m1 s0 hagree hboard hpc_m2 hwin2 hwin4 hmap2 hmap4
    0x6110#16 hread2 hrvc i0 hdec hm1, hb1, ?_⟩
  rw [cpuStep_i0]; exact hag1

theorem step_02 {canRead : Addr → Nat → Bool}
    (p : Preset) (m1 : SailMachine) (s1 : CPU) (base : Addr)
    (hagree : StateAgrees canRead m1 s1) (hboard : ScalarBoard m1)
    (hwin : RAMWindow base (presetBytes p).size) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < (presetBytes p).size, s1.mem (base + BitVec.ofNat 64 i) = linkedByte p i)
    (himgRead : ∀ q, Within base.toNat (presetBytes p).size q → canRead q 1 = true)
    (hpc : s1.pc = base + BitVec.ofNat 64 2) :
    ∃ m2, stepScalar.run m1 = .ok (some (i2 p)) m2 ∧
      ScalarBoard m2 ∧ StateAgrees canRead m2 (cpuStep s1 (i2 p)) := by
  have hsz := presetBytes_size p
  have hpc_m2 : s1.pc.toNat % 2 = 0 := by
    rw [hpc]; exact pc_mod2 base hba hwin 2 (by omega) (by decide)
  have hwin4 : RAMWindow s1.pc 4 := by
    rw [hpc]; exact hwin.offset (k := 2) (size := 4) (by omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s1.pc) 4 = true → canReadSpan canRead s1.pc 4 = true := by
    intro _; rw [hpc]; exact fetch_map base himgRead hwin 2 4 (by omega)
  have hmap2a : is_aligned_vaddr (.Virtaddr s1.pc) 4 = false → canReadSpan canRead s1.pc 2 = true := by
    intro _; rw [hpc]; exact fetch_map base himgRead hwin 2 2 (by omega)
  have hmap2b : is_aligned_vaddr (.Virtaddr s1.pc) 4 = false →
      canReadSpan canRead (s1.pc + 2#64) 2 = true := by
    intro _; rw [hpc, BitVec.add_assoc, show BitVec.ofNat 64 2 + 2#64 = BitVec.ofNat 64 4 from rfl]
    exact fetch_map base himgRead hwin 4 2 (by omega)
  have hread4 : readValue s1.mem s1.pc 4 = lWord p 2 := by
    rw [hpc, img_read4 himg 2 (by omega)]
  have hnotrvc : isRVC (readValue s1.mem s1.pc 2) = false := by
    rw [hpc, img_read2 himg 2 (by omega)]
    cases p <;> decide
  have hdec := dec_02 p m1 hboard
  have hret := retire_gpr m1 s1 hagree hboard 4 (i2 p) 13#5 (s1.reg 12#5 >>> shiftLimit p) (by
    let pcNext := (cpuAdvance s1 4).pc
    have hrg := hagree.regs.next pcNext
    have hexec := exec_SHIFTIOP (setNextPC m1 pcNext) s1 hrg
      (BitVec.ofNat 6 (shiftLimit p)) 12#5 13#5 .SRLI
    have hsh : (BitVec.ofNat 6 (shiftLimit p)).toNat = shiftLimit p := by cases p <;> decide
    rw [hsh] at hexec
    exact hexec)
  obtain ⟨m2, hm2, hb2, hag2⟩ := hret
  refine ⟨m2, stepScalar_base m1 m2 s1 hagree hboard hpc_m2 hwin4 hmap4 hmap2a hmap2b
    (lWord p 2) hread4 hnotrvc (i2 p) hdec hm2, hb2, ?_⟩
  rw [cpuStep_i2]; exact hag2

theorem step_06 {canRead : Addr → Nat → Bool}
    (p : Preset) (m2 : SailMachine) (s2 : CPU) (base : Addr)
    (hagree : StateAgrees canRead m2 s2) (hboard : ScalarBoard m2)
    (hwin : RAMWindow base (presetBytes p).size) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < (presetBytes p).size, s2.mem (base + BitVec.ofNat 64 i) = linkedByte p i)
    (himgRead : ∀ q, Within base.toNat (presetBytes p).size q → canRead q 1 = true)
    (hpc : s2.pc = base + BitVec.ofNat 64 6) :
    ∃ m3, stepScalar.run m2 = .ok (some i6) m3 ∧
      ScalarBoard m3 ∧ StateAgrees canRead m3 (cpuStep s2 i6) := by
  have hsz := presetBytes_size p
  have hpc_m2 : s2.pc.toNat % 2 = 0 := by
    rw [hpc]; exact pc_mod2 base hba hwin 6 (by omega) (by decide)
  have hwin2 : RAMWindow s2.pc 2 := by
    rw [hpc]; exact hwin.offset (k := 6) (size := 2) (by omega)
  have hwin4 : is_aligned_vaddr (.Virtaddr s2.pc) 4 = true → RAMWindow s2.pc 4 := by
    intro _; rw [hpc]; exact hwin.offset (k := 6) (size := 4) (by omega)
  have hmap2 : is_aligned_vaddr (.Virtaddr s2.pc) 4 = false → canReadSpan canRead s2.pc 2 = true := by
    intro _; rw [hpc]; exact fetch_map base himgRead hwin 6 2 (by omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s2.pc) 4 = true → canReadSpan canRead s2.pc 4 = true := by
    intro _; rw [hpc]; exact fetch_map base himgRead hwin 6 4 (by omega)
  have hread2 : readValue s2.mem s2.pc 2 = 0xe689#16 := by
    rw [hpc, img_read2 himg 6 (by omega), lh_06]
  have hrvc : isRVC 0xe689#16 = true := by decide
  have hdec := dec_06 m2 hboard
  let exp : instruction := .Make_instruction_B (.BTYPE (10#13, zreg, .Regidx 13#5, .BNE))
  have hz : zreg = .Regidx 0#5 := rfl
  have hcr : creg2reg_idx (.Cregidx 5#3) = .Regidx 13#5 := rfl
  have himm13 : sign_extend (m := 13) (10#9 : BitVec 9) = (10#13 : BitVec 13) := by decide
  have hret := retire_branch_expanded m2 s2 hagree hboard 2 i6 exp
    (decide (s2.reg 13#5 ≠ 0#64)) (s2.pc + 10#64)
    (by
      dsimp only [executeSupported, executeScalar, i6, exp]
      simp [hcr, himm13])
    (by
      have hbd := hboard.of_system (SystemRegistersAgree.setNextPC m2 (cpuAdvance s2 2).pc)
      have hrg := hagree.regs.next (cpuAdvance s2 2).pc
      have hexec := run_BTYPE_BNE (setNextPC m2 (cpuAdvance s2 2).pc) s2 hrg hbd 13#5 0#5 10#13
        (by decide) hpc_m2
      have h0 : s2.reg 0#5 = 0#64 := rfl
      have himm10 : (10#13 : BitVec 13).signExtend 64 = 10#64 := by decide
      dsimp only [exp]
      rw [hz]
      rw [h0, himm10] at hexec
      by_cases hne : s2.reg 13#5 ≠ 0#64
      · rw [ite_eq_left (by simp [hne])]
        rw [ite_eq_left hne] at hexec
        exact hexec
      · rw [ite_eq_right (by simp [hne])]
        rw [ite_eq_right hne] at hexec
        exact hexec)
  obtain ⟨m3, hm3, hb3, hag3⟩ := hret
  refine ⟨m3, stepScalar_rvc m2 m3 s2 hagree hboard hpc_m2 hwin2 hwin4 hmap2 hmap4
    0xe689#16 hread2 hrvc i6 hdec hm3, hb3, ?_⟩
  rw [cpuStep_i6]
  by_cases hne : s2.reg 13#5 ≠ 0#64
  · simpa [hne] using hag3
  · simpa [hne, cpuAdvance] using hag3

theorem step_08 {canRead : Addr → Nat → Bool}
    (p : Preset) (m3 : SailMachine) (s3 : CPU) (base : Addr)
    (hagree : StateAgrees canRead m3 s3) (hboard : ScalarBoard m3)
    (hwin : RAMWindow base (presetBytes p).size) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < (presetBytes p).size, s3.mem (base + BitVec.ofNat 64 i) = linkedByte p i)
    (himgRead : ∀ q, Within base.toNat (presetBytes p).size q → canRead q 1 = true)
    (hpc : s3.pc = base + BitVec.ofNat 64 8) :
    ∃ m4, stepScalar.run m3 = .ok (some (i8 p)) m4 ∧
      ScalarBoard m4 ∧ StateAgrees canRead m4 (cpuStep s3 (i8 p)) := by
  have hsz := presetBytes_size p
  have hpc_m2 : s3.pc.toNat % 2 = 0 := by
    rw [hpc]; exact pc_mod2 base hba hwin 8 (by omega) (by decide)
  have hwin2 : RAMWindow s3.pc 2 := by
    rw [hpc]; exact hwin.offset (k := 8) (size := 2) (by omega)
  have hwin4 : is_aligned_vaddr (.Virtaddr s3.pc) 4 = true → RAMWindow s3.pc 4 := by
    intro _; rw [hpc]; exact hwin.offset (k := 8) (size := 4) (by omega)
  have hmap2 : is_aligned_vaddr (.Virtaddr s3.pc) 4 = false → canReadSpan canRead s3.pc 2 = true := by
    intro _; rw [hpc]; exact fetch_map base himgRead hwin 8 2 (by omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s3.pc) 4 = true → canReadSpan canRead s3.pc 4 = true := by
    intro _; rw [hpc]; exact fetch_map base himgRead hwin 8 4 (by omega)
  have hread2 : readValue s3.mem s3.pc 2 = lHalf p 8 := by
    rw [hpc, img_read2 himg 8 (by omega)]
  have hrvc : isRVC (lHalf p 8) = true := by cases p <;> decide
  have hdec := dec_08 p m3 hboard
  let exp : instruction :=
    .Make_instruction_S (.SHIFTIOP (BitVec.ofNat 6 (log2SlotsPerEpoch p), .Regidx 12#5, .Regidx 12#5, .SLLI))
  have hret := retire_gpr_expanded m3 s3 hagree hboard 2 (i8 p) exp 12#5
    (s3.reg 12#5 <<< log2SlotsPerEpoch p)
    (by cases p <;> simp [executeSupported, executeScalar, exp, log2SlotsPerEpoch])
    (by
      have hrg := hagree.regs.next (cpuAdvance s3 2).pc
      have hexec := exec_SHIFTIOP (setNextPC m3 (cpuAdvance s3 2).pc) s3 hrg
        (BitVec.ofNat 6 (log2SlotsPerEpoch p)) 12#5 12#5 .SLLI
      have hsh : (BitVec.ofNat 6 (log2SlotsPerEpoch p)).toNat = log2SlotsPerEpoch p := by
        cases p <;> decide
      rw [hsh] at hexec
      exact hexec)
  obtain ⟨m4, hm4, hb4, hag4⟩ := hret
  refine ⟨m4, stepScalar_rvc m3 m4 s3 hagree hboard hpc_m2 hwin2 hwin4 hmap2 hmap4
    (lHalf p 8) hread2 hrvc (i8 p) hdec hm4, hb4, ?_⟩
  rw [cpuStep_i8]; exact hag4

theorem step_0a {canRead : Addr → Nat → Bool}
    (p : Preset) (m4 : SailMachine) (s4 : CPU) (base : Addr) (a : Args)
    (hfit_o : Fits a.out 8) (ho_al : a.out % 8 = 0)
    (hagree : StateAgrees canRead m4 s4) (hboard : ScalarBoard m4)
    (hwin : RAMWindow base (presetBytes p).size) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < (presetBytes p).size, s4.mem (base + BitVec.ofNat 64 i) = linkedByte p i)
    (himgRead : ∀ q, Within base.toNat (presetBytes p).size q → canRead q 1 = true)
    (hrw : ∀ q, canRead q 1 = true → RAMWindow q 1)
    (hpc : s4.pc = base + BitVec.ofNat 64 10)
    (ha1 : s4.reg 11#5 = addr a.out)
    (hperm_o : ∀ j < 8, canRead (addr a.out + BitVec.ofNat 64 j) 1 = true) :
    ∃ m5, stepScalar.run m4 = .ok (some i10) m5 ∧
      ScalarBoard m5 ∧ StateAgrees canRead m5 (cpuStep s4 i10) := by
  have hsz := presetBytes_size p
  have hpc_m2 : s4.pc.toNat % 2 = 0 := by
    rw [hpc]; exact pc_mod2 base hba hwin 10 (by omega) (by decide)
  have hwin2 : RAMWindow s4.pc 2 := by
    rw [hpc]; exact hwin.offset (k := 10) (size := 2) (by omega)
  have hwin4 : is_aligned_vaddr (.Virtaddr s4.pc) 4 = true → RAMWindow s4.pc 4 := by
    intro _; rw [hpc]; exact hwin.offset (k := 10) (size := 4) (by omega)
  have hmap2 : is_aligned_vaddr (.Virtaddr s4.pc) 4 = false → canReadSpan canRead s4.pc 2 = true := by
    intro _; rw [hpc]; exact fetch_map base himgRead hwin 10 2 (by omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s4.pc) 4 = true → canReadSpan canRead s4.pc 4 = true := by
    intro _; rw [hpc]; exact fetch_map base himgRead hwin 10 4 (by omega)
  have hread2 : readValue s4.mem s4.pc 2 = 0xe190#16 := by
    rw [hpc, img_read2 himg 10 (by omega), lh_0a]
  have hrvc : isRVC 0xe190#16 = true := by decide
  have hdec := dec_0a m4 hboard
  have hwin_o : RAMWindow (s4.reg 11#5 + (0#12 : BitVec 12).signExtend 64) 8 := by
    rw [ha1]; simp only [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]
    exact ramWindow8_of (by unfold Fits at hfit_o; simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a.out < 2 ^ 64)]; omega)
      hrw hperm_o
  have hal_o : (s4.reg 11#5 + (0#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
    rw [ha1]; simp only [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]
    simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit_o; omega : a.out < 2 ^ 64), ho_al]
  let pc := (cpuAdvance s4 2).pc
  let next := setNextPC m4 pc
  have boardNext := hboard.of_system (SystemRegistersAgree.setNextPC m4 pc)
  have regsNext := hagree.regs.next pc
  have ramNext := hagree.ram.of_mem_eq (after := next) rfl
  obtain ⟨written, hexec, hregs, hram'⟩ :=
    execute_STORE8_RAM next s4 12#5 11#5 0#12 boardNext regsNext ramNext hwin_o hal_o
  have hexpand : (executeSupported i10).run next =
      .ok (.ExecuteAs (.Make_instruction_S (.STORE (0#12, .Regidx 12#5, .Regidx 11#5, 8)))) next := by
    dsimp only [executeSupported, executeScalar, i10]
    simp [creg2reg_idx, zero_extend, Sail.BitVec.zeroExtend]
  have hret : (retireScalar 2 i10).run m4 = .ok true (setPC written pc) := by
    dsimp only [next, pc] at hexec hexpand
    simp only [retireScalar, run_bind, run_get_arch_pc m4 s4 hagree.regs, run_set_next_pc, ← cpuAdvance_pc]
    simp only [hexpand, run_bind, hexec, run_pure]
    dsimp only [pc]
    rw [run_tick_pc _ (cpuAdvance s4 2).pc (by rw [hregs]; exact lookup_setNextPC m4 _)]
  have hb5 := (boardNext.of_regs_eq hregs).of_system (SystemRegistersAgree.setPC written pc)
  have hag5 : StateAgrees canRead (setPC written pc) (cpuStep s4 i10) := by
    rw [cpuStep_i10]
    simp only [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero] at hram'
    exact ⟨⟨((SailData.RegistersAgree.of_regs_eq regsNext hregs).setPC pc).pc,
      ((SailData.RegistersAgree.of_regs_eq regsNext hregs).setPC pc).gprs⟩, hram'.of_mem_eq rfl⟩
  exact ⟨setPC written pc, stepScalar_rvc m4 (setPC written pc) s4 hagree hboard hpc_m2 hwin2 hwin4
    hmap2 hmap4 0xe190#16 hread2 hrvc i10 hdec hret, hb5, hag5⟩

private theorem step_li {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr) (off : Nat) (hw : BitVec 16)
    (imm6 : BitVec 6) (i : instruction)
    (hi : i = .Make_instruction_C (.C_LI (imm6, .Regidx 10#5)))
    (hoff : off + 4 ≤ (presetBytes p).size)
    (hlh : lHalf p off = hw) (hrvc : isRVC hw = true)
    (hdec : (ext_decode_compressed hw).run m = .ok i m)
    (himm_eq : (imm6.signExtend 12).signExtend 64 = imm6.signExtend 64)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hwin : RAMWindow base (presetBytes p).size) (hba : base.toNat % 4 = 0)
    (himg : ∀ k < (presetBytes p).size, s.mem (base + BitVec.ofNat 64 k) = linkedByte p k)
    (himgRead : ∀ q, Within base.toNat (presetBytes p).size q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) (heven : off % 2 = 0) :
    ∃ m', stepScalar.run m = .ok (some i) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuPut (cpuAdvance s 2) 10#5 (imm6.signExtend 64)) := by
  have hpc_m2 : s.pc.toNat % 2 = 0 := by
    rw [hpc]; exact pc_mod2 base hba hwin off (by omega) heven
  have hwin2 : RAMWindow s.pc 2 := by
    rw [hpc]; exact hwin.offset (k := off) (size := 2) (by omega)
  have hwin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := by
    intro _; rw [hpc]; exact hwin.offset (k := off) (size := 4) hoff
  have hmap2 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := by
    intro _; rw [hpc]; exact fetch_map base himgRead hwin off 2 (by omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := by
    intro _; rw [hpc]; exact fetch_map base himgRead hwin off 4 hoff
  have hread2 : readValue s.mem s.pc 2 = hw := by
    rw [hpc, img_read2 himg off (by omega), hlh]
  let exp : instruction := .Make_instruction_I (.ITYPE (imm6.signExtend 12, zreg, .Regidx 10#5, .ADDI))
  have hret := retire_gpr_expanded m s hagree hboard 2 i exp 10#5 (imm6.signExtend 64)
    (by
      rw [hi]; simp [executeSupported, executeScalar, exp, sign_extend, Sail.BitVec.signExtend])
    (by
      have hrg := hagree.regs.next (cpuAdvance s 2).pc
      have hexec := exec_ITYPE (setNextPC m (cpuAdvance s 2).pc) s hrg
        (imm6.signExtend 12) 0#5 10#5 .ADDI
      have hzero : s.reg 0#5 = 0#64 := rfl
      have hz : zreg = .Regidx 0#5 := by simp [zreg, zero_extend, Sail.BitVec.zeroExtend]
      dsimp only [exp]
      rw [hz]
      simpa [hzero, himm_eq] using hexec)
  obtain ⟨m', hm', hb', hag'⟩ := hret
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hpc_m2 hwin2 hwin4 hmap2 hmap4
    hw hread2 hrvc i hdec hm', hb', hag'⟩

theorem step_ret_at {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr) (off : Nat)
    (hoff : off + 2 ≤ (presetBytes p).size) (hlh : lHalf p off = 0x8082#16)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hwin : RAMWindow base (presetBytes p).size) (hba : base.toNat % 4 = 0)
    (himg : ∀ k < (presetBytes p).size, s.mem (base + BitVec.ofNat 64 k) = linkedByte p k)
    (himgRead : ∀ q, Within base.toNat (presetBytes p).size q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) (hmod4_2 : off % 4 = 2)
    (hra : (s.reg 1#5).toNat % 2 = 0) :
    ∃ m', stepScalar.run m = .ok (some i14) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s i14) := by
  have hpc_m2 : s.pc.toNat % 2 = 0 := by
    rw [hpc]; exact pc_mod2 base hba hwin off (by omega) (by omega)
  have hwin2 : RAMWindow s.pc 2 := by
    rw [hpc]; exact hwin.offset (k := off) (size := 2) hoff
  have hnotalign : is_aligned_vaddr (.Virtaddr s.pc) 4 = false := by
    rw [hpc, is_aligned_offset_eq base (presetBytes p).size off hba hwin.noWrap (by omega)]
    simp [hmod4_2]
  have hwin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := by
    intro h; rw [hnotalign] at h; cases h
  have hmap2 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := by
    intro _; rw [hpc]; exact fetch_map base himgRead hwin off 2 hoff
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := by
    intro h; rw [hnotalign] at h; cases h
  have hread2 : readValue s.mem s.pc 2 = 0x8082#16 := by
    rw [hpc, img_read2 himg off hoff, hlh]
  have hrvc : isRVC 0x8082#16 = true := by decide
  have hdec := dec_0e m hboard
  let exp : instruction := .Make_instruction_J (.JALR (0#12, .Regidx 1#5, .Regidx 0#5))
  have hret := retire_jump_expanded m s hagree hboard 2 i14 exp (s.reg 1#5)
    (by
      have hz : zreg = .Regidx 0#5 := by simp [zreg, zero_extend, Sail.BitVec.zeroExtend]
      simp [executeSupported, executeScalar, exp, zeros, hz])
    (by
      have hbd := hboard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 2).pc)
      have hrg := hagree.regs.next (cpuAdvance s 2).pc
      exact run_JALR_zero (setNextPC m (cpuAdvance s 2).pc) s hrg hbd 1#5 0#5
        (cpuAdvance s 2).pc (lookup_setNextPC m (cpuAdvance s 2).pc) hra)
  obtain ⟨m', hm', hb', hag'⟩ := hret
  refine ⟨m', stepScalar_rvc m m' s hagree hboard hpc_m2 hwin2 hwin4 hmap2 hmap4
    0x8082#16 hread2 hrvc i14 hdec hm', hb', ?_⟩
  rw [cpuStep_i14]; exact hag'

/-! ### Full Execution Theorem & Contract Proofs -/


theorem SailWalk_unique {canRead : Addr → Nat → Bool}
    {m m₁' m₂' : SailMachine} {s s₁' s₂' : CPU} {evs₁ evs₂ : List Event}
    (w₁ : SailWalk canRead m s m₁' s₁' evs₁) (w₂ : SailWalk canRead m s m₂' s₂' evs₂) :
    m₁' = m₂' ∧ s₁' = s₂' ∧ evs₁ = evs₂ := by
  induction w₁ generalizing m₂' s₂' evs₂ with
  | last hEq₁ hRun₁ hCpu₁ _ =>
    cases w₂ with
    | last _ hRun₂ hCpu₂ _ =>
      rw [hRun₁] at hRun₂
      obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      obtain rfl := (EStateM.Result.ok.inj hRun₂).2
      subst hCpu₁; subst hCpu₂; exact ⟨rfl, rfl, rfl⟩
    | step hNe₂ hRun₂ _ _ _ =>
      rw [hRun₁] at hRun₂
      obtain hEq := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      exact absurd (hEq.symm.trans hEq₁) hNe₂
  | step hNe₁ hRun₁ hCpu₁ _ rest₁ ih =>
    cases w₂ with
    | last hEq₂ hRun₂ _ _ =>
      rw [hRun₁] at hRun₂
      obtain hEq := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      exact absurd (hEq.trans hEq₂) hNe₁
    | step _ hRun₂ hCpu₂ _ rest₂ =>
      rw [hRun₁] at hRun₂
      obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      obtain rfl := (EStateM.Result.ok.inj hRun₂).2
      subst hCpu₁; subst hCpu₂
      obtain ⟨hm, hs, hevs⟩ := ih rest₂
      exact ⟨hm, hs, by rw [hevs]⟩

end Lantern.Proofs.RISCV64.lantern_get_block_root.C1Steps
end C1StepsSection

section C2StepsSection
namespace Lantern.Proofs.RISCV64.lantern_get_block_root.C2Steps

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models
open Lantern.Models.RISCV64
open Lantern.Models.RISCV64.lantern_get_block_root_at_slot
open Lantern.Reference
open Lantern.Reference.GetBlockRootAtSlot
open Lantern.Contract
open Lantern.Proofs.RISCV64
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.SailData.Mem
open Lantern.RISCV64.lantern_get_block_root_at_slot

private def linkedBytes : Preset → ByteArray
  | .mainnet =>
    if relocations0 == [
      ⟨0x4, ".local+0x44", "R_RISCV_BRANCH"⟩,
      ⟨0xe, ".local+0x44", "R_RISCV_BRANCH"⟩
    ] then
      let b1 := bytes0.data.set! 7 (0x04 : UInt8)
      let b2 := b1.set! 15 (0xeb : UInt8)
      let b3 := b2.set! 17 (0x03 : UInt8)
      ByteArray.mk b3
    else
      bytes0
  | .minimal =>
    if relocations1 == [
      ⟨0x4, ".local+0x46", "R_RISCV_BRANCH"⟩,
      ⟨0x10, ".local+0x46", "R_RISCV_BRANCH"⟩
    ] then
      let b1 := bytes1.data.set! 5 (0x71 : UInt8)
      let b2 := b1.set! 7 (0x04 : UInt8)
      let b3 := b2.set! 17 (0xeb : UInt8)
      let b4 := b3.set! 19 (0x03 : UInt8)
      ByteArray.mk b4
    else
      bytes1

abbrev rawHalf (p : Preset) (off : Nat) : BitVec 16 :=
  (rawByte p (off + 1)).append (rawByte p off)

abbrev rawWord (p : Preset) (off : Nat) : BitVec 32 :=
  (((rawByte p (off + 3)).append (rawByte p (off + 2))).append
    (rawByte p (off + 1))).append (rawByte p off)

private theorem reloc_and_sizes :
    (linkedBytes .mainnet).size = 72 ∧ (linkedBytes .minimal).size = 74 := by
  exact ⟨by decide, by decide⟩

theorem th_00 (p : Preset) : rawHalf p 0 = 0x6198#16 := by cases p <;> decide
theorem th_02 (p : Preset) : rawHalf p 2 = 0x791c#16 := by cases p <;> decide
theorem mw_04 : rawWord .mainnet 4 = 0x04f77063#32 := by decide
theorem nw_04 : rawWord .minimal 4 = 0x04f77163#32 := by decide
theorem tw_08_sub (p : Preset) : rawWord p 8 = 0x40e78833#32 := by cases p <;> decide

theorem mh_0c : rawHalf .mainnet 0x0c = 0x6689#16 := by decide
theorem mw_0e : rawWord .mainnet 0x0e = 0x0306eb63#32 := by decide
theorem mh_12 : rawHalf .mainnet 0x12 = 0x6689#16 := by decide
theorem mh_14 : rawHalf .mainnet 0x14 = 0x16fd#16 := by decide
theorem mh_16 : rawHalf .mainnet 0x16 = 0x8f75#16 := by decide
theorem mw_18 : rawWord .mainnet 0x18 = 0x0b850793#32 := by decide
theorem mh_1c : rawHalf .mainnet 0x1c = 0x0716#16 := by decide
theorem mh_1e : rawHalf .mainnet 0x1e = 0x97ba#16 := by decide

theorem nw_0c : rawWord .minimal 0x0c = 0x04000693#32 := by decide
theorem nw_10 : rawWord .minimal 0x10 = 0x0306eb63#32 := by decide
theorem nw_14 : rawWord .minimal 0x14 = 0x03f00693#32 := by decide
theorem nh_18 : rawHalf .minimal 0x18 = 0x8f75#16 := by decide
theorem nw_1a : rawWord .minimal 0x1a = 0x0b850793#32 := by decide
theorem nh_1e : rawHalf .minimal 0x1e = 0x0716#16 := by decide
theorem nh_20 : rawHalf .minimal 0x20 = 0x97ba#16 := by decide

theorem tw_00 (p : Preset) : rawWord p (tailOff p + 0)  = 0x0007b803#32 := by cases p <;> decide
theorem tw_04 (p : Preset) : rawWord p (tailOff p + 4)  = 0x0087b883#32 := by cases p <;> decide
theorem tw_08 (p : Preset) : rawWord p (tailOff p + 8)  = 0x01063023#32 := by cases p <;> decide
theorem tw_0c (p : Preset) : rawWord p (tailOff p + 12) = 0x01163423#32 := by cases p <;> decide
theorem tw_10 (p : Preset) : rawWord p (tailOff p + 16) = 0x0107b803#32 := by cases p <;> decide
theorem tw_14 (p : Preset) : rawWord p (tailOff p + 20) = 0x0187b883#32 := by cases p <;> decide
theorem tw_18 (p : Preset) : rawWord p (tailOff p + 24) = 0x01063823#32 := by cases p <;> decide
theorem tw_1c (p : Preset) : rawWord p (tailOff p + 28) = 0x01163c23#32 := by cases p <;> decide
theorem th_20 (p : Preset) : rawHalf p (tailOff p + 32) = 0x4501#16 := by cases p <;> decide
theorem th_22 (p : Preset) : rawHalf p (tailOff p + 34) = 0x8082#16 := by cases p <;> decide
theorem th_err0 (p : Preset) : rawHalf p (errOff p)     = 0x4509#16 := by cases p <;> decide
theorem th_err2 (p : Preset) : rawHalf p (errOff p + 2) = 0x8082#16 := by cases p <;> decide

abbrev iCldSlot   : instruction := .Make_instruction_C (.C_LD (0#5, .Cregidx 3#3, .Cregidx 6#3))
abbrev iCldSSlot  : instruction := .Make_instruction_C (.C_LD (6#5, .Cregidx 2#3, .Cregidx 7#3))
abbrev imBgeu     : instruction := .Make_instruction_B (.BTYPE (64#13, .Regidx 15#5, .Regidx 14#5, .BGEU))
abbrev inBgeu     : instruction := .Make_instruction_B (.BTYPE (66#13, .Regidx 15#5, .Regidx 14#5, .BGEU))
abbrev iSub       : instruction := .Make_instruction_R (.RTYPE (.Regidx 14#5, .Regidx 15#5, .Regidx 16#5, .SUB))
abbrev imClui2    : instruction := .Make_instruction_C (.C_LUI (2#6, .Regidx 13#5))
abbrev inAddi40   : instruction := .Make_instruction_I (.ITYPE (0x040#12, .Regidx 0#5, .Regidx 13#5, .ADDI))
abbrev iBltu      : instruction := .Make_instruction_B (.BTYPE (54#13, .Regidx 16#5, .Regidx 13#5, .BLTU))
abbrev imCaddiM1  : instruction := .Make_instruction_C (.C_ADDI (0x3f#6, .Regidx 13#5))
abbrev inAddi3f   : instruction := .Make_instruction_I (.ITYPE (0x03f#12, .Regidx 0#5, .Regidx 13#5, .ADDI))
abbrev iCand      : instruction := .Make_instruction_C (.C_AND (.Cregidx 6#3, .Cregidx 5#3))
abbrev iAddiB8    : instruction := .Make_instruction_I (.ITYPE (0x0b8#12, .Regidx 10#5, .Regidx 15#5, .ADDI))
abbrev iCslli5    : instruction := .Make_instruction_C (.C_SLLI (5#6, .Regidx 14#5))
abbrev iCaddSrc   : instruction := .Make_instruction_C (.C_ADD (.Regidx 15#5, .Regidx 14#5))

abbrev it0 : instruction := .Make_instruction_L (.LOAD (0#12, .Regidx 15#5, .Regidx 16#5, false, 8))
abbrev it1 : instruction := .Make_instruction_L (.LOAD (8#12, .Regidx 15#5, .Regidx 17#5, false, 8))
abbrev it2 : instruction := .Make_instruction_S (.STORE (0#12, .Regidx 16#5, .Regidx 12#5, 8))
abbrev it3 : instruction := .Make_instruction_S (.STORE (8#12, .Regidx 17#5, .Regidx 12#5, 8))
abbrev it4 : instruction := .Make_instruction_L (.LOAD (16#12, .Regidx 15#5, .Regidx 16#5, false, 8))
abbrev it5 : instruction := .Make_instruction_L (.LOAD (24#12, .Regidx 15#5, .Regidx 17#5, false, 8))
abbrev it6 : instruction := .Make_instruction_S (.STORE (16#12, .Regidx 16#5, .Regidx 12#5, 8))
abbrev it7 : instruction := .Make_instruction_S (.STORE (24#12, .Regidx 17#5, .Regidx 12#5, 8))
abbrev it8 : instruction := .Make_instruction_C (.C_LI (0#6, .Regidx 10#5))
abbrev it9 : instruction := .Make_instruction_C (.C_JR (.Regidx 1#5))
abbrev iErrLi : instruction := .Make_instruction_C (.C_LI (2#6, .Regidx 10#5))

theorem dec_CldSlot (m : SailMachine) (hb : BareMachine m) :
    (ext_decode_compressed 0x6198#16).run m = .ok iCldSlot m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m hb]

theorem dec_CldSSlot (m : SailMachine) (hb : BareMachine m) :
    (ext_decode_compressed 0x791c#16).run m = .ok iCldSSlot m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m hb]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
theorem dec_imBgeu (m : SailMachine) (hb : BareMachine m) :
    (ext_decode 0x04f77063#32).run m = .ok imBgeu m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
theorem dec_inBgeu (m : SailMachine) (hb : BareMachine m) :
    (ext_decode 0x04f77163#32).run m = .ok inBgeu m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
theorem dec_iSub (m : SailMachine) (hb : BareMachine m) :
    (ext_decode 0x40e78833#32).run m = .ok iSub m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

theorem dec_imClui2 (m : SailMachine) (hb : BareMachine m) :
    (ext_decode_compressed 0x6689#16).run m = .ok imClui2 m := by
  have hne : (regidx.Regidx 13#5 != sp) = true := by simp [sp, bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    run_zca_ok m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, hne]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
theorem dec_inAddi40 (m : SailMachine) (hb : BareMachine m) :
    (ext_decode 0x04000693#32).run m = .ok inAddi40 m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
theorem dec_iBltu (m : SailMachine) (hb : BareMachine m) :
    (ext_decode 0x0306eb63#32).run m = .ok iBltu m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

theorem dec_imCaddiM1 (m : SailMachine) (hb : BareMachine m) :
    (ext_decode_compressed 0x16fd#16).run m = .ok imCaddiM1 m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [bne_regidx, run_andM, run_encdec_reg_ok, zreg,
    zero_extend, Sail.BitVec.zeroExtend, Functions.xlen, Sail.BitVec.extractLsb,
    BitVec.extractLsb, run_zca_ok m hb]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
theorem dec_inAddi3f (m : SailMachine) (hb : BareMachine m) :
    (ext_decode 0x03f00693#32).run m = .ok inAddi3f m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

theorem dec_iCand (m : SailMachine) (hb : BareMachine m) :
    (ext_decode_compressed 0x8f75#16).run m = .ok iCand m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m hb]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
theorem dec_iAddiB8 (m : SailMachine) (hb : BareMachine m) :
    (ext_decode 0x0b850793#32).run m = .ok iAddiB8 m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

theorem dec_iCslli5 (m : SailMachine) (hb : BareMachine m) :
    (ext_decode_compressed 0x0716#16).run m = .ok iCslli5 m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m hb]

theorem dec_iCaddSrc (m : SailMachine) (hb : BareMachine m) :
    (ext_decode_compressed 0x97ba#16).run m = .ok iCaddSrc m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [bne_regidx, run_andM, run_encdec_reg_ok, zreg,
    zero_extend, Sail.BitVec.zeroExtend, Functions.xlen, Sail.BitVec.extractLsb,
    BitVec.extractLsb, run_zca_ok m hb]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
theorem dec_it0 (m : SailMachine) (hb : BareMachine m) :
    (ext_decode 0x0007b803#32).run m = .ok it0 m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
theorem dec_it1 (m : SailMachine) (hb : BareMachine m) :
    (ext_decode 0x0087b883#32).run m = .ok it1 m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
theorem dec_it2 (m : SailMachine) (hb : BareMachine m) :
    (ext_decode 0x01063023#32).run m = .ok it2 m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
theorem dec_it3 (m : SailMachine) (hb : BareMachine m) :
    (ext_decode 0x01163423#32).run m = .ok it3 m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
theorem dec_it4 (m : SailMachine) (hb : BareMachine m) :
    (ext_decode 0x0107b803#32).run m = .ok it4 m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
theorem dec_it5 (m : SailMachine) (hb : BareMachine m) :
    (ext_decode 0x0187b883#32).run m = .ok it5 m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
theorem dec_it6 (m : SailMachine) (hb : BareMachine m) :
    (ext_decode 0x01063823#32).run m = .ok it6 m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
theorem dec_it7 (m : SailMachine) (hb : BareMachine m) :
    (ext_decode 0x01163c23#32).run m = .ok it7 m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

theorem dec_it8 (m : SailMachine) (hb : BareMachine m) :
    (ext_decode_compressed 0x4501#16).run m = .ok it8 m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m hb]

theorem dec_it9 (m : SailMachine) (hb : BareMachine m) :
    (ext_decode_compressed 0x8082#16).run m = .ok it9 m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg,
    zero_extend, Sail.BitVec.zeroExtend, Functions.xlen, Sail.BitVec.extractLsb,
    BitVec.extractLsb, run_zca_ok m hb]

theorem dec_iErrLi (m : SailMachine) (hb : BareMachine m) :
    (ext_decode_compressed 0x4509#16).run m = .ok iErrLi m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m hb]

/-! ## Symbolic Transitions & `GenericSailWalk` -/

theorem cpuStep_iCldSlot (s : CPU) : cpuStep s iCldSlot = cpuPut (cpuAdvance s 2) 14#5 (read64Mem s.mem (s.reg 11#5)) := rfl
theorem cpuStep_iCldSSlot (s : CPU) : cpuStep s iCldSSlot = cpuPut (cpuAdvance s 2) 15#5 (read64Mem s.mem (s.reg 10#5 + 48#64)) := rfl
theorem cpuStep_imBgeu (s : CPU) : cpuStep s imBgeu = if (s.reg 15#5).toNat ≤ (s.reg 14#5).toNat then { s with pc := s.pc + 64#64 } else cpuAdvance s 4 := rfl
theorem cpuStep_inBgeu (s : CPU) : cpuStep s inBgeu = if (s.reg 15#5).toNat ≤ (s.reg 14#5).toNat then { s with pc := s.pc + 66#64 } else cpuAdvance s 4 := rfl
theorem cpuStep_iSub (s : CPU) : cpuStep s iSub = cpuPut (cpuAdvance s 4) 16#5 (s.reg 15#5 - s.reg 14#5) := rfl
theorem cpuStep_imClui2 (s : CPU) : cpuStep s imClui2 = cpuPut (cpuAdvance s 2) 13#5 0x2000#64 := rfl
theorem cpuStep_inAddi40 (s : CPU) : cpuStep s inAddi40 = cpuPut (cpuAdvance s 4) 13#5 (s.reg 0#5 + 0x40#64) := rfl
theorem cpuStep_iBltu (s : CPU) : cpuStep s iBltu = if (s.reg 13#5).toNat < (s.reg 16#5).toNat then { s with pc := s.pc + 54#64 } else cpuAdvance s 4 := rfl
theorem cpuStep_imCaddiM1 (s : CPU) : cpuStep s imCaddiM1 = cpuPut (cpuAdvance s 2) 13#5 (s.reg 13#5 + 0xffffffffffffffff#64) := rfl
theorem cpuStep_inAddi3f (s : CPU) : cpuStep s inAddi3f = cpuPut (cpuAdvance s 4) 13#5 (s.reg 0#5 + 0x3f#64) := rfl
theorem cpuStep_iCand (s : CPU) : cpuStep s iCand = cpuPut (cpuAdvance s 2) 14#5 (s.reg 14#5 &&& s.reg 13#5) := rfl
theorem cpuStep_iAddiB8 (s : CPU) : cpuStep s iAddiB8 = cpuPut (cpuAdvance s 4) 15#5 (s.reg 10#5 + 0xb8#64) := rfl
theorem cpuStep_iCslli5 (s : CPU) : cpuStep s iCslli5 = cpuPut (cpuAdvance s 2) 14#5 (s.reg 14#5 <<< 5) := rfl
theorem cpuStep_iCaddSrc (s : CPU) : cpuStep s iCaddSrc = cpuPut (cpuAdvance s 2) 15#5 (s.reg 15#5 + s.reg 14#5) := rfl
theorem cpuStep_it0 (s : CPU) : cpuStep s it0 = cpuPut (cpuAdvance s 4) 16#5 (read64Mem s.mem (s.reg 15#5)) := rfl
theorem cpuStep_it1 (s : CPU) : cpuStep s it1 = cpuPut (cpuAdvance s 4) 17#5 (read64Mem s.mem (s.reg 15#5 + 8#64)) := rfl
theorem cpuStep_it2 (s : CPU) : cpuStep s it2 = { cpuAdvance s 4 with mem := store64Mem s.mem (s.reg 12#5) (s.reg 16#5) } := rfl
theorem cpuStep_it3 (s : CPU) : cpuStep s it3 = { cpuAdvance s 4 with mem := store64Mem s.mem (s.reg 12#5 + 8#64) (s.reg 17#5) } := rfl
theorem cpuStep_it4 (s : CPU) : cpuStep s it4 = cpuPut (cpuAdvance s 4) 16#5 (read64Mem s.mem (s.reg 15#5 + 16#64)) := rfl
theorem cpuStep_it5 (s : CPU) : cpuStep s it5 = cpuPut (cpuAdvance s 4) 17#5 (read64Mem s.mem (s.reg 15#5 + 24#64)) := rfl
theorem cpuStep_it6 (s : CPU) : cpuStep s it6 = { cpuAdvance s 4 with mem := store64Mem s.mem (s.reg 12#5 + 16#64) (s.reg 16#5) } := rfl
theorem cpuStep_it7 (s : CPU) : cpuStep s it7 = { cpuAdvance s 4 with mem := store64Mem s.mem (s.reg 12#5 + 24#64) (s.reg 17#5) } := rfl
theorem cpuStep_it8 (s : CPU) : cpuStep s it8 = cpuPut (cpuAdvance s 2) 10#5 0#64 := rfl
theorem cpuStep_it9 (s : CPU) : cpuStep s it9 = { s with pc := s.reg 1#5 &&& ~~~(1 : Addr) } := rfl
theorem cpuStep_iErrLi (s : CPU) : cpuStep s iErrLi = cpuPut (cpuAdvance s 2) 10#5 2#64 := rfl

theorem mask_mod_eq (x : Nat) (p : Preset) (_hx : x < 2 ^ 64) :
    (BitVec.ofNat 64 x &&& (match p with | .mainnet => 0x1fff#64 | .minimal => 0x3f#64)) =
      BitVec.ofNat 64 (x % slotsPerHistoricalRoot p) := by
  have hk : ∀ (k : Nat), k ≤ 64 →
      BitVec.ofNat 64 x &&& BitVec.ofNat 64 (2 ^ k - 1) = BitVec.ofNat 64 (x % 2 ^ k) := by
    intro k _
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and,
      Nat.testBit_mod_two_pow]
    by_cases hik : i < k
    · have htb : (2 ^ k - 1).testBit i = true := by
        rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true hik
      simp [hik, htb]
    · have htb : (2 ^ k - 1).testBit i = false := by
        rw [Nat.testBit_two_pow_sub_one]; simp [hik]
      simp [hik, htb]
  cases p
  · exact hk 13 (by decide)
  · exact hk 6 (by decide)

theorem ramWindow_8_of_pointwise {canRead : Addr → Nat → Bool}
    (hram : ∀ q, canRead q 1 = true → RAMWindow q 1)
    (a : Nat) (hfit : Fits a 8)
    (hall : ∀ j < 8, canRead (addr a + BitVec.ofNat 64 j) 1 = true) :
    RAMWindow (addr a) 8 := by
  have h0 := hram _ (hall 0 (by omega))
  have h7 := hram _ (hall 7 (by omega))
  rw [BitVec.add_zero] at h0
  have ha7 : (addr a + BitVec.ofNat 64 7).toNat = (addr a).toNat + 7 := by
    rw [addr_add_nat a 7 (by unfold Fits at hfit; omega)]
    simp [addr, Lantern.Reference.addr, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by unfold Fits at hfit; omega : a < 2 ^ 64),
      Nat.mod_eq_of_lt (by unfold Fits at hfit; omega : a + 7 < 2 ^ 64)]
  have h72 := h7.2
  rw [ha7] at h72
  exact ⟨h0.1, by omega⟩

theorem mask1_eq_of_even (a : Addr) (heven : a.toNat % 2 = 0) :
    a &&& ~~~(1 : Addr) = a := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not]
  by_cases hi0 : i = 0
  · subst hi0
    have h0 : a[0] = false := by
      simpa [BitVec.getElem_eq_testBit_toNat] using Nat.mod_two_eq_zero_iff_testBit_zero.mp heven
    simp [h0]
  · simp [hi0, hi]

private theorem code_readValue_2 {p : Preset} {base : Addr} {mem : Lantern.Reference.Memory}
    (hpl : CodePlaced p base mem) {off : Nat} (hoff : off + 2 ≤ presetTextBytes p) :
    readValue mem (base + BitVec.ofNat 64 off) 2 = rawHalf p off := by
  rw [readValue_two, read16Mem]
  have h0 := hpl.2.2 off (by omega)
  have h1 := hpl.2.2 (off + 1) (by omega)
  have had : base + BitVec.ofNat 64 off + 1#64 = base + BitVec.ofNat 64 (off + 1) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [had, h0, h1]

private theorem code_readValue_4 {p : Preset} {base : Addr} {mem : Lantern.Reference.Memory}
    (hpl : CodePlaced p base mem) {off : Nat} (hoff : off + 4 ≤ presetTextBytes p) :
    readValue mem (base + BitVec.ofNat 64 off) 4 = rawWord p off := by
  rw [readValue_four, read32Mem]
  have h0 := hpl.2.2 off (by omega)
  have h1 := hpl.2.2 (off + 1) (by omega)
  have h2 := hpl.2.2 (off + 2) (by omega)
  have h3 := hpl.2.2 (off + 3) (by omega)
  have ha1 : base + BitVec.ofNat 64 off + 1#64 = base + BitVec.ofNat 64 (off + 1) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have ha2 : base + BitVec.ofNat 64 off + 2#64 = base + BitVec.ofNat 64 (off + 2) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have ha3 : base + BitVec.ofNat 64 off + 3#64 = base + BitVec.ofNat 64 (off + 3) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [ha1, ha2, ha3, h0, h1, h2, h3]

private theorem canReadSpan_of_all {canRead : Addr → Nat → Bool}
    (a : Addr) (n : Nat) (h : ∀ j < n, canRead (a + BitVec.ofNat 64 j) 1 = true) :
    canReadSpan canRead a n = true := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    simp only [canReadSpan, Bool.and_eq_true]
    refine ⟨by simpa using h 0 (by omega), ih (a + 1#64) (fun j hj => ?_)⟩
    have hadd : a + 1#64 + BitVec.ofNat 64 j = a + BitVec.ofNat 64 (j + 1) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm 1 j]
    rw [hadd]
    exact h (j + 1) (by omega)

private theorem code_canReadSpan {p : Preset} {base : Addr} {canRead : Addr → Nat → Bool}
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hwin : RAMWindow base (fetchTextBytes p))
    {off n : Nat} (hoff : off + n ≤ fetchTextBytes p) :
    canReadSpan canRead (base + BitVec.ofNat 64 off) n = true := by
  apply canReadSpan_of_all
  intro j hj
  apply him
  have hadd : base + BitVec.ofNat 64 off + BitVec.ofNat 64 j = base + BitVec.ofNat 64 (off + j) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [hadd]
  have hno := hwin.noWrap
  have hsum : base.toNat + (off + j) < 2 ^ 64 := by omega
  have hoj : off + j < 2 ^ 64 := by omega
  unfold Within
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hoj, Nat.mod_eq_of_lt hsum]
  omega

private theorem pc_mod2_zero {p : Preset} {base : Addr} (_hal : base.toNat % 4 = 0)
    {off : Nat} (heven : off % 2 = 0)
    (hwin : RAMWindow base (fetchTextBytes p)) (hoff : off < fetchTextBytes p) :
    (base + BitVec.ofNat 64 off).toNat % 2 = 0 := by
  have hno := hwin.noWrap
  have hoff64 : off < 2 ^ 64 := by omega
  have hsum : base.toNat + off < 2 ^ 64 := by omega
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hoff64, Nat.mod_eq_of_lt hsum]
  omega

private theorem pc_align4_false {p : Preset} {base : Addr} (_hal : base.toNat % 4 = 0)
    {off : Nat} (hmod : off % 4 = 2)
    (hwin : RAMWindow base (fetchTextBytes p)) (hoff : off < fetchTextBytes p) :
    is_aligned_vaddr (.Virtaddr (base + BitVec.ofNat 64 off)) 4 = false := by
  have hno := hwin.noWrap
  have hoff64 : off < 2 ^ 64 := by omega
  have hsum : base.toNat + off < 2 ^ 64 := by omega
  have hnat : (base + BitVec.ofNat 64 off).toNat = base.toNat + off := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hoff64, Nat.mod_eq_of_lt hsum]
  simp only [is_aligned_vaddr, Sail.BitVec.toNatInt]
  rw [Int.ofNat_eq_natCast, Int.tmod_eq_emod_of_nonneg (Int.natCast_nonneg _), ← Int.natCast_emod, hnat]
  have hm : (base.toNat + off) % 4 ≠ 0 := by omega
  exact decide_eq_false (by omega)

private theorem mod2_add_even {a b : Addr} (ha : a.toNat % 2 = 0) (hb : b.toNat % 2 = 0) :
    (a + b).toNat % 2 = 0 := by
  rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 64)]
  omega

private theorem access0_of_mod2 {a : Addr} (h : a.toNat % 2 = 0) :
    Sail.BitVec.access a 0 = 0#1 := by
  have hb : a[0] = false := by
    rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]
    simp [h]
  exact congrArg BitVec.ofBool hb

private theorem run_BTYPE_BLTU (m : SailMachine) (s : CPU) (h : RegistersAgree m s) (board : ScalarBoard m)
    (x y : Reg) (imm : BitVec 13) (himm2 : (imm.signExtend 64).toNat % 2 = 0)
    (hpc2 : s.pc.toNat % 2 = 0) :
    (executeSupported (.Make_instruction_B (.BTYPE (imm, .Regidx y, .Regidx x, .BLTU)))).run m =
      .ok (.Retire_Success ())
        (if (s.reg x).toNat < (s.reg y).toNat then setNextPC m (s.pc + imm.signExtend 64) else m) := by
  have hJump := run_jump_to m (s.pc + imm.signExtend 64)
    board.bare (access0_of_mod2 (mod2_add_even hpc2 himm2))
  change (execute_BTYPE imm (.Regidx y) (.Regidx x) .BLTU).run m = _
  unfold execute_BTYPE
  by_cases hlt : (s.reg x).toNat < (s.reg y).toNat
  · have hz : zopz0zI_u (s.reg x) (s.reg y) = true := by
      simp only [zopz0zI_u, Sail.BitVec.toNatInt]
      exact decide_eq_true (Int.ofNat_lt.mpr hlt)
    simp [hlt, hz, run_readGpr _ _ h, run_readRegister _ h.pc,
      sign_extend, Sail.BitVec.signExtend, hJump]
  · have hz : zopz0zI_u (s.reg x) (s.reg y) = false := by
      simp only [zopz0zI_u, Sail.BitVec.toNatInt]
      exact decide_eq_false (mt Int.ofNat_lt.mp hlt)
    simp [hlt, hz, run_readGpr _ _ h, RETIRE_SUCCESS]

/-! ## Opaque Per-Instruction Step Lemmas -/

theorem step_iCldSlot {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr) (a : Args)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 0)
    (ha11 : s.reg 11#5 = addr a.slot)
    (hfit_s : Fits a.slot 8) (hal_s : a.slot % 8 = 0)
    (hwin_s : RAMWindow (addr a.slot) 8)
    (hspan_s : canReadSpan canRead (addr a.slot) 8 = true) :
    ∃ m', stepScalar.run m = .ok (some iCldSlot) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iCldSlot) := by
  have hread2 : readValue s.mem s.pc 2 = 0x6198#16 := by
    rw [hpc]; exact (code_readValue_2 hpl (by cases p <;> decide)).trans (th_00 p)
  have hwin2 : RAMWindow s.pc 2 := hpc ▸ hpl.1.offset (by cases p <;> decide)
  have hwin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun _ =>
    hpc ▸ hpl.1.offset (by cases p <;> decide)
  have hmod2 : s.pc.toNat % 2 = 0 :=
    hpc ▸ pc_mod2_zero hpl.2.1 (by decide) hpl.1 (by cases p <;> decide)
  have hmap2 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by cases p <;> decide)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by cases p <;> decide)
  let exp : instruction := .Make_instruction_L (.LOAD (0#12, .Regidx 11#5, .Regidx 14#5, false, 8))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported iCldSlot).run next = .ok (.ExecuteAs exp) next := rfl
  have hadd : s.reg 11#5 + (0#12 : BitVec 12).signExtend 64 = s.reg 11#5 := by
    rw [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]
  have hea : s.reg 11#5 + (0#12 : BitVec 12).signExtend 64 = addr a.slot := by rw [hadd, ha11]
  have hal_a : (s.reg 11#5 + (0#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
    rw [hea]
    simp [addr, Lantern.Reference.addr, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by unfold Fits at hfit_s; omega : a.slot < 2 ^ 64), hal_s]
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ()) (writeGpr next 14#5 (read64Mem s.mem (s.reg 11#5))) := by
    exact hadd ▸ execute_LOAD8_RAM next s 11#5 14#5 0#12
      (hboard.of_system (SystemRegistersAgree.setNextPC m pc'))
      (hagree.regs.next pc') (hagree.ram.of_mem_eq rfl)
      (hea ▸ hwin_s) hal_a (hea ▸ hspan_s)
  obtain ⟨m', hret, hb', hag'⟩ :=
    retire_gpr_expanded m s hagree hboard 2 iCldSlot exp 14#5 (read64Mem s.mem (s.reg 11#5)) hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hmod2 hwin2 hwin4 hmap2 hmap4
    0x6198#16 hread2 (by decide) iCldSlot (dec_CldSlot m hboard.bare) hret, hb', hag'⟩

theorem step_iCldSSlot {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr) (a : Args)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 2)
    (ha10 : s.reg 10#5 = addr a.state)
    (hfit_ss : Fits (a.state + beaconStateSlotOffset) 8)
    (hal_ss : (a.state + beaconStateSlotOffset) % 8 = 0)
    (hwin_ss : RAMWindow (addr (a.state + beaconStateSlotOffset)) 8)
    (hspan_ss : canReadSpan canRead (addr (a.state + beaconStateSlotOffset)) 8 = true) :
    ∃ m', stepScalar.run m = .ok (some iCldSSlot) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iCldSSlot) := by
  have hread2 : readValue s.mem s.pc 2 = 0x791c#16 := by
    rw [hpc]; exact (code_readValue_2 hpl (by cases p <;> decide)).trans (th_02 p)
  have hwin2 : RAMWindow s.pc 2 := hpc ▸ hpl.1.offset (by cases p <;> decide)
  have hwin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun hal => by
    have hna : is_aligned_vaddr (.Virtaddr s.pc) 4 = false := by
      rw [hpc]; exact pc_align4_false hpl.2.1 (by decide) hpl.1 (by cases p <;> decide)
    rw [hna] at hal; cases hal
  have hmod2 : s.pc.toNat % 2 = 0 :=
    hpc ▸ pc_mod2_zero hpl.2.1 (by decide) hpl.1 (by cases p <;> decide)
  have hmap2 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by cases p <;> decide)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun hal => by
    have hna : is_aligned_vaddr (.Virtaddr s.pc) 4 = false := by
      rw [hpc]; exact pc_align4_false hpl.2.1 (by decide) hpl.1 (by cases p <;> decide)
    rw [hna] at hal; cases hal
  let exp : instruction := .Make_instruction_L (.LOAD (0x30#12, .Regidx 10#5, .Regidx 15#5, false, 8))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported iCldSSlot).run next = .ok (.ExecuteAs exp) next := rfl
  have himm48 : (0x30#12 : BitVec 12).signExtend 64 = 48#64 := rfl
  have hadd : s.reg 10#5 + 48#64 = addr (a.state + beaconStateSlotOffset) := by
    rw [ha10]; exact addr_add_nat a.state beaconStateSlotOffset (by unfold Fits at hfit_ss; omega)
  have hea : s.reg 10#5 + (0x30#12 : BitVec 12).signExtend 64 = addr (a.state + beaconStateSlotOffset) := by
    rw [himm48, hadd]
  have hal_a : (s.reg 10#5 + (0x30#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
    rw [hea]
    simp [addr, Lantern.Reference.addr, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by unfold Fits at hfit_ss; omega : a.state + beaconStateSlotOffset < 2 ^ 64), hal_ss]
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ()) (writeGpr next 15#5 (read64Mem s.mem (s.reg 10#5 + 48#64))) := by
    exact himm48 ▸ execute_LOAD8_RAM next s 10#5 15#5 0x30#12
      (hboard.of_system (SystemRegistersAgree.setNextPC m pc'))
      (hagree.regs.next pc') (hagree.ram.of_mem_eq rfl)
      (hea ▸ hwin_ss) hal_a (hea ▸ hspan_ss)
  obtain ⟨m', hret, hb', hag'⟩ :=
    retire_gpr_expanded m s hagree hboard 2 iCldSSlot exp 15#5 (read64Mem s.mem (s.reg 10#5 + 48#64)) hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hmod2 hwin2 hwin4 hmap2 hmap4
    0x791c#16 hread2 (by decide) iCldSSlot (dec_CldSSlot m hboard.bare) hret, hb', hag'⟩

theorem step_bgeu {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 4) :
    let inst := match p with | .mainnet => imBgeu | .minimal => inBgeu
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s inst) := by
  cases p
  · have hmod2 : s.pc.toNat % 2 = 0 := hpc ▸ pc_mod2_zero hpl.2.1 (by decide) hpl.1 (by decide)
    have hwin4 : RAMWindow s.pc 4 := hpc ▸ hpl.1.offset (by decide)
    have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun _ =>
      hpc ▸ code_canReadSpan him hpl.1 (by decide)
    have hmap2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
      hpc ▸ code_canReadSpan him hpl.1 (by decide)
    have hmap2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead (s.pc + 2#64) 2 = true := fun _ => by
      rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact code_canReadSpan him hpl.1 (by decide)
    have hplM : CodePlaced .mainnet base s.mem := hpl
    have hread4 : readValue s.mem s.pc 4 = 0x04f77063#32 := by
      rw [hpc]; exact (code_readValue_4 hplM (by decide)).trans mw_04
    have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
      rw [hpc, code_readValue_2 hplM (by decide)]; decide
    have himm : ((64#13 : BitVec 13).signExtend 64) = 64#64 := by decide
    have himm2 : ((64#13 : BitVec 13).signExtend 64).toNat % 2 = 0 := by decide
    obtain ⟨m', hret, hb', hag'⟩ := retire_branch m s hagree hboard 4 imBgeu
      (decide ((s.reg 15#5).toNat ≤ (s.reg 14#5).toNat)) (s.pc + 64#64) (by
        have hbd := hboard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 4).pc)
        have hrg := hagree.regs.next (cpuAdvance s 4).pc
        have hexec := run_BTYPE_BGEU (setNextPC m (cpuAdvance s 4).pc) s hrg hbd 14#5 15#5 64#13 himm2 hmod2
        simpa [imBgeu, himm] using hexec)
    refine ⟨m', stepScalar_base m m' s hagree hboard hmod2 hwin4 hmap4 hmap2a hmap2b
      0x04f77063#32 hread4 hnrvc imBgeu (dec_imBgeu m hboard.bare) hret, hb', ?_⟩
    rw [cpuStep_imBgeu]
    by_cases hc : (s.reg 15#5).toNat ≤ (s.reg 14#5).toNat
    · simp only [decide_eq_true hc, ↓reduceIte] at hag'
      simp only [hc, ↓reduceIte]; exact hag'
    · simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte] at hag'
      simp only [hc, ↓reduceIte]; exact hag'
  · have hmod2 : s.pc.toNat % 2 = 0 := hpc ▸ pc_mod2_zero hpl.2.1 (by decide) hpl.1 (by decide)
    have hwin4 : RAMWindow s.pc 4 := hpc ▸ hpl.1.offset (by decide)
    have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun _ =>
      hpc ▸ code_canReadSpan him hpl.1 (by decide)
    have hmap2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
      hpc ▸ code_canReadSpan him hpl.1 (by decide)
    have hmap2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead (s.pc + 2#64) 2 = true := fun _ => by
      rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact code_canReadSpan him hpl.1 (by decide)
    have hplN : CodePlaced .minimal base s.mem := hpl
    have hread4 : readValue s.mem s.pc 4 = 0x04f77163#32 := by
      rw [hpc]; exact (code_readValue_4 hplN (by decide)).trans nw_04
    have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
      rw [hpc, code_readValue_2 hplN (by decide)]; decide
    have himm : ((66#13 : BitVec 13).signExtend 64) = 66#64 := by decide
    have himm2 : ((66#13 : BitVec 13).signExtend 64).toNat % 2 = 0 := by decide
    obtain ⟨m', hret, hb', hag'⟩ := retire_branch m s hagree hboard 4 inBgeu
      (decide ((s.reg 15#5).toNat ≤ (s.reg 14#5).toNat)) (s.pc + 66#64) (by
        have hbd := hboard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 4).pc)
        have hrg := hagree.regs.next (cpuAdvance s 4).pc
        have hexec := run_BTYPE_BGEU (setNextPC m (cpuAdvance s 4).pc) s hrg hbd 14#5 15#5 66#13 himm2 hmod2
        simpa [inBgeu, himm] using hexec)
    refine ⟨m', stepScalar_base m m' s hagree hboard hmod2 hwin4 hmap4 hmap2a hmap2b
      0x04f77163#32 hread4 hnrvc inBgeu (dec_inBgeu m hboard.bare) hret, hb', ?_⟩
    rw [cpuStep_inBgeu]
    by_cases hc : (s.reg 15#5).toNat ≤ (s.reg 14#5).toNat
    · simp only [decide_eq_true hc, ↓reduceIte] at hag'
      simp only [hc, ↓reduceIte]; exact hag'
    · simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte] at hag'
      simp only [hc, ↓reduceIte]; exact hag'

theorem step_iSub {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 8) :
    ∃ m', stepScalar.run m = .ok (some iSub) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iSub) := by
  have hread4 : readValue s.mem s.pc 4 = 0x40e78833#32 := by
    rw [hpc]; exact (code_readValue_4 hpl (by cases p <;> decide)).trans (tw_08_sub p)
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, code_readValue_2 hpl (by cases p <;> decide)]; cases p <;> decide
  have hwin4 : RAMWindow s.pc 4 := hpc ▸ hpl.1.offset (by cases p <;> decide)
  have hmod2 : s.pc.toNat % 2 = 0 := hpc ▸ pc_mod2_zero hpl.2.1 (by decide) hpl.1 (by cases p <;> decide)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by cases p <;> decide)
  have hmap2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by cases p <;> decide)
  have hmap2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead (s.pc + 2#64) 2 = true := fun _ => by
    rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact code_canReadSpan him hpl.1 (by cases p <;> decide)
  let pc' := (cpuAdvance s 4).pc
  let next := setNextPC m pc'
  have hexec : (executeSupported iSub).run next =
      .ok (.Retire_Success ()) (writeGpr next 16#5 (s.reg 15#5 - s.reg 14#5)) := by
    simpa [iSub] using exec_RTYPE next s (hagree.regs.next pc') 14#5 15#5 16#5 .SUB
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr m s hagree hboard 4 iSub 16#5 (s.reg 15#5 - s.reg 14#5) hexec
  exact ⟨m', stepScalar_base m m' s hagree hboard hmod2 hwin4 hmap4 hmap2a hmap2b
    0x40e78833#32 hread4 hnrvc iSub (dec_iSub m hboard.bare) hret, hb', hag'⟩

private theorem exec_UTYPE_LUI (m : SailMachine) (imm : BitVec 20) (rd : Reg) :
    (executeSupported (.Make_instruction_U (.UTYPE (imm, .Regidx rd, .LUI)))).run m =
      .ok (.Retire_Success ()) (writeGpr m rd ((imm +++ 0#12).signExtend 64)) := by
  simp [executeSupported, executeScalar, execute_UTYPE, sign_extend, Sail.BitVec.signExtend,
    RETIRE_SUCCESS, run_map, run_writeGpr]

theorem step_imClui2 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (off : Nat)
    (hoff : off = 0x0c ∨ off = 0x12)
    (hw : rawHalf .mainnet off = 0x6689#16)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced .mainnet base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes .mainnet) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    ∃ m', stepScalar.run m = .ok (some imClui2) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s imClui2) := by
  have hread2 : readValue s.mem s.pc 2 = 0x6689#16 := by
    rw [hpc]; exact (code_readValue_2 hpl (by rcases hoff with rfl | rfl <;> decide)).trans hw
  have hwin2 : RAMWindow s.pc 2 := hpc ▸ hpl.1.offset (by rcases hoff with rfl | rfl <;> decide)
  have hwin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun _ =>
    hpc ▸ hpl.1.offset (by rcases hoff with rfl | rfl <;> decide)
  have hmod2 : s.pc.toNat % 2 = 0 :=
    hpc ▸ pc_mod2_zero hpl.2.1 (by rcases hoff with rfl | rfl <;> decide) hpl.1 (by rcases hoff with rfl | rfl <;> decide)
  have hmap2 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by rcases hoff with rfl | rfl <;> decide)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by rcases hoff with rfl | rfl <;> decide)
  let exp : instruction := .Make_instruction_U (.UTYPE ((2#6).signExtend 20, .Regidx 13#5, .LUI))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported imClui2).run next = .ok (.ExecuteAs exp) next := rfl
  have hexec : (executeSupported exp).run next = .ok (.Retire_Success ()) (writeGpr next 13#5 0x2000#64) := by
    simpa [exp, show (((2#6 : BitVec 6).signExtend 20 +++ 0#12 : BitVec 32).signExtend 64) = 0x2000#64 from rfl] using
      exec_UTYPE_LUI next ((2#6).signExtend 20) 13#5
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr_expanded m s hagree hboard 2 imClui2 exp 13#5 0x2000#64 hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hmod2 hwin2 hwin4 hmap2 hmap4
    0x6689#16 hread2 (by decide) imClui2 (dec_imClui2 m hboard.bare) hret, hb', hag'⟩

theorem step_inAddi40 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced .minimal base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes .minimal) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 0x0c) :
    ∃ m', stepScalar.run m = .ok (some inAddi40) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s inAddi40) := by
  have hread4 : readValue s.mem s.pc 4 = 0x04000693#32 := by
    rw [hpc]; exact (code_readValue_4 hpl (by decide)).trans nw_0c
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, code_readValue_2 hpl (by decide)]; decide
  have hwin4 : RAMWindow s.pc 4 := hpc ▸ hpl.1.offset (by decide)
  have hmod2 : s.pc.toNat % 2 = 0 := hpc ▸ pc_mod2_zero hpl.2.1 (by decide) hpl.1 (by decide)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by decide)
  have hmap2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by decide)
  have hmap2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead (s.pc + 2#64) 2 = true := fun _ => by
    rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]; exact code_canReadSpan him hpl.1 (by decide)
  let pc' := (cpuAdvance s 4).pc
  let next := setNextPC m pc'
  have hexec : (executeSupported inAddi40).run next =
      .ok (.Retire_Success ()) (writeGpr next 13#5 (s.reg 0#5 + 0x40#64)) := by
    have he := exec_ITYPE next s (hagree.regs.next pc') 0x040#12 0#5 13#5 .ADDI
    simpa [inAddi40, show (0x040#12 : BitVec 12).signExtend 64 = 0x40#64 from by decide] using he
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr m s hagree hboard 4 inAddi40 13#5 (s.reg 0#5 + 0x40#64) hexec
  exact ⟨m', stepScalar_base m m' s hagree hboard hmod2 hwin4 hmap4 hmap2a hmap2b
    0x04000693#32 hread4 hnrvc inAddi40 (dec_inAddi40 m hboard.bare) hret, hb', hag'⟩

theorem step_iBltu_aux {canRead : Addr → Nat → Bool}
    (p : Preset) (off : Nat) (hoff4 : off + 4 ≤ presetTextBytes p) (hoffF : off + 4 ≤ fetchTextBytes p)
    (hoffe : off % 2 = 0) (hw : rawWord p off = 0x0306eb63#32)
    (m : SailMachine) (s : CPU) (base : Addr)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    ∃ m', stepScalar.run m = .ok (some iBltu) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iBltu) := by
  have hleF : presetTextBytes p ≤ fetchTextBytes p := by cases p <;> decide
  have hread4 : readValue s.mem s.pc 4 = 0x0306eb63#32 := by
    rw [hpc]; exact (code_readValue_4 hpl hoff4).trans hw
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, code_readValue_2 hpl (by omega)]
    have hlo : (rawWord p off).extractLsb' 0 16 = rawHalf p off := by
      apply BitVec.eq_of_getLsbD_eq; intro k hk
      have happ : ∀ {n m} (x : BitVec n) (y : BitVec m), x.append y = x ++ y := fun _ _ => rfl
      simp only [rawWord, rawHalf, BitVec.getLsbD_extractLsb', happ, BitVec.getLsbD_append]
      have hkc : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨
          k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 := by omega
      rcases hkc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    rw [← hlo, hw]; decide
  have hwin4 : RAMWindow s.pc 4 := hpc ▸ hpl.1.offset hoffF
  have hmod2 : s.pc.toNat % 2 = 0 := hpc ▸ pc_mod2_zero hpl.2.1 hoffe hpl.1 (by omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 hoffF
  have hmap2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by omega)
  have hmap2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead (s.pc + 2#64) 2 = true := fun _ => by
    rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact code_canReadSpan him hpl.1 (by omega)
  have himm : ((54#13 : BitVec 13).signExtend 64) = 54#64 := by decide
  have himm2 : ((54#13 : BitVec 13).signExtend 64).toNat % 2 = 0 := by decide
  obtain ⟨m', hret, hb', hag'⟩ := retire_branch m s hagree hboard 4 iBltu
    (decide ((s.reg 13#5).toNat < (s.reg 16#5).toNat)) (s.pc + 54#64) (by
      have hbd := hboard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 4).pc)
      have hrg := hagree.regs.next (cpuAdvance s 4).pc
      have hexec := run_BTYPE_BLTU (setNextPC m (cpuAdvance s 4).pc) s hrg hbd 13#5 16#5 54#13 himm2 hmod2
      simpa [iBltu, himm] using hexec)
  refine ⟨m', stepScalar_base m m' s hagree hboard hmod2 hwin4 hmap4 hmap2a hmap2b
    0x0306eb63#32 hread4 hnrvc iBltu (dec_iBltu m hboard.bare) hret, hb', ?_⟩
  rw [cpuStep_iBltu]
  by_cases hc : (s.reg 13#5).toNat < (s.reg 16#5).toNat
  · simp only [decide_eq_true hc, ↓reduceIte] at hag'
    simp only [hc, ↓reduceIte]; exact hag'
  · simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte] at hag'
    simp only [hc, ↓reduceIte]; exact hag'

@[simp] def off_0e : Preset → Nat | .mainnet => 0x0e | .minimal => 0x10
@[simp] def off_12 : Preset → Nat | .mainnet => 0x12 | .minimal => 0x14
@[simp] def off_14 : Preset → Nat | .mainnet => 0x14 | .minimal => 0x14
@[simp] def off_16 : Preset → Nat | .mainnet => 0x16 | .minimal => 0x18
@[simp] def off_18 : Preset → Nat | .mainnet => 0x18 | .minimal => 0x1a
@[simp] def off_1c : Preset → Nat | .mainnet => 0x1c | .minimal => 0x1e
@[simp] def off_1e : Preset → Nat | .mainnet => 0x1e | .minimal => 0x20
@[simp] def off_idx_len : Preset → Nat | .mainnet => 16 | .minimal => 15
@[simp] def off_c2_len : Preset → Nat | .mainnet => 22 | .minimal => 21

theorem step_iBltu {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 (off_0e p)) :
    ∃ m', stepScalar.run m = .ok (some iBltu) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iBltu) := by
  cases p
  · exact step_iBltu_aux .mainnet 0x0e (by decide) (by decide) (by decide) mw_0e m s base hboard hagree hpl him hpc
  · exact step_iBltu_aux .minimal 0x10 (by decide) (by decide) (by decide) nw_10 m s base hboard hagree hpl him hpc

theorem step_imCaddiM1 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced .mainnet base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes .mainnet) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 0x14) :
    ∃ m', stepScalar.run m = .ok (some imCaddiM1) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s imCaddiM1) := by
  have hread2 : readValue s.mem s.pc 2 = 0x16fd#16 := by
    rw [hpc]; exact (code_readValue_2 hpl (by decide)).trans mh_14
  have hwin2 : RAMWindow s.pc 2 := hpc ▸ hpl.1.offset (by decide)
  have hwin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun _ =>
    hpc ▸ hpl.1.offset (by decide)
  have hmod2 : s.pc.toNat % 2 = 0 := hpc ▸ pc_mod2_zero hpl.2.1 (by decide) hpl.1 (by decide)
  have hmap2 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by decide)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by decide)
  let exp : instruction := .Make_instruction_I (.ITYPE ((0x3f#6).signExtend 12, .Regidx 13#5, .Regidx 13#5, .ADDI))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported imCaddiM1).run next = .ok (.ExecuteAs exp) next := rfl
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ()) (writeGpr next 13#5 (s.reg 13#5 + 0xffffffffffffffff#64)) := by
    have he := exec_ITYPE next s (hagree.regs.next pc') ((0x3f#6).signExtend 12) 13#5 13#5 .ADDI
    simpa [exp, show (((0x3f#6 : BitVec 6).signExtend 12).signExtend 64) = 0xffffffffffffffff#64 from by decide] using he
  obtain ⟨m', hret, hb', hag'⟩ :=
    retire_gpr_expanded m s hagree hboard 2 imCaddiM1 exp 13#5 (s.reg 13#5 + 0xffffffffffffffff#64) hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hmod2 hwin2 hwin4 hmap2 hmap4
    0x16fd#16 hread2 (by decide) imCaddiM1 (dec_imCaddiM1 m hboard.bare) hret, hb', hag'⟩

theorem step_inAddi3f {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced .minimal base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes .minimal) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 0x14) :
    ∃ m', stepScalar.run m = .ok (some inAddi3f) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s inAddi3f) := by
  have hread4 : readValue s.mem s.pc 4 = 0x03f00693#32 := by
    rw [hpc]; exact (code_readValue_4 hpl (by decide)).trans nw_14
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, code_readValue_2 hpl (by decide)]; decide
  have hwin4 : RAMWindow s.pc 4 := hpc ▸ hpl.1.offset (by decide)
  have hmod2 : s.pc.toNat % 2 = 0 := hpc ▸ pc_mod2_zero hpl.2.1 (by decide) hpl.1 (by decide)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by decide)
  have hmap2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by decide)
  have hmap2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead (s.pc + 2#64) 2 = true := fun _ => by
    rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]; exact code_canReadSpan him hpl.1 (by decide)
  let pc' := (cpuAdvance s 4).pc
  let next := setNextPC m pc'
  have hexec : (executeSupported inAddi3f).run next =
      .ok (.Retire_Success ()) (writeGpr next 13#5 (s.reg 0#5 + 0x3f#64)) := by
    have he := exec_ITYPE next s (hagree.regs.next pc') 0x03f#12 0#5 13#5 .ADDI
    simpa [inAddi3f, show (0x03f#12 : BitVec 12).signExtend 64 = 0x3f#64 from by decide] using he
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr m s hagree hboard 4 inAddi3f 13#5 (s.reg 0#5 + 0x3f#64) hexec
  exact ⟨m', stepScalar_base m m' s hagree hboard hmod2 hwin4 hmap4 hmap2a hmap2b
    0x03f00693#32 hread4 hnrvc inAddi3f (dec_inAddi3f m hboard.bare) hret, hb', hag'⟩

private theorem step_rvc_gpr_aux {canRead : Addr → Nat → Bool}
    (p : Preset) (off : Nat) (hoff2 : off + 2 ≤ presetTextBytes p)
    (hoffF4 : off + 4 ≤ fetchTextBytes p) (hoffe : off % 2 = 0)
    (half : BitVec 16) (hw : rawHalf p off = half) (hnrvc : isRVC half = true)
    (inst exp : instruction) (hdec : ∀ m, BareMachine m → (ext_decode_compressed half).run m = .ok inst m)
    (rd : Reg) (val : Addr)
    (m : SailMachine) (s : CPU) (base : Addr)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off)
    (hexp : (executeSupported inst).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs exp) (setNextPC m (cpuAdvance s 2).pc))
    (hexec : (executeSupported exp).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m (cpuAdvance s 2).pc) rd val))
    (hcpu : cpuPut (cpuAdvance s 2) rd val = cpuStep s inst) :
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s inst) := by
  have hleF : presetTextBytes p ≤ fetchTextBytes p := by cases p <;> decide
  have hread2 : readValue s.mem s.pc 2 = half := by
    rw [hpc]; exact (code_readValue_2 hpl hoff2).trans hw
  have hwin2 : RAMWindow s.pc 2 := hpc ▸ hpl.1.offset (by omega)
  have hwin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun _ =>
    hpc ▸ hpl.1.offset hoffF4
  have hmod2 : s.pc.toNat % 2 = 0 := hpc ▸ pc_mod2_zero hpl.2.1 hoffe hpl.1 (by omega)
  have hmap2 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 hoffF4
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr_expanded m s hagree hboard 2 inst exp rd val hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hmod2 hwin2 hwin4 hmap2 hmap4
    half hread2 hnrvc inst (hdec m hboard.bare) hret, hb', hcpu ▸ hag'⟩

theorem step_iCand {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 (off_16 p)) :
    ∃ m', stepScalar.run m = .ok (some iCand) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iCand) := by
  let exp : instruction := .Make_instruction_R (.RTYPE (.Regidx 13#5, .Regidx 14#5, .Regidx 14#5, .AND))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported iCand).run next = .ok (.ExecuteAs exp) next := rfl
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ()) (writeGpr next 14#5 (s.reg 14#5 &&& s.reg 13#5)) := by
    simpa [exp] using exec_RTYPE next s (hagree.regs.next pc') 13#5 14#5 14#5 .AND
  have hcpu : cpuPut (cpuAdvance s 2) 14#5 (s.reg 14#5 &&& s.reg 13#5) = cpuStep s iCand := by
    rw [cpuStep_iCand]
  cases p
  · exact step_rvc_gpr_aux .mainnet 0x16 (by decide) (by decide) (by decide) 0x8f75#16 mh_16 (by decide)
      iCand exp dec_iCand 14#5 (s.reg 14#5 &&& s.reg 13#5) m s base hboard hagree hpl him hpc hexp hexec hcpu
  · exact step_rvc_gpr_aux .minimal 0x18 (by decide) (by decide) (by decide) 0x8f75#16 nh_18 (by decide)
      iCand exp dec_iCand 14#5 (s.reg 14#5 &&& s.reg 13#5) m s base hboard hagree hpl him hpc hexp hexec hcpu

theorem step_iAddiB8_aux {canRead : Addr → Nat → Bool}
    (p : Preset) (off : Nat) (hoff4 : off + 4 ≤ presetTextBytes p) (hoffF : off + 4 ≤ fetchTextBytes p)
    (hoffe : off % 2 = 0) (hw : rawWord p off = 0x0b850793#32)
    (m : SailMachine) (s : CPU) (base : Addr)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    ∃ m', stepScalar.run m = .ok (some iAddiB8) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iAddiB8) := by
  have hleF : presetTextBytes p ≤ fetchTextBytes p := by cases p <;> decide
  have hread4 : readValue s.mem s.pc 4 = 0x0b850793#32 := by
    rw [hpc]; exact (code_readValue_4 hpl hoff4).trans hw
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, code_readValue_2 hpl (by omega)]
    have hlo : (rawWord p off).extractLsb' 0 16 = rawHalf p off := by
      apply BitVec.eq_of_getLsbD_eq; intro k hk
      have happ : ∀ {n m} (x : BitVec n) (y : BitVec m), x.append y = x ++ y := fun _ _ => rfl
      simp only [rawWord, rawHalf, BitVec.getLsbD_extractLsb', happ, BitVec.getLsbD_append]
      have hkc : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨
          k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 := by omega
      rcases hkc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    rw [← hlo, hw]; decide
  have hwin4 : RAMWindow s.pc 4 := hpc ▸ hpl.1.offset hoffF
  have hmod2 : s.pc.toNat % 2 = 0 := hpc ▸ pc_mod2_zero hpl.2.1 hoffe hpl.1 (by omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 hoffF
  have hmap2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by omega)
  have hmap2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead (s.pc + 2#64) 2 = true := fun _ => by
    rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]; exact code_canReadSpan him hpl.1 (by omega)
  have hexec : (executeSupported iAddiB8).run (setNextPC m (cpuAdvance s 4).pc) =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m (cpuAdvance s 4).pc) 15#5 (s.reg 10#5 + 0xb8#64)) := by
    have he := exec_ITYPE (setNextPC m (cpuAdvance s 4).pc) s (hagree.regs.next (cpuAdvance s 4).pc)
      0x0b8#12 10#5 15#5 .ADDI
    simpa [iAddiB8, show (0x0b8#12 : BitVec 12).signExtend 64 = 0xb8#64 from by decide] using he
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr m s hagree hboard 4 iAddiB8 15#5 (s.reg 10#5 + 0xb8#64) hexec
  exact ⟨m', stepScalar_base m m' s hagree hboard hmod2 hwin4 hmap4 hmap2a hmap2b
    0x0b850793#32 hread4 hnrvc iAddiB8 (dec_iAddiB8 m hboard.bare) hret, hb', hag'⟩

theorem step_iAddiB8 {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 (off_18 p)) :
    ∃ m', stepScalar.run m = .ok (some iAddiB8) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iAddiB8) := by
  cases p
  · exact step_iAddiB8_aux .mainnet 0x18 (by decide) (by decide) (by decide) mw_18 m s base hboard hagree hpl him hpc
  · exact step_iAddiB8_aux .minimal 0x1a (by decide) (by decide) (by decide) nw_1a m s base hboard hagree hpl him hpc

theorem step_iCslli5 {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 (off_1c p)) :
    ∃ m', stepScalar.run m = .ok (some iCslli5) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iCslli5) := by
  let exp : instruction := .Make_instruction_S (.SHIFTIOP (5#6, .Regidx 14#5, .Regidx 14#5, .SLLI))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported iCslli5).run next = .ok (.ExecuteAs exp) next := rfl
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ()) (writeGpr next 14#5 (s.reg 14#5 <<< 5)) := by
    simpa [exp] using exec_SHIFTIOP next s (hagree.regs.next pc') 5#6 14#5 14#5 .SLLI
  have hcpu : cpuPut (cpuAdvance s 2) 14#5 (s.reg 14#5 <<< 5) = cpuStep s iCslli5 := by
    rw [cpuStep_iCslli5]
  cases p
  · exact step_rvc_gpr_aux .mainnet 0x1c (by decide) (by decide) (by decide) 0x0716#16 mh_1c (by decide)
      iCslli5 exp dec_iCslli5 14#5 (s.reg 14#5 <<< 5) m s base hboard hagree hpl him hpc hexp hexec hcpu
  · exact step_rvc_gpr_aux .minimal 0x1e (by decide) (by decide) (by decide) 0x0716#16 nh_1e (by decide)
      iCslli5 exp dec_iCslli5 14#5 (s.reg 14#5 <<< 5) m s base hboard hagree hpl him hpc hexp hexec hcpu

theorem step_iCaddSrc {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 (off_1e p)) :
    ∃ m', stepScalar.run m = .ok (some iCaddSrc) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iCaddSrc) := by
  let exp : instruction := .Make_instruction_R (.RTYPE (.Regidx 14#5, .Regidx 15#5, .Regidx 15#5, .ADD))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported iCaddSrc).run next = .ok (.ExecuteAs exp) next := rfl
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ()) (writeGpr next 15#5 (s.reg 15#5 + s.reg 14#5)) := by
    simpa [exp] using exec_RTYPE next s (hagree.regs.next pc') 14#5 15#5 15#5 .ADD
  have hcpu : cpuPut (cpuAdvance s 2) 15#5 (s.reg 15#5 + s.reg 14#5) = cpuStep s iCaddSrc := by
    rw [cpuStep_iCaddSrc]
  cases p
  · exact step_rvc_gpr_aux .mainnet 0x1e (by decide) (by decide) (by decide) 0x97ba#16 mh_1e (by decide)
      iCaddSrc exp dec_iCaddSrc 15#5 (s.reg 15#5 + s.reg 14#5) m s base hboard hagree hpl him hpc hexp hexec hcpu
  · exact step_rvc_gpr_aux .minimal 0x20 (by decide) (by decide) (by decide) 0x97ba#16 nh_20 (by decide)
      iCaddSrc exp dec_iCaddSrc 15#5 (s.reg 15#5 + s.reg 14#5) m s base hboard hagree hpl him hpc hexp hexec hcpu

private theorem presetText_le_fetchText (p : Preset) : presetTextBytes p ≤ fetchTextBytes p := by
  cases p <;> decide

theorem step_load_off {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (offPC : Nat) (hoffPC : tailOff p + offPC + 4 ≤ presetTextBytes p)
    (word : BitVec 32) (hw : rawWord p (tailOff p + offPC) = word)
    (hnrvc_w : isRVC (word.extractLsb' 0 16) = false)
    (imm : BitVec 12) (imm64 : Addr) (himm : imm.signExtend 64 = imm64)
    (dst : Reg) (targetNat : Nat)
    (inst : instruction) (hinst : inst = .Make_instruction_L (.LOAD (imm, .Regidx 15#5, .Regidx dst, false, 8)))
    (hdec : (ext_decode word).run m = .ok inst m)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 (tailOff p + offPC))
    (hmod : (tailOff p + offPC) % 2 = 0)
    (htarg : s.reg 15#5 + imm64 = addr targetNat)
    (hfit_t : Fits targetNat 8) (hal_t : targetNat % 8 = 0)
    (hwin_t : RAMWindow (addr targetNat) 8)
    (hspan_t : canReadSpan canRead (addr targetNat) 8 = true) :
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuPut (cpuAdvance s 4) dst (read64Mem s.mem (s.reg 15#5 + imm64))) := by
  have hleF := presetText_le_fetchText p
  have hread4 : readValue s.mem s.pc 4 = word := by
    rw [hpc]; exact (code_readValue_4 hpl hoffPC).trans hw
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    have hlow : word.extractLsb' 0 16 = rawHalf p (tailOff p + offPC) := by
      rw [← hw]; apply BitVec.eq_of_getLsbD_eq; intro k hk
      have happ : ∀ {n m} (x : BitVec n) (y : BitVec m), x.append y = x ++ y := fun _ _ => rfl
      simp only [rawWord, rawHalf, BitVec.getLsbD_extractLsb', happ, BitVec.getLsbD_append]
      have hkc : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨
          k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 := by omega
      rcases hkc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    rw [hpc, code_readValue_2 hpl (by omega), ← hlow]; exact hnrvc_w
  have hwin4 : RAMWindow s.pc 4 := hpc ▸ hpl.1.offset (by omega)
  have hmod2 : s.pc.toNat % 2 = 0 := hpc ▸ pc_mod2_zero hpl.2.1 hmod hpl.1 (by omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by omega)
  have hmap2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by omega)
  have hmap2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead (s.pc + 2#64) 2 = true := fun _ => by
    rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]; exact code_canReadSpan him hpl.1 (by omega)
  let pc' := (cpuAdvance s 4).pc
  let next := setNextPC m pc'
  have hea : s.reg 15#5 + imm.signExtend 64 = addr targetNat := by rw [himm, htarg]
  have hal_a : (s.reg 15#5 + imm.signExtend 64).toNat % 8 = 0 := by
    rw [hea]; simp [addr, Lantern.Reference.addr, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by unfold Fits at hfit_t; omega : targetNat < 2 ^ 64), hal_t]
  have hexec : (executeSupported inst).run next =
      .ok (.Retire_Success ()) (writeGpr next dst (read64Mem s.mem (s.reg 15#5 + imm.signExtend 64))) := by
    rw [hinst]
    exact execute_LOAD8_RAM next s 15#5 dst imm
      (hboard.of_system (SystemRegistersAgree.setNextPC m pc'))
      (hagree.regs.next pc') (hagree.ram.of_mem_eq rfl) (hea ▸ hwin_t) hal_a (hea ▸ hspan_t)
  obtain ⟨m', hret, hb', hag'⟩ :=
    retire_gpr m s hagree hboard 4 inst dst (read64Mem s.mem (s.reg 15#5 + imm.signExtend 64)) hexec
  have hag'' : StateAgrees canRead m' (cpuPut (cpuAdvance s 4) dst (read64Mem s.mem (s.reg 15#5 + imm64))) :=
    himm ▸ hag'
  exact ⟨m', stepScalar_base m m' s hagree hboard hmod2 hwin4 hmap4 hmap2a hmap2b
    word hread4 hnrvc inst hdec hret, hb', hag''⟩

theorem step_store_off {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (offPC : Nat) (hoffPC : tailOff p + offPC + 4 ≤ presetTextBytes p)
    (word : BitVec 32) (hw : rawWord p (tailOff p + offPC) = word)
    (hnrvc_w : isRVC (word.extractLsb' 0 16) = false)
    (imm : BitVec 12) (imm64 : Addr) (himm : imm.signExtend 64 = imm64)
    (src : Reg) (targetNat : Nat)
    (inst : instruction) (hinst : inst = .Make_instruction_S (.STORE (imm, .Regidx src, .Regidx 12#5, 8)))
    (hdec : (ext_decode word).run m = .ok inst m)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 (tailOff p + offPC))
    (hmod : (tailOff p + offPC) % 2 = 0)
    (htarg : s.reg 12#5 + imm64 = addr targetNat)
    (hfit_t : Fits targetNat 8) (hal_t : targetNat % 8 = 0)
    (hwin_t : RAMWindow (addr targetNat) 8) :
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧
      ScalarBoard m' ∧
      StateAgrees canRead m' { cpuAdvance s 4 with mem := store64Mem s.mem (s.reg 12#5 + imm64) (s.reg src) } := by
  have hleF := presetText_le_fetchText p
  have hread4 : readValue s.mem s.pc 4 = word := by
    rw [hpc]; exact (code_readValue_4 hpl hoffPC).trans hw
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    have hlow : word.extractLsb' 0 16 = rawHalf p (tailOff p + offPC) := by
      rw [← hw]; apply BitVec.eq_of_getLsbD_eq; intro k hk
      have happ : ∀ {n m} (x : BitVec n) (y : BitVec m), x.append y = x ++ y := fun _ _ => rfl
      simp only [rawWord, rawHalf, BitVec.getLsbD_extractLsb', happ, BitVec.getLsbD_append]
      have hkc : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨
          k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 := by omega
      rcases hkc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    rw [hpc, code_readValue_2 hpl (by omega), ← hlow]; exact hnrvc_w
  have hwin4 : RAMWindow s.pc 4 := hpc ▸ hpl.1.offset (by omega)
  have hmod2 : s.pc.toNat % 2 = 0 := hpc ▸ pc_mod2_zero hpl.2.1 hmod hpl.1 (by omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by omega)
  have hmap2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by omega)
  have hmap2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead (s.pc + 2#64) 2 = true := fun _ => by
    rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]; exact code_canReadSpan him hpl.1 (by omega)
  have hea : s.reg 12#5 + imm.signExtend 64 = addr targetNat := by rw [himm, htarg]
  have hal_a : (s.reg 12#5 + imm.signExtend 64).toNat % 8 = 0 := by
    rw [hea]; simp [addr, Lantern.Reference.addr, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by unfold Fits at hfit_t; omega : targetNat < 2 ^ 64), hal_t]
  obtain ⟨m', hret, hb', hag'⟩ := retire_store_8 m s hagree hboard src 12#5 imm
    (hea ▸ hwin_t) hal_a
  have hag'' : StateAgrees canRead m'
      { cpuAdvance s 4 with mem := store64Mem s.mem (s.reg 12#5 + imm64) (s.reg src) } :=
    himm ▸ hag'
  subst hinst
  exact ⟨m', stepScalar_base m m' s hagree hboard hmod2 hwin4 hmap4 hmap2a hmap2b
    word hread4 hnrvc _ hdec hret, hb', hag''⟩

theorem step_it8 {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 (tailOff p + 32)) :
    ∃ m', stepScalar.run m = .ok (some it8) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s it8) := by
  have hread2 : readValue s.mem s.pc 2 = 0x4501#16 := by
    rw [hpc]; exact (code_readValue_2 hpl (by cases p <;> decide)).trans (th_20 p)
  have hwin2 : RAMWindow s.pc 2 := hpc ▸ hpl.1.offset (by cases p <;> decide)
  have hwin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun _ =>
    hpc ▸ hpl.1.offset (by cases p <;> decide)
  have hmod2 : s.pc.toNat % 2 = 0 :=
    hpc ▸ pc_mod2_zero hpl.2.1 (by cases p <;> decide) hpl.1 (by cases p <;> decide)
  have hmap2 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by cases p <;> decide)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by cases p <;> decide)
  let exp : instruction := .Make_instruction_I (.ITYPE ((0#6).signExtend 12, .Regidx 0#5, .Regidx 10#5, .ADDI))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported it8).run next = .ok (.ExecuteAs exp) next := rfl
  have hexec : (executeSupported exp).run next = .ok (.Retire_Success ()) (writeGpr next 10#5 0#64) := by
    simpa [exp, CPU.reg] using exec_ITYPE next s (hagree.regs.next pc') ((0#6).signExtend 12) 0#5 10#5 .ADDI
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr_expanded m s hagree hboard 2 it8 exp 10#5 0#64 hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hmod2 hwin2 hwin4 hmap2 hmap4
    0x4501#16 hread2 (by decide) it8 (dec_it8 m hboard.bare) hret, hb', hag'⟩

theorem step_iErrLi {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 (errOff p)) :
    ∃ m', stepScalar.run m = .ok (some iErrLi) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iErrLi) := by
  have hread2 : readValue s.mem s.pc 2 = 0x4509#16 := by
    rw [hpc]; exact (code_readValue_2 hpl (by cases p <;> decide)).trans (th_err0 p)
  have hwin2 : RAMWindow s.pc 2 := hpc ▸ hpl.1.offset (by cases p <;> decide)
  have hwin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun _ =>
    hpc ▸ hpl.1.offset (by cases p <;> decide)
  have hmod2 : s.pc.toNat % 2 = 0 :=
    hpc ▸ pc_mod2_zero hpl.2.1 (by cases p <;> decide) hpl.1 (by cases p <;> decide)
  have hmap2 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by cases p <;> decide)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by cases p <;> decide)
  let exp : instruction := .Make_instruction_I (.ITYPE ((2#6).signExtend 12, .Regidx 0#5, .Regidx 10#5, .ADDI))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported iErrLi).run next = .ok (.ExecuteAs exp) next := rfl
  have hexec : (executeSupported exp).run next = .ok (.Retire_Success ()) (writeGpr next 10#5 2#64) := by
    simpa [exp, CPU.reg] using exec_ITYPE next s (hagree.regs.next pc') ((2#6).signExtend 12) 0#5 10#5 .ADDI
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr_expanded m s hagree hboard 2 iErrLi exp 10#5 2#64 hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hmod2 hwin2 hwin4 hmap2 hmap4
    0x4509#16 hread2 (by decide) iErrLi (dec_iErrLi m hboard.bare) hret, hb', hag'⟩

theorem step_jr_ret {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr) (off : Nat)
    (hoff : off = tailOff p + 34 ∨ off = errOff p + 2)
    (hw : rawHalf p off = 0x8082#16)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off)
    (hra_even : (s.reg 1#5).toNat % 2 = 0) :
    ∃ m', stepScalar.run m = .ok (some it9) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s it9) := by
  have hle2 : off + 2 ≤ presetTextBytes p := by
    rcases hoff with rfl | rfl <;> cases p <;> decide
  have hleF2 : off + 2 ≤ fetchTextBytes p := by
    rcases hoff with rfl | rfl <;> cases p <;> decide
  have hev : off % 2 = 0 := by rcases hoff with rfl | rfl <;> cases p <;> decide
  have hlt : off < fetchTextBytes p := by rcases hoff with rfl | rfl <;> cases p <;> decide
  have hread2 : readValue s.mem s.pc 2 = 0x8082#16 := by
    rw [hpc]; exact (code_readValue_2 hpl hle2).trans hw
  have hwin2 : RAMWindow s.pc 2 := hpc ▸ hpl.1.offset hleF2
  have hwin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun hal => by
    rcases hoff with rfl | rfl <;> cases hp' : p
    · have hna : is_aligned_vaddr (.Virtaddr s.pc) 4 = false := by
        rw [hpc]; exact pc_align4_false hpl.2.1 (by rw [hp']; decide) hpl.1 (by rw [hp']; decide)
      rw [hna] at hal; cases hal
    · rw [hpc]; exact hpl.1.offset (by rw [hp']; decide)
    · have hna : is_aligned_vaddr (.Virtaddr s.pc) 4 = false := by
        rw [hpc]; exact pc_align4_false hpl.2.1 (by rw [hp']; decide) hpl.1 (by rw [hp']; decide)
      rw [hna] at hal; cases hal
    · rw [hpc]; exact hpl.1.offset (by rw [hp']; decide)
  have hmod2 : s.pc.toNat % 2 = 0 := hpc ▸ pc_mod2_zero hpl.2.1 hev hpl.1 hlt
  have hmap2 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 hleF2
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun hal => by
    rcases hoff with rfl | rfl <;> cases hp' : p
    · have hna : is_aligned_vaddr (.Virtaddr s.pc) 4 = false := by
        rw [hpc]; exact pc_align4_false hpl.2.1 (by rw [hp']; decide) hpl.1 (by rw [hp']; decide)
      rw [hna] at hal; cases hal
    · rw [hpc]; exact code_canReadSpan him hpl.1 (by rw [hp']; decide)
    · have hna : is_aligned_vaddr (.Virtaddr s.pc) 4 = false := by
        rw [hpc]; exact pc_align4_false hpl.2.1 (by rw [hp']; decide) hpl.1 (by rw [hp']; decide)
      rw [hna] at hal; cases hal
    · rw [hpc]; exact code_canReadSpan him hpl.1 (by rw [hp']; decide)
  let fall := (cpuAdvance s 2).pc
  let next := setNextPC m fall
  have hexp : (executeSupported it9).run next =
      .ok (.ExecuteAs (.Make_instruction_J (.JALR (0#12, .Regidx 1#5, .Regidx 0#5)))) next := rfl
  have hexec0 := run_JALR_zero next s (hagree.regs.next fall)
    (hboard.of_system (SystemRegistersAgree.setNextPC m fall)) 1#5 0#5 fall (lookup_setNextPC m fall) hra_even
  have hmask : s.reg 1#5 &&& ~~~(1 : Addr) = s.reg 1#5 := mask1_eq_of_even _ hra_even
  have hexec : (executeSupported (.Make_instruction_J (.JALR (0#12, .Regidx 1#5, .Regidx 0#5)))).run next =
      .ok (.Retire_Success ())
        (writeGpr (setNextPC next (s.reg 1#5 &&& ~~~(1 : Addr))) 0#5 fall) := by
    rw [hmask]; exact hexec0
  obtain ⟨m', hret, hb', hag'⟩ := retire_jump_expanded m s hagree hboard 2 it9
    (.Make_instruction_J (.JALR (0#12, .Regidx 1#5, .Regidx 0#5)))
    (s.reg 1#5 &&& ~~~(1 : Addr)) hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hmod2 hwin2 hwin4 hmap2 hmap4
    0x8082#16 hread2 (by decide) it9 (dec_it9 m hboard.bare) hret, hb', hag'⟩

/-! ## Public Filter & Preserved Register Helpers -/

private def pubFilter (e : Env) (p : Lantern.Reference.Address) : Bool :=
  !decide (Contract.stack e p) && !decide (Contract.image e p)

private theorem pubFilter_eq {e₁ e₂ : Env} (hpub : SamePublic e₁ e₂) :
    pubFilter e₁ = pubFilter e₂ := by
  funext p
  simp only [pubFilter]
  have hr2 : e₁.cpu.reg 2#5 = e₂.cpu.reg 2#5 := hpub.2.2.2.2.2.2.1
  have hs : Contract.stack e₁ p ↔ Contract.stack e₂ p := by
    simp [Contract.stack, hpub.2.2.2.1, hr2]
  have hi : Contract.image e₁ p ↔ Contract.image e₂ p := by
    simp [Contract.image, hpub.1, hpub.2.1]
  simp only [decide_eq_decide.mpr hs, decide_eq_decide.mpr hi]

private theorem lp64d_preserved_ne {r : Nat} (hr : r ∈ lp64dPreservedRegs) :
    BitVec.ofNat 5 r ≠ 0#5 ∧ BitVec.ofNat 5 r ≠ 10#5 ∧ BitVec.ofNat 5 r ≠ 13#5 ∧
    BitVec.ofNat 5 r ≠ 14#5 ∧ BitVec.ofNat 5 r ≠ 15#5 ∧ BitVec.ofNat 5 r ≠ 16#5 ∧
    BitVec.ofNat 5 r ≠ 17#5 := by
  simp only [lp64dPreservedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (intro h; have ht := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at ht; omega)

private theorem cpuPut_reg_ne (s : CPU) {r r' : Reg} (h0 : r' ≠ 0#5) (hne : r' ≠ r) (v : Addr) :
    (cpuPut s r v).reg r' = s.reg r' := by
  rw [cpuPut_reg, ite_eq_right (by simpa using h0), ite_eq_right hne]

private theorem cpuPut_reg_eq (s : CPU) {r : Reg} (h0 : r ≠ 0#5) (v : Addr) :
    (cpuPut s r v).reg r = v := by
  rw [cpuPut_reg, ite_eq_right (by simpa using h0), ite_eq_left rfl]

private theorem dataBytes_eq_filter (e : Env) (write : Bool) (evs : List Event) :
    Contract.dataBytes e write evs =
      (((evs.flatMap Event.accesses).filter fun a => a.write == write).flatMap
        DataAccess.addresses).filter (pubFilter e) := rfl

private theorem dataBytes_append (e : Env) (write : Bool) (xs ys : List Event) :
    Contract.dataBytes e write (xs ++ ys) =
      Contract.dataBytes e write xs ++ Contract.dataBytes e write ys := by
  simp [Contract.dataBytes, List.flatMap_append, List.filter_append]

private theorem calls_append (e : Env) (xs ys : List Event) :
    Contract.calls e (xs ++ ys) = Contract.calls e xs ++ Contract.calls e ys := by
  simp [Contract.calls, List.filterMap_append]


/-! ## Error Tail & OK Tail -/

private theorem eval_err_tail (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hImg : HasImage e a.preset)
    (hAdm : Admissible (argsList a) (GetBlockRootAtSlot.spec.stackBound .riscv64 m a)
      (GetBlockRootAtSlot.spec.readable m a) (GetBlockRootAtSlot.spec.writable m a) e m)
    (mErr : SailMachine) (sErr : CPU)
    (hbErr : ScalarBoard mErr) (hvErr : StateAgrees e.canRead mErr sErr)
    (hpcErr : sErr.pc = e.base + BitVec.ofNat 64 (errOff a.preset))
    (hmemErr : sErr.mem = m)
    (hraErr : sErr.reg 1#5 = e.cpu.reg 1#5)
    (hspErr : sErr.reg 2#5 = e.cpu.reg 2#5)
    (hprErr : ∀ r ∈ lp64dPreservedRegs, sErr.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) :
    ∃ mf f tailEvs,
      SailWalk e.canRead mErr sErr mf f tailEvs ∧
      tailEvs.length = 2 ∧
      (f.reg 10#5).toNat = Status.INVALID_BLOCK_ROOT_SLOT ∧
      Returned e ⟨mf, f⟩ ∧
      f.mem = m ∧
      (∀ ev ∈ tailEvs, ev.sp = e.cpu.reg 2#5) ∧
      Contract.dataBytes e false tailEvs = [] ∧
      Contract.dataBytes e true tailEvs = [] ∧
      Contract.calls e tailEvs = [] := by
  rcases hImg with ⟨_, _, _, _, hPlacedProp, hImgProp, _⟩
  have hPl : CodePlaced a.preset e.base sErr.mem := by
    rw [hmemErr, ← funext hAdm.memory]; exact hPlacedProp ▸ hAdm.placed
  have hIm : ∀ q, Within e.base.toNat (fetchTextBytes a.preset) q → e.canRead q 1 = true :=
    hImgProp ▸ hAdm.imageRead
  obtain ⟨m1, hs0, hb1, hv1⟩ := step_iErrLi a.preset mErr sErr e.base hbErr hvErr hPl hIm hpcErr
  obtain ⟨s1, hs1_def⟩ : ∃ s1, s1 = cpuStep sErr iErrLi := ⟨_, rfl⟩
  rw [← hs1_def] at hv1
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (errOff a.preset + 2) := by
    rw [hs1_def, cpuStep_iErrLi, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hpcErr, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs1_mem : s1.mem = m := by rw [hs1_def, cpuStep_iErrLi, cpuPut_mem, cpuAdvance_mem, hmemErr]
  have hs1_pl : CodePlaced a.preset e.base s1.mem := by rw [hs1_mem, ← hmemErr]; exact hPl
  have hs1_10 : s1.reg 10#5 = 2#64 := by rw [hs1_def, cpuStep_iErrLi, cpuPut_reg_eq _ (by decide)]
  have hs1_1 : s1.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs1_def, cpuStep_iErrLi, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hraErr
  have hs1_2 : s1.reg 2#5 = e.cpu.reg 2#5 := by
    rw [hs1_def, cpuStep_iErrLi, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hspErr
  have hs1_pr : ∀ r ∈ lp64dPreservedRegs, s1.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; have ⟨h0, hne10, _, _, _, _⟩ := lp64d_preserved_ne hr
    rw [hs1_def, cpuStep_iErrLi, cpuPut_reg_ne _ h0 hne10, cpuAdvance_reg]; exact hprErr r hr
  have hra_even : (s1.reg 1#5).toNat % 2 = 0 := by rw [hs1_1]; exact hAdm.raEven
  obtain ⟨mf, hs1, hbf, hvf⟩ :=
    step_jr_ret a.preset m1 s1 e.base (errOff a.preset + 2) (Or.inr rfl) (th_err2 a.preset)
      hb1 hv1 hs1_pl hIm hs1_pc hra_even
  obtain ⟨f, hf_def⟩ : ∃ f, f = cpuStep s1 it9 := ⟨_, rfl⟩
  rw [← hf_def] at hvf
  let ev0 : Event := ⟨sErr.pc, sErr.reg 2#5, dataAccessesAt sErr iErrLi, none⟩
  let ev1 : Event := ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 it9, none⟩
  let tailEvs := [ev0, ev1]
  have hWalk : SailWalk e.canRead mErr sErr mf f tailEvs := by
    dsimp only [SailWalk]
    exact GenericSailWalk.step (by rfl) hs0 hs1_def hv1 (GenericSailWalk.last (by rfl) hs1 hf_def hvf)
  refine ⟨mf, f, tailEvs, hWalk, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hf_def, cpuStep_it9]; dsimp only [CPU.reg]; change (s1.reg 10#5).toNat = _; rw [hs1_10]; rfl
  · refine ⟨?_, ?_⟩
    · rw [hf_def, cpuStep_it9]; change s1.reg 1#5 &&& ~~~(1 : Addr) = e.cpu.reg 1#5
      rw [hs1_1]; exact mask1_eq_of_even _ hAdm.raEven
    · intro r hr; rw [hf_def, cpuStep_it9]; dsimp only [CPU.reg]; exact hs1_pr r hr
  · rw [hf_def, cpuStep_it9]; exact hs1_mem
  · intro ev hev; simp only [tailEvs, ev0, ev1, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl
    · exact hspErr
    · exact hs1_2
  · simp [tailEvs, ev0, ev1, Contract.dataBytes, dataAccessesAt]
  · simp [tailEvs, ev0, ev1, Contract.dataBytes, dataAccessesAt]
  · simp [tailEvs, ev0, ev1, Contract.calls, it9]


theorem SailWalk_unique {canRead : Addr → Nat → Bool}
    {m m₁' m₂' : SailMachine} {s s₁' s₂' : CPU} {evs₁ evs₂ : List Event}
    (w₁ : SailWalk canRead m s m₁' s₁' evs₁) (w₂ : SailWalk canRead m s m₂' s₂' evs₂) :
    m₁' = m₂' ∧ s₁' = s₂' ∧ evs₁ = evs₂ :=
  GenericSailWalk.unique w₁ w₂

end Lantern.Proofs.RISCV64.lantern_get_block_root.C2Steps
end C2StepsSection

namespace Lantern.Proofs.RISCV64.lantern_get_block_root

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models
open Lantern.Models.RISCV64
open Lantern.Models.RISCV64.lantern_get_block_root
open Lantern.Reference
open Lantern.Reference.GetBlockRoot
open Lantern.Contract
open Lantern.Proofs.RISCV64
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.SailData.Mem

abbrev spec := Lantern.Reference.GetBlockRoot.spec

def argsList (a : Args) : List Nat := [a.state, a.epoch, a.out]

def stepBound (_ : Lantern.Reference.Memory) (a : Args) : Nat :=
  match a.preset with
  | .mainnet => 46
  | .minimal => 45

def fetchTextBytes : Nat := 44

def auipcWord (hi20 : BitVec 20) : BitVec 32 :=
  (hi20.setWidth 32 <<< 12) ||| 0x97#32

def jalrWord (lo12 : BitVec 12) : BitVec 32 :=
  (lo12.signExtend 32 <<< 20) ||| 0x80e7#32

def linkedByte (hi1 : BitVec 20) (lo1 : BitVec 12)
    (hi2 : BitVec 20) (lo2 : BitVec 12) (i : Nat) : BitVec 8 :=
  if i == 0xc then (auipcWord hi1).extractLsb' 0 8
  else if i == 0xd then (auipcWord hi1).extractLsb' 8 8
  else if i == 0xe then (auipcWord hi1).extractLsb' 16 8
  else if i == 0xf then (auipcWord hi1).extractLsb' 24 8
  else if i == 0x10 then (jalrWord lo1).extractLsb' 0 8
  else if i == 0x11 then (jalrWord lo1).extractLsb' 8 8
  else if i == 0x12 then (jalrWord lo1).extractLsb' 16 8
  else if i == 0x13 then (jalrWord lo1).extractLsb' 24 8
  else if i == 0x14 then 0x01#8
  else if i == 0x15 then 0xe9#8
  else if i == 0x1c then (auipcWord hi2).extractLsb' 0 8
  else if i == 0x1d then (auipcWord hi2).extractLsb' 8 8
  else if i == 0x1e then (auipcWord hi2).extractLsb' 16 8
  else if i == 0x1f then (auipcWord hi2).extractLsb' 24 8
  else if i == 0x20 then (jalrWord lo2).extractLsb' 0 8
  else if i == 0x21 then (jalrWord lo2).extractLsb' 8 8
  else if i == 0x22 then (jalrWord lo2).extractLsb' 16 8
  else if i == 0x23 then (jalrWord lo2).extractLsb' 24 8
  else if h : i < bytes0.size then (bytes0[i]).toBitVec
  else 0#8

/-! ## Caller + Callees Instruction Semantics & `SailDWalk` -/

private abbrev inst00 : instruction := .Make_instruction_C (.C_ADDI16SP 0x3d#6)
private abbrev inst02 : instruction := .Make_instruction_C (.C_SDSP (4#6, .Regidx 1#5))
private abbrev inst04 : instruction := .Make_instruction_C (.C_SDSP (0#6, .Regidx 10#5))
private abbrev inst06 : instruction := .Make_instruction_C (.C_SDSP (1#6, .Regidx 12#5))
private abbrev inst08 : instruction := .Make_instruction_C (.C_MV (.Regidx 10#5, .Regidx 11#5))
private abbrev inst0a : instruction := .Make_instruction_C (.C_ADDI4SPN (.Cregidx 3#3, 4#8))
private abbrev instAuipc (hi : BitVec 20) : instruction := .Make_instruction_U (.UTYPE (hi, .Regidx 1#5, .AUIPC))
private abbrev instJalr (lo : BitVec 12) : instruction := .Make_instruction_J (.JALR (lo, .Regidx 1#5, .Regidx 1#5))
private abbrev inst14 : instruction := .Make_instruction_C (.C_BNEZ (8#8, .Cregidx 2#3))
private abbrev inst16 : instruction := .Make_instruction_C (.C_LDSP (0#6, .Regidx 10#5))
private abbrev inst1a : instruction := .Make_instruction_C (.C_LDSP (1#6, .Regidx 12#5))
private abbrev inst24 : instruction := .Make_instruction_C (.C_LDSP (4#6, .Regidx 1#5))
private abbrev inst26 : instruction := .Make_instruction_C (.C_ADDI16SP 3#6)
private abbrev inst28 : instruction := .Make_instruction_C (.C_JR (.Regidx 1#5))

def dataAccessesAt (s : CPU) : instruction → List DataAccess
  | .Make_instruction_C (.C_SDSP (4#6, .Regidx 1#5)) => [⟨true, s.reg 2#5 + 32#64, 8⟩]
  | .Make_instruction_C (.C_SDSP (0#6, .Regidx 10#5)) => [⟨true, s.reg 2#5, 8⟩]
  | .Make_instruction_C (.C_SDSP (1#6, .Regidx 12#5)) => [⟨true, s.reg 2#5 + 8#64, 8⟩]
  | .Make_instruction_C (.C_LDSP (0#6, .Regidx 10#5)) => [⟨false, s.reg 2#5, 8⟩]
  | .Make_instruction_C (.C_LDSP (1#6, .Regidx 12#5)) => [⟨false, s.reg 2#5 + 8#64, 8⟩]
  | .Make_instruction_C (.C_LDSP (4#6, .Regidx 1#5)) => [⟨false, s.reg 2#5 + 32#64, 8⟩]
  | .Make_instruction_C (.C_LD (0#5, .Cregidx 2#3, .Cregidx 4#3)) => [⟨false, s.reg 10#5, 8⟩]
  | .Make_instruction_C (.C_SD (0#5, .Cregidx 3#3, .Cregidx 4#3)) => [⟨true, s.reg 11#5, 8⟩]
  | .Make_instruction_C (.C_LD (0#5, .Cregidx 3#3, .Cregidx 6#3)) => [⟨false, s.reg 11#5, 8⟩]
  | .Make_instruction_C (.C_LD (6#5, .Cregidx 2#3, .Cregidx 7#3)) => [⟨false, s.reg 10#5 + 48#64, 8⟩]
  | .Make_instruction_L (.LOAD (0#12, .Regidx 15#5, .Regidx 16#5, false, 8)) => [⟨false, s.reg 15#5, 8⟩]
  | .Make_instruction_L (.LOAD (8#12, .Regidx 15#5, .Regidx 17#5, false, 8)) => [⟨false, s.reg 15#5 + 8#64, 8⟩]
  | .Make_instruction_S (.STORE (0#12, .Regidx 16#5, .Regidx 12#5, 8)) => [⟨true, s.reg 12#5, 8⟩]
  | .Make_instruction_S (.STORE (8#12, .Regidx 17#5, .Regidx 12#5, 8)) => [⟨true, s.reg 12#5 + 8#64, 8⟩]
  | .Make_instruction_L (.LOAD (16#12, .Regidx 15#5, .Regidx 16#5, false, 8)) => [⟨false, s.reg 15#5 + 16#64, 8⟩]
  | .Make_instruction_L (.LOAD (24#12, .Regidx 15#5, .Regidx 17#5, false, 8)) => [⟨false, s.reg 15#5 + 24#64, 8⟩]
  | .Make_instruction_S (.STORE (16#12, .Regidx 16#5, .Regidx 12#5, 8)) => [⟨true, s.reg 12#5 + 16#64, 8⟩]
  | .Make_instruction_S (.STORE (24#12, .Regidx 17#5, .Regidx 12#5, 8)) => [⟨true, s.reg 12#5 + 24#64, 8⟩]
  | _ => []

def targetAt (s : CPU) : instruction → Option Addr
  | .Make_instruction_J (.JALR (lo, .Regidx 1#5, .Regidx 1#5)) =>
      some (Sail.BitVec.update (s.reg 1#5 + lo.signExtend 64) 0 0#1)
  | _ => none

def isCall : instruction → Bool
  | .Make_instruction_J (.JALR (_, .Regidx 1#5, .Regidx 1#5)) => true
  | _ => false

def isRet : instruction → Bool
  | .Make_instruction_C (.C_JR (.Regidx 1#5)) => true
  | _ => false

def cpuStep (s : CPU) : instruction → CPU
  | .Make_instruction_C (.C_ADDI16SP 0x3d#6) =>
      cpuPut (cpuAdvance s 2) 2#5 (s.reg 2#5 + (0xfd0#12 : BitVec 12).signExtend 64)
  | .Make_instruction_C (.C_SDSP (4#6, .Regidx 1#5)) =>
      { cpuAdvance s 2 with mem := store64Mem s.mem (s.reg 2#5 + 32#64) (s.reg 1#5) }
  | .Make_instruction_C (.C_SDSP (0#6, .Regidx 10#5)) =>
      { cpuAdvance s 2 with mem := store64Mem s.mem (s.reg 2#5) (s.reg 10#5) }
  | .Make_instruction_C (.C_SDSP (1#6, .Regidx 12#5)) =>
      { cpuAdvance s 2 with mem := store64Mem s.mem (s.reg 2#5 + 8#64) (s.reg 12#5) }
  | .Make_instruction_C (.C_MV (.Regidx 10#5, .Regidx 11#5)) =>
      cpuPut (cpuAdvance s 2) 10#5 (s.reg 11#5)
  | .Make_instruction_C (.C_ADDI4SPN (.Cregidx 3#3, 4#8)) =>
      cpuPut (cpuAdvance s 2) 11#5 (s.reg 2#5 + 16#64)
  | .Make_instruction_U (.UTYPE (hi, .Regidx 1#5, .AUIPC)) =>
      cpuPut (cpuAdvance s 4) 1#5 (s.pc + (hi +++ 0#12).signExtend 64)
  | .Make_instruction_J (.JALR (lo, .Regidx 1#5, .Regidx 1#5)) =>
      cpuPut { s with pc := Sail.BitVec.update (s.reg 1#5 + lo.signExtend 64) 0 0#1 } 1#5 (cpuAdvance s 4).pc
  | .Make_instruction_C (.C_BNEZ (8#8, .Cregidx 2#3)) =>
      if s.reg 10#5 ≠ 0#64 then { s with pc := s.pc + 16#64 } else cpuAdvance s 2
  | .Make_instruction_C (.C_LDSP (0#6, .Regidx 10#5)) =>
      cpuPut (cpuAdvance s 2) 10#5 (read64Mem s.mem (s.reg 2#5))
  | .Make_instruction_C (.C_LDSP (1#6, .Regidx 12#5)) =>
      cpuPut (cpuAdvance s 2) 12#5 (read64Mem s.mem (s.reg 2#5 + 8#64))
  | .Make_instruction_C (.C_LDSP (4#6, .Regidx 1#5)) =>
      cpuPut (cpuAdvance s 2) 1#5 (read64Mem s.mem (s.reg 2#5 + 32#64))
  | .Make_instruction_C (.C_ADDI16SP 3#6) =>
      cpuPut (cpuAdvance s 2) 2#5 (s.reg 2#5 + (0x030#12 : BitVec 12).signExtend 64)
  | .Make_instruction_C (.C_JR (.Regidx 1#5)) =>
      { s with pc := s.reg 1#5 &&& ~~~(1 : Addr) }
  | .Make_instruction_C (.C_LD (0#5, .Cregidx 2#3, .Cregidx 4#3)) =>
      cpuPut (cpuAdvance s 2) 12#5 (read64Mem s.mem (s.reg 10#5))
  | .Make_instruction_S (.SHIFTIOP (shamt, .Regidx 12#5, .Regidx 13#5, .SRLI)) =>
      cpuPut (cpuAdvance s 4) 13#5 (s.reg 12#5 >>> shamt.toNat)
  | .Make_instruction_C (.C_BNEZ (5#8, .Cregidx 5#3)) =>
      if s.reg 13#5 ≠ 0#64 then { s with pc := s.pc + 10#64 } else cpuAdvance s 2
  | .Make_instruction_C (.C_SLLI (shamt, .Regidx 12#5)) =>
      cpuPut (cpuAdvance s 2) 12#5 (s.reg 12#5 <<< shamt.toNat)
  | .Make_instruction_C (.C_SD (0#5, .Cregidx 3#3, .Cregidx 4#3)) =>
      { cpuAdvance s 2 with mem := store64Mem s.mem (s.reg 11#5) (s.reg 12#5) }
  | .Make_instruction_C (.C_LI (0#6, .Regidx 10#5)) =>
      cpuPut (cpuAdvance s 2) 10#5 0#64
  | .Make_instruction_C (.C_LI (4#6, .Regidx 10#5)) =>
      cpuPut (cpuAdvance s 2) 10#5 4#64
  | .Make_instruction_C (.C_LD (0#5, .Cregidx 3#3, .Cregidx 6#3)) =>
      cpuPut (cpuAdvance s 2) 14#5 (read64Mem s.mem (s.reg 11#5))
  | .Make_instruction_C (.C_LD (6#5, .Cregidx 2#3, .Cregidx 7#3)) =>
      cpuPut (cpuAdvance s 2) 15#5 (read64Mem s.mem (s.reg 10#5 + 48#64))
  | .Make_instruction_B (.BTYPE (64#13, .Regidx 15#5, .Regidx 14#5, .BGEU)) =>
      if (s.reg 15#5).toNat ≤ (s.reg 14#5).toNat then { s with pc := s.pc + 64#64 } else cpuAdvance s 4
  | .Make_instruction_B (.BTYPE (66#13, .Regidx 15#5, .Regidx 14#5, .BGEU)) =>
      if (s.reg 15#5).toNat ≤ (s.reg 14#5).toNat then { s with pc := s.pc + 66#64 } else cpuAdvance s 4
  | .Make_instruction_R (.RTYPE (.Regidx 14#5, .Regidx 15#5, .Regidx 16#5, .SUB)) =>
      cpuPut (cpuAdvance s 4) 16#5 (s.reg 15#5 - s.reg 14#5)
  | .Make_instruction_C (.C_LUI (2#6, .Regidx 13#5)) =>
      cpuPut (cpuAdvance s 2) 13#5 0x2000#64
  | .Make_instruction_I (.ITYPE (0x040#12, .Regidx 0#5, .Regidx 13#5, .ADDI)) =>
      cpuPut (cpuAdvance s 4) 13#5 (s.reg 0#5 + 0x40#64)
  | .Make_instruction_B (.BTYPE (54#13, .Regidx 16#5, .Regidx 13#5, .BLTU)) =>
      if (s.reg 13#5).toNat < (s.reg 16#5).toNat then { s with pc := s.pc + 54#64 } else cpuAdvance s 4
  | .Make_instruction_C (.C_ADDI (0x3f#6, .Regidx 13#5)) =>
      cpuPut (cpuAdvance s 2) 13#5 (s.reg 13#5 + 0xffffffffffffffff#64)
  | .Make_instruction_I (.ITYPE (0x03f#12, .Regidx 0#5, .Regidx 13#5, .ADDI)) =>
      cpuPut (cpuAdvance s 4) 13#5 (s.reg 0#5 + 0x3f#64)
  | .Make_instruction_C (.C_AND (.Cregidx 6#3, .Cregidx 5#3)) =>
      cpuPut (cpuAdvance s 2) 14#5 (s.reg 14#5 &&& s.reg 13#5)
  | .Make_instruction_I (.ITYPE (0x0b8#12, .Regidx 10#5, .Regidx 15#5, .ADDI)) =>
      cpuPut (cpuAdvance s 4) 15#5 (s.reg 10#5 + 0xb8#64)
  | .Make_instruction_C (.C_SLLI (5#6, .Regidx 14#5)) =>
      cpuPut (cpuAdvance s 2) 14#5 (s.reg 14#5 <<< 5)
  | .Make_instruction_C (.C_ADD (.Regidx 15#5, .Regidx 14#5)) =>
      cpuPut (cpuAdvance s 2) 15#5 (s.reg 15#5 + s.reg 14#5)
  | .Make_instruction_L (.LOAD (0#12, .Regidx 15#5, .Regidx 16#5, false, 8)) =>
      cpuPut (cpuAdvance s 4) 16#5 (read64Mem s.mem (s.reg 15#5))
  | .Make_instruction_L (.LOAD (8#12, .Regidx 15#5, .Regidx 17#5, false, 8)) =>
      cpuPut (cpuAdvance s 4) 17#5 (read64Mem s.mem (s.reg 15#5 + 8#64))
  | .Make_instruction_S (.STORE (0#12, .Regidx 16#5, .Regidx 12#5, 8)) =>
      { cpuAdvance s 4 with mem := store64Mem s.mem (s.reg 12#5) (s.reg 16#5) }
  | .Make_instruction_S (.STORE (8#12, .Regidx 17#5, .Regidx 12#5, 8)) =>
      { cpuAdvance s 4 with mem := store64Mem s.mem (s.reg 12#5 + 8#64) (s.reg 17#5) }
  | .Make_instruction_L (.LOAD (16#12, .Regidx 15#5, .Regidx 16#5, false, 8)) =>
      cpuPut (cpuAdvance s 4) 16#5 (read64Mem s.mem (s.reg 15#5 + 16#64))
  | .Make_instruction_L (.LOAD (24#12, .Regidx 15#5, .Regidx 17#5, false, 8)) =>
      cpuPut (cpuAdvance s 4) 17#5 (read64Mem s.mem (s.reg 15#5 + 24#64))
  | .Make_instruction_S (.STORE (16#12, .Regidx 16#5, .Regidx 12#5, 8)) =>
      { cpuAdvance s 4 with mem := store64Mem s.mem (s.reg 12#5 + 16#64) (s.reg 16#5) }
  | .Make_instruction_S (.STORE (24#12, .Regidx 17#5, .Regidx 12#5, 8)) =>
      { cpuAdvance s 4 with mem := store64Mem s.mem (s.reg 12#5 + 24#64) (s.reg 17#5) }
  | .Make_instruction_C (.C_LI (2#6, .Regidx 10#5)) =>
      cpuPut (cpuAdvance s 2) 10#5 2#64
  | _ => s

private theorem cpuStep_inst00 (s : CPU) :
    cpuStep s inst00 = cpuPut (cpuAdvance s 2) 2#5 (s.reg 2#5 + (0xfd0#12 : BitVec 12).signExtend 64) := rfl
private theorem cpuStep_inst02 (s : CPU) :
    cpuStep s inst02 = { cpuAdvance s 2 with mem := store64Mem s.mem (s.reg 2#5 + 32#64) (s.reg 1#5) } := rfl
private theorem cpuStep_inst04 (s : CPU) :
    cpuStep s inst04 = { cpuAdvance s 2 with mem := store64Mem s.mem (s.reg 2#5) (s.reg 10#5) } := rfl
private theorem cpuStep_inst06 (s : CPU) :
    cpuStep s inst06 = { cpuAdvance s 2 with mem := store64Mem s.mem (s.reg 2#5 + 8#64) (s.reg 12#5) } := rfl
private theorem cpuStep_inst08 (s : CPU) :
    cpuStep s inst08 = cpuPut (cpuAdvance s 2) 10#5 (s.reg 11#5) := rfl
private theorem cpuStep_inst0a (s : CPU) :
    cpuStep s inst0a = cpuPut (cpuAdvance s 2) 11#5 (s.reg 2#5 + 16#64) := rfl
private theorem cpuStep_instAuipc (hi : BitVec 20) (s : CPU) :
    cpuStep s (instAuipc hi) = cpuPut (cpuAdvance s 4) 1#5 (s.pc + (hi +++ 0#12).signExtend 64) := rfl
private theorem cpuStep_instJalr (lo : BitVec 12) (s : CPU) :
    cpuStep s (instJalr lo) =
      cpuPut { s with pc := Sail.BitVec.update (s.reg 1#5 + lo.signExtend 64) 0 0#1 } 1#5 (cpuAdvance s 4).pc := rfl
private theorem cpuStep_inst14 (s : CPU) :
    cpuStep s inst14 = if s.reg 10#5 ≠ 0#64 then { s with pc := s.pc + 16#64 } else cpuAdvance s 2 := rfl
private theorem cpuStep_inst16 (s : CPU) :
    cpuStep s inst16 = cpuPut (cpuAdvance s 2) 10#5 (read64Mem s.mem (s.reg 2#5)) := rfl
private theorem cpuStep_inst1a (s : CPU) :
    cpuStep s inst1a = cpuPut (cpuAdvance s 2) 12#5 (read64Mem s.mem (s.reg 2#5 + 8#64)) := rfl
private theorem cpuStep_inst24 (s : CPU) :
    cpuStep s inst24 = cpuPut (cpuAdvance s 2) 1#5 (read64Mem s.mem (s.reg 2#5 + 32#64)) := rfl
private theorem cpuStep_inst26 (s : CPU) :
    cpuStep s inst26 = cpuPut (cpuAdvance s 2) 2#5 (s.reg 2#5 + (0x030#12 : BitVec 12).signExtend 64) := rfl
private theorem cpuStep_inst28 (s : CPU) :
    cpuStep s inst28 = { s with pc := s.reg 1#5 &&& ~~~(1 : Addr) } := rfl

def mkEvent (s : CPU) (i : instruction) : Event :=
  ⟨s.pc, s.reg 2#5, dataAccessesAt s i, targetAt s i⟩

-- Use Contract.calls and Contract.dataBytes directly (avoiding shadowing)

inductive SailDWalk (canRead : Addr → Nat → Bool) :
    Nat → SailMachine → CPU → SailMachine → CPU → List Event → Prop
  | done {m m' : SailMachine} {s s' : CPU} {i : instruction} :
      isRet i = true →
      stepScalar.run m = .ok (some i) m' →
      s' = cpuStep s i →
      StateAgrees canRead m' s' →
      SailDWalk canRead 0 m s m' s' [mkEvent s i]
  | ret {d : Nat} {m m1 m' : SailMachine} {s s1 s' : CPU} {i : instruction} {evs : List Event} :
      isRet i = true →
      stepScalar.run m = .ok (some i) m1 →
      s1 = cpuStep s i →
      StateAgrees canRead m1 s1 →
      SailDWalk canRead d m1 s1 m' s' evs →
      SailDWalk canRead (d + 1) m s m' s' (mkEvent s i :: evs)
  | call {d : Nat} {m m1 m' : SailMachine} {s s1 s' : CPU} {i : instruction} {evs : List Event} :
      isCall i = true →
      stepScalar.run m = .ok (some i) m1 →
      s1 = cpuStep s i →
      StateAgrees canRead m1 s1 →
      SailDWalk canRead (d + 1) m1 s1 m' s' evs →
      SailDWalk canRead d m s m' s' (mkEvent s i :: evs)
  | step {d : Nat} {m m1 m' : SailMachine} {s s1 s' : CPU} {i : instruction} {evs : List Event} :
      isCall i = false →
      isRet i = false →
      stepScalar.run m = .ok (some i) m1 →
      s1 = cpuStep s i →
      StateAgrees canRead m1 s1 →
      SailDWalk canRead d m1 s1 m' s' evs →
      SailDWalk canRead d m s m' s' (mkEvent s i :: evs)

private theorem SailDWalk.unique {canRead : Addr → Nat → Bool} {d : Nat}
    {m m₁' m₂' : SailMachine} {s s₁' s₂' : CPU} {evs₁ evs₂ : List Event}
    (w₁ : SailDWalk canRead d m s m₁' s₁' evs₁)
    (w₂ : SailDWalk canRead d m s m₂' s₂' evs₂) :
    m₁' = m₂' ∧ s₁' = s₂' ∧ evs₁ = evs₂ := by
  induction w₁ generalizing m₂' s₂' evs₂ with
  | done hRet₁ hRun₁ hCpu₁ _ =>
    cases w₂ with
    | done _ hRun₂ hCpu₂ _ =>
      rw [hRun₁] at hRun₂
      obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      obtain rfl := (EStateM.Result.ok.inj hRun₂).2
      subst hCpu₁; subst hCpu₂; exact ⟨rfl, rfl, rfl⟩
    | call hCall₂ hRun₂ _ _ _ =>
      rw [hRun₁] at hRun₂
      obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      simp [isRet] at hRet₁; split at hRet₁ <;> cases hRet₁ <;> simp [isCall] at hCall₂
    | step _ hRet₂ hRun₂ _ _ _ =>
      rw [hRun₁] at hRun₂
      obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      rw [hRet₁] at hRet₂; cases hRet₂
  | ret hRet₁ hRun₁ hCpu₁ _ rest₁ ih =>
    cases w₂ with
    | ret _ hRun₂ hCpu₂ _ rest₂ =>
      rw [hRun₁] at hRun₂
      obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      obtain rfl := (EStateM.Result.ok.inj hRun₂).2
      subst hCpu₁; subst hCpu₂
      obtain ⟨hm, hs, hevs⟩ := ih rest₂
      exact ⟨hm, hs, congrArg (_ :: ·) hevs⟩
    | call hCall₂ hRun₂ _ _ _ =>
      rw [hRun₁] at hRun₂
      obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      simp [isRet] at hRet₁; split at hRet₁ <;> cases hRet₁ <;> simp [isCall] at hCall₂
    | step _ hRet₂ hRun₂ _ _ _ =>
      rw [hRun₁] at hRun₂
      obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      rw [hRet₁] at hRet₂; cases hRet₂
  | call hCall₁ hRun₁ hCpu₁ _ rest₁ ih =>
    cases w₂ with
    | done hRet₂ hRun₂ _ _ =>
      rw [hRun₁] at hRun₂
      obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      simp [isRet] at hRet₂; split at hRet₂ <;> cases hRet₂ <;> simp [isCall] at hCall₁
    | ret hRet₂ hRun₂ _ _ _ =>
      rw [hRun₁] at hRun₂
      obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      simp [isRet] at hRet₂; split at hRet₂ <;> cases hRet₂ <;> simp [isCall] at hCall₁
    | call _ hRun₂ hCpu₂ _ rest₂ =>
      rw [hRun₁] at hRun₂
      obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      obtain rfl := (EStateM.Result.ok.inj hRun₂).2
      subst hCpu₁; subst hCpu₂
      obtain ⟨hm, hs, hevs⟩ := ih rest₂
      exact ⟨hm, hs, congrArg (_ :: ·) hevs⟩
    | step hNot₂ _ hRun₂ _ _ _ =>
      rw [hRun₁] at hRun₂
      obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      rw [hCall₁] at hNot₂; cases hNot₂
  | step hNot₁ hRet₁ hRun₁ hCpu₁ _ rest₁ ih =>
    cases w₂ with
    | done hRet₂ hRun₂ _ _ =>
      rw [hRun₁] at hRun₂
      obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      rw [hRet₂] at hRet₁; cases hRet₁
    | ret hRet₂ hRun₂ _ _ _ =>
      rw [hRun₁] at hRun₂
      obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      rw [hRet₂] at hRet₁; cases hRet₁
    | call hCall₂ hRun₂ _ _ _ =>
      rw [hRun₁] at hRun₂
      obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      rw [hCall₂] at hNot₁; cases hNot₁
    | step _ _ hRun₂ hCpu₂ _ rest₂ =>
      rw [hRun₁] at hRun₂
      obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      obtain rfl := (EStateM.Result.ok.inj hRun₂).2
      subst hCpu₁; subst hCpu₂
      obtain ⟨hm, hs, hevs⟩ := ih rest₂
      exact ⟨hm, hs, congrArg (_ :: ·) hevs⟩

def HasCalleePreset (e : Env) (p : Preset) : Prop :=
  e.textBytes = bytes0.size ∧
  e.entryOffset = 0 ∧
  e.board = ScalarBoard e.sail ∧
  e.view = StateAgrees e.canRead e.sail e.cpu ∧
  e.imageRead = (∀ q, image e q → e.canRead q 1 = true) ∧
  (∀ a, e.canRead a 1 = true → RAMWindow a 1) ∧
  e.execRun = SailDWalk e.canRead 0 ∧
  relocations0 = [
    ⟨0xc, "lantern_compute_start_slot_at_epoch", "R_RISCV_CALL_PLT"⟩,
    ⟨0x14, ".local+0x24", "R_RISCV_RVC_JUMP"⟩,
    ⟨0x1c, "lantern_get_block_root_at_slot", "R_RISCV_CALL_PLT"⟩
  ] ∧
  ∃ c1Base c2Base : Addr, ∃ hi1 hi2 : BitVec 20, ∃ lo1 lo2 : BitVec 12,
    e.calleeName c1Base = "lantern_compute_start_slot_at_epoch" ∧
    (e.base + 12#64 + (hi1.signExtend 64 <<< 12)) + lo1.signExtend 64 = c1Base ∧
    e.calleeName c2Base = "lantern_get_block_root_at_slot" ∧
    (e.base + 28#64 + (hi2.signExtend 64 <<< 12)) + lo2.signExtend 64 = c2Base ∧
    e.placed = (RAMWindow e.base fetchTextBytes ∧ e.base.toNat % 4 = 0 ∧
      e.canRead (e.base + 42#64) 1 = true ∧ e.canRead (e.base + 43#64) 1 = true ∧
      ∀ i < bytes0.size, e.cpu.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi1 lo1 hi2 lo2 i) ∧
    (∃ c1v ∈ Lantern.Models.RISCV64.lantern_compute_start_slot_at_epoch.variants, c1v.preset = p) ∧
    RAMWindow c1Base (Lantern.Proofs.RISCV64.lantern_compute_start_slot_at_epoch.presetBytes p).size ∧
    c1Base.toNat % 4 = 0 ∧
    (∀ i < (Lantern.Proofs.RISCV64.lantern_compute_start_slot_at_epoch.presetBytes p).size,
      e.cpu.mem (c1Base + BitVec.ofNat 64 i) =
        Lantern.Proofs.RISCV64.lantern_compute_start_slot_at_epoch.linkedByte p i) ∧
    (∀ q, Within c1Base.toNat (Lantern.Proofs.RISCV64.lantern_compute_start_slot_at_epoch.presetBytes p).size q →
      e.canRead q 1 = true ∧ ¬stack e q ∧ ¬image e q ∧ ¬e.canWrite q 1 = true) ∧
    Lantern.RISCV64.lantern_get_block_root_at_slot.CodePlaced p c2Base e.cpu.mem ∧
    (∀ q, Within c2Base.toNat (Lantern.RISCV64.lantern_get_block_root_at_slot.fetchTextBytes p) q →
      e.canRead q 1 = true ∧ ¬stack e q ∧ ¬image e q ∧ ¬e.canWrite q 1 = true)

def fixEnv (e : Env) : Prop :=
  ∃ p : Preset, HasCalleePreset e p

def machine : Lantern.Contract.Machine Args :=
  let base := Lantern.Proofs.RISCV64.Contract.machine spec argsList fixEnv
  { base with admissible := fun e m a => base.admissible e m a ∧ HasCalleePreset e a.preset }

/-! ## Word Arithmetic & Symbolic Decode Proofs -/

private theorem or_add_of_lt {a b k : Nat} (hb : b < 2 ^ k) :
    (a * 2 ^ k) ||| b = a * 2 ^ k + b := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or]
  have hmul : a * 2 ^ k = a <<< k := (Nat.shiftLeft_eq a k).symm
  rw [hmul, Nat.shiftLeft_add_eq_or_of_lt hb, Nat.testBit_or]

private theorem auipcWord_toNat (hi20 : BitVec 20) :
    (auipcWord hi20).toNat = hi20.toNat * 4096 + 0x97 := by
  have h1 : (auipcWord hi20).toNat = (hi20.setWidth 32 <<< 12).toNat ||| 0x97 := rfl
  have h2 : (hi20.setWidth 32 <<< 12).toNat = hi20.toNat * 4096 := by
    have hlt : hi20.toNat < 2 ^ 20 := hi20.isLt
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
    rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  rw [h1, h2]
  simpa using or_add_of_lt (a := hi20.toNat) (b := 0x97) (k := 12) (by omega)

private theorem jalrWord_toNat (lo12 : BitVec 12) :
    (jalrWord lo12).toNat = lo12.toNat * 1048576 + 0x80e7 := by
  have hdisj : (jalrWord lo12).toNat = (lo12.signExtend 32 <<< 20).toNat ||| 0x80e7 := rfl
  have hsh : (lo12.signExtend 32 <<< 20).toNat = lo12.toNat * 1048576 := by
    have hlt : lo12.toNat < 4096 := lo12.isLt
    rw [BitVec.toNat_shiftLeft]
    have hse0 : BitVec.setWidth 12 (lo12.signExtend 32) = lo12 := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have h32 : i < 32 := by omega
      simp [hi, h32, BitVec.getElem_signExtend]
    have hse : (lo12.signExtend 32).toNat % 4096 = lo12.toNat := by
      simpa [BitVec.toNat_setWidth] using congrArg BitVec.toNat hse0
    have hpow : (2 ^ 32 : Nat) = 4096 * 2 ^ 20 := by decide
    have hmod : (lo12.signExtend 32).toNat * 2 ^ 20 % 2 ^ 32 = lo12.toNat * 2 ^ 20 := by
      calc (lo12.signExtend 32).toNat * 2 ^ 20 % 2 ^ 32
          = ((lo12.signExtend 32).toNat * 2 ^ 20) % (4096 * 2 ^ 20) := by rw [hpow]
        _ = ((lo12.signExtend 32).toNat % 4096) * 2 ^ 20 := by rw [Nat.mul_mod_mul_right]
        _ = lo12.toNat * 2 ^ 20 := by rw [hse]
    simpa [Nat.shiftLeft_eq] using hmod
  rw [hdisj, hsh]
  simpa using or_add_of_lt (a := lo12.toNat) (b := 0x80e7) (k := 20) (by omega)

private theorem auipc_extract_lt12 (hi20 : BitVec 20) (hi lo : Nat) (hlo : lo ≤ hi) (h : hi < 12) :
    Sail.BitVec.extractLsb (auipcWord hi20) hi lo =
      BitVec.ofNat (hi - lo + 1) (0x97 >>> lo) := by
  apply BitVec.eq_of_toNat_eq
  simp only [Sail.BitVec.extractLsb, BitVec.extractLsb, BitVec.extractLsb',
    BitVec.toNat_ofNat, auipcWord_toNat]
  have h1 : (hi20.toNat * 4096 + 0x97) >>> lo =
      hi20.toNat * 2 ^ (12 - lo) + (0x97 >>> lo) := by
    have h4096 : (4096 : Nat) = 2 ^ (12 - lo) * 2 ^ lo := by
      rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
    rw [h4096, ← Nat.mul_assoc, Nat.shiftRight_eq_div_pow, Nat.add_comm (hi20.toNat * 2 ^ (12 - lo) * 2 ^ lo),
      Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.shiftRight_eq_div_pow, Nat.add_comm]
  rw [h1]
  have hdiv : 2 ^ (hi - lo + 1) ∣ 2 ^ (12 - lo) := Nat.pow_dvd_pow 2 (by omega)
  rcases hdiv with ⟨q, hq⟩
  rw [hq, show hi20.toNat * (2 ^ (hi - lo + 1) * q) = 2 ^ (hi - lo + 1) * (hi20.toNat * q) by
    rw [Nat.mul_left_comm]]
  rw [Nat.mul_add_mod_self_left]

private theorem auipc_extract_31_12 (hi20 : BitVec 20) :
    Sail.BitVec.extractLsb (auipcWord hi20) 31 12 = hi20 := by
  apply BitVec.eq_of_toNat_eq
  simp only [Sail.BitVec.extractLsb, BitVec.extractLsb, BitVec.extractLsb',
    BitVec.toNat_ofNat, auipcWord_toNat]
  rw [Nat.shiftRight_eq_div_pow]
  have hlt : hi20.toNat < 2 ^ 20 := hi20.isLt
  have : (hi20.toNat * 4096 + 0x97) / 2 ^ 12 = hi20.toNat := by omega
  rw [this, Nat.mod_eq_of_lt hlt]

private theorem jalr_extract_lt20 (lo12 : BitVec 12) (hi lo : Nat) (hlo : lo ≤ hi) (h : hi < 20) :
    Sail.BitVec.extractLsb (jalrWord lo12) hi lo =
      BitVec.ofNat (hi - lo + 1) (0x80e7 >>> lo) := by
  apply BitVec.eq_of_toNat_eq
  simp only [Sail.BitVec.extractLsb, BitVec.extractLsb, BitVec.extractLsb',
    BitVec.toNat_ofNat, jalrWord_toNat]
  have h1 : (lo12.toNat * 1048576 + 0x80e7) >>> lo =
      lo12.toNat * 2 ^ (20 - lo) + (0x80e7 >>> lo) := by
    have hpow : (1048576 : Nat) = 2 ^ (20 - lo) * 2 ^ lo := by
      rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
    rw [hpow, ← Nat.mul_assoc, Nat.shiftRight_eq_div_pow, Nat.add_comm (lo12.toNat * 2 ^ (20 - lo) * 2 ^ lo),
      Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.shiftRight_eq_div_pow, Nat.add_comm]
  rw [h1]
  have hdiv : 2 ^ (hi - lo + 1) ∣ 2 ^ (20 - lo) := Nat.pow_dvd_pow 2 (by omega)
  rcases hdiv with ⟨q, hq⟩
  rw [hq, show lo12.toNat * (2 ^ (hi - lo + 1) * q) = 2 ^ (hi - lo + 1) * (lo12.toNat * q) by
    rw [Nat.mul_left_comm]]
  rw [Nat.mul_add_mod_self_left]

private theorem jalr_extract_31_20 (lo12 : BitVec 12) :
    Sail.BitVec.extractLsb (jalrWord lo12) 31 20 = lo12 := by
  apply BitVec.eq_of_toNat_eq
  simp only [Sail.BitVec.extractLsb, BitVec.extractLsb, BitVec.extractLsb',
    BitVec.toNat_ofNat, jalrWord_toNat]
  rw [Nat.shiftRight_eq_div_pow]
  have hlt : lo12.toNat < 2 ^ 12 := lo12.isLt
  have : (lo12.toNat * 1048576 + 0x80e7) / 2 ^ 20 = lo12.toNat := by omega
  rw [this, Nat.mod_eq_of_lt hlt]

private theorem auipc_ne_11_0 (hi20 : BitVec 20) :
    (Sail.BitVec.extractLsb (auipcWord hi20) 11 0 == 0x017#12) = false := by
  rw [auipc_extract_lt12 hi20 11 0 (by omega) (by omega)]; rfl

private theorem auipc_ne_24595 (hi20 : BitVec 20) :
    (Sail.BitVec.extractLsb (auipcWord hi20) 14 0 == 24595#15) = false := by
  apply Bool.eq_false_iff.mpr; intro heq
  have h := congrArg (fun x => x.toNat % 4096) (beq_iff_eq.mp heq)
  simp only [Sail.BitVec.extractLsb, BitVec.extractLsb, BitVec.extractLsb',
    BitVec.toNat_ofNat, auipcWord_toNat] at h
  have h1 : 24595 % 2 ^ (14 - 0 + 1) % 4096 = 19 := by decide
  have h2 : (hi20.toNat * 4096 + 0x97) >>> 0 % 2 ^ (14 - 0 + 1) % 4096 = 0x97 := by
    have : 2 ^ (14 - 0 + 1) = 4096 * 8 := by decide
    rw [Nat.shiftRight_zero, this, Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right 4096 8)]
    omega
  rw [h1, h2] at h; omega

private theorem auipc_ne_32 (hi20 : BitVec 20) :
    (auipcWord hi20 == 0x0100000F#32) = false := by
  apply Bool.eq_false_iff.mpr; intro heq
  have h := congrArg (fun x => x.toNat % 4096) (beq_iff_eq.mp heq)
  have h0 : (0x0100000F#32 : BitVec 32).toNat % 4096 = 0xF := rfl
  rw [auipcWord_toNat, h0] at h; omega

private theorem auipc_ne_ntl (hi20 : BitVec 20) :
    (Sail.BitVec.extractLsb (auipcWord hi20) 19 0 == 0x00033#20) = false := by
  apply Bool.eq_false_iff.mpr; intro heq
  have h := congrArg (fun x => x.toNat % 4096) (beq_iff_eq.mp heq)
  simp only [Sail.BitVec.extractLsb, BitVec.extractLsb, BitVec.extractLsb',
    BitVec.toNat_ofNat, auipcWord_toNat] at h
  have h0 : 0x00033 % 2 ^ (19 - 0 + 1) % 4096 = 0x33 := by decide
  have h1 : (hi20.toNat * 4096 + 0x97) >>> 0 % 2 ^ (19 - 0 + 1) % 4096 = 0x97 := by
    have : 2 ^ (19 - 0 + 1) = 4096 * 256 := by decide
    rw [Nat.shiftRight_zero, this, Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right 4096 256)]
    omega
  rw [h0, h1] at h; omega

private theorem auipc_reg1 (hi20 : BitVec 20) :
    Sail.BitVec.extractLsb (auipcWord hi20) 11 7 = 1#5 := by
  rw [auipc_extract_lt12 hi20 11 7 (by omega) (by omega)]; rfl

private theorem auipc_op (hi20 : BitVec 20) :
    Sail.BitVec.extractLsb (auipcWord hi20) 6 0 = 0b0010111#7 := by
  rw [auipc_extract_lt12 hi20 6 0 (by omega) (by omega)]; rfl

private theorem jalr_ne_pause (lo12 : BitVec 12) :
    (jalrWord lo12 == 0x0100000F#32) = false := by
  apply Bool.eq_false_iff.mpr; intro heq
  have h := congrArg (fun x => x.toNat % 1048576) (beq_iff_eq.mp heq)
  have h0 : (0x0100000F#32 : BitVec 32).toNat % 1048576 = 0xF := rfl
  rw [jalrWord_toNat, h0] at h; omega

private theorem jalr_ne_lpad (lo12 : BitVec 12) :
    (Sail.BitVec.extractLsb (jalrWord lo12) 11 0 == 0x017#12) = false := by
  rw [jalr_extract_lt20 lo12 11 0 (by omega) (by omega)]; rfl

private theorem jalr_ne_24595 (lo12 : BitVec 12) :
    (Sail.BitVec.extractLsb (jalrWord lo12) 14 0 == 24595#15) = false := by
  rw [jalr_extract_lt20 lo12 14 0 (by omega) (by omega)]; rfl

private theorem jalr_ne_19_0 (lo12 : BitVec 12) :
    (Sail.BitVec.extractLsb (jalrWord lo12) 19 0 == 0x00033#20) = false := by
  rw [jalr_extract_lt20 lo12 19 0 (by omega) (by omega)]; rfl

private theorem jalr_rs1 (lo12 : BitVec 12) :
    Sail.BitVec.extractLsb (jalrWord lo12) 19 15 = 1#5 := by
  rw [jalr_extract_lt20 lo12 19 15 (by omega) (by omega)]; rfl

private theorem jalr_funct3 (lo12 : BitVec 12) :
    Sail.BitVec.extractLsb (jalrWord lo12) 14 12 = 0#3 := by
  rw [jalr_extract_lt20 lo12 14 12 (by omega) (by omega)]; rfl

private theorem jalr_rd (lo12 : BitVec 12) :
    Sail.BitVec.extractLsb (jalrWord lo12) 11 7 = 1#5 := by
  rw [jalr_extract_lt20 lo12 11 7 (by omega) (by omega)]; rfl

private theorem jalr_op (lo12 : BitVec 12) :
    Sail.BitVec.extractLsb (jalrWord lo12) 6 0 = 0x67#7 := by
  rw [jalr_extract_lt20 lo12 6 0 (by omega) (by omega)]; rfl

private theorem dec00 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x7179#16).run m = .ok inst00 m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,
    show ∀ r q : BitVec 5, ((.Regidx r : regidx) != .Regidx q) = (r != q) from fun _ _ => rfl,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

private theorem dec02 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0xf006#16).run m = .ok inst02 m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

private theorem dec04 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0xe02a#16).run m = .ok inst04 m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

private theorem dec06 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0xe432#16).run m = .ok inst06 m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

private theorem dec08 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x852e#16).run m = .ok inst08 m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok,
    show zreg = .Regidx 0#5 from rfl,
    show ∀ r q : BitVec 5, ((.Regidx r : regidx) != .Regidx q) = (r != q) from fun _ _ => rfl,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

private theorem dec0a (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x080c#16).run m = .ok inst0a m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem decAuipc (m : SailMachine) (b : ScalarBoard m) (hi20 : BitVec 20) :
    (ext_decode (auipcWord hi20)).run m = .ok (instAuipc hi20) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure,
    run_pause_ok, run_zicfilp_off m b.bare, run_encdec_reg_ok,
    show ∀ st, (encdec_uop_backwards 23#7).run st = .ok .AUIPC st from fun _ => rfl,
    auipc_ne_24595, auipc_ne_ntl, auipc_ne_32, auipc_ne_11_0,
    auipc_reg1, auipc_op, auipc_extract_31_12,
    Bool.and_false, ite_false, ite_true]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem decJalr (m : SailMachine) (b : ScalarBoard m) (lo12 : BitVec 12) :
    (ext_decode (jalrWord lo12)).run m = .ok (instJalr lo12) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure,
    run_pause_ok, run_zicfilp_off m b.bare, run_encdec_reg_ok,
    jalr_ne_24595, jalr_ne_19_0, jalr_ne_pause, jalr_ne_lpad,
    jalr_rs1, jalr_funct3, jalr_rd, jalr_op, jalr_extract_31_20,
    Bool.and_false, ite_false, ite_true]

private theorem dec14 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0xe901#16).run m = .ok inst14 m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

private theorem dec16 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x6502#16).run m = .ok inst16 m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok,
    show zreg = .Regidx 0#5 from rfl,
    show ∀ r q : BitVec 5, ((.Regidx r : regidx) != .Regidx q) = (r != q) from fun _ _ => rfl,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

private theorem dec1a (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x6622#16).run m = .ok inst1a m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok,
    show zreg = .Regidx 0#5 from rfl,
    show ∀ r q : BitVec 5, ((.Regidx r : regidx) != .Regidx q) = (r != q) from fun _ _ => rfl,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

private theorem dec24 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x7082#16).run m = .ok inst24 m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok,
    show zreg = .Regidx 0#5 from rfl,
    show ∀ r q : BitVec 5, ((.Regidx r : regidx) != .Regidx q) = (r != q) from fun _ _ => rfl,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

private theorem dec26 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x6145#16).run m = .ok inst26 m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM,
    show ∀ r q : BitVec 5, ((.Regidx r : regidx) != .Regidx q) = (r != q) from fun _ _ => rfl,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

private theorem dec28 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x8082#16).run m = .ok inst28 m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok,
    show zreg = .Regidx 0#5 from rfl,
    show ∀ r q : BitVec 5, ((.Regidx r : regidx) != .Regidx q) = (r != q) from fun _ _ => rfl,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

/-! ## Shared Low-Level Helper Lemmas -/

private theorem getLsbD_bvAppend {n m : Nat} (x : BitVec n) (y : BitVec m) (k : Nat) :
    (x.append y).getLsbD k = if k < m then y.getLsbD k else x.getLsbD (k - m) :=
  BitVec.getLsbD_append

private theorem word32_bytes_roundtrip (w : BitVec 32) :
    (((w.extractLsb' 24 8).append (w.extractLsb' 16 8)).append
      (w.extractLsb' 8 8)).append (w.extractLsb' 0 8) = w := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [getLsbD_bvAppend, BitVec.getLsbD_extractLsb']
  have h : k < 8 ∨ (8 ≤ k ∧ k < 16) ∨ (16 ≤ k ∧ k < 24) ∨ (24 ≤ k ∧ k < 32) := by omega
  rcases h with h | h | h | h
  · simp [show k < 8 by omega]
  · simp [show ¬(k < 8) by omega, show k - 8 < 8 by omega, show 8 + (k - 8) = k by omega]
  · simp [show ¬(k < 8) by omega, show ¬(k - 8 < 8) by omega,
      show k - 8 - 8 < 8 by omega, show 16 + (k - 8 - 8) = k by omega]
  · simp [show ¬(k < 8) by omega, show ¬(k - 8 < 8) by omega,
      show ¬(k - 8 - 8 < 8) by omega, show k - 8 - 8 - 8 < 8 by omega,
      show 24 + (k - 8 - 8 - 8) = k by omega]

private theorem isRVC_of_low3 (b1 b0 : BitVec 8) (h : b0.toNat % 4 = 3) :
    isRVC (b1.append b0) = false := by
  have hextr : Sail.BitVec.extractLsb (b1.append b0) 1 0 = 3#2 := by
    apply BitVec.eq_of_toNat_eq
    change (BitVec.extractLsb' 0 2 (b1 ++ b0)).toNat = 3
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_zero,
      BitVec.toNat_append, Nat.shiftLeft_eq]
    have hlt : b0.toNat < 2 ^ 8 := b0.isLt
    rw [or_add_of_lt hlt]
    omega
  unfold isRVC
  rw [hextr]
  rfl

private theorem auipc_low_mod4 (hi20 : BitVec 20) :
    ((auipcWord hi20).extractLsb' 0 8).toNat % 4 = 3 := by
  simp [BitVec.extractLsb', BitVec.toNat_ofNat, auipcWord_toNat]
  omega

private theorem jalr_low_mod4 (lo12 : BitVec 12) :
    ((jalrWord lo12).extractLsb' 0 8).toNat % 4 = 3 := by
  simp [BitVec.extractLsb', BitVec.toNat_ofNat, jalrWord_toNat]
  omega

private theorem cpu_with_pc_mem (s : CPU) (p : Addr) :
    ({ s with pc := p } : CPU).mem = s.mem := rfl

private theorem read16_linked (s : CPU) (base : Addr) (hi1 : BitVec 20) (lo1 : BitVec 12)
    (hi2 : BitVec 20) (lo2 : BitVec 12)
    (off : Nat) (hoff : off + 2 ≤ bytes0.size)
    (hcode : ∀ i < bytes0.size, s.mem (base + BitVec.ofNat 64 i) = linkedByte hi1 lo1 hi2 lo2 i) :
    readValue s.mem (base + BitVec.ofNat 64 off) 2 =
      (linkedByte hi1 lo1 hi2 lo2 (off + 1)).append (linkedByte hi1 lo1 hi2 lo2 off) := by
  rw [readValue_two, read16Mem]
  have h0 := hcode off (by omega)
  have h1 := hcode (off + 1) (by omega)
  rw [BitVec.add_assoc, show (BitVec.ofNat 64 off + 1#64 : Addr) = BitVec.ofNat 64 (off + 1) from by
    rw [← BitVec.ofNat_add]]
  rw [h0, h1]

private theorem read32_linked (s : CPU) (base : Addr) (hi1 : BitVec 20) (lo1 : BitVec 12)
    (hi2 : BitVec 20) (lo2 : BitVec 12)
    (off : Nat) (hoff : off + 4 ≤ bytes0.size)
    (hcode : ∀ i < bytes0.size, s.mem (base + BitVec.ofNat 64 i) = linkedByte hi1 lo1 hi2 lo2 i) :
    readValue s.mem (base + BitVec.ofNat 64 off) 4 =
      (((linkedByte hi1 lo1 hi2 lo2 (off + 3)).append (linkedByte hi1 lo1 hi2 lo2 (off + 2))).append
        (linkedByte hi1 lo1 hi2 lo2 (off + 1))).append (linkedByte hi1 lo1 hi2 lo2 off) := by
  rw [readValue_four, read32Mem]
  have h0 := hcode off (by omega)
  have h1 := hcode (off + 1) (by omega)
  have h2 := hcode (off + 2) (by omega)
  have h3 := hcode (off + 3) (by omega)
  have ha1 : base + BitVec.ofNat 64 off + 1#64 = base + BitVec.ofNat 64 (off + 1) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have ha2 : base + BitVec.ofNat 64 off + 2#64 = base + BitVec.ofNat 64 (off + 2) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have ha3 : base + BitVec.ofNat 64 off + 3#64 = base + BitVec.ofNat 64 (off + 3) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [ha1, ha2, ha3, h0, h1, h2, h3]

private theorem canReadSpan_of {canRead : Addr → Nat → Bool} {a : Addr} :
    ∀ k, (∀ j < k, canRead (a + BitVec.ofNat 64 j) 1 = true) →
      canReadSpan canRead a k = true
  | 0, _ => rfl
  | k + 1, hb => by
    simp only [canReadSpan, Bool.and_eq_true]
    refine ⟨by simpa using hb 0 (by omega), canReadSpan_of k (fun j hj => ?_)⟩
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm 1 j]
    exact hb (j + 1) (by omega)

private theorem sail_update_even (target : Addr) (h : target.toNat % 2 = 0) :
    Sail.BitVec.update target 0 0#1 = target := by
  have h0 : target[0] = false := by
    rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]; simp [h]
  apply BitVec.eq_of_getElem_eq
  intro i hi
  by_cases hne : i = 0
  · subst hne; simp [Sail.BitVec.update, Sail.BitVec.updateSubrange', h0]
  · have : (18446744073709551614#64)[i] = true := by revert hi hne; revert i; decide
    simp [Sail.BitVec.update, Sail.BitVec.updateSubrange', this]

private theorem access0_of_mod2_local {a : Addr} (h : a.toNat % 2 = 0) :
    Sail.BitVec.access a 0 = 0#1 := by
  have hb : a[0] = false := by
    rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]
    simp [h]
  exact congrArg BitVec.ofBool hb

private theorem retire_store_8_expanded {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (agree : StateAgrees canRead m s) (board : ScalarBoard m)
    (bytes : Nat) (orig : instruction) (src base : Reg) (imm : BitVec 12)
    (win : RAMWindow (s.reg base + imm.signExtend 64) 8)
    (aligned : (s.reg base + imm.signExtend 64).toNat % 8 = 0)
    (hexpand : (executeSupported orig).run (setNextPC m (cpuAdvance s bytes).pc) =
      .ok (.ExecuteAs (.Make_instruction_S (.STORE (imm, .Regidx src, .Regidx base, 8))))
        (setNextPC m (cpuAdvance s bytes).pc)) :
    let a := s.reg base + imm.signExtend 64
    let v := s.reg src
    ∃ m', (retireScalar bytes orig).run m = .ok true m' ∧
      ScalarBoard m' ∧
      StateAgrees canRead m'
        { s with
          pc := (cpuAdvance s bytes).pc
          mem := fun p =>
            if p = a + 7#64 then v.extractLsb' 56 8
            else if p = a + 6#64 then v.extractLsb' 48 8
            else if p = a + 5#64 then v.extractLsb' 40 8
            else if p = a + 4#64 then v.extractLsb' 32 8
            else if p = a + 3#64 then v.extractLsb' 24 8
            else if p = a + 2#64 then v.extractLsb' 16 8
            else if p = a + 1#64 then v.extractLsb' 8 8
            else if p = a then v.extractLsb' 0 8
            else s.mem p } := by
  intro a v
  let pc := (cpuAdvance s bytes).pc
  let next := setNextPC m pc
  have boardNext := board.of_system (SystemRegistersAgree.setNextPC m pc)
  have regsNext := agree.regs.next pc
  have ramNext := agree.ram.of_mem_eq (after := next) rfl
  obtain ⟨written, hexec, hregs, hram'⟩ :=
    execute_STORE8_RAM next s src base imm boardNext regsNext ramNext win aligned
  refine ⟨setPC written pc, ?_, ?_, ⟨?_, ?_⟩⟩
  · dsimp only [next, pc] at hexpand hexec
    simp only [retireScalar, run_bind, run_get_arch_pc m s agree.regs, run_set_next_pc, ← cpuAdvance_pc]
    simp only [hexpand, run_bind, hexec, run_pure]
    dsimp only [pc]
    rw [run_tick_pc _ (cpuAdvance s bytes).pc (by rw [hregs]; exact lookup_setNextPC m _)]
  · exact (boardNext.of_regs_eq hregs).of_system (SystemRegistersAgree.setPC written pc)
  · exact ⟨((SailData.RegistersAgree.of_regs_eq regsNext hregs).setPC pc).pc,
      ((SailData.RegistersAgree.of_regs_eq regsNext hregs).setPC pc).gprs⟩
  · exact hram'.of_mem_eq rfl

private theorem run_JALR_any (m : SailMachine) (s : CPU) (h : RegistersAgree m s)
    (board : ScalarBoard m) (imm : BitVec 12) (x d : Reg) (link : Addr)
    (hlink : m.regs.get? .nextPC = some link)
    (hx2 : (s.reg x + imm.signExtend 64).toNat % 2 = 0) :
    (executeSupported (.Make_instruction_J (.JALR (imm, .Regidx x, .Regidx d)))).run m =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m (s.reg x + imm.signExtend 64)) d link) := by
  let target := s.reg x + imm.signExtend 64
  have hMask : Sail.BitVec.update target 0 0#1 = target := sail_update_even target hx2
  have hJump := run_jump_to m target board.bare (access0_of_mod2_local hx2)
  have hcf := run_zicfilp_off m board.bare
  have hElp : (update_elp_state (.Regidx x)).run m = .ok () m := by
    simp [update_elp_state, hcf]
  change (execute_JALR imm (.Regidx x) (.Regidx d)).run m = _
  unfold execute_JALR
  simp [run_map, hElp, get_next_pc, sign_extend, Sail.BitVec.signExtend,
    run_readGpr _ _ h, run_readRegister _ hlink, hMask, hJump, run_writeGpr, target]

private theorem retire_jalr {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (agree : StateAgrees canRead m s) (board : ScalarBoard m)
    (bytes : Nat) (imm : BitVec 12) (x d : Reg)
    (hx2 : (s.reg x + imm.signExtend 64).toNat % 2 = 0) :
    let link := (cpuAdvance s bytes).pc
    let target := s.reg x + imm.signExtend 64
    ∃ m', (retireScalar bytes (.Make_instruction_J (.JALR (imm, .Regidx x, .Regidx d)))).run m = .ok true m' ∧
      ScalarBoard m' ∧
      StateAgrees canRead m' { cpuPut s d link with pc := target } := by
  intro link target
  let next := setNextPC m link
  have hboardNext := board.of_system (SystemRegistersAgree.setNextPC m link)
  have hregsNext := agree.regs.next link
  have hlink : next.regs.get? .nextPC = some link := lookup_setNextPC m link
  have hexec := run_JALR_any next s hregsNext hboardNext imm x d link hlink hx2
  let written := writeGpr (setNextPC next target) d link
  have hnextT : written.regs.get? .nextPC = some target := by
    rw [lookup_writeGpr_nextPC (setNextPC next target) d link]
    exact lookup_setNextPC next target
  have hboardW : ScalarBoard written :=
    (hboardNext.of_system (SystemRegistersAgree.setNextPC next target)).of_system
      (SystemRegistersAgree.writeGpr _ d link)
  have hregsNT : RegistersAgree (setNextPC next target) s :=
    hregsNext.next target
  have hregsW : RegistersAgree written (cpuPut s d link) :=
    Helpers.RegistersAgree.writeGpr hregsNT d link
  have hregsFinal : RegistersAgree (setPC written target) { cpuPut s d link with pc := target } :=
    ⟨(hregsW.setPC target).pc, (hregsW.setPC target).gprs⟩
  refine ⟨setPC written target, ?_, ?_, ⟨hregsFinal, ?_⟩⟩
  · simp only [retireScalar, run_bind, run_get_arch_pc m s agree.regs, run_set_next_pc, ← cpuAdvance_pc]
    simp only [next, link] at hexec ⊢
    simp only [hexec]
    change (do tick_pc (); pure true).run written = .ok true (setPC written target)
    rw [run_bind, run_tick_pc written target hnextT]
    rfl
  · exact hboardW.of_system (SystemRegistersAgree.setPC written target)
  · rw [cpu_with_pc_mem, cpuPut_mem]
    have hmem : (setPC written target).mem = m.mem := by
      dsimp only [written, next]
      simp only [setPC, setNextPC, writeGpr]
      split <;> rfl
    exact agree.ram.of_mem_eq hmem

/-! ## Caller Per-Instruction Step Lemmas (`step_00 .. step_28`) -/

private theorem caller_fetch_common {canRead : Addr → Nat → Bool}
    (s : CPU) (base : Addr)
    (hPlaced : RAMWindow base fetchTextBytes)
    (hImgRead : ∀ p, Within base.toNat 42 p → canRead p 1 = true)
    (hPad42 : canRead (base + 42#64) 1 = true) (hPad43 : canRead (base + 43#64) 1 = true)
    (off : Nat) (heven : off % 2 = 0) (hoff : off + 4 ≤ fetchTextBytes)
    (hpc : s.pc = base + BitVec.ofNat 64 off) (hBase4 : base.toNat % 4 = 0) :
    s.pc.toNat % 2 = 0 ∧
    RAMWindow s.pc 2 ∧
    RAMWindow s.pc 4 ∧
    canReadSpan canRead s.pc 2 = true ∧
    canReadSpan canRead s.pc 4 = true ∧
    canReadSpan canRead (s.pc + 2#64) 2 = true := by
  have hlt := hPlaced.noWrap
  have himg44 : ∀ p, Within base.toNat fetchTextBytes p → canRead p 1 = true := by
    intro p hp; unfold Within at hp
    by_cases h42 : p.toNat < base.toNat + 42
    · exact hImgRead p ⟨hp.1, h42⟩
    · have hcase : p.toNat = base.toNat + 42 ∨ p.toNat = base.toNat + 43 := by
        change base.toNat ≤ p.toNat ∧ p.toNat < base.toNat + 44 at hp; omega
      have h42_eq : (base + 42#64).toNat = base.toNat + 42 := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 42 < 2 ^ 64),
          Nat.mod_eq_of_lt (by unfold fetchTextBytes at hlt; omega)]
      have h43_eq : (base + 43#64).toNat = base.toNat + 43 := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 43 < 2 ^ 64),
          Nat.mod_eq_of_lt (by unfold fetchTextBytes at hlt; omega)]
      rcases hcase with h | h
      · have : p = base + 42#64 := BitVec.eq_of_toNat_eq (h.trans h42_eq.symm)
        rwa [this]
      · have : p = base + 43#64 := BitVec.eq_of_toNat_eq (h.trans h43_eq.symm)
        rwa [this]
  have hm2 : s.pc.toNat % 2 = 0 := by
    rw [hpc, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by unfold fetchTextBytes at hoff; omega : off < 2 ^ 64),
      Nat.mod_eq_of_lt (by unfold fetchTextBytes at hlt hoff; omega : base.toNat + off < 2 ^ 64)]
    omega
  have hW2 : RAMWindow s.pc 2 := hpc ▸ hPlaced.offset (k := off) (size := 2) (by unfold fetchTextBytes at hoff ⊢; omega)
  have hW4 : RAMWindow s.pc 4 := hpc ▸ hPlaced.offset (k := off) (size := 4) hoff
  have hS2 : canReadSpan canRead s.pc 2 = true := by
    apply canReadSpan_of; intro j hj; apply himg44
    rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by unfold fetchTextBytes at hoff; omega : off + j < 2 ^ 64),
      Nat.mod_eq_of_lt (by unfold fetchTextBytes at hlt hoff; omega : base.toNat + (off + j) < 2 ^ 64)]
    unfold fetchTextBytes at hoff ⊢; omega
  have hS4 : canReadSpan canRead s.pc 4 = true := by
    apply canReadSpan_of; intro j hj; apply himg44
    rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by unfold fetchTextBytes at hoff; omega : off + j < 2 ^ 64),
      Nat.mod_eq_of_lt (by unfold fetchTextBytes at hlt hoff; omega : base.toNat + (off + j) < 2 ^ 64)]
    unfold fetchTextBytes at hoff ⊢; omega
  have hS2b : canReadSpan canRead (s.pc + 2#64) 2 = true := by
    apply canReadSpan_of; intro j hj; apply himg44
    rw [hpc, BitVec.add_assoc, BitVec.add_assoc,
      show (BitVec.ofNat 64 off + (2#64 + BitVec.ofNat 64 j) : Addr) = BitVec.ofNat 64 (off + 2 + j) from by
        rw [← BitVec.ofNat_add, ← BitVec.ofNat_add]; congr 1; omega]
    unfold Within
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by unfold fetchTextBytes at hoff; omega : off + 2 + j < 2 ^ 64),
      Nat.mod_eq_of_lt (by unfold fetchTextBytes at hlt hoff; omega : base.toNat + (off + 2 + j) < 2 ^ 64)]
    unfold fetchTextBytes at hoff ⊢; omega
  exact ⟨hm2, hW2, hW4, hS2, hS4, hS2b⟩

private theorem step_00 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (hi1 : BitVec 20) (lo1 : BitVec 12) (hi2 : BitVec 20) (lo2 : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base fetchTextBytes) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 42 p → canRead p 1 = true)
    (hPad42 : canRead (base + 42#64) 1 = true) (hPad43 : canRead (base + 43#64) 1 = true)
    (hCode : ∀ i < 42, s.mem (base + BitVec.ofNat 64 i) = linkedByte hi1 lo1 hi2 lo2 i)
    (hPc : s.pc = base + BitVec.ofNat 64 0) :
    ∃ m', stepScalar.run m = .ok (some inst00) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s inst00) := by
  obtain ⟨hm2, hW2, hW4, hS2, hS4, _⟩ :=
    caller_fetch_common s base hPlaced hImgRead hPad42 hPad43 0 (by decide) (by decide) hPc hBase4
  have hw16 : readValue s.mem s.pc 2 = 0x7179#16 := by
    rw [hPc, read16_linked s base hi1 lo1 hi2 lo2 0 (by decide) hCode]; simp [linkedByte]; decide
  let exp : instruction := .Make_instruction_I (.ITYPE (0xfd0#12, .Regidx 2#5, .Regidx 2#5, .ADDI))
  have hexpand : (executeSupported inst00).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs exp) (setNextPC m (cpuAdvance s 2).pc) := by
    dsimp [executeSupported, executeScalar, exp]; simp [sp, zero_extend, Sail.BitVec.zeroExtend, sign_extend, Sail.BitVec.signExtend]
  have hexec := exec_ITYPE (setNextPC m (cpuAdvance s 2).pc) s (hAgree.regs.next _) 0xfd0#12 2#5 2#5 .ADDI
  obtain ⟨m', hret, hb', hag'⟩ :=
    retire_gpr_expanded m s hAgree hBoard 2 inst00 exp 2#5 (s.reg 2#5 + (0xfd0#12 : BitVec 12).signExtend 64) hexpand hexec
  exact ⟨m', stepScalar_rvc m m' s hAgree hBoard hm2 hW2 (fun _ => hW4) (fun _ => hS2) (fun _ => hS4)
    0x7179#16 hw16 (by decide) inst00 (dec00 m hBoard) hret, hb', cpuStep_inst00 s ▸ hag'⟩

private theorem step_sdsp_at {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (hi1 : BitVec 20) (lo1 : BitVec 12) (hi2 : BitVec 20) (lo2 : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base fetchTextBytes) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 42 p → canRead p 1 = true)
    (hPad42 : canRead (base + 42#64) 1 = true) (hPad43 : canRead (base + 43#64) 1 = true)
    (hCode : ∀ i < 42, s.mem (base + BitVec.ofNat 64 i) = linkedByte hi1 lo1 hi2 lo2 i)
    (off : Nat) (hoff : off + 4 ≤ fetchTextBytes) (hoff42 : off + 2 ≤ 42) (heven : off % 2 = 0)
    (hPc : s.pc = base + BitVec.ofNat 64 off)
    (hw : BitVec 16) (hrv : (linkedByte hi1 lo1 hi2 lo2 (off + 1)).append (linkedByte hi1 lo1 hi2 lo2 off) = hw)
    (inst : instruction) (hdec : (ext_decode_compressed hw).run m = .ok inst m)
    (hrvc : isRVC hw = true)
    (src : Reg) (imm6 : BitVec 6) (imm12 : BitVec 12) (himmEq : imm12.signExtend 64 = BitVec.ofNat 64 (8 * imm6.toNat))
    (hexpand : (executeSupported inst).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs (.Make_instruction_S (.STORE (imm12, .Regidx src, .Regidx 2#5, 8))))
        (setNextPC m (cpuAdvance s 2).pc))
    (hWin : RAMWindow (s.reg 2#5 + BitVec.ofNat 64 (8 * imm6.toNat)) 8)
    (hAlign : (s.reg 2#5 + BitVec.ofNat 64 (8 * imm6.toNat)).toNat % 8 = 0)
    (hcpu : cpuStep s inst = { cpuAdvance s 2 with mem := store64Mem s.mem (s.reg 2#5 + BitVec.ofNat 64 (8 * imm6.toNat)) (s.reg src) }) :
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s inst) := by
  obtain ⟨hm2, hW2, hW4, hS2, hS4, _⟩ :=
    caller_fetch_common s base hPlaced hImgRead hPad42 hPad43 off heven hoff hPc hBase4
  have hw16 : readValue s.mem s.pc 2 = hw := by
    rw [hPc, read16_linked s base hi1 lo1 hi2 lo2 off hoff42 hCode, hrv]
  obtain ⟨m', hret, hb', hag'⟩ :=
    retire_store_8_expanded m s hAgree hBoard 2 inst src 2#5 imm12 (himmEq ▸ hWin) (himmEq ▸ hAlign) hexpand
  have hag'' : StateAgrees canRead m' (cpuStep s inst) := by
    rw [hcpu]
    refine ⟨⟨hag'.regs.pc, hag'.regs.gprs⟩, ?_⟩
    intro p hp; rw [hag'.ram p hp]; dsimp only [store64Mem]; rw [himmEq]
  exact ⟨m', stepScalar_rvc m m' s hAgree hBoard hm2 hW2 (fun _ => hW4) (fun _ => hS2) (fun _ => hS4)
    hw hw16 hrvc inst hdec hret, hb', hag''⟩

private theorem step_08 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (hi1 : BitVec 20) (lo1 : BitVec 12) (hi2 : BitVec 20) (lo2 : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base fetchTextBytes) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 42 p → canRead p 1 = true)
    (hPad42 : canRead (base + 42#64) 1 = true) (hPad43 : canRead (base + 43#64) 1 = true)
    (hCode : ∀ i < 42, s.mem (base + BitVec.ofNat 64 i) = linkedByte hi1 lo1 hi2 lo2 i)
    (hPc : s.pc = base + BitVec.ofNat 64 8) :
    ∃ m', stepScalar.run m = .ok (some inst08) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s inst08) := by
  obtain ⟨hm2, hW2, hW4, hS2, hS4, _⟩ :=
    caller_fetch_common s base hPlaced hImgRead hPad42 hPad43 8 (by decide) (by decide) hPc hBase4
  have hw16 : readValue s.mem s.pc 2 = 0x852e#16 := by
    rw [hPc, read16_linked s base hi1 lo1 hi2 lo2 8 (by decide) hCode]; simp [linkedByte]; decide
  let exp : instruction := .Make_instruction_R (.RTYPE (.Regidx 11#5, .Regidx 0#5, .Regidx 10#5, .ADD))
  have hexpand : (executeSupported inst08).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs exp) (setNextPC m (cpuAdvance s 2).pc) := by
    dsimp [executeSupported, executeScalar, exp]; simp [zreg, zero_extend, Sail.BitVec.zeroExtend]
  have hexec := exec_RTYPE (setNextPC m (cpuAdvance s 2).pc) s (hAgree.regs.next _) 11#5 0#5 10#5 .ADD
  have hexec' : (executeSupported exp).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m (cpuAdvance s 2).pc) 10#5 (s.reg 11#5)) := by
    have hz : s.reg 0#5 = 0#64 := rfl
    have hadd : s.reg 0#5 + s.reg 11#5 = s.reg 11#5 := by rw [hz]; exact BitVec.zero_add _
    dsimp only [exp] at hexec ⊢
    rwa [hadd] at hexec
  obtain ⟨m', hret, hb', hag'⟩ :=
    retire_gpr_expanded m s hAgree hBoard 2 inst08 exp 10#5 (s.reg 11#5) hexpand hexec'
  exact ⟨m', stepScalar_rvc m m' s hAgree hBoard hm2 hW2 (fun _ => hW4) (fun _ => hS2) (fun _ => hS4)
    0x852e#16 hw16 (by decide) inst08 (dec08 m hBoard) hret, hb', cpuStep_inst08 s ▸ hag'⟩

private theorem step_addi4spn_at {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (hi1 : BitVec 20) (lo1 : BitVec 12) (hi2 : BitVec 20) (lo2 : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base fetchTextBytes) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 42 p → canRead p 1 = true)
    (hPad42 : canRead (base + 42#64) 1 = true) (hPad43 : canRead (base + 43#64) 1 = true)
    (hCode : ∀ i < 42, s.mem (base + BitVec.ofNat 64 i) = linkedByte hi1 lo1 hi2 lo2 i)
    (off : Nat) (hoff : off + 4 ≤ fetchTextBytes) (hoff42 : off + 2 ≤ 42) (heven : off % 2 = 0)
    (hPc : s.pc = base + BitVec.ofNat 64 off)
    (hrv : (linkedByte hi1 lo1 hi2 lo2 (off + 1)).append (linkedByte hi1 lo1 hi2 lo2 off) = 0x080c#16) :
    ∃ m', stepScalar.run m = .ok (some inst0a) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s inst0a) := by
  obtain ⟨hm2, hW2, hW4, hS2, hS4, _⟩ :=
    caller_fetch_common s base hPlaced hImgRead hPad42 hPad43 off heven hoff hPc hBase4
  have hw16 : readValue s.mem s.pc 2 = 0x080c#16 := by
    rw [hPc, read16_linked s base hi1 lo1 hi2 lo2 off hoff42 hCode, hrv]
  let exp : instruction := .Make_instruction_I (.ITYPE (0x010#12, .Regidx 2#5, .Regidx 11#5, .ADDI))
  have hexpand : (executeSupported inst0a).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs exp) (setNextPC m (cpuAdvance s 2).pc) := by
    dsimp [executeSupported, executeScalar, exp]; simp [sp, creg2reg_idx, zero_extend, Sail.BitVec.zeroExtend]
  have hexec := exec_ITYPE (setNextPC m (cpuAdvance s 2).pc) s (hAgree.regs.next _) 0x010#12 2#5 11#5 .ADDI
  have himm : (0x010#12 : BitVec 12).signExtend 64 = 16#64 := rfl
  obtain ⟨m', hret, hb', hag'⟩ :=
    retire_gpr_expanded m s hAgree hBoard 2 inst0a exp 11#5 (s.reg 2#5 + 16#64) hexpand (himm ▸ hexec)
  exact ⟨m', stepScalar_rvc m m' s hAgree hBoard hm2 hW2 (fun _ => hW4) (fun _ => hS2) (fun _ => hS4)
    0x080c#16 hw16 (by decide) inst0a (dec0a m hBoard) hret, hb', cpuStep_inst0a s ▸ hag'⟩

private theorem step_auipc_at {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (hi1 : BitVec 20) (lo1 : BitVec 12) (hi2 : BitVec 20) (lo2 : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base fetchTextBytes) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 42 p → canRead p 1 = true)
    (hPad42 : canRead (base + 42#64) 1 = true) (hPad43 : canRead (base + 43#64) 1 = true)
    (_hCode : ∀ i < 42, s.mem (base + BitVec.ofNat 64 i) = linkedByte hi1 lo1 hi2 lo2 i)
    (off : Nat) (hoff : off + 4 ≤ fetchTextBytes) (heven : off % 2 = 0)
    (hPc : s.pc = base + BitVec.ofNat 64 off)
    (hi : BitVec 20)
    (hw32 : readValue s.mem s.pc 4 = auipcWord hi)
    (hnrvc : isRVC (readValue s.mem s.pc 2) = false) :
    ∃ m', stepScalar.run m = .ok (some (instAuipc hi)) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s (instAuipc hi)) := by
  obtain ⟨hm2, _, hW4, hS2, hS4, hS2b⟩ :=
    caller_fetch_common s base hPlaced hImgRead hPad42 hPad43 off heven hoff hPc hBase4
  have hexec := run_UTYPE_AUIPC (setNextPC m (cpuAdvance s 4).pc) s (hAgree.regs.next _) 1#5 hi
  obtain ⟨m', hret, hb', hag'⟩ :=
    retire_gpr m s hAgree hBoard 4 (instAuipc hi) 1#5 (s.pc + (hi +++ 0#12).signExtend 64) hexec
  exact ⟨m', stepScalar_base m m' s hAgree hBoard hm2 hW4 (fun _ => hS4) (fun _ => hS2) (fun _ => hS2b)
    (auipcWord hi) hw32 hnrvc (instAuipc hi) (decAuipc m hBoard hi) hret, hb', cpuStep_instAuipc hi s ▸ hag'⟩

private theorem step_jalr_at {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (hi1 : BitVec 20) (lo1 : BitVec 12) (hi2 : BitVec 20) (lo2 : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base fetchTextBytes) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 42 p → canRead p 1 = true)
    (hPad42 : canRead (base + 42#64) 1 = true) (hPad43 : canRead (base + 43#64) 1 = true)
    (_hCode : ∀ i < 42, s.mem (base + BitVec.ofNat 64 i) = linkedByte hi1 lo1 hi2 lo2 i)
    (off : Nat) (hoff : off + 4 ≤ fetchTextBytes) (heven : off % 2 = 0)
    (hPc : s.pc = base + BitVec.ofNat 64 off)
    (lo : BitVec 12)
    (hw32 : readValue s.mem s.pc 4 = jalrWord lo)
    (hnrvc : isRVC (readValue s.mem s.pc 2) = false)
    (hTargetMod : (s.reg 1#5 + lo.signExtend 64).toNat % 2 = 0) :
    ∃ m', stepScalar.run m = .ok (some (instJalr lo)) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s (instJalr lo)) := by
  obtain ⟨hm2, _, hW4, hS2, hS4, hS2b⟩ :=
    caller_fetch_common s base hPlaced hImgRead hPad42 hPad43 off heven hoff hPc hBase4
  obtain ⟨m', hret, hb', hag'⟩ := retire_jalr m s hAgree hBoard 4 lo 1#5 1#5 hTargetMod
  have hMask : Sail.BitVec.update (s.reg 1#5 + lo.signExtend 64) 0 0#1 =
      s.reg 1#5 + lo.signExtend 64 := sail_update_even _ hTargetMod
  have hag'' : StateAgrees canRead m' (cpuStep s (instJalr lo)) := by
    rw [cpuStep_instJalr, hMask]; exact hag'
  exact ⟨m', stepScalar_base m m' s hAgree hBoard hm2 hW4 (fun _ => hS4) (fun _ => hS2) (fun _ => hS2b)
    (jalrWord lo) hw32 hnrvc (instJalr lo) (decJalr m hBoard lo) hret, hb', hag''⟩

private theorem step_14 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (hi1 : BitVec 20) (lo1 : BitVec 12) (hi2 : BitVec 20) (lo2 : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base fetchTextBytes) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 42 p → canRead p 1 = true)
    (hPad42 : canRead (base + 42#64) 1 = true) (hPad43 : canRead (base + 43#64) 1 = true)
    (hCode : ∀ i < 42, s.mem (base + BitVec.ofNat 64 i) = linkedByte hi1 lo1 hi2 lo2 i)
    (hPc : s.pc = base + BitVec.ofNat 64 20) :
    ∃ m', stepScalar.run m = .ok (some inst14) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s inst14) := by
  obtain ⟨hm2, hW2, hW4, hS2, hS4, _⟩ :=
    caller_fetch_common s base hPlaced hImgRead hPad42 hPad43 20 (by decide) (by decide) hPc hBase4
  have hw16 : readValue s.mem s.pc 2 = 0xe901#16 := by
    rw [hPc, read16_linked s base hi1 lo1 hi2 lo2 20 (by decide) hCode]; simp [linkedByte]
  let exp : instruction := .Make_instruction_B (.BTYPE (0x010#13, .Regidx 0#5, .Regidx 10#5, .BNE))
  have hexpand : (executeSupported inst14).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs exp) (setNextPC m (cpuAdvance s 2).pc) := by
    dsimp [executeSupported, executeScalar, exp]
    simp [creg2reg_idx, zreg, zero_extend, Sail.BitVec.zeroExtend, sign_extend, Sail.BitVec.signExtend]
  have himm : (0x010#13 : BitVec 13).signExtend 64 = 16#64 := by decide
  have himm2 : ((0x010#13 : BitVec 13).signExtend 64).toNat % 2 = 0 := by decide
  have hbd := hBoard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 2).pc)
  have hrg := hAgree.regs.next (cpuAdvance s 2).pc
  have hex0 := run_BTYPE_BNE (setNextPC m (cpuAdvance s 2).pc) s hrg hbd 10#5 0#5 0x010#13 himm2 hm2
  have hz : s.reg 0#5 = 0#64 := rfl
  rw [hz, himm] at hex0
  obtain ⟨m', hret, hb', hag'⟩ := retire_branch_expanded m s hAgree hBoard 2 inst14 exp
    (decide (s.reg 10#5 ≠ 0#64)) (s.pc + 16#64) hexpand (by simpa only [decide_eq_true_eq] using hex0)
  refine ⟨m', stepScalar_rvc m m' s hAgree hBoard hm2 hW2 (fun _ => hW4) (fun _ => hS2) (fun _ => hS4)
    0xe901#16 hw16 (by decide) inst14 (dec14 m hBoard) hret, hb', ?_⟩
  rw [cpuStep_inst14]
  by_cases hc : s.reg 10#5 ≠ 0#64
  · simpa [hc, cpuAdvance] using hag'
  · simpa [hc, cpuAdvance] using hag'

private theorem step_ldsp_at {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (hi1 : BitVec 20) (lo1 : BitVec 12) (hi2 : BitVec 20) (lo2 : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base fetchTextBytes) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 42 p → canRead p 1 = true)
    (hPad42 : canRead (base + 42#64) 1 = true) (hPad43 : canRead (base + 43#64) 1 = true)
    (hCode : ∀ i < 42, s.mem (base + BitVec.ofNat 64 i) = linkedByte hi1 lo1 hi2 lo2 i)
    (off : Nat) (hoff : off + 4 ≤ fetchTextBytes) (hoff42 : off + 2 ≤ 42) (heven : off % 2 = 0)
    (hPc : s.pc = base + BitVec.ofNat 64 off)
    (hw : BitVec 16) (hrv : (linkedByte hi1 lo1 hi2 lo2 (off + 1)).append (linkedByte hi1 lo1 hi2 lo2 off) = hw)
    (inst : instruction) (hdec : (ext_decode_compressed hw).run m = .ok inst m)
    (hrvc : isRVC hw = true)
    (rd : Reg) (imm6 : BitVec 6) (imm12 : BitVec 12) (himmEq : imm12.signExtend 64 = BitVec.ofNat 64 (8 * imm6.toNat))
    (hexpand : (executeSupported inst).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs (.Make_instruction_L (.LOAD (imm12, .Regidx 2#5, .Regidx rd, false, 8))))
        (setNextPC m (cpuAdvance s 2).pc))
    (hWin : RAMWindow (s.reg 2#5 + BitVec.ofNat 64 (8 * imm6.toNat)) 8)
    (hAlign : (s.reg 2#5 + BitVec.ofNat 64 (8 * imm6.toNat)).toNat % 8 = 0)
    (hSpan : canReadSpan canRead (s.reg 2#5 + BitVec.ofNat 64 (8 * imm6.toNat)) 8 = true)
    (hcpu : cpuStep s inst = cpuPut (cpuAdvance s 2) rd (read64Mem s.mem (s.reg 2#5 + BitVec.ofNat 64 (8 * imm6.toNat)))) :
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s inst) := by
  obtain ⟨hm2, hW2, hW4, hS2, hS4, _⟩ :=
    caller_fetch_common s base hPlaced hImgRead hPad42 hPad43 off heven hoff hPc hBase4
  have hw16 : readValue s.mem s.pc 2 = hw := by
    rw [hPc, read16_linked s base hi1 lo1 hi2 lo2 off hoff42 hCode, hrv]
  have hbd := hBoard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 2).pc)
  have hrm := hAgree.ram.of_mem_eq (after := setNextPC m (cpuAdvance s 2).pc) rfl
  have hexec := execute_LOAD8_RAM (setNextPC m (cpuAdvance s 2).pc) s 2#5 rd imm12
    hbd (hAgree.regs.next _) hrm (himmEq ▸ hWin) (himmEq ▸ hAlign) (himmEq ▸ hSpan)
  rw [himmEq] at hexec
  obtain ⟨m', hret, hb', hag'⟩ :=
    retire_gpr_expanded m s hAgree hBoard 2 inst _ rd
      (read64Mem s.mem (s.reg 2#5 + BitVec.ofNat 64 (8 * imm6.toNat))) hexpand hexec
  exact ⟨m', stepScalar_rvc m m' s hAgree hBoard hm2 hW2 (fun _ => hW4) (fun _ => hS2) (fun _ => hS4)
    hw hw16 hrvc inst hdec hret, hb', hcpu ▸ hag'⟩

private theorem step_26 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (hi1 : BitVec 20) (lo1 : BitVec 12) (hi2 : BitVec 20) (lo2 : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base fetchTextBytes) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 42 p → canRead p 1 = true)
    (hPad42 : canRead (base + 42#64) 1 = true) (hPad43 : canRead (base + 43#64) 1 = true)
    (hCode : ∀ i < 42, s.mem (base + BitVec.ofNat 64 i) = linkedByte hi1 lo1 hi2 lo2 i)
    (hPc : s.pc = base + BitVec.ofNat 64 38) :
    ∃ m', stepScalar.run m = .ok (some inst26) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s inst26) := by
  obtain ⟨hm2, hW2, hW4, hS2, hS4, _⟩ :=
    caller_fetch_common s base hPlaced hImgRead hPad42 hPad43 38 (by decide) (by decide) hPc hBase4
  have hw16 : readValue s.mem s.pc 2 = 0x6145#16 := by
    rw [hPc, read16_linked s base hi1 lo1 hi2 lo2 38 (by decide) hCode]; simp [linkedByte]; decide
  let exp : instruction := .Make_instruction_I (.ITYPE (0x030#12, .Regidx 2#5, .Regidx 2#5, .ADDI))
  have hexpand : (executeSupported inst26).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs exp) (setNextPC m (cpuAdvance s 2).pc) := by
    dsimp [executeSupported, executeScalar, exp]; simp [sp, zero_extend, Sail.BitVec.zeroExtend, sign_extend, Sail.BitVec.signExtend]
  have hexec := exec_ITYPE (setNextPC m (cpuAdvance s 2).pc) s (hAgree.regs.next _) 0x030#12 2#5 2#5 .ADDI
  obtain ⟨m', hret, hb', hag'⟩ :=
    retire_gpr_expanded m s hAgree hBoard 2 inst26 exp 2#5 (s.reg 2#5 + (0x030#12 : BitVec 12).signExtend 64) hexpand hexec
  exact ⟨m', stepScalar_rvc m m' s hAgree hBoard hm2 hW2 (fun _ => hW4) (fun _ => hS2) (fun _ => hS4)
    0x6145#16 hw16 (by decide) inst26 (dec26 m hBoard) hret, hb', cpuStep_inst26 s ▸ hag'⟩

private theorem mask1_eq_of_even_local (a : Addr) (ha : a.toNat % 2 = 0) :
    a &&& ~~~(1 : Addr) = a := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hk, decide_true, Bool.true_and]
  cases k with
  | zero =>
    have hz : a.getLsbD 0 = false := by
      change Nat.testBit a.toNat 0 = false; rw [Nat.testBit_zero]; simp [ha]
    rw [hz]; rfl
  | succ k' =>
    have h1 : (1 : Addr).getLsbD (k' + 1) = false := by
      change Nat.testBit (1 : Addr).toNat (k' + 1) = false
      rw [show (1 : Addr).toNat = 1 from rfl, Nat.testBit_succ]; simp
    rw [h1]; simp

private theorem step_28 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (hi1 : BitVec 20) (lo1 : BitVec 12) (hi2 : BitVec 20) (lo2 : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base fetchTextBytes) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 42 p → canRead p 1 = true)
    (hPad42 : canRead (base + 42#64) 1 = true) (hPad43 : canRead (base + 43#64) 1 = true)
    (hCode : ∀ i < 42, s.mem (base + BitVec.ofNat 64 i) = linkedByte hi1 lo1 hi2 lo2 i)
    (hPc : s.pc = base + BitVec.ofNat 64 40)
    (hra : (s.reg 1#5).toNat % 2 = 0) :
    ∃ m', stepScalar.run m = .ok (some inst28) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s inst28) := by
  obtain ⟨hm2, hW2, hW4, hS2, hS4, _⟩ :=
    caller_fetch_common s base hPlaced hImgRead hPad42 hPad43 40 (by decide) (by decide) hPc hBase4
  have hw16 : readValue s.mem s.pc 2 = 0x8082#16 := by
    rw [hPc, read16_linked s base hi1 lo1 hi2 lo2 40 (by decide) hCode]; simp [linkedByte]; decide
  let exp : instruction := .Make_instruction_J (.JALR (0#12, .Regidx 1#5, .Regidx 0#5))
  have hexpand : (executeSupported inst28).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs exp) (setNextPC m (cpuAdvance s 2).pc) := by
    have hz : zreg = .Regidx 0#5 := by simp [zreg, zero_extend, Sail.BitVec.zeroExtend]
    simp [executeSupported, executeScalar, exp, zeros, hz]
  have hbd := hBoard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 2).pc)
  have hrg := hAgree.regs.next (cpuAdvance s 2).pc
  have hexec := run_JALR_zero (setNextPC m (cpuAdvance s 2).pc) s hrg hbd 1#5 0#5
    (cpuAdvance s 2).pc (lookup_setNextPC m _) hra
  have hmask : s.reg 1#5 &&& ~~~(1 : Addr) = s.reg 1#5 := mask1_eq_of_even_local _ hra
  obtain ⟨m', hret, hb', hag'⟩ :=
    retire_jump_expanded m s hAgree hBoard 2 inst28 exp (s.reg 1#5) hexpand hexec
  have hag'' : StateAgrees canRead m' (cpuStep s inst28) := by
    rw [cpuStep_inst28, hmask]; exact hag'
  exact ⟨m', stepScalar_rvc m m' s hAgree hBoard hm2 hW2 (fun _ => hW4) (fun _ => hS2) (fun _ => hS4)
    0x8082#16 hw16 (by decide) inst28 (dec28 m hBoard) hret, hb', hag''⟩


/-! ## Callee 1 & Callee 2 Concrete Walk Builders (composing `C1Steps` / `C2Steps`) -/

private theorem c1_isCall_false (p : Preset) (i : instruction)
    (hi : i = C1Steps.i0 ∨ i = C1Steps.i2 p ∨ i = C1Steps.i6 ∨ i = C1Steps.i8 p ∨
      i = C1Steps.i10 ∨ i = C1Steps.i12 ∨ i = C1Steps.i16 ∨ i = C1Steps.i14 := by simp) :
    isCall i = false := by
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  cases p <;> rfl

private theorem c1_isRet_false (p : Preset) (i : instruction)
    (hi : i = C1Steps.i0 ∨ i = C1Steps.i2 p ∨ i = C1Steps.i6 ∨ i = C1Steps.i8 p ∨
      i = C1Steps.i10 ∨ i = C1Steps.i12 ∨ i = C1Steps.i16 := by simp) :
    isRet i = false := by
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  cases p <;> rfl

private theorem c1_cpuStep_eq (p : Preset) (s : CPU) (i : instruction)
    (hra : (s.reg 1#5).toNat % 2 = 0)
    (hi : i = C1Steps.i0 ∨ i = C1Steps.i2 p ∨ i = C1Steps.i6 ∨ i = C1Steps.i8 p ∨
      i = C1Steps.i10 ∨ i = C1Steps.i12 ∨ i = C1Steps.i16 ∨ i = C1Steps.i14 := by simp) :
    Lantern.Proofs.RISCV64.lantern_compute_start_slot_at_epoch.cpuStep s i = cpuStep s i := by
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rfl
  · cases p <;> rfl
  · rfl
  · cases p <;> rfl
  · rfl
  · rfl
  · rfl
  · change ({ s with pc := s.reg 1#5 } : CPU) = { s with pc := s.reg 1#5 &&& ~~~(1 : Addr) }
    rw [mask1_eq_of_even_local _ hra]

private theorem c1_mkEvent_eq (p : Preset) (s : CPU) (i : instruction)
    (hi : i = C1Steps.i0 ∨ i = C1Steps.i2 p ∨ i = C1Steps.i6 ∨ i = C1Steps.i8 p ∨
      i = C1Steps.i10 ∨ i = C1Steps.i12 ∨ i = C1Steps.i16 ∨ i = C1Steps.i14 := by simp) :
    (⟨s.pc, s.reg 2#5, Lantern.Proofs.RISCV64.lantern_compute_start_slot_at_epoch.dataAccessesAt s i, none⟩ : Event) =
      mkEvent s i := by
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  cases p <;> rfl

private theorem eval_c1_walk {canRead : Addr → Nat → Bool}
    (p : Preset) (c1Base : Addr) (a1 : ComputeStartSlotAtEpoch.Args)
    (_hp : a1.preset = p)
    (m0 : SailMachine) (s0 : CPU)
    (hagree : StateAgrees canRead m0 s0) (hboard : ScalarBoard m0)
    (hrw : ∀ q, canRead q 1 = true → RAMWindow q 1)
    (hwin : RAMWindow c1Base (Lantern.Proofs.RISCV64.lantern_compute_start_slot_at_epoch.presetBytes p).size)
    (hba : c1Base.toNat % 4 = 0)
    (himg : ∀ i < (Lantern.Proofs.RISCV64.lantern_compute_start_slot_at_epoch.presetBytes p).size,
      s0.mem (c1Base + BitVec.ofNat 64 i) = Lantern.Proofs.RISCV64.lantern_compute_start_slot_at_epoch.linkedByte p i)
    (himgRead : ∀ q, Within c1Base.toNat (Lantern.Proofs.RISCV64.lantern_compute_start_slot_at_epoch.presetBytes p).size q →
      canRead q 1 = true)
    (hpc : s0.pc = c1Base)
    (ha0 : s0.reg 10#5 = addr a1.epoch) (ha1 : s0.reg 11#5 = addr a1.out)
    (hra : (s0.reg 1#5).toNat % 2 = 0)
    (hfit_ep : Fits a1.epoch 8) (hep_al : a1.epoch % 8 = 0)
    (hperm_ep : ∀ j < 8, canRead (addr a1.epoch + BitVec.ofNat 64 j) 1 = true)
    (hfit_out : Fits a1.out 8) (hout_al : a1.out % 8 = 0)
    (hperm_out : ∀ j < 8, canRead (addr a1.out + BitVec.ofNat 64 j) 1 = true)
    (hDisjOut : ∀ q, Within c1Base.toNat (Lantern.Proofs.RISCV64.lantern_compute_start_slot_at_epoch.presetBytes p).size q → ¬Within a1.out 8 q) :
    ∃ mc fc evsC,
      ScalarBoard mc ∧ StateAgrees canRead mc fc ∧
      Lantern.Proofs.RISCV64.lantern_compute_start_slot_at_epoch.SailWalk canRead m0 s0 mc fc evsC ∧
      (∀ mf f tail, SailDWalk canRead 0 mc fc mf f tail → SailDWalk canRead 1 m0 s0 mf f (evsC ++ tail)) ∧
      evsC.length = (if u64At s0.mem a1.epoch >>> ComputeStartSlotAtEpoch.shiftLimit p = 0 then 7 else 5) ∧
      (∀ ev ∈ evsC, ev.sp = s0.reg 2#5 ∧ ev.target = none) ∧
      ((evsC.flatMap (·.accesses)).filter (fun d => d.write == false)).flatMap DataAccess.addresses =
        (List.range 8).map (fun j => addr a1.epoch + BitVec.ofNat 64 j) ∧
      ((evsC.flatMap (·.accesses)).filter (fun d => d.write == true)).flatMap DataAccess.addresses =
        (if u64At s0.mem a1.epoch >>> ComputeStartSlotAtEpoch.shiftLimit p = 0 then
          (List.range 8).map (fun j => addr a1.out + BitVec.ofNat 64 j) else []) := by
  have hpc0 : s0.pc = c1Base + BitVec.ofNat 64 0 := by simpa using hpc
  obtain ⟨m1, hm1, hb1, hag1⟩ :=
    C1Steps.step_00 p m0 s0 c1Base a1 hfit_ep hep_al hagree hboard hwin hba himg himgRead hrw hpc0 ha0 hperm_ep
  obtain ⟨s1, hs1_r⟩ : ∃ s1, s1 = cpuStep s0 C1Steps.i0 := ⟨_, rfl⟩
  have hs1_eq : s1 = Lantern.Proofs.RISCV64.lantern_compute_start_slot_at_epoch.cpuStep s0 C1Steps.i0 :=
    hs1_r.trans (c1_cpuStep_eq p s0 C1Steps.i0 hra).symm
  rw [← hs1_eq] at hag1
  have hs1_def : s1 = cpuPut (cpuAdvance s0 2) 12#5 (read64Mem s0.mem (s0.reg 10#5)) := by
    rw [hs1_eq, C1Steps.cpuStep_i0]
  have hs1_pc : s1.pc = c1Base + BitVec.ofNat 64 2 := by
    rw [hs1_def, cpuPut_pc]; simp [cpuAdvance, hpc0]
  have hs1_mem : s1.mem = s0.mem := by rw [hs1_def, cpuPut_mem, cpuAdvance_mem]
  have hs1_12 : s1.reg 12#5 = BitVec.ofNat 64 (u64At s0.mem a1.epoch) := by
    rw [hs1_def, cpuPut_reg]; simp [ha0, read64Mem_eq_ofNat_u64At s0.mem a1.epoch hfit_ep]
  have hs1_11 : s1.reg 11#5 = addr a1.out := by rw [hs1_def, cpuPut_reg]; simp [ha1]
  have hs1_1 : s1.reg 1#5 = s0.reg 1#5 := by rw [hs1_def, cpuPut_reg]; simp
  have hs1_2 : s1.reg 2#5 = s0.reg 2#5 := by rw [hs1_def, cpuPut_reg]; simp
  have hs1_img : ∀ i < (Lantern.Proofs.RISCV64.lantern_compute_start_slot_at_epoch.presetBytes p).size,
      s1.mem (c1Base + BitVec.ofNat 64 i) = Lantern.Proofs.RISCV64.lantern_compute_start_slot_at_epoch.linkedByte p i := by
    simpa [hs1_mem] using himg
  obtain ⟨m2, hm2, hb2, hag2⟩ := C1Steps.step_02 p m1 s1 c1Base hag1 hb1 hwin hba hs1_img himgRead hs1_pc
  obtain ⟨s2, hs2_r⟩ : ∃ s2, s2 = cpuStep s1 (C1Steps.i2 p) := ⟨_, rfl⟩
  have hs2_eq : s2 = Lantern.Proofs.RISCV64.lantern_compute_start_slot_at_epoch.cpuStep s1 (C1Steps.i2 p) :=
    hs2_r.trans (c1_cpuStep_eq p s1 (C1Steps.i2 p) (hs1_1 ▸ hra)).symm
  rw [← hs2_eq] at hag2
  have hs2_def : s2 = cpuPut (cpuAdvance s1 4) 13#5 (s1.reg 12#5 >>> ComputeStartSlotAtEpoch.shiftLimit p) := by
    rw [hs2_eq, C1Steps.cpuStep_i2]
  have hs2_pc : s2.pc = c1Base + BitVec.ofNat 64 6 := by
    rw [hs2_def, cpuPut_pc, cpuAdvance_pc, hs1_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs2_mem : s2.mem = s0.mem := by rw [hs2_def, cpuPut_mem, cpuAdvance_mem, hs1_mem]
  have hs2_13 : s2.reg 13#5 = BitVec.ofNat 64 (u64At s0.mem a1.epoch >>> ComputeStartSlotAtEpoch.shiftLimit p) := by
    rw [hs2_def, cpuPut_reg]; simp [hs1_12]
    apply BitVec.eq_of_toNat_eq
    have hlt1 : u64At s0.mem a1.epoch < 2 ^ 64 := u64At_lt s0.mem a1.epoch
    have hlt2 : u64At s0.mem a1.epoch >>> ComputeStartSlotAtEpoch.shiftLimit p < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) hlt1
    simp [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2]
  have hs2_12 : s2.reg 12#5 = BitVec.ofNat 64 (u64At s0.mem a1.epoch) := by rw [hs2_def, cpuPut_reg]; simp [hs1_12]
  have hs2_11 : s2.reg 11#5 = addr a1.out := by rw [hs2_def, cpuPut_reg]; simp [hs1_11]
  have hs2_1 : s2.reg 1#5 = s0.reg 1#5 := by rw [hs2_def, cpuPut_reg]; simp [hs1_1]
  have hs2_2 : s2.reg 2#5 = s0.reg 2#5 := by rw [hs2_def, cpuPut_reg]; simp [hs1_2]
  have hs2_img : ∀ i < (Lantern.Proofs.RISCV64.lantern_compute_start_slot_at_epoch.presetBytes p).size,
      s2.mem (c1Base + BitVec.ofNat 64 i) = Lantern.Proofs.RISCV64.lantern_compute_start_slot_at_epoch.linkedByte p i := by
    simpa [hs2_mem] using himg
  obtain ⟨m3, hm3, hb3, hag3⟩ := C1Steps.step_06 p m2 s2 c1Base hag2 hb2 hwin hba hs2_img himgRead hs2_pc
  obtain ⟨s3, hs3_r⟩ : ∃ s3, s3 = cpuStep s2 C1Steps.i6 := ⟨_, rfl⟩
  have hs3_eq : s3 = Lantern.Proofs.RISCV64.lantern_compute_start_slot_at_epoch.cpuStep s2 C1Steps.i6 :=
    hs3_r.trans (c1_cpuStep_eq p s2 C1Steps.i6 (hs2_1 ▸ hra)).symm
  rw [← hs3_eq] at hag3
  have hs3_def : s3 = if s2.reg 13#5 ≠ 0#64 then { s2 with pc := s2.pc + 10#64 } else cpuAdvance s2 2 := by
    rw [hs3_eq, C1Steps.cpuStep_i6]
  have hs3_nz_iff : (s2.reg 13#5 ≠ 0#64) ↔
      u64At s0.mem a1.epoch >>> ComputeStartSlotAtEpoch.shiftLimit p ≠ 0 := by
    rw [hs2_13]; constructor
    · intro hne heq; apply hne; rw [heq]
    · intro hne heq; apply hne
      have h1 := congrArg BitVec.toNat heq
      have hlt : u64At s0.mem a1.epoch >>> ComputeStartSlotAtEpoch.shiftLimit p < 2 ^ 64 :=
        Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) (u64At_lt s0.mem a1.epoch)
      simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] using h1
  have hda0 : dataAccessesAt s0 C1Steps.i0 = [⟨false, addr a1.epoch, 8⟩] := by simp [dataAccessesAt, C1Steps.i0, ha0]
  have hda1 : dataAccessesAt s1 (C1Steps.i2 p) = [] := by cases p <;> rfl
  have hda2 : dataAccessesAt s2 C1Steps.i6 = [] := rfl
  by_cases hsh0 : u64At s0.mem a1.epoch >>> ComputeStartSlotAtEpoch.shiftLimit p = 0
  · have hnot : ¬(s2.reg 13#5 ≠ 0#64) := fun h => hs3_nz_iff.mp h hsh0
    have hs3_val : s3 = cpuAdvance s2 2 := by rw [hs3_def]; simp [hnot]
    have hs3_pc : s3.pc = c1Base + BitVec.ofNat 64 8 := by
      rw [hs3_val]; simp [cpuAdvance, hs2_pc]; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have hs3_mem : s3.mem = s0.mem := by rw [hs3_val, cpuAdvance_mem, hs2_mem]
    have hs3_12 : s3.reg 12#5 = BitVec.ofNat 64 (u64At s0.mem a1.epoch) := by rw [hs3_val]; exact hs2_12
    have hs3_11 : s3.reg 11#5 = addr a1.out := by rw [hs3_val]; exact hs2_11
    have hs3_1 : s3.reg 1#5 = s0.reg 1#5 := by rw [hs3_val]; exact hs2_1
    have hs3_2 : s3.reg 2#5 = s0.reg 2#5 := by rw [hs3_val]; exact hs2_2
    have hs3_img : ∀ i < (Lantern.Proofs.RISCV64.lantern_compute_start_slot_at_epoch.presetBytes p).size,
        s3.mem (c1Base + BitVec.ofNat 64 i) = Lantern.Proofs.RISCV64.lantern_compute_start_slot_at_epoch.linkedByte p i := by
      simpa [hs3_mem] using himg
    obtain ⟨m4, hm4, hb4, hag4⟩ := C1Steps.step_08 p m3 s3 c1Base hag3 hb3 hwin hba hs3_img himgRead hs3_pc
    obtain ⟨s4, hs4_r⟩ : ∃ s4, s4 = cpuStep s3 (C1Steps.i8 p) := ⟨_, rfl⟩
    have hs4_eq : s4 = Lantern.Proofs.RISCV64.lantern_compute_start_slot_at_epoch.cpuStep s3 (C1Steps.i8 p) :=
      hs4_r.trans (c1_cpuStep_eq p s3 (C1Steps.i8 p) (hs3_1 ▸ hra)).symm
    rw [← hs4_eq] at hag4
    have hs4_def : s4 = cpuPut (cpuAdvance s3 2) 12#5 (s3.reg 12#5 <<< ComputeStartSlotAtEpoch.log2SlotsPerEpoch p) := by
      rw [hs4_eq, C1Steps.cpuStep_i8]
    have hs4_pc : s4.pc = c1Base + BitVec.ofNat 64 10 := by
      rw [hs4_def, cpuPut_pc, cpuAdvance_pc, hs3_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hs4_mem : s4.mem = s0.mem := by rw [hs4_def, cpuPut_mem, cpuAdvance_mem, hs3_mem]
    have hs4_11 : s4.reg 11#5 = addr a1.out := by rw [hs4_def, cpuPut_reg]; simp [hs3_11]
    have hs4_1 : s4.reg 1#5 = s0.reg 1#5 := by rw [hs4_def, cpuPut_reg]; simp [hs3_1]
    have hs4_2 : s4.reg 2#5 = s0.reg 2#5 := by rw [hs4_def, cpuPut_reg]; simp [hs3_2]
    have hs4_img : ∀ i < (Lantern.Proofs.RISCV64.lantern_compute_start_slot_at_epoch.presetBytes p).size,
        s4.mem (c1Base + BitVec.ofNat 64 i) = Lantern.Proofs.RISCV64.lantern_compute_start_slot_at_epoch.linkedByte p i := by
      simpa [hs4_mem] using himg
    obtain ⟨m5, hm5, hb5, hag5⟩ :=
      C1Steps.step_0a p m4 s4 c1Base a1 hfit_out hout_al hag4 hb4 hwin hba hs4_img himgRead hrw hs4_pc hs4_11 hperm_out
    obtain ⟨s5, hs5_r⟩ : ∃ s5, s5 = cpuStep s4 C1Steps.i10 := ⟨_, rfl⟩
    have hs5_eq : s5 = Lantern.Proofs.RISCV64.lantern_compute_start_slot_at_epoch.cpuStep s4 C1Steps.i10 :=
      hs5_r.trans (c1_cpuStep_eq p s4 C1Steps.i10 (hs4_1 ▸ hra)).symm
    rw [← hs5_eq] at hag5
    have hst_eq : ∀ mm aa vv, Lantern.Proofs.RISCV64.lantern_compute_start_slot_at_epoch.store64Mem mm aa vv =
        store64Mem mm aa vv := fun _ _ _ => rfl
    have hs5_def : s5 = { cpuAdvance s4 2 with mem := store64Mem s4.mem (s4.reg 11#5) (s4.reg 12#5) } := by
      rw [hs5_eq, C1Steps.cpuStep_i10, hst_eq]
    have hs5_pc : s5.pc = c1Base + BitVec.ofNat 64 12 := by
      rw [hs5_def]; simp [cpuAdvance, hs4_pc]; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have hs5_1 : s5.reg 1#5 = s0.reg 1#5 := by rw [hs5_def]; exact hs4_1
    have hs5_2 : s5.reg 2#5 = s0.reg 2#5 := by rw [hs5_def]; exact hs4_2
    have hs5_img : ∀ i < (Lantern.Proofs.RISCV64.lantern_compute_start_slot_at_epoch.presetBytes p).size,
        s5.mem (c1Base + BitVec.ofNat 64 i) = Lantern.Proofs.RISCV64.lantern_compute_start_slot_at_epoch.linkedByte p i := by
      intro i hi
      have hnw : ¬Within a1.out 8 (c1Base + BitVec.ofNat 64 i) := by
        apply hDisjOut
        have hno := hwin.noWrap
        unfold Within
        rw [BitVec.toNat_add, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : c1Base.toNat + i < 2 ^ 64)]
        omega
      have hs5_out : s5.mem (c1Base + BitVec.ofNat 64 i) = s4.mem (c1Base + BitVec.ofNat 64 i) := by
        rw [hs5_def, hs4_11]
        have hne : ∀ k < 8, c1Base + BitVec.ofNat 64 i ≠ addr a1.out + BitVec.ofNat 64 k := fun k hk heq => by
          apply hnw; rw [heq]; exact C1Steps.within_of_add hfit_out hk
        have h0 := hne 0 (by omega); simp only [BitVec.add_zero] at h0
        have h1 := hne 1 (by omega); have h2 := hne 2 (by omega); have h3 := hne 3 (by omega)
        have h4 := hne 4 (by omega); have h5 := hne 5 (by omega); have h6 := hne 6 (by omega); have h7 := hne 7 (by omega)
        simp [Lantern.Proofs.RISCV64.SailData.Mem.store64Mem, h0, h1, h2, h3, h4, h5, h6, h7]
      rw [hs5_out]; exact hs4_img i hi
    obtain ⟨m6, hm6, hb6, hag6⟩ :=
      C1Steps.step_li p m5 s5 c1Base 12 (0x4501#16) 0#6 C1Steps.i12 rfl
        (by rw [C1Steps.presetBytes_size]; decide) (C1Steps.lh_0c p) (by decide)
        (C1Steps.dec_0c m5 hb5) (by decide) hag5 hb5 hwin hba hs5_img himgRead hs5_pc (by decide)
    obtain ⟨s6, hs6_r⟩ : ∃ s6, s6 = cpuStep s5 C1Steps.i12 := ⟨_, rfl⟩
    have hs6_eq : s6 = Lantern.Proofs.RISCV64.lantern_compute_start_slot_at_epoch.cpuStep s5 C1Steps.i12 :=
      hs6_r.trans (c1_cpuStep_eq p s5 C1Steps.i12 (hs5_1 ▸ hra)).symm
    have hs6_def : s6 = cpuPut (cpuAdvance s5 2) 10#5 0#64 := by rw [hs6_eq, C1Steps.cpuStep_i12]
    have hag6' : StateAgrees canRead m6 s6 := by
      rw [hs6_def]; simpa [show (0#6 : BitVec 6).signExtend 64 = 0#64 from rfl] using hag6
    have hs6_pc : s6.pc = c1Base + BitVec.ofNat 64 14 := by
      rw [hs6_def, cpuPut_pc, cpuAdvance_pc, hs5_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hs6_1 : s6.reg 1#5 = s0.reg 1#5 := by rw [hs6_def, cpuPut_reg]; simp [hs5_1]
    have hs6_2 : s6.reg 2#5 = s0.reg 2#5 := by rw [hs6_def, cpuPut_reg]; simp [hs5_2]
    have hs6_img : ∀ i < (Lantern.Proofs.RISCV64.lantern_compute_start_slot_at_epoch.presetBytes p).size,
        s6.mem (c1Base + BitVec.ofNat 64 i) = Lantern.Proofs.RISCV64.lantern_compute_start_slot_at_epoch.linkedByte p i := by
      rw [hs6_def, cpuPut_mem, cpuAdvance_mem]; exact hs5_img
    obtain ⟨m7, hm7, hb7, hag7⟩ :=
      C1Steps.step_ret_at p m6 s6 c1Base 14 (by rw [C1Steps.presetBytes_size]; decide)
        (C1Steps.lh_0e p) hag6' hb6 hwin hba hs6_img himgRead hs6_pc (by decide) (hs6_1 ▸ hra)
    obtain ⟨s7, hs7_r⟩ : ∃ s7, s7 = cpuStep s6 C1Steps.i14 := ⟨_, rfl⟩
    have hs7_eq : s7 = Lantern.Proofs.RISCV64.lantern_compute_start_slot_at_epoch.cpuStep s6 C1Steps.i14 :=
      hs7_r.trans (c1_cpuStep_eq p s6 C1Steps.i14 (hs6_1 ▸ hra)).symm
    rw [← hs7_eq] at hag7
    let evs := [mkEvent s0 C1Steps.i0, mkEvent s1 (C1Steps.i2 p), mkEvent s2 C1Steps.i6,
      mkEvent s3 (C1Steps.i8 p), mkEvent s4 C1Steps.i10, mkEvent s5 C1Steps.i12, mkEvent s6 C1Steps.i14]
    have hda3 : dataAccessesAt s3 (C1Steps.i8 p) = [] := by cases p <;> rfl
    have hda4 : dataAccessesAt s4 C1Steps.i10 = [⟨true, addr a1.out, 8⟩] := by simp [dataAccessesAt, C1Steps.i10, hs4_11]
    have hda5 : dataAccessesAt s5 C1Steps.i12 = [] := rfl
    have hda6 : dataAccessesAt s6 C1Steps.i14 = [] := rfl
    refine ⟨m7, s7, evs, hb7, hag7, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [evs]
      rw [← c1_mkEvent_eq p s0 C1Steps.i0, ← c1_mkEvent_eq p s1 (C1Steps.i2 p),
        ← c1_mkEvent_eq p s2 C1Steps.i6, ← c1_mkEvent_eq p s3 (C1Steps.i8 p),
        ← c1_mkEvent_eq p s4 C1Steps.i10, ← c1_mkEvent_eq p s5 C1Steps.i12,
        ← c1_mkEvent_eq p s6 C1Steps.i14]
      exact .step (by intro h; injection h with h; cases h) hm1 hs1_eq hag1
        (.step (by cases p <;> (intro h; cases h)) hm2 hs2_eq hag2
        (.step (by intro h; injection h with h; cases h) hm3 hs3_eq hag3
        (.step (by cases p <;> (intro h; first | cases h | (injection h with h; cases h))) hm4 hs4_eq hag4
        (.step (by intro h; injection h with h; cases h) hm5 hs5_eq hag5
        (.step (by intro h; injection h with h; cases h) hm6 hs6_eq hag6'
        (.last rfl hm7 hs7_eq hag7))))))
    · intro mf f tail hTail
      dsimp only [evs]
      exact .step (c1_isCall_false p C1Steps.i0) (c1_isRet_false p C1Steps.i0) hm1 hs1_r hag1
        (.step (c1_isCall_false p (C1Steps.i2 p)) (c1_isRet_false p (C1Steps.i2 p)) hm2 hs2_r hag2
        (.step (c1_isCall_false p C1Steps.i6) (c1_isRet_false p C1Steps.i6) hm3 hs3_r hag3
        (.step (c1_isCall_false p (C1Steps.i8 p)) (c1_isRet_false p (C1Steps.i8 p)) hm4 hs4_r hag4
        (.step (c1_isCall_false p C1Steps.i10) (c1_isRet_false p C1Steps.i10) hm5 hs5_r hag5
        (.step (c1_isCall_false p C1Steps.i12) (c1_isRet_false p C1Steps.i12) hm6 hs6_r hag6'
        (.ret rfl hm7 hs7_r hag7 hTail))))))
    · simp [evs, hsh0]
    · intro ev hev; simp only [evs, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨rfl, rfl⟩
      · exact ⟨hs1_2, by cases p <;> rfl⟩
      · exact ⟨hs2_2, rfl⟩
      · exact ⟨hs3_2, by cases p <;> rfl⟩
      · exact ⟨hs4_2, rfl⟩
      · exact ⟨hs5_2, rfl⟩
      · exact ⟨hs6_2, rfl⟩
    · simp [evs, mkEvent, hda0, hda1, hda2, hda3, hda4, hda5, hda6, DataAccess.addresses]
    · simp [evs, mkEvent, hsh0, hda0, hda1, hda2, hda3, hda4, hda5, hda6, DataAccess.addresses]
  · have hnz : s2.reg 13#5 ≠ 0#64 := hs3_nz_iff.mpr hsh0
    have hs3_val : s3 = { s2 with pc := s2.pc + 10#64 } := by rw [hs3_def]; simp [hnz]
    have hs3_pc : s3.pc = c1Base + BitVec.ofNat 64 16 := by
      rw [hs3_val]; dsimp; rw [hs2_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hs3_mem : s3.mem = s0.mem := by rw [hs3_val]; exact hs2_mem
    have hs3_1 : s3.reg 1#5 = s0.reg 1#5 := by rw [hs3_val]; exact hs2_1
    have hs3_2 : s3.reg 2#5 = s0.reg 2#5 := by rw [hs3_val]; exact hs2_2
    have hs3_img : ∀ i < (Lantern.Proofs.RISCV64.lantern_compute_start_slot_at_epoch.presetBytes p).size,
        s3.mem (c1Base + BitVec.ofNat 64 i) = Lantern.Proofs.RISCV64.lantern_compute_start_slot_at_epoch.linkedByte p i := by
      simpa [hs3_mem] using himg
    obtain ⟨m4, hm4, hb4, hag4⟩ :=
      C1Steps.step_li p m3 s3 c1Base 16 (0x4511#16) 4#6 C1Steps.i16 rfl
        (by rw [C1Steps.presetBytes_size]; decide) (C1Steps.lh_10 p) (by decide)
        (C1Steps.dec_10 m3 hb3) (by decide) hag3 hb3 hwin hba hs3_img himgRead hs3_pc (by decide)
    obtain ⟨s4, hs4_r⟩ : ∃ s4, s4 = cpuStep s3 C1Steps.i16 := ⟨_, rfl⟩
    have hs4_eq : s4 = Lantern.Proofs.RISCV64.lantern_compute_start_slot_at_epoch.cpuStep s3 C1Steps.i16 :=
      hs4_r.trans (c1_cpuStep_eq p s3 C1Steps.i16 (hs3_1 ▸ hra)).symm
    have hs4_def : s4 = cpuPut (cpuAdvance s3 2) 10#5 4#64 := by rw [hs4_eq, C1Steps.cpuStep_i16]
    have hag4' : StateAgrees canRead m4 s4 := by
      rw [hs4_def]; simpa [show (4#6 : BitVec 6).signExtend 64 = 4#64 from rfl] using hag4
    have hs4_pc : s4.pc = c1Base + BitVec.ofNat 64 18 := by
      rw [hs4_def, cpuPut_pc, cpuAdvance_pc, hs3_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hs4_mem : s4.mem = s0.mem := by rw [hs4_def, cpuPut_mem, cpuAdvance_mem, hs3_mem]
    have hs4_1 : s4.reg 1#5 = s0.reg 1#5 := by rw [hs4_def, cpuPut_reg]; simp [hs3_1]
    have hs4_2 : s4.reg 2#5 = s0.reg 2#5 := by rw [hs4_def, cpuPut_reg]; simp [hs3_2]
    have hs4_img : ∀ i < (Lantern.Proofs.RISCV64.lantern_compute_start_slot_at_epoch.presetBytes p).size,
        s4.mem (c1Base + BitVec.ofNat 64 i) = Lantern.Proofs.RISCV64.lantern_compute_start_slot_at_epoch.linkedByte p i := by
      simpa [hs4_mem] using himg
    obtain ⟨m5, hm5, hb5, hag5⟩ :=
      C1Steps.step_ret_at p m4 s4 c1Base 18 (by rw [C1Steps.presetBytes_size]; decide)
        (C1Steps.lh_12 p) hag4' hb4 hwin hba hs4_img himgRead hs4_pc (by decide) (hs4_1 ▸ hra)
    obtain ⟨s5, hs5_r⟩ : ∃ s5, s5 = cpuStep s4 C1Steps.i14 := ⟨_, rfl⟩
    have hs5_eq : s5 = Lantern.Proofs.RISCV64.lantern_compute_start_slot_at_epoch.cpuStep s4 C1Steps.i14 :=
      hs5_r.trans (c1_cpuStep_eq p s4 C1Steps.i14 (hs4_1 ▸ hra)).symm
    rw [← hs5_eq] at hag5
    have hda3 : dataAccessesAt s3 C1Steps.i16 = [] := rfl
    have hda4 : dataAccessesAt s4 C1Steps.i14 = [] := rfl
    let evs := [mkEvent s0 C1Steps.i0, mkEvent s1 (C1Steps.i2 p), mkEvent s2 C1Steps.i6,
      mkEvent s3 C1Steps.i16, mkEvent s4 C1Steps.i14]
    refine ⟨m5, s5, evs, hb5, hag5, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [evs]
      rw [← c1_mkEvent_eq p s0 C1Steps.i0, ← c1_mkEvent_eq p s1 (C1Steps.i2 p),
        ← c1_mkEvent_eq p s2 C1Steps.i6, ← c1_mkEvent_eq p s3 C1Steps.i16,
        ← c1_mkEvent_eq p s4 C1Steps.i14]
      exact .step (by intro h; injection h with h; cases h) hm1 hs1_eq hag1
        (.step (by cases p <;> (intro h; cases h)) hm2 hs2_eq hag2
        (.step (by intro h; injection h with h; cases h) hm3 hs3_eq hag3
        (.step (by intro h; injection h with h; cases h) hm4 hs4_eq hag4'
        (.last rfl hm5 hs5_eq hag5))))
    · intro mf f tail hTail
      dsimp only [evs]
      exact .step (c1_isCall_false p C1Steps.i0) (c1_isRet_false p C1Steps.i0) hm1 hs1_r hag1
        (.step (c1_isCall_false p (C1Steps.i2 p)) (c1_isRet_false p (C1Steps.i2 p)) hm2 hs2_r hag2
        (.step (c1_isCall_false p C1Steps.i6) (c1_isRet_false p C1Steps.i6) hm3 hs3_r hag3
        (.step (c1_isCall_false p C1Steps.i16) (c1_isRet_false p C1Steps.i16) hm4 hs4_r hag4'
        (.ret rfl hm5 hs5_r hag5 hTail))))
    · simp [evs, hsh0]
    · intro ev hev; simp only [evs, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl | rfl | rfl
      · exact ⟨rfl, rfl⟩
      · exact ⟨hs1_2, by cases p <;> rfl⟩
      · exact ⟨hs2_2, rfl⟩
      · exact ⟨hs3_2, rfl⟩
      · exact ⟨hs4_2, rfl⟩
    have hda3 : dataAccessesAt s3 C1Steps.i16 = [] := rfl
    have hda4 : dataAccessesAt s4 C1Steps.i14 = [] := rfl
    · simp [evs, mkEvent, hda0, hda1, hda2, hda3, hda4, DataAccess.addresses]
    · simp [evs, mkEvent, hsh0, hda0, hda1, hda2, hda3, hda4]

private theorem c2_isCall_false (i : instruction)
    (hi : i = C2Steps.iCldSlot ∨ i = C2Steps.iCldSSlot ∨
      i = C2Steps.imBgeu ∨ i = C2Steps.inBgeu ∨ i = C2Steps.iSub ∨
      i = C2Steps.imClui2 ∨ i = C2Steps.inAddi40 ∨ i = C2Steps.iBltu ∨
      i = C2Steps.imCaddiM1 ∨ i = C2Steps.inAddi3f ∨
      i = C2Steps.iCand ∨ i = C2Steps.iAddiB8 ∨ i = C2Steps.iCslli5 ∨ i = C2Steps.iCaddSrc ∨
      i = C2Steps.it0 ∨ i = C2Steps.it1 ∨ i = C2Steps.it2 ∨ i = C2Steps.it3 ∨
      i = C2Steps.it4 ∨ i = C2Steps.it5 ∨ i = C2Steps.it6 ∨ i = C2Steps.it7 ∨
      i = C2Steps.it8 ∨ i = C2Steps.iErrLi ∨ i = C2Steps.it9 := by
        first | simp | (dsimp; split <;> simp)) :
    isCall i = false := by
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem c2_isRet_false (i : instruction)
    (hi : i = C2Steps.iCldSlot ∨ i = C2Steps.iCldSSlot ∨
      i = C2Steps.imBgeu ∨ i = C2Steps.inBgeu ∨ i = C2Steps.iSub ∨
      i = C2Steps.imClui2 ∨ i = C2Steps.inAddi40 ∨ i = C2Steps.iBltu ∨
      i = C2Steps.imCaddiM1 ∨ i = C2Steps.inAddi3f ∨
      i = C2Steps.iCand ∨ i = C2Steps.iAddiB8 ∨ i = C2Steps.iCslli5 ∨ i = C2Steps.iCaddSrc ∨
      i = C2Steps.it0 ∨ i = C2Steps.it1 ∨ i = C2Steps.it2 ∨ i = C2Steps.it3 ∨
      i = C2Steps.it4 ∨ i = C2Steps.it5 ∨ i = C2Steps.it6 ∨ i = C2Steps.it7 ∨
      i = C2Steps.it8 ∨ i = C2Steps.iErrLi := by
        first | simp | (dsimp; split <;> simp)) :
    isRet i = false := by
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem c2_instRet_false (i : instruction)
    (hi : i = C2Steps.iCldSlot ∨ i = C2Steps.iCldSSlot ∨
      i = C2Steps.imBgeu ∨ i = C2Steps.inBgeu ∨ i = C2Steps.iSub ∨
      i = C2Steps.imClui2 ∨ i = C2Steps.inAddi40 ∨ i = C2Steps.iBltu ∨
      i = C2Steps.imCaddiM1 ∨ i = C2Steps.inAddi3f ∨
      i = C2Steps.iCand ∨ i = C2Steps.iAddiB8 ∨ i = C2Steps.iCslli5 ∨ i = C2Steps.iCaddSrc ∨
      i = C2Steps.it0 ∨ i = C2Steps.it1 ∨ i = C2Steps.it2 ∨ i = C2Steps.it3 ∨
      i = C2Steps.it4 ∨ i = C2Steps.it5 ∨ i = C2Steps.it6 ∨ i = C2Steps.it7 ∨
      i = C2Steps.it8 ∨ i = C2Steps.iErrLi := by
        first | simp | (dsimp; split <;> simp)) :
    Lantern.RISCV64.lantern_get_block_root_at_slot.instRet i = false := by
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem c2_cpuStep_eq (s : CPU) (i : instruction)
    (hi : i = C2Steps.iCldSlot ∨ i = C2Steps.iCldSSlot ∨
      i = C2Steps.imBgeu ∨ i = C2Steps.inBgeu ∨ i = C2Steps.iSub ∨
      i = C2Steps.imClui2 ∨ i = C2Steps.inAddi40 ∨ i = C2Steps.iBltu ∨
      i = C2Steps.imCaddiM1 ∨ i = C2Steps.inAddi3f ∨
      i = C2Steps.iCand ∨ i = C2Steps.iAddiB8 ∨ i = C2Steps.iCslli5 ∨ i = C2Steps.iCaddSrc ∨
      i = C2Steps.it0 ∨ i = C2Steps.it1 ∨ i = C2Steps.it2 ∨ i = C2Steps.it3 ∨
      i = C2Steps.it4 ∨ i = C2Steps.it5 ∨ i = C2Steps.it6 ∨ i = C2Steps.it7 ∨
      i = C2Steps.it8 ∨ i = C2Steps.iErrLi ∨ i = C2Steps.it9 := by
        first | simp | (dsimp; split <;> simp)) :
    Lantern.RISCV64.lantern_get_block_root_at_slot.cpuStep s i = cpuStep s i := by
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem c2_mkEvent_eq (s : CPU) (i : instruction)
    (hi : i = C2Steps.iCldSlot ∨ i = C2Steps.iCldSSlot ∨
      i = C2Steps.imBgeu ∨ i = C2Steps.inBgeu ∨ i = C2Steps.iSub ∨
      i = C2Steps.imClui2 ∨ i = C2Steps.inAddi40 ∨ i = C2Steps.iBltu ∨
      i = C2Steps.imCaddiM1 ∨ i = C2Steps.inAddi3f ∨
      i = C2Steps.iCand ∨ i = C2Steps.iAddiB8 ∨ i = C2Steps.iCslli5 ∨ i = C2Steps.iCaddSrc ∨
      i = C2Steps.it0 ∨ i = C2Steps.it1 ∨ i = C2Steps.it2 ∨ i = C2Steps.it3 ∨
      i = C2Steps.it4 ∨ i = C2Steps.it5 ∨ i = C2Steps.it6 ∨ i = C2Steps.it7 ∨
      i = C2Steps.it8 ∨ i = C2Steps.iErrLi ∨ i = C2Steps.it9 := by
        first | simp | (dsimp; split <;> simp)) :
    (⟨s.pc, s.reg 2#5, Lantern.RISCV64.lantern_get_block_root_at_slot.dataAccessesAt s i, none⟩ : Event) =
      mkEvent s i := by
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem u64At_lt (mem : Lantern.Reference.Memory) (a : Nat) :
    u64At mem a < 2 ^ 64 := by
  unfold u64At
  exact readLE_lt mem a 8

private theorem c2_tail_bounds (p : Preset) (idx : Nat) (hidx : idx < GetBlockRootAtSlot.slotsPerHistoricalRoot p) :
    GetBlockRootAtSlot.beaconStateBlockRootsOffset + 32 * idx + 32 ≤ GetBlockRootAtSlot.beaconStateMinBytes p := by
  cases p <;> simp only [GetBlockRootAtSlot.slotsPerHistoricalRoot, GetBlockRootAtSlot.beaconStateBlockRootsOffset,
    GetBlockRootAtSlot.beaconStateMinBytes] at hidx ⊢ <;> omega

private theorem c2_beaconState_bounds (p : Preset) :
    GetBlockRootAtSlot.beaconStateBlockRootsOffset + 32 * GetBlockRootAtSlot.slotsPerHistoricalRoot p ≤
      GetBlockRootAtSlot.beaconStateMinBytes p := by
  cases p <;> decide

private theorem c2_code_mem_eq_store64 {p : Preset} {c2Base : Addr} {mem0 mem1 : Lantern.Reference.Memory}
    {offNat : Nat} (hpl : Lantern.RISCV64.lantern_get_block_root_at_slot.CodePlaced p c2Base mem0)
    (hDisj : ∀ q, Within c2Base.toNat (Lantern.RISCV64.lantern_get_block_root_at_slot.fetchTextBytes p) q →
      ¬Within offNat 32 q)
    (hOutside : ∀ q, ¬Within offNat 32 q → mem1 q = mem0 q) :
    Lantern.RISCV64.lantern_get_block_root_at_slot.CodePlaced p c2Base mem1 := by
  refine ⟨hpl.1, hpl.2.1, fun i hi => ?_⟩
  have hle : Lantern.RISCV64.lantern_get_block_root_at_slot.presetTextBytes p ≤
      Lantern.RISCV64.lantern_get_block_root_at_slot.fetchTextBytes p := by cases p <;> decide
  have hin : Within c2Base.toNat (Lantern.RISCV64.lantern_get_block_root_at_slot.fetchTextBytes p)
      (c2Base + BitVec.ofNat 64 i) := by
    have hlt64 : c2Base.toNat + i < 2 ^ 64 := by have := hpl.1.2; omega
    unfold Within
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
      Nat.mod_eq_of_lt hlt64]
    omega
  rw [hOutside _ (hDisj _ hin)]
  exact hpl.2.2 i hi

private theorem store64Mem_outside_32 (mem : Lantern.Reference.Memory) (base off : Nat)
    (hoff : off + 8 ≤ 32) (hfit : Fits base 32) (val : BitVec 64)
    (q : Addr) (hq : ¬Within base 32 q) :
    store64Mem mem (addr (base + off)) val q = mem q := by
  apply store64Mem_outside
  · unfold Fits at hfit ⊢; omega
  · intro hw
    apply hq
    unfold Within at hw ⊢
    omega

private theorem eval_c2_tail_walk {canRead : Addr → Nat → Bool}
    (p : Preset) (c2Base : Addr) (src outNat : Nat)
    (m0 : SailMachine) (s0 : CPU)
    (hagree : StateAgrees canRead m0 s0) (hboard : ScalarBoard m0)
    (hrw : ∀ q, canRead q 1 = true → RAMWindow q 1)
    (hpl : Lantern.RISCV64.lantern_get_block_root_at_slot.CodePlaced p c2Base s0.mem)
    (him : ∀ q, Within c2Base.toNat (Lantern.RISCV64.lantern_get_block_root_at_slot.fetchTextBytes p) q →
      canRead q 1 = true)
    (hpc : s0.pc = c2Base + BitVec.ofNat 64 (Lantern.RISCV64.lantern_get_block_root_at_slot.tailOff p))
    (ha15 : s0.reg 15#5 = addr src) (ha12 : s0.reg 12#5 = addr outNat)
    (hra : (s0.reg 1#5).toNat % 2 = 0)
    (hfit_src : Fits src 32) (hal_src : src % 8 = 0)
    (hperm_src : ∀ j < 32, canRead (addr src + BitVec.ofNat 64 j) 1 = true)
    (hfit_out : Fits outNat 32) (hal_out : outNat % 8 = 0)
    (hperm_out : ∀ j < 32, canRead (addr outNat + BitVec.ofNat 64 j) 1 = true)
    (hDisjOut : ∀ q, Within c2Base.toNat (Lantern.RISCV64.lantern_get_block_root_at_slot.fetchTextBytes p) q →
      ¬Within outNat 32 q) :
    ∃ mc fc evsT,
      ScalarBoard mc ∧ StateAgrees canRead mc fc ∧
      Lantern.RISCV64.lantern_get_block_root_at_slot.SailWalk canRead m0 s0 mc fc evsT ∧
      (∀ mf f tail, SailDWalk canRead 0 mc fc mf f tail → SailDWalk canRead 1 m0 s0 mf f (evsT ++ tail)) ∧
      evsT.length = 10 ∧
      (∀ ev ∈ evsT, ev.sp = s0.reg 2#5 ∧ ev.target = none) ∧
      ((evsT.flatMap (·.accesses)).filter (fun d => d.write == false)).flatMap DataAccess.addresses =
        (List.range 32).map (fun j => addr src + BitVec.ofNat 64 j) ∧
      ((evsT.flatMap (·.accesses)).filter (fun d => d.write == true)).flatMap DataAccess.addresses =
        (List.range 32).map (fun j => addr outNat + BitVec.ofNat 64 j) := by
  have hFitsSrc0 : Fits src 8 := by unfold Fits at hfit_src ⊢; omega
  have hFitsSrc8 : Fits (src + 8) 8 := by unfold Fits at hfit_src ⊢; omega
  have hFitsSrc16 : Fits (src + 16) 8 := by unfold Fits at hfit_src ⊢; omega
  have hFitsSrc24 : Fits (src + 24) 8 := by unfold Fits at hfit_src ⊢; omega
  have hFitsOut0 : Fits outNat 8 := by unfold Fits at hfit_out ⊢; omega
  have hFitsOut8 : Fits (outNat + 8) 8 := by unfold Fits at hfit_out ⊢; omega
  have hFitsOut16 : Fits (outNat + 16) 8 := by unfold Fits at hfit_out ⊢; omega
  have hFitsOut24 : Fits (outNat + 24) 8 := by unfold Fits at hfit_out ⊢; omega
  have hWinSrc0 := C2Steps.ramWindow_8_of_pointwise hrw src hFitsSrc0 (fun j hj => hperm_src j (by omega))
  have hWinSrc8 := C2Steps.ramWindow_8_of_pointwise hrw (src + 8) hFitsSrc8 (fun j hj => by
    rw [← addr_add_nat src 8 (by unfold Fits at hfit_src; omega), BitVec.add_assoc, ← BitVec.ofNat_add]; exact hperm_src (8 + j) (by omega))
  have hWinSrc16 := C2Steps.ramWindow_8_of_pointwise hrw (src + 16) hFitsSrc16 (fun j hj => by
    rw [← addr_add_nat src 16 (by unfold Fits at hfit_src; omega), BitVec.add_assoc, ← BitVec.ofNat_add]; exact hperm_src (16 + j) (by omega))
  have hWinSrc24 := C2Steps.ramWindow_8_of_pointwise hrw (src + 24) hFitsSrc24 (fun j hj => by
    rw [← addr_add_nat src 24 (by unfold Fits at hfit_src; omega), BitVec.add_assoc, ← BitVec.ofNat_add]; exact hperm_src (24 + j) (by omega))
  have hWinOut0 := C2Steps.ramWindow_8_of_pointwise hrw outNat hFitsOut0 (fun j hj => hperm_out j (by omega))
  have hWinOut8 := C2Steps.ramWindow_8_of_pointwise hrw (outNat + 8) hFitsOut8 (fun j hj => by
    rw [← addr_add_nat outNat 8 (by unfold Fits at hfit_out; omega), BitVec.add_assoc, ← BitVec.ofNat_add]; exact hperm_out (8 + j) (by omega))
  have hWinOut16 := C2Steps.ramWindow_8_of_pointwise hrw (outNat + 16) hFitsOut16 (fun j hj => by
    rw [← addr_add_nat outNat 16 (by unfold Fits at hfit_out; omega), BitVec.add_assoc, ← BitVec.ofNat_add]; exact hperm_out (16 + j) (by omega))
  have hWinOut24 := C2Steps.ramWindow_8_of_pointwise hrw (outNat + 24) hFitsOut24 (fun j hj => by
    rw [← addr_add_nat outNat 24 (by unfold Fits at hfit_out; omega), BitVec.add_assoc, ← BitVec.ofNat_add]; exact hperm_out (24 + j) (by omega))
  have hSpanSrc0 : canReadSpan canRead (addr src) 8 = true := canReadSpan_of 8 (fun j hj => hperm_src j (by omega))
  have hSpanSrc8 : canReadSpan canRead (addr (src + 8)) 8 = true := canReadSpan_of 8 (fun j hj => by
    rw [← addr_add_nat src 8 (by unfold Fits at hfit_src; omega), BitVec.add_assoc, ← BitVec.ofNat_add]; exact hperm_src (8 + j) (by omega))
  have hSpanSrc16 : canReadSpan canRead (addr (src + 16)) 8 = true := canReadSpan_of 8 (fun j hj => by
    rw [← addr_add_nat src 16 (by unfold Fits at hfit_src; omega), BitVec.add_assoc, ← BitVec.ofNat_add]; exact hperm_src (16 + j) (by omega))
  have hSpanSrc24 : canReadSpan canRead (addr (src + 24)) 8 = true := canReadSpan_of 8 (fun j hj => by
    rw [← addr_add_nat src 24 (by unfold Fits at hfit_src; omega), BitVec.add_assoc, ← BitVec.ofNat_add]; exact hperm_src (24 + j) (by omega))
  -- t0: ld a6, 0(a5)
  obtain ⟨mt1, hmt0, hbt1, hagt1⟩ := C2Steps.step_load_off p m0 s0 c2Base 0 (by cases p <;> decide)
    0x0007b803#32 (C2Steps.tw_00 p) (by decide) 0#12 0#64 rfl 16#5 src C2Steps.it0 rfl
    (C2Steps.dec_it0 m0 hboard.bare) hboard hagree hpl him (by simpa using hpc) (by cases p <;> decide)
    (by simpa using ha15) hFitsSrc0 hal_src hWinSrc0 hSpanSrc0
  obtain ⟨st1, hst1_r⟩ : ∃ st1, st1 = cpuStep s0 C2Steps.it0 := ⟨_, rfl⟩
  have hst1_eq : st1 = Lantern.RISCV64.lantern_get_block_root_at_slot.cpuStep s0 C2Steps.it0 :=
    hst1_r.trans (c2_cpuStep_eq s0 C2Steps.it0).symm
  have hst1_def : st1 = cpuPut (cpuAdvance s0 4) 16#5 (read64Mem s0.mem (s0.reg 15#5)) := by rw [hst1_eq, C2Steps.cpuStep_it0]
  have hagt1' : StateAgrees canRead mt1 st1 := by rw [hst1_def]; simpa using hagt1
  have hst1_pc : st1.pc = c2Base + BitVec.ofNat 64 (Lantern.RISCV64.lantern_get_block_root_at_slot.tailOff p + 4) := by
    rw [hst1_def, cpuPut_pc]; simp [cpuAdvance, hpc]; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hst1_mem : st1.mem = s0.mem := by rw [hst1_def, cpuPut_mem, cpuAdvance_mem]
  have hst1_15 : st1.reg 15#5 = addr src := by rw [hst1_def, cpuPut_reg]; simp [ha15]
  have hst1_12 : st1.reg 12#5 = addr outNat := by rw [hst1_def, cpuPut_reg]; simp [ha12]
  have hst1_1 : st1.reg 1#5 = s0.reg 1#5 := by rw [hst1_def, cpuPut_reg]; simp
  have hst1_2 : st1.reg 2#5 = s0.reg 2#5 := by rw [hst1_def, cpuPut_reg]; simp
  have hst1_pl : Lantern.RISCV64.lantern_get_block_root_at_slot.CodePlaced p c2Base st1.mem := by simpa [hst1_mem] using hpl
  -- t1: ld a7, 8(a5)
  obtain ⟨mt2, hmt1, hbt2, hagt2⟩ := C2Steps.step_load_off p mt1 st1 c2Base 4 (by cases p <;> decide)
    0x0087b883#32 (C2Steps.tw_04 p) (by decide) 8#12 8#64 rfl 17#5 (src + 8) C2Steps.it1 rfl
    (C2Steps.dec_it1 mt1 hbt1.bare) hbt1 hagt1' hst1_pl him hst1_pc (by cases p <;> decide)
    (by rw [hst1_15]; exact addr_add_nat src 8 (by unfold Fits at hfit_src; omega)) hFitsSrc8 (by omega) hWinSrc8 hSpanSrc8
  obtain ⟨st2, hst2_r⟩ : ∃ st2, st2 = cpuStep st1 C2Steps.it1 := ⟨_, rfl⟩
  have hst2_eq : st2 = Lantern.RISCV64.lantern_get_block_root_at_slot.cpuStep st1 C2Steps.it1 :=
    hst2_r.trans (c2_cpuStep_eq st1 C2Steps.it1).symm
  have hst2_def : st2 = cpuPut (cpuAdvance st1 4) 17#5 (read64Mem st1.mem (st1.reg 15#5 + 8#64)) := by rw [hst2_eq, C2Steps.cpuStep_it1]
  have hagt2' : StateAgrees canRead mt2 st2 := by rw [hst2_def]; exact hagt2
  have hst2_pc : st2.pc = c2Base + BitVec.ofNat 64 (Lantern.RISCV64.lantern_get_block_root_at_slot.tailOff p + 8) := by
    rw [hst2_def, cpuPut_pc]; simp [cpuAdvance, hst1_pc]; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hst2_mem : st2.mem = s0.mem := by rw [hst2_def, cpuPut_mem, cpuAdvance_mem, hst1_mem]
  have hst2_15 : st2.reg 15#5 = addr src := by rw [hst2_def, cpuPut_reg]; simp [hst1_15]
  have hst2_12 : st2.reg 12#5 = addr outNat := by rw [hst2_def, cpuPut_reg]; simp [hst1_12]
  have hst2_1 : st2.reg 1#5 = s0.reg 1#5 := by rw [hst2_def, cpuPut_reg]; simp [hst1_1]
  have hst2_2 : st2.reg 2#5 = s0.reg 2#5 := by rw [hst2_def, cpuPut_reg]; simp [hst1_2]
  have hst2_pl : Lantern.RISCV64.lantern_get_block_root_at_slot.CodePlaced p c2Base st2.mem := by simpa [hst2_mem] using hpl
  -- t2: sd a6, 0(a2)
  obtain ⟨mt3, hmt2, hbt3, hagt3⟩ := C2Steps.step_store_off p mt2 st2 c2Base 8 (by cases p <;> decide)
    0x01063023#32 (C2Steps.tw_08 p) (by decide) 0#12 0#64 rfl 16#5 outNat C2Steps.it2 rfl
    (C2Steps.dec_it2 mt2 hbt2.bare) hbt2 hagt2' hst2_pl him hst2_pc (by cases p <;> decide)
    (by simpa using hst2_12) hFitsOut0 hal_out hWinOut0
  obtain ⟨st3, hst3_r⟩ : ∃ st3, st3 = cpuStep st2 C2Steps.it2 := ⟨_, rfl⟩
  have hst3_eq : st3 = Lantern.RISCV64.lantern_get_block_root_at_slot.cpuStep st2 C2Steps.it2 :=
    hst3_r.trans (c2_cpuStep_eq st2 C2Steps.it2).symm
  have hst3_def : st3 = { cpuAdvance st2 4 with mem := store64Mem st2.mem (st2.reg 12#5) (st2.reg 16#5) } := by
    rw [hst3_eq, C2Steps.cpuStep_it2]
  have hagt3' : StateAgrees canRead mt3 st3 := by rw [hst3_def]; simpa using hagt3
  have hst3_pc : st3.pc = c2Base + BitVec.ofNat 64 (Lantern.RISCV64.lantern_get_block_root_at_slot.tailOff p + 12) := by
    rw [hst3_def]; simp [cpuAdvance, hst2_pc]; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hst3_out : ∀ q, ¬Within outNat 32 q → st3.mem q = st2.mem q := fun q hq => by
    rw [hst3_def, hst2_12]
    simpa using store64Mem_outside_32 st2.mem outNat 0 (by omega) hfit_out (st2.reg 16#5) q hq
  have hst3_15 : st3.reg 15#5 = addr src := by rw [hst3_def]; exact hst2_15
  have hst3_12 : st3.reg 12#5 = addr outNat := by rw [hst3_def]; exact hst2_12
  have hst3_1 : st3.reg 1#5 = s0.reg 1#5 := by rw [hst3_def]; exact hst2_1
  have hst3_2 : st3.reg 2#5 = s0.reg 2#5 := by rw [hst3_def]; exact hst2_2
  have hst3_pl : Lantern.RISCV64.lantern_get_block_root_at_slot.CodePlaced p c2Base st3.mem :=
    c2_code_mem_eq_store64 hst2_pl hDisjOut hst3_out
  -- t3: sd a7, 8(a2)
  obtain ⟨mt4, hmt3, hbt4, hagt4⟩ := C2Steps.step_store_off p mt3 st3 c2Base 12 (by cases p <;> decide)
    0x01163423#32 (C2Steps.tw_0c p) (by decide) 8#12 8#64 rfl 17#5 (outNat + 8) C2Steps.it3 rfl
    (C2Steps.dec_it3 mt3 hbt3.bare) hbt3 hagt3' hst3_pl him hst3_pc (by cases p <;> decide)
    (by rw [hst3_12]; exact addr_add_nat outNat 8 (by unfold Fits at hfit_out; omega)) hFitsOut8 (by omega) hWinOut8
  obtain ⟨st4, hst4_r⟩ : ∃ st4, st4 = cpuStep st3 C2Steps.it3 := ⟨_, rfl⟩
  have hst4_eq : st4 = Lantern.RISCV64.lantern_get_block_root_at_slot.cpuStep st3 C2Steps.it3 :=
    hst4_r.trans (c2_cpuStep_eq st3 C2Steps.it3).symm
  have hst4_def : st4 = { cpuAdvance st3 4 with mem := store64Mem st3.mem (st3.reg 12#5 + 8#64) (st3.reg 17#5) } := by
    rw [hst4_eq, C2Steps.cpuStep_it3]
  have hagt4' : StateAgrees canRead mt4 st4 := by rw [hst4_def]; exact hagt4
  have hst4_pc : st4.pc = c2Base + BitVec.ofNat 64 (Lantern.RISCV64.lantern_get_block_root_at_slot.tailOff p + 16) := by
    rw [hst4_def]; simp [cpuAdvance, hst3_pc]; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hst4_out : ∀ q, ¬Within outNat 32 q → st4.mem q = st3.mem q := fun q hq => by
    rw [hst4_def, hst3_12, addr_add_nat outNat 8 (by unfold Fits at hfit_out; omega)]
    exact store64Mem_outside_32 st3.mem outNat 8 (by omega) hfit_out (st3.reg 17#5) q hq
  have hst4_15 : st4.reg 15#5 = addr src := by rw [hst4_def]; exact hst3_15
  have hst4_12 : st4.reg 12#5 = addr outNat := by rw [hst4_def]; exact hst3_12
  have hst4_1 : st4.reg 1#5 = s0.reg 1#5 := by rw [hst4_def]; exact hst3_1
  have hst4_2 : st4.reg 2#5 = s0.reg 2#5 := by rw [hst4_def]; exact hst3_2
  have hst4_pl : Lantern.RISCV64.lantern_get_block_root_at_slot.CodePlaced p c2Base st4.mem :=
    c2_code_mem_eq_store64 hst3_pl hDisjOut hst4_out
  -- t4: ld a6, 16(a5)
  obtain ⟨mt5, hmt4, hbt5, hagt5⟩ := C2Steps.step_load_off p mt4 st4 c2Base 16 (by cases p <;> decide)
    0x0107b803#32 (C2Steps.tw_10 p) (by decide) 16#12 16#64 rfl 16#5 (src + 16) C2Steps.it4 rfl
    (C2Steps.dec_it4 mt4 hbt4.bare) hbt4 hagt4' hst4_pl him hst4_pc (by cases p <;> decide)
    (by rw [hst4_15]; exact addr_add_nat src 16 (by unfold Fits at hfit_src; omega)) hFitsSrc16 (by omega) hWinSrc16 hSpanSrc16
  obtain ⟨st5, hst5_r⟩ : ∃ st5, st5 = cpuStep st4 C2Steps.it4 := ⟨_, rfl⟩
  have hst5_eq : st5 = Lantern.RISCV64.lantern_get_block_root_at_slot.cpuStep st4 C2Steps.it4 :=
    hst5_r.trans (c2_cpuStep_eq st4 C2Steps.it4).symm
  have hst5_def : st5 = cpuPut (cpuAdvance st4 4) 16#5 (read64Mem st4.mem (st4.reg 15#5 + 16#64)) := by rw [hst5_eq, C2Steps.cpuStep_it4]
  have hagt5' : StateAgrees canRead mt5 st5 := by rw [hst5_def]; exact hagt5
  have hst5_pc : st5.pc = c2Base + BitVec.ofNat 64 (Lantern.RISCV64.lantern_get_block_root_at_slot.tailOff p + 20) := by
    rw [hst5_def, cpuPut_pc]; simp [cpuAdvance, hst4_pc]; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hst5_mem : st5.mem = st4.mem := by rw [hst5_def, cpuPut_mem, cpuAdvance_mem]
  have hst5_15 : st5.reg 15#5 = addr src := by rw [hst5_def, cpuPut_reg]; simp [hst4_15]
  have hst5_12 : st5.reg 12#5 = addr outNat := by rw [hst5_def, cpuPut_reg]; simp [hst4_12]
  have hst5_1 : st5.reg 1#5 = s0.reg 1#5 := by rw [hst5_def, cpuPut_reg]; simp [hst4_1]
  have hst5_2 : st5.reg 2#5 = s0.reg 2#5 := by rw [hst5_def, cpuPut_reg]; simp [hst4_2]
  have hst5_pl : Lantern.RISCV64.lantern_get_block_root_at_slot.CodePlaced p c2Base st5.mem := by simpa [hst5_mem] using hst4_pl
  -- t5: ld a7, 24(a5)
  obtain ⟨mt6, hmt5, hbt6, hagt6⟩ := C2Steps.step_load_off p mt5 st5 c2Base 20 (by cases p <;> decide)
    0x0187b883#32 (C2Steps.tw_14 p) (by decide) 24#12 24#64 rfl 17#5 (src + 24) C2Steps.it5 rfl
    (C2Steps.dec_it5 mt5 hbt5.bare) hbt5 hagt5' hst5_pl him hst5_pc (by cases p <;> decide)
    (by rw [hst5_15]; exact addr_add_nat src 24 (by unfold Fits at hfit_src; omega)) hFitsSrc24 (by omega) hWinSrc24 hSpanSrc24
  obtain ⟨st6, hst6_r⟩ : ∃ st6, st6 = cpuStep st5 C2Steps.it5 := ⟨_, rfl⟩
  have hst6_eq : st6 = Lantern.RISCV64.lantern_get_block_root_at_slot.cpuStep st5 C2Steps.it5 :=
    hst6_r.trans (c2_cpuStep_eq st5 C2Steps.it5).symm
  have hst6_def : st6 = cpuPut (cpuAdvance st5 4) 17#5 (read64Mem st5.mem (st5.reg 15#5 + 24#64)) := by rw [hst6_eq, C2Steps.cpuStep_it5]
  have hagt6' : StateAgrees canRead mt6 st6 := by rw [hst6_def]; exact hagt6
  have hst6_pc : st6.pc = c2Base + BitVec.ofNat 64 (Lantern.RISCV64.lantern_get_block_root_at_slot.tailOff p + 24) := by
    rw [hst6_def, cpuPut_pc]; simp [cpuAdvance, hst5_pc]; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hst6_mem : st6.mem = st4.mem := by rw [hst6_def, cpuPut_mem, cpuAdvance_mem, hst5_mem]
  have hst6_15 : st6.reg 15#5 = addr src := by rw [hst6_def, cpuPut_reg]; simp [hst5_15]
  have hst6_12 : st6.reg 12#5 = addr outNat := by rw [hst6_def, cpuPut_reg]; simp [hst5_12]
  have hst6_1 : st6.reg 1#5 = s0.reg 1#5 := by rw [hst6_def, cpuPut_reg]; simp [hst5_1]
  have hst6_2 : st6.reg 2#5 = s0.reg 2#5 := by rw [hst6_def, cpuPut_reg]; simp [hst5_2]
  have hst6_pl : Lantern.RISCV64.lantern_get_block_root_at_slot.CodePlaced p c2Base st6.mem := by simpa [hst6_mem] using hst4_pl
  -- t6: sd a6, 16(a2)
  obtain ⟨mt7, hmt6, hbt7, hagt7⟩ := C2Steps.step_store_off p mt6 st6 c2Base 24 (by cases p <;> decide)
    0x01063823#32 (C2Steps.tw_18 p) (by decide) 16#12 16#64 rfl 16#5 (outNat + 16) C2Steps.it6 rfl
    (C2Steps.dec_it6 mt6 hbt6.bare) hbt6 hagt6' hst6_pl him hst6_pc (by cases p <;> decide)
    (by rw [hst6_12]; exact addr_add_nat outNat 16 (by unfold Fits at hfit_out; omega)) hFitsOut16 (by omega) hWinOut16
  obtain ⟨st7, hst7_r⟩ : ∃ st7, st7 = cpuStep st6 C2Steps.it6 := ⟨_, rfl⟩
  have hst7_eq : st7 = Lantern.RISCV64.lantern_get_block_root_at_slot.cpuStep st6 C2Steps.it6 :=
    hst7_r.trans (c2_cpuStep_eq st6 C2Steps.it6).symm
  have hst7_def : st7 = { cpuAdvance st6 4 with mem := store64Mem st6.mem (st6.reg 12#5 + 16#64) (st6.reg 16#5) } := by
    rw [hst7_eq, C2Steps.cpuStep_it6]
  have hagt7' : StateAgrees canRead mt7 st7 := by rw [hst7_def]; exact hagt7
  have hst7_pc : st7.pc = c2Base + BitVec.ofNat 64 (Lantern.RISCV64.lantern_get_block_root_at_slot.tailOff p + 28) := by
    rw [hst7_def]; simp [cpuAdvance, hst6_pc]; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hst7_out : ∀ q, ¬Within outNat 32 q → st7.mem q = st6.mem q := fun q hq => by
    rw [hst7_def, hst6_12, addr_add_nat outNat 16 (by unfold Fits at hfit_out; omega)]
    exact store64Mem_outside_32 st6.mem outNat 16 (by omega) hfit_out (st6.reg 16#5) q hq
  have hst7_15 : st7.reg 15#5 = addr src := by rw [hst7_def]; exact hst6_15
  have hst7_12 : st7.reg 12#5 = addr outNat := by rw [hst7_def]; exact hst6_12
  have hst7_1 : st7.reg 1#5 = s0.reg 1#5 := by rw [hst7_def]; exact hst6_1
  have hst7_2 : st7.reg 2#5 = s0.reg 2#5 := by rw [hst7_def]; exact hst6_2
  have hst7_pl : Lantern.RISCV64.lantern_get_block_root_at_slot.CodePlaced p c2Base st7.mem :=
    c2_code_mem_eq_store64 hst6_pl hDisjOut hst7_out
  -- t7: sd a7, 24(a2)
  obtain ⟨mt8, hmt7, hbt8, hagt8⟩ := C2Steps.step_store_off p mt7 st7 c2Base 28 (by cases p <;> decide)
    0x01163c23#32 (C2Steps.tw_1c p) (by decide) 24#12 24#64 rfl 17#5 (outNat + 24) C2Steps.it7 rfl
    (C2Steps.dec_it7 mt7 hbt7.bare) hbt7 hagt7' hst7_pl him hst7_pc (by cases p <;> decide)
    (by rw [hst7_12]; exact addr_add_nat outNat 24 (by unfold Fits at hfit_out; omega)) hFitsOut24 (by omega) hWinOut24
  obtain ⟨st8, hst8_r⟩ : ∃ st8, st8 = cpuStep st7 C2Steps.it7 := ⟨_, rfl⟩
  have hst8_eq : st8 = Lantern.RISCV64.lantern_get_block_root_at_slot.cpuStep st7 C2Steps.it7 :=
    hst8_r.trans (c2_cpuStep_eq st7 C2Steps.it7).symm
  have hst8_def : st8 = { cpuAdvance st7 4 with mem := store64Mem st7.mem (st7.reg 12#5 + 24#64) (st7.reg 17#5) } := by
    rw [hst8_eq, C2Steps.cpuStep_it7]
  have hagt8' : StateAgrees canRead mt8 st8 := by rw [hst8_def]; exact hagt8
  have hst8_pc : st8.pc = c2Base + BitVec.ofNat 64 (Lantern.RISCV64.lantern_get_block_root_at_slot.tailOff p + 32) := by
    rw [hst8_def]; simp [cpuAdvance, hst7_pc]; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hst8_out : ∀ q, ¬Within outNat 32 q → st8.mem q = st7.mem q := fun q hq => by
    rw [hst8_def, hst7_12, addr_add_nat outNat 24 (by unfold Fits at hfit_out; omega)]
    exact store64Mem_outside_32 st7.mem outNat 24 (by omega) hfit_out (st7.reg 17#5) q hq
  have hst8_1 : st8.reg 1#5 = s0.reg 1#5 := by rw [hst8_def]; exact hst7_1
  have hst8_2 : st8.reg 2#5 = s0.reg 2#5 := by rw [hst8_def]; exact hst7_2
  have hst8_pl : Lantern.RISCV64.lantern_get_block_root_at_slot.CodePlaced p c2Base st8.mem :=
    c2_code_mem_eq_store64 hst7_pl hDisjOut hst8_out
  -- t8: c.li a0, 0
  obtain ⟨mt9, hmt8, hbt9, hagt9⟩ := C2Steps.step_it8 p mt8 st8 c2Base hbt8 hagt8' hst8_pl him hst8_pc
  obtain ⟨st9, hst9_r⟩ : ∃ st9, st9 = cpuStep st8 C2Steps.it8 := ⟨_, rfl⟩
  have hst9_eq : st9 = Lantern.RISCV64.lantern_get_block_root_at_slot.cpuStep st8 C2Steps.it8 :=
    hst9_r.trans (c2_cpuStep_eq st8 C2Steps.it8).symm
  have hst9_def : st9 = cpuPut (cpuAdvance st8 2) 10#5 0#64 := by rw [hst9_eq, C2Steps.cpuStep_it8]
  have hagt9' : StateAgrees canRead mt9 st9 := by rw [hst9_def]; exact hagt9
  have hst9_pc : st9.pc = c2Base + BitVec.ofNat 64 (Lantern.RISCV64.lantern_get_block_root_at_slot.tailOff p + 34) := by
    rw [hst9_def, cpuPut_pc]; simp [cpuAdvance, hst8_pc]; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hst9_mem : st9.mem = st8.mem := by rw [hst9_def, cpuPut_mem, cpuAdvance_mem]
  have hst9_1 : st9.reg 1#5 = s0.reg 1#5 := by rw [hst9_def, cpuPut_reg]; simp [hst8_1]
  have hst9_2 : st9.reg 2#5 = s0.reg 2#5 := by rw [hst9_def, cpuPut_reg]; simp [hst8_2]
  have hst9_pl : Lantern.RISCV64.lantern_get_block_root_at_slot.CodePlaced p c2Base st9.mem := by simpa [hst9_mem] using hst8_pl
  -- t9: c.jr ra
  obtain ⟨mt10, hmt9, hbt10, hagt10⟩ := C2Steps.step_jr_ret p mt9 st9 c2Base
    (Lantern.RISCV64.lantern_get_block_root_at_slot.tailOff p + 34) (Or.inl rfl) (C2Steps.th_22 p)
    hbt9 hagt9' hst9_pl him hst9_pc (hst9_1 ▸ hra)
  obtain ⟨st10, hst10_r⟩ : ∃ st10, st10 = cpuStep st9 C2Steps.it9 := ⟨_, rfl⟩
  have hst10_eq : st10 = Lantern.RISCV64.lantern_get_block_root_at_slot.cpuStep st9 C2Steps.it9 :=
    hst10_r.trans (c2_cpuStep_eq st9 C2Steps.it9).symm
  rw [← hst10_eq] at hagt10
  let evs := [mkEvent s0 C2Steps.it0, mkEvent st1 C2Steps.it1, mkEvent st2 C2Steps.it2,
    mkEvent st3 C2Steps.it3, mkEvent st4 C2Steps.it4, mkEvent st5 C2Steps.it5,
    mkEvent st6 C2Steps.it6, mkEvent st7 C2Steps.it7, mkEvent st8 C2Steps.it8,
    mkEvent st9 C2Steps.it9]
  let cevs : List Event := [
    ⟨s0.pc, s0.reg 2#5, Lantern.RISCV64.lantern_get_block_root_at_slot.dataAccessesAt s0 C2Steps.it0, none⟩,
    ⟨st1.pc, st1.reg 2#5, Lantern.RISCV64.lantern_get_block_root_at_slot.dataAccessesAt st1 C2Steps.it1, none⟩,
    ⟨st2.pc, st2.reg 2#5, Lantern.RISCV64.lantern_get_block_root_at_slot.dataAccessesAt st2 C2Steps.it2, none⟩,
    ⟨st3.pc, st3.reg 2#5, Lantern.RISCV64.lantern_get_block_root_at_slot.dataAccessesAt st3 C2Steps.it3, none⟩,
    ⟨st4.pc, st4.reg 2#5, Lantern.RISCV64.lantern_get_block_root_at_slot.dataAccessesAt st4 C2Steps.it4, none⟩,
    ⟨st5.pc, st5.reg 2#5, Lantern.RISCV64.lantern_get_block_root_at_slot.dataAccessesAt st5 C2Steps.it5, none⟩,
    ⟨st6.pc, st6.reg 2#5, Lantern.RISCV64.lantern_get_block_root_at_slot.dataAccessesAt st6 C2Steps.it6, none⟩,
    ⟨st7.pc, st7.reg 2#5, Lantern.RISCV64.lantern_get_block_root_at_slot.dataAccessesAt st7 C2Steps.it7, none⟩,
    ⟨st8.pc, st8.reg 2#5, Lantern.RISCV64.lantern_get_block_root_at_slot.dataAccessesAt st8 C2Steps.it8, none⟩,
    ⟨st9.pc, st9.reg 2#5, Lantern.RISCV64.lantern_get_block_root_at_slot.dataAccessesAt st9 C2Steps.it9, none⟩]
  have hcevs : cevs = evs := by
    dsimp only [cevs, evs]
    rw [c2_mkEvent_eq s0 C2Steps.it0, c2_mkEvent_eq st1 C2Steps.it1, c2_mkEvent_eq st2 C2Steps.it2,
      c2_mkEvent_eq st3 C2Steps.it3, c2_mkEvent_eq st4 C2Steps.it4, c2_mkEvent_eq st5 C2Steps.it5,
      c2_mkEvent_eq st6 C2Steps.it6, c2_mkEvent_eq st7 C2Steps.it7, c2_mkEvent_eq st8 C2Steps.it8,
      c2_mkEvent_eq st9 C2Steps.it9]
  refine ⟨mt10, st10, evs, hbt10, hagt10, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hcevs]
    exact .step (c2_instRet_false C2Steps.it0) hmt0 hst1_eq hagt1'
      (.step (c2_instRet_false C2Steps.it1) hmt1 hst2_eq hagt2'
      (.step (c2_instRet_false C2Steps.it2) hmt2 hst3_eq hagt3'
      (.step (c2_instRet_false C2Steps.it3) hmt3 hst4_eq hagt4'
      (.step (c2_instRet_false C2Steps.it4) hmt4 hst5_eq hagt5'
      (.step (c2_instRet_false C2Steps.it5) hmt5 hst6_eq hagt6'
      (.step (c2_instRet_false C2Steps.it6) hmt6 hst7_eq hagt7'
      (.step (c2_instRet_false C2Steps.it7) hmt7 hst8_eq hagt8'
      (.step (c2_instRet_false C2Steps.it8) hmt8 hst9_eq hagt9'
      (.last rfl hmt9 hst10_eq hagt10)))))))))
  · intro mf f tail hTail
    dsimp only [evs]
    exact .step (c2_isCall_false C2Steps.it0) (c2_isRet_false C2Steps.it0) hmt0 hst1_r hagt1'
      (.step (c2_isCall_false C2Steps.it1) (c2_isRet_false C2Steps.it1) hmt1 hst2_r hagt2'
      (.step (c2_isCall_false C2Steps.it2) (c2_isRet_false C2Steps.it2) hmt2 hst3_r hagt3'
      (.step (c2_isCall_false C2Steps.it3) (c2_isRet_false C2Steps.it3) hmt3 hst4_r hagt4'
      (.step (c2_isCall_false C2Steps.it4) (c2_isRet_false C2Steps.it4) hmt4 hst5_r hagt5'
      (.step (c2_isCall_false C2Steps.it5) (c2_isRet_false C2Steps.it5) hmt5 hst6_r hagt6'
      (.step (c2_isCall_false C2Steps.it6) (c2_isRet_false C2Steps.it6) hmt6 hst7_r hagt7'
      (.step (c2_isCall_false C2Steps.it7) (c2_isRet_false C2Steps.it7) hmt7 hst8_r hagt8'
      (.step (c2_isCall_false C2Steps.it8) (c2_isRet_false C2Steps.it8) hmt8 hst9_r hagt9'
      (.ret rfl hmt9 hst10_r hagt10 hTail)))))))))
  · rfl
  · intro ev hev; simp only [evs, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨rfl, rfl⟩
    · exact ⟨hst1_2, rfl⟩
    · exact ⟨hst2_2, rfl⟩
    · exact ⟨hst3_2, rfl⟩
    · exact ⟨hst4_2, rfl⟩
    · exact ⟨hst5_2, rfl⟩
    · exact ⟨hst6_2, rfl⟩
    · exact ⟨hst7_2, rfl⟩
    · exact ⟨hst8_2, rfl⟩
    · exact ⟨hst9_2, rfl⟩
  · have hda0 : dataAccessesAt s0 C2Steps.it0 = [⟨false, addr src, 8⟩] := by simp [dataAccessesAt, C2Steps.it0, ha15]
    have hda1 : dataAccessesAt st1 C2Steps.it1 = [⟨false, addr (src + 8), 8⟩] := by
      simp [dataAccessesAt, C2Steps.it1, hst1_15, addr_add_nat src 8 (by unfold Fits at hfit_src; omega)]
    have hda2 : dataAccessesAt st2 C2Steps.it2 = [⟨true, addr outNat, 8⟩] := by simp [dataAccessesAt, C2Steps.it2, hst2_12]
    have hda3 : dataAccessesAt st3 C2Steps.it3 = [⟨true, addr (outNat + 8), 8⟩] := by
      simp [dataAccessesAt, C2Steps.it3, hst3_12, addr_add_nat outNat 8 (by unfold Fits at hfit_out; omega)]
    have hda4 : dataAccessesAt st4 C2Steps.it4 = [⟨false, addr (src + 16), 8⟩] := by
      simp [dataAccessesAt, C2Steps.it4, hst4_15, addr_add_nat src 16 (by unfold Fits at hfit_src; omega)]
    have hda5 : dataAccessesAt st5 C2Steps.it5 = [⟨false, addr (src + 24), 8⟩] := by
      simp [dataAccessesAt, C2Steps.it5, hst5_15, addr_add_nat src 24 (by unfold Fits at hfit_src; omega)]
    have hda6 : dataAccessesAt st6 C2Steps.it6 = [⟨true, addr (outNat + 16), 8⟩] := by
      simp [dataAccessesAt, C2Steps.it6, hst6_12, addr_add_nat outNat 16 (by unfold Fits at hfit_out; omega)]
    have hda7 : dataAccessesAt st7 C2Steps.it7 = [⟨true, addr (outNat + 24), 8⟩] := by
      simp [dataAccessesAt, C2Steps.it7, hst7_12, addr_add_nat outNat 24 (by unfold Fits at hfit_out; omega)]
    have hda8 : dataAccessesAt st8 C2Steps.it8 = [] := rfl
    have hda9 : dataAccessesAt st9 C2Steps.it9 = [] := rfl
    simp [evs, mkEvent, hda0, hda1, hda2, hda3, hda4, hda5, hda6, hda7, hda8, hda9]
    change DataAccess.addresses ⟨false, addr src, 8⟩ ++
        (DataAccess.addresses ⟨false, addr (src + 8), 8⟩ ++
        (DataAccess.addresses ⟨false, addr (src + 16), 8⟩ ++
        DataAccess.addresses ⟨false, addr (src + 24), 8⟩)) = _
    have hs8 : ∀ j < 8, addr (src + 8) + BitVec.ofNat 64 j = addr src + BitVec.ofNat 64 (8 + j) := fun j hj => by
      rw [← addr_add_nat src 8 (by unfold Fits at hfit_src; omega), BitVec.add_assoc, ← BitVec.ofNat_add]
    have hs16 : ∀ j < 8, addr (src + 16) + BitVec.ofNat 64 j = addr src + BitVec.ofNat 64 (16 + j) := fun j hj => by
      rw [← addr_add_nat src 16 (by unfold Fits at hfit_src; omega), BitVec.add_assoc, ← BitVec.ofNat_add]
    have hs24 : ∀ j < 8, addr (src + 24) + BitVec.ofNat 64 j = addr src + BitVec.ofNat 64 (24 + j) := fun j hj => by
      rw [← addr_add_nat src 24 (by unfold Fits at hfit_src; omega), BitVec.add_assoc, ← BitVec.ofNat_add]
    dsimp only [DataAccess.addresses]
    rw [List.map_congr_left (fun j hj => hs8 j (List.mem_range.mp hj)),
      List.map_congr_left (fun j hj => hs16 j (List.mem_range.mp hj)),
      List.map_congr_left (fun j hj => hs24 j (List.mem_range.mp hj))]
    have hm8 : List.map (fun j => addr src + BitVec.ofNat 64 (8 + j)) (List.range 8) =
        List.map (fun j => addr src + BitVec.ofNat 64 j) ((List.range 8).map (8 + ·)) := by simp [List.map_map]
    have hm16 : List.map (fun j => addr src + BitVec.ofNat 64 (16 + j)) (List.range 8) =
        List.map (fun j => addr src + BitVec.ofNat 64 j) ((List.range 8).map (16 + ·)) := by simp [List.map_map]
    have hm24 : List.map (fun j => addr src + BitVec.ofNat 64 (24 + j)) (List.range 8) =
        List.map (fun j => addr src + BitVec.ofNat 64 j) ((List.range 8).map (24 + ·)) := by simp [List.map_map]
    rw [hm8, hm16, hm24, ← List.map_append, ← List.map_append, ← List.map_append,
      ← List.append_assoc, ← List.append_assoc]
    have hsplit : List.range 8 ++ (List.range 8 |>.map (8 + ·)) ++ (List.range 8 |>.map (16 + ·)) ++
        (List.range 8 |>.map (24 + ·)) = List.range 32 := by decide
    rw [hsplit]
  · have hda0 : dataAccessesAt s0 C2Steps.it0 = [⟨false, addr src, 8⟩] := by simp [dataAccessesAt, C2Steps.it0, ha15]
    have hda1 : dataAccessesAt st1 C2Steps.it1 = [⟨false, addr (src + 8), 8⟩] := by
      simp [dataAccessesAt, C2Steps.it1, hst1_15, addr_add_nat src 8 (by unfold Fits at hfit_src; omega)]
    have hda2 : dataAccessesAt st2 C2Steps.it2 = [⟨true, addr outNat, 8⟩] := by simp [dataAccessesAt, C2Steps.it2, hst2_12]
    have hda3 : dataAccessesAt st3 C2Steps.it3 = [⟨true, addr (outNat + 8), 8⟩] := by
      simp [dataAccessesAt, C2Steps.it3, hst3_12, addr_add_nat outNat 8 (by unfold Fits at hfit_out; omega)]
    have hda4 : dataAccessesAt st4 C2Steps.it4 = [⟨false, addr (src + 16), 8⟩] := by
      simp [dataAccessesAt, C2Steps.it4, hst4_15, addr_add_nat src 16 (by unfold Fits at hfit_src; omega)]
    have hda5 : dataAccessesAt st5 C2Steps.it5 = [⟨false, addr (src + 24), 8⟩] := by
      simp [dataAccessesAt, C2Steps.it5, hst5_15, addr_add_nat src 24 (by unfold Fits at hfit_src; omega)]
    have hda6 : dataAccessesAt st6 C2Steps.it6 = [⟨true, addr (outNat + 16), 8⟩] := by
      simp [dataAccessesAt, C2Steps.it6, hst6_12, addr_add_nat outNat 16 (by unfold Fits at hfit_out; omega)]
    have hda7 : dataAccessesAt st7 C2Steps.it7 = [⟨true, addr (outNat + 24), 8⟩] := by
      simp [dataAccessesAt, C2Steps.it7, hst7_12, addr_add_nat outNat 24 (by unfold Fits at hfit_out; omega)]
    have hda8 : dataAccessesAt st8 C2Steps.it8 = [] := rfl
    have hda9 : dataAccessesAt st9 C2Steps.it9 = [] := rfl
    simp [evs, mkEvent, hda0, hda1, hda2, hda3, hda4, hda5, hda6, hda7, hda8, hda9]
    change DataAccess.addresses ⟨true, addr outNat, 8⟩ ++
        (DataAccess.addresses ⟨true, addr (outNat + 8), 8⟩ ++
        (DataAccess.addresses ⟨true, addr (outNat + 16), 8⟩ ++
        DataAccess.addresses ⟨true, addr (outNat + 24), 8⟩)) = _
    have hs8 : ∀ j < 8, addr (outNat + 8) + BitVec.ofNat 64 j = addr outNat + BitVec.ofNat 64 (8 + j) := fun j hj => by
      rw [← addr_add_nat outNat 8 (by unfold Fits at hfit_out; omega), BitVec.add_assoc, ← BitVec.ofNat_add]
    have hs16 : ∀ j < 8, addr (outNat + 16) + BitVec.ofNat 64 j = addr outNat + BitVec.ofNat 64 (16 + j) := fun j hj => by
      rw [← addr_add_nat outNat 16 (by unfold Fits at hfit_out; omega), BitVec.add_assoc, ← BitVec.ofNat_add]
    have hs24 : ∀ j < 8, addr (outNat + 24) + BitVec.ofNat 64 j = addr outNat + BitVec.ofNat 64 (24 + j) := fun j hj => by
      rw [← addr_add_nat outNat 24 (by unfold Fits at hfit_out; omega), BitVec.add_assoc, ← BitVec.ofNat_add]
    dsimp only [DataAccess.addresses]
    rw [List.map_congr_left (fun j hj => hs8 j (List.mem_range.mp hj)),
      List.map_congr_left (fun j hj => hs16 j (List.mem_range.mp hj)),
      List.map_congr_left (fun j hj => hs24 j (List.mem_range.mp hj))]
    have hm8 : List.map (fun j => addr outNat + BitVec.ofNat 64 (8 + j)) (List.range 8) =
        List.map (fun j => addr outNat + BitVec.ofNat 64 j) ((List.range 8).map (8 + ·)) := by simp [List.map_map]
    have hm16 : List.map (fun j => addr outNat + BitVec.ofNat 64 (16 + j)) (List.range 8) =
        List.map (fun j => addr outNat + BitVec.ofNat 64 j) ((List.range 8).map (16 + ·)) := by simp [List.map_map]
    have hm24 : List.map (fun j => addr outNat + BitVec.ofNat 64 (24 + j)) (List.range 8) =
        List.map (fun j => addr outNat + BitVec.ofNat 64 j) ((List.range 8).map (24 + ·)) := by simp [List.map_map]
    rw [hm8, hm16, hm24, ← List.map_append, ← List.map_append, ← List.map_append,
      ← List.append_assoc, ← List.append_assoc]
    have hsplit : List.range 8 ++ (List.range 8 |>.map (8 + ·)) ++ (List.range 8 |>.map (16 + ·)) ++
        (List.range 8 |>.map (24 + ·)) = List.range 32 := by decide
    rw [hsplit]

private theorem eval_c2_index_walk_from0x14 {canRead : Addr → Nat → Bool}
    (p : Preset) (c2Base : Addr) (src outNat slotVal stNat : Nat)
    (hslotLt : slotVal < 2 ^ 64)
    (mA : SailMachine) (sA : CPU)
    (hagA : StateAgrees canRead mA sA) (hbA : ScalarBoard mA)
    (hrw : ∀ q, canRead q 1 = true → RAMWindow q 1)
    (hplA : Lantern.RISCV64.lantern_get_block_root_at_slot.CodePlaced p c2Base sA.mem)
    (him : ∀ q, Within c2Base.toNat (Lantern.RISCV64.lantern_get_block_root_at_slot.fetchTextBytes p) q →
      canRead q 1 = true)
    (hpcA : sA.pc = c2Base + BitVec.ofNat 64 0x14)
    (h13A : sA.reg 13#5 = BitVec.ofNat 64 (GetBlockRootAtSlot.slotsPerHistoricalRoot p))
    (h14A : sA.reg 14#5 = BitVec.ofNat 64 slotVal)
    (h10A : sA.reg 10#5 = addr stNat)
    (h12A : sA.reg 12#5 = addr outNat)
    (hraA : (sA.reg 1#5).toNat % 2 = 0)
    (hsrcEq : src = stNat + GetBlockRootAtSlot.beaconStateBlockRootsOffset +
      32 * (slotVal % GetBlockRootAtSlot.slotsPerHistoricalRoot p))
    (hfit_state : Fits stNat (GetBlockRootAtSlot.beaconStateMinBytes p))
    (hfit_src : Fits src 32) (hal_src : src % 8 = 0)
    (hperm_src : ∀ j < 32, canRead (addr src + BitVec.ofNat 64 j) 1 = true)
    (hfit_out : Fits outNat 32) (hal_out : outNat % 8 = 0)
    (hperm_out : ∀ j < 32, canRead (addr outNat + BitVec.ofNat 64 j) 1 = true)
    (hDisjOut : ∀ q, Within c2Base.toNat (Lantern.RISCV64.lantern_get_block_root_at_slot.fetchTextBytes p) q →
      ¬Within outNat 32 q) :
    ∃ mc fc evsT5,
      ScalarBoard mc ∧ StateAgrees canRead mc fc ∧
      Lantern.RISCV64.lantern_get_block_root_at_slot.SailWalk canRead mA sA mc fc evsT5 ∧
      (∀ mf f tail, SailDWalk canRead 0 mc fc mf f tail → SailDWalk canRead 1 mA sA mf f (evsT5 ++ tail)) ∧
      evsT5.length = 15 ∧
      (∀ ev ∈ evsT5, ev.sp = sA.reg 2#5 ∧ ev.target = none) ∧
      ((evsT5.flatMap (·.accesses)).filter (fun d => d.write == false)).flatMap DataAccess.addresses =
        (List.range 32).map (fun j => addr src + BitVec.ofNat 64 j) ∧
      ((evsT5.flatMap (·.accesses)).filter (fun d => d.write == true)).flatMap DataAccess.addresses =
        (List.range 32).map (fun j => addr outNat + BitVec.ofNat 64 j) := by
  let iM1 := match p with | .mainnet => C2Steps.imCaddiM1 | .minimal => C2Steps.inAddi3f
  have hstepA : ∃ mB, stepScalar.run mA = .ok (some iM1) mB ∧
      ScalarBoard mB ∧ StateAgrees canRead mB (Lantern.RISCV64.lantern_get_block_root_at_slot.cpuStep sA iM1) := by
    cases p
    · exact C2Steps.step_imCaddiM1 mA sA c2Base hbA hagA hplA him hpcA
    · exact C2Steps.step_inAddi3f mA sA c2Base hbA hagA hplA him hpcA
  obtain ⟨mB, hmA, hbB, hagB⟩ := hstepA
  obtain ⟨sB, hsB_r⟩ : ∃ sB, sB = cpuStep sA iM1 := ⟨_, rfl⟩
  have hsB_eq : sB = Lantern.RISCV64.lantern_get_block_root_at_slot.cpuStep sA iM1 :=
    hsB_r.trans (c2_cpuStep_eq sA iM1 (by dsimp [iM1]; split <;> simp)).symm
  rw [← hsB_eq] at hagB
  have hsB_pc : sB.pc = c2Base + BitVec.ofNat 64 (C2Steps.off_16 p) := by
    rw [hsB_eq]; cases p
    · simp [iM1, C2Steps.cpuStep_imCaddiM1, cpuPut_pc, cpuAdvance, hpcA]; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    · simp [iM1, C2Steps.cpuStep_inAddi3f, cpuPut_pc, cpuAdvance, hpcA]; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hsB_mem : sB.mem = sA.mem := by
    rw [hsB_eq]; cases p <;> simp [iM1, C2Steps.cpuStep_imCaddiM1, C2Steps.cpuStep_inAddi3f]
  have hsB_13 : sB.reg 13#5 = BitVec.ofNat 64 (GetBlockRootAtSlot.slotsPerHistoricalRoot p - 1) := by
    rw [hsB_eq]; cases p
    · simp [iM1, C2Steps.cpuStep_imCaddiM1, cpuPut_reg, h13A]; decide
    · simp [iM1, C2Steps.cpuStep_inAddi3f, cpuPut_reg, show sA.reg 0#5 = 0#64 from rfl]; rfl
  have hsB_14 : sB.reg 14#5 = BitVec.ofNat 64 slotVal := by
    rw [hsB_eq]; cases p <;> simp [iM1, C2Steps.cpuStep_imCaddiM1, C2Steps.cpuStep_inAddi3f, cpuPut_reg, h14A]
  have hsB_10 : sB.reg 10#5 = addr stNat := by
    rw [hsB_eq]; cases p <;> simp [iM1, C2Steps.cpuStep_imCaddiM1, C2Steps.cpuStep_inAddi3f, cpuPut_reg, h10A]
  have hsB_12 : sB.reg 12#5 = addr outNat := by
    rw [hsB_eq]; cases p <;> simp [iM1, C2Steps.cpuStep_imCaddiM1, C2Steps.cpuStep_inAddi3f, cpuPut_reg, h12A]
  have hsB_1 : sB.reg 1#5 = sA.reg 1#5 := by
    rw [hsB_eq]; cases p <;> simp [iM1, C2Steps.cpuStep_imCaddiM1, C2Steps.cpuStep_inAddi3f, cpuPut_reg]
  have hsB_2 : sB.reg 2#5 = sA.reg 2#5 := by
    rw [hsB_eq]; cases p <;> simp [iM1, C2Steps.cpuStep_imCaddiM1, C2Steps.cpuStep_inAddi3f, cpuPut_reg]
  have hsB_pl : Lantern.RISCV64.lantern_get_block_root_at_slot.CodePlaced p c2Base sB.mem := by simpa [hsB_mem] using hplA
  obtain ⟨mC, hmB, hbC, hagC⟩ := C2Steps.step_iCand p mB sB c2Base hbB hagB hsB_pl him hsB_pc
  obtain ⟨sC, hsC_r⟩ : ∃ sC, sC = cpuStep sB C2Steps.iCand := ⟨_, rfl⟩
  have hsC_eq : sC = Lantern.RISCV64.lantern_get_block_root_at_slot.cpuStep sB C2Steps.iCand :=
    hsC_r.trans (c2_cpuStep_eq sB C2Steps.iCand).symm
  rw [← hsC_eq] at hagC
  have hsC_def : sC = cpuPut (cpuAdvance sB 2) 14#5 (sB.reg 14#5 &&& sB.reg 13#5) := by rw [hsC_eq, C2Steps.cpuStep_iCand]
  have hsC_pc : sC.pc = c2Base + BitVec.ofNat 64 (C2Steps.off_18 p) := by
    rw [hsC_def, cpuPut_pc]; simp [cpuAdvance, hsB_pc]; rw [BitVec.add_assoc, ← BitVec.ofNat_add]; cases p <;> rfl
  have hsC_mem : sC.mem = sA.mem := by rw [hsC_def, cpuPut_mem, cpuAdvance_mem, hsB_mem]
  have hsC_14 : sC.reg 14#5 = BitVec.ofNat 64 (slotVal % GetBlockRootAtSlot.slotsPerHistoricalRoot p) := by
    rw [hsC_def, cpuPut_reg]; simp [hsB_14, hsB_13]
    cases p
    · change (BitVec.ofNat 64 slotVal &&& 0x1fff#64) = _
      exact C2Steps.mask_mod_eq slotVal .mainnet hslotLt
    · change (BitVec.ofNat 64 slotVal &&& 0x3f#64) = _
      exact C2Steps.mask_mod_eq slotVal .minimal hslotLt
  have hsC_10 : sC.reg 10#5 = addr stNat := by rw [hsC_def, cpuPut_reg]; simp [hsB_10]
  have hsC_12 : sC.reg 12#5 = addr outNat := by rw [hsC_def, cpuPut_reg]; simp [hsB_12]
  have hsC_1 : sC.reg 1#5 = sA.reg 1#5 := by rw [hsC_def, cpuPut_reg]; simp [hsB_1]
  have hsC_2 : sC.reg 2#5 = sA.reg 2#5 := by rw [hsC_def, cpuPut_reg]; simp [hsB_2]
  have hsC_pl : Lantern.RISCV64.lantern_get_block_root_at_slot.CodePlaced p c2Base sC.mem := by simpa [hsC_mem] using hplA
  obtain ⟨mD, hmC, hbD, hagD⟩ := C2Steps.step_iAddiB8 p mC sC c2Base hbC hagC hsC_pl him hsC_pc
  obtain ⟨sD, hsD_r⟩ : ∃ sD, sD = cpuStep sC C2Steps.iAddiB8 := ⟨_, rfl⟩
  have hsD_eq : sD = Lantern.RISCV64.lantern_get_block_root_at_slot.cpuStep sC C2Steps.iAddiB8 :=
    hsD_r.trans (c2_cpuStep_eq sC C2Steps.iAddiB8).symm
  rw [← hsD_eq] at hagD
  have hsD_def : sD = cpuPut (cpuAdvance sC 4) 15#5 (sC.reg 10#5 + 184#64) := by rw [hsD_eq, C2Steps.cpuStep_iAddiB8]
  have hsD_pc : sD.pc = c2Base + BitVec.ofNat 64 (C2Steps.off_1c p) := by
    rw [hsD_def, cpuPut_pc]; simp [cpuAdvance, hsC_pc]; rw [BitVec.add_assoc, ← BitVec.ofNat_add]; cases p <;> rfl
  have hsD_mem : sD.mem = sA.mem := by rw [hsD_def, cpuPut_mem, cpuAdvance_mem, hsC_mem]
  have hsD_15 : sD.reg 15#5 = addr (stNat + GetBlockRootAtSlot.beaconStateBlockRootsOffset) := by
    rw [hsD_def, cpuPut_reg]; simp [hsC_10]
    exact addr_add_nat stNat 184 (by unfold Fits at hfit_state; have := c2_beaconState_bounds p; cases p <;> simp only [GetBlockRootAtSlot.beaconStateBlockRootsOffset, GetBlockRootAtSlot.beaconStateMinBytes, GetBlockRootAtSlot.slotsPerHistoricalRoot] at * <;> omega)
  have hsD_14 : sD.reg 14#5 = BitVec.ofNat 64 (slotVal % GetBlockRootAtSlot.slotsPerHistoricalRoot p) := by
    rw [hsD_def, cpuPut_reg]; simp [hsC_14]
  have hsD_12 : sD.reg 12#5 = addr outNat := by rw [hsD_def, cpuPut_reg]; simp [hsC_12]
  have hsD_1 : sD.reg 1#5 = sA.reg 1#5 := by rw [hsD_def, cpuPut_reg]; simp [hsC_1]
  have hsD_2 : sD.reg 2#5 = sA.reg 2#5 := by rw [hsD_def, cpuPut_reg]; simp [hsC_2]
  have hsD_pl : Lantern.RISCV64.lantern_get_block_root_at_slot.CodePlaced p c2Base sD.mem := by simpa [hsD_mem] using hplA
  obtain ⟨mE, hmD, hbE, hagE⟩ := C2Steps.step_iCslli5 p mD sD c2Base hbD hagD hsD_pl him hsD_pc
  obtain ⟨sE, hsE_r⟩ : ∃ sE, sE = cpuStep sD C2Steps.iCslli5 := ⟨_, rfl⟩
  have hsE_eq : sE = Lantern.RISCV64.lantern_get_block_root_at_slot.cpuStep sD C2Steps.iCslli5 :=
    hsE_r.trans (c2_cpuStep_eq sD C2Steps.iCslli5).symm
  rw [← hsE_eq] at hagE
  have hsE_def : sE = cpuPut (cpuAdvance sD 2) 14#5 (sD.reg 14#5 <<< 5) := by rw [hsE_eq, C2Steps.cpuStep_iCslli5]
  have hsE_pc : sE.pc = c2Base + BitVec.ofNat 64 (C2Steps.off_1e p) := by
    rw [hsE_def, cpuPut_pc]; simp [cpuAdvance, hsD_pc]; rw [BitVec.add_assoc, ← BitVec.ofNat_add]; cases p <;> rfl
  have hsE_mem : sE.mem = sA.mem := by rw [hsE_def, cpuPut_mem, cpuAdvance_mem, hsD_mem]
  have hsE_14 : sE.reg 14#5 = BitVec.ofNat 64 (32 * (slotVal % GetBlockRootAtSlot.slotsPerHistoricalRoot p)) := by
    rw [hsE_def, cpuPut_reg]; simp [hsD_14]
    have hmodlt : slotVal % GetBlockRootAtSlot.slotsPerHistoricalRoot p < 2 ^ 59 := by
      cases p <;> simp only [GetBlockRootAtSlot.slotsPerHistoricalRoot] <;> omega
    have hm64 : slotVal % GetBlockRootAtSlot.slotsPerHistoricalRoot p < 2 ^ 64 := by omega
    have hm32 : 32 * (slotVal % GetBlockRootAtSlot.slotsPerHistoricalRoot p) < 2 ^ 64 := by omega
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt hm64,
      show (2 : Nat) ^ 5 = 32 from rfl]
    rw [Nat.mod_eq_of_lt (by omega : (slotVal % GetBlockRootAtSlot.slotsPerHistoricalRoot p) * 32 < 2 ^ 64)]
    omega
  have hsE_15 : sE.reg 15#5 = addr (stNat + GetBlockRootAtSlot.beaconStateBlockRootsOffset) := by
    rw [hsE_def, cpuPut_reg]; simp [hsD_15]
  have hsE_12 : sE.reg 12#5 = addr outNat := by rw [hsE_def, cpuPut_reg]; simp [hsD_12]
  have hsE_1 : sE.reg 1#5 = sA.reg 1#5 := by rw [hsE_def, cpuPut_reg]; simp [hsD_1]
  have hsE_2 : sE.reg 2#5 = sA.reg 2#5 := by rw [hsE_def, cpuPut_reg]; simp [hsD_2]
  have hsE_pl : Lantern.RISCV64.lantern_get_block_root_at_slot.CodePlaced p c2Base sE.mem := by simpa [hsE_mem] using hplA
  obtain ⟨mF, hmE, hbF, hagF⟩ := C2Steps.step_iCaddSrc p mE sE c2Base hbE hagE hsE_pl him hsE_pc
  obtain ⟨sF, hsF_r⟩ : ∃ sF, sF = cpuStep sE C2Steps.iCaddSrc := ⟨_, rfl⟩
  have hsF_eq : sF = Lantern.RISCV64.lantern_get_block_root_at_slot.cpuStep sE C2Steps.iCaddSrc :=
    hsF_r.trans (c2_cpuStep_eq sE C2Steps.iCaddSrc).symm
  rw [← hsF_eq] at hagF
  have hsF_def : sF = cpuPut (cpuAdvance sE 2) 15#5 (sE.reg 15#5 + sE.reg 14#5) := by rw [hsF_eq, C2Steps.cpuStep_iCaddSrc]
  have hsF_pc : sF.pc = c2Base + BitVec.ofNat 64 (Lantern.RISCV64.lantern_get_block_root_at_slot.tailOff p) := by
    rw [hsF_def, cpuPut_pc]; simp [cpuAdvance, hsE_pc]; rw [BitVec.add_assoc, ← BitVec.ofNat_add]; cases p <;> rfl
  have hsF_mem : sF.mem = sA.mem := by rw [hsF_def, cpuPut_mem, cpuAdvance_mem, hsE_mem]
  have hsF_15 : sF.reg 15#5 = addr src := by
    rw [hsF_def, cpuPut_reg]; simp [hsE_15, hsE_14]
    rw [addr_add_nat (stNat + GetBlockRootAtSlot.beaconStateBlockRootsOffset) _ (by rw [← hsrcEq]; unfold Fits at hfit_src; omega)]
    rw [← hsrcEq]
  have hsF_12 : sF.reg 12#5 = addr outNat := by rw [hsF_def, cpuPut_reg]; simp [hsE_12]
  have hsF_1 : sF.reg 1#5 = sA.reg 1#5 := by rw [hsF_def, cpuPut_reg]; simp [hsE_1]
  have hsF_2 : sF.reg 2#5 = sA.reg 2#5 := by rw [hsF_def, cpuPut_reg]; simp [hsE_2]
  have hsF_pl : Lantern.RISCV64.lantern_get_block_root_at_slot.CodePlaced p c2Base sF.mem := by simpa [hsF_mem] using hplA
  obtain ⟨mt, ft, evsT, hbt, hagt, hwT, hdT, hlenT, hspT, hrdT, hwrT⟩ := eval_c2_tail_walk p c2Base src outNat mF sF
    hagF hbF hrw hsF_pl him hsF_pc hsF_15 hsF_12 (hsF_1 ▸ hraA) hfit_src hal_src hperm_src hfit_out hal_out hperm_out hDisjOut
  have hdaA : dataAccessesAt sA iM1 = [] := by cases p <;> rfl
  have hdaB : dataAccessesAt sB C2Steps.iCand = [] := rfl
  have hdaC : dataAccessesAt sC C2Steps.iAddiB8 = [] := rfl
  have hdaD : dataAccessesAt sD C2Steps.iCslli5 = [] := rfl
  have hdaE : dataAccessesAt sE C2Steps.iCaddSrc = [] := rfl
  let mid := [mkEvent sA iM1, mkEvent sB C2Steps.iCand, mkEvent sC C2Steps.iAddiB8, mkEvent sD C2Steps.iCslli5, mkEvent sE C2Steps.iCaddSrc]
  let cmid : List Event := [
    ⟨sA.pc, sA.reg 2#5, Lantern.RISCV64.lantern_get_block_root_at_slot.dataAccessesAt sA iM1, none⟩,
    ⟨sB.pc, sB.reg 2#5, Lantern.RISCV64.lantern_get_block_root_at_slot.dataAccessesAt sB C2Steps.iCand, none⟩,
    ⟨sC.pc, sC.reg 2#5, Lantern.RISCV64.lantern_get_block_root_at_slot.dataAccessesAt sC C2Steps.iAddiB8, none⟩,
    ⟨sD.pc, sD.reg 2#5, Lantern.RISCV64.lantern_get_block_root_at_slot.dataAccessesAt sD C2Steps.iCslli5, none⟩,
    ⟨sE.pc, sE.reg 2#5, Lantern.RISCV64.lantern_get_block_root_at_slot.dataAccessesAt sE C2Steps.iCaddSrc, none⟩]
  have hcmid : cmid = mid := by
    dsimp only [cmid, mid]
    rw [c2_mkEvent_eq sA iM1 (by dsimp [iM1]; split <;> simp), c2_mkEvent_eq sB C2Steps.iCand, c2_mkEvent_eq sC C2Steps.iAddiB8,
      c2_mkEvent_eq sD C2Steps.iCslli5, c2_mkEvent_eq sE C2Steps.iCaddSrc]
  refine ⟨mt, ft, mid ++ evsT, hbt, hagt, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hcmid]
    exact .step (c2_instRet_false iM1 (by dsimp [iM1]; split <;> simp)) hmA hsB_eq hagB
      (.step (c2_instRet_false C2Steps.iCand) hmB hsC_eq hagC
      (.step (c2_instRet_false C2Steps.iAddiB8) hmC hsD_eq hagD
      (.step (c2_instRet_false C2Steps.iCslli5) hmD hsE_eq hagE
      (.step (c2_instRet_false C2Steps.iCaddSrc) hmE hsF_eq hagF hwT))))
  · intro mf f tail hTail
    dsimp only [mid]
    simp only [List.cons_append, List.nil_append]
    exact .step (c2_isCall_false iM1 (by dsimp [iM1]; split <;> simp)) (c2_isRet_false iM1 (by dsimp [iM1]; split <;> simp)) hmA hsB_r hagB
      (.step (c2_isCall_false C2Steps.iCand) (c2_isRet_false C2Steps.iCand) hmB hsC_r hagC
      (.step (c2_isCall_false C2Steps.iAddiB8) (c2_isRet_false C2Steps.iAddiB8) hmC hsD_r hagD
      (.step (c2_isCall_false C2Steps.iCslli5) (c2_isRet_false C2Steps.iCslli5) hmD hsE_r hagE
      (.step (c2_isCall_false C2Steps.iCaddSrc) (c2_isRet_false C2Steps.iCaddSrc) hmE hsF_r hagF
      (hdT mf f tail hTail)))))
  · simp [mid, hlenT]
  · intro ev hev; simp only [List.mem_append, mid, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with (rfl | rfl | rfl | rfl | rfl) | hev
    · exact ⟨rfl, by cases p <;> rfl⟩
    · exact ⟨hsB_2, rfl⟩
    · exact ⟨hsC_2, rfl⟩
    · exact ⟨hsD_2, rfl⟩
    · exact ⟨hsE_2, rfl⟩
    · have h := hspT ev hev; rw [hsF_2] at h; exact h
  · simpa [mid, mkEvent, hdaA, hdaB, hdaC, hdaD, hdaE] using hrdT
  · simpa [mid, mkEvent, hdaA, hdaB, hdaC, hdaD, hdaE] using hwrT

private theorem eval_c2_index_walk {canRead : Addr → Nat → Bool}
    (p : Preset) (c2Base : Addr) (src outNat slotVal : Nat)
    (hslotLt : slotVal < 2 ^ 64)
    (m6 : SailMachine) (s6 : CPU)
    (hagree : StateAgrees canRead m6 s6) (hboard : ScalarBoard m6)
    (hrw : ∀ q, canRead q 1 = true → RAMWindow q 1)
    (hpl : Lantern.RISCV64.lantern_get_block_root_at_slot.CodePlaced p c2Base s6.mem)
    (him : ∀ q, Within c2Base.toNat (Lantern.RISCV64.lantern_get_block_root_at_slot.fetchTextBytes p) q →
      canRead q 1 = true)
    (hpc6 : s6.pc = c2Base + BitVec.ofNat 64 (C2Steps.off_12 p))
    (hs6_13 : s6.reg 13#5 = BitVec.ofNat 64 (GetBlockRootAtSlot.slotsPerHistoricalRoot p))
    (hs6_14 : s6.reg 14#5 = BitVec.ofNat 64 slotVal)
    (hs6_10 : s6.reg 10#5 = addr (src - GetBlockRootAtSlot.beaconStateBlockRootsOffset -
      32 * (slotVal % GetBlockRootAtSlot.slotsPerHistoricalRoot p)))
    (hs6_12 : s6.reg 12#5 = addr outNat)
    (hra : (s6.reg 1#5).toNat % 2 = 0)
    (hsrcEq : src = (src - GetBlockRootAtSlot.beaconStateBlockRootsOffset -
      32 * (slotVal % GetBlockRootAtSlot.slotsPerHistoricalRoot p)) +
      GetBlockRootAtSlot.beaconStateBlockRootsOffset +
      32 * (slotVal % GetBlockRootAtSlot.slotsPerHistoricalRoot p))
    (hfit_state : Fits (src - GetBlockRootAtSlot.beaconStateBlockRootsOffset -
      32 * (slotVal % GetBlockRootAtSlot.slotsPerHistoricalRoot p)) (GetBlockRootAtSlot.beaconStateMinBytes p))
    (hfit_src : Fits src 32) (hal_src : src % 8 = 0)
    (hperm_src : ∀ j < 32, canRead (addr src + BitVec.ofNat 64 j) 1 = true)
    (hfit_out : Fits outNat 32) (hal_out : outNat % 8 = 0)
    (hperm_out : ∀ j < 32, canRead (addr outNat + BitVec.ofNat 64 j) 1 = true)
    (hDisjOut : ∀ q, Within c2Base.toNat (Lantern.RISCV64.lantern_get_block_root_at_slot.fetchTextBytes p) q →
      ¬Within outNat 32 q) :
    ∃ mc fc evsR,
      ScalarBoard mc ∧ StateAgrees canRead mc fc ∧
      Lantern.RISCV64.lantern_get_block_root_at_slot.SailWalk canRead m6 s6 mc fc evsR ∧
      (∀ mf f tail, SailDWalk canRead 0 mc fc mf f tail → SailDWalk canRead 1 m6 s6 mf f (evsR ++ tail)) ∧
      evsR.length = C2Steps.off_idx_len p ∧
      (∀ ev ∈ evsR, ev.sp = s6.reg 2#5 ∧ ev.target = none) ∧
      ((evsR.flatMap (·.accesses)).filter (fun d => d.write == false)).flatMap DataAccess.addresses =
        (List.range 32).map (fun j => addr src + BitVec.ofNat 64 j) ∧
      ((evsR.flatMap (·.accesses)).filter (fun d => d.write == true)).flatMap DataAccess.addresses =
        (List.range 32).map (fun j => addr outNat + BitVec.ofNat 64 j) := by
  let stNat := src - GetBlockRootAtSlot.beaconStateBlockRootsOffset - 32 * (slotVal % GetBlockRootAtSlot.slotsPerHistoricalRoot p)
  cases p
  · obtain ⟨m7, hm6, hb7, hag7⟩ := C2Steps.step_imClui2 m6 s6 c2Base 0x12 (Or.inr rfl) C2Steps.mh_12
      hboard hagree hpl him (by simpa using hpc6)
    obtain ⟨s7, hs7_r⟩ : ∃ s7, s7 = cpuStep s6 C2Steps.imClui2 := ⟨_, rfl⟩
    have hs7_eq : s7 = Lantern.RISCV64.lantern_get_block_root_at_slot.cpuStep s6 C2Steps.imClui2 :=
      hs7_r.trans (c2_cpuStep_eq s6 C2Steps.imClui2).symm
    rw [← hs7_eq] at hag7
    have hs7_def : s7 = cpuPut (cpuAdvance s6 2) 13#5 0x2000#64 := by rw [hs7_eq, C2Steps.cpuStep_imClui2]
    have hs7_pc : s7.pc = c2Base + BitVec.ofNat 64 0x14 := by
      rw [hs7_def, cpuPut_pc]; simp [cpuAdvance, hpc6]; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have hs7_mem : s7.mem = s6.mem := by rw [hs7_def, cpuPut_mem, cpuAdvance_mem]
    have hs7_13 : s7.reg 13#5 = BitVec.ofNat 64 (GetBlockRootAtSlot.slotsPerHistoricalRoot .mainnet) := by
      rw [hs7_def, cpuPut_reg]; rfl
    have hs7_14 : s7.reg 14#5 = BitVec.ofNat 64 slotVal := by rw [hs7_def, cpuPut_reg]; simp [hs6_14]
    have hs7_10 : s7.reg 10#5 = addr stNat := by rw [hs7_def, cpuPut_reg]; exact hs6_10
    have hs7_12 : s7.reg 12#5 = addr outNat := by rw [hs7_def, cpuPut_reg]; simp [hs6_12]
    have hs7_1 : s7.reg 1#5 = s6.reg 1#5 := by rw [hs7_def, cpuPut_reg]; simp
    have hs7_2 : s7.reg 2#5 = s6.reg 2#5 := by rw [hs7_def, cpuPut_reg]; simp
    have hs7_pl : Lantern.RISCV64.lantern_get_block_root_at_slot.CodePlaced .mainnet c2Base s7.mem := by
      simpa [hs7_mem] using hpl
    obtain ⟨mt, ft, evsT5, hbt5, hagt5, hwT5, hdT5, hlenT5, hspT5, hrdT5, hwrT5⟩ :=
      eval_c2_index_walk_from0x14 .mainnet c2Base src outNat slotVal stNat hslotLt m7 s7 hag7 hb7 hrw
        hs7_pl him hs7_pc hs7_13 hs7_14 hs7_10 hs7_12 (hs7_1 ▸ hra) hsrcEq hfit_state hfit_src hal_src
        hperm_src hfit_out hal_out hperm_out hDisjOut
    have hda6 : dataAccessesAt s6 C2Steps.imClui2 = [] := rfl
    let ev6 := mkEvent s6 C2Steps.imClui2
    refine ⟨mt, ft, ev6 :: evsT5, hbt5, hagt5, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hc6 : (⟨s6.pc, s6.reg 2#5, Lantern.RISCV64.lantern_get_block_root_at_slot.dataAccessesAt s6 C2Steps.imClui2, none⟩ : Event) = ev6 :=
        c2_mkEvent_eq s6 C2Steps.imClui2
      rw [← hc6]
      exact .step (c2_instRet_false C2Steps.imClui2) hm6 hs7_eq hag7 hwT5
    · intro mf f tail hTail
      exact .step (c2_isCall_false C2Steps.imClui2) (c2_isRet_false C2Steps.imClui2)
        hm6 hs7_r hag7 (hdT5 mf f tail hTail)
    · simp [hlenT5]
    · intro ev hev; simp only [List.mem_cons] at hev
      rcases hev with rfl | hev
      · exact ⟨rfl, rfl⟩
      · have h := hspT5 ev hev; rw [hs7_2] at h; exact h
    · simpa [ev6, mkEvent, hda6] using hrdT5
    · simpa [ev6, mkEvent, hda6] using hwrT5
  · exact eval_c2_index_walk_from0x14 .minimal c2Base src outNat slotVal stNat hslotLt m6 s6 hagree hboard hrw
      hpl him (by simpa using hpc6) hs6_13 hs6_14 hs6_10 hs6_12 hra hsrcEq hfit_state hfit_src hal_src
      hperm_src hfit_out hal_out hperm_out hDisjOut

private theorem eval_c2_walk {canRead : Addr → Nat → Bool}
    (p : Preset) (c2Base : Addr) (a2 : GetBlockRootAtSlot.Args)
    (hp : a2.preset = p)
    (m0 : SailMachine) (s0 : CPU)
    (hagree : StateAgrees canRead m0 s0) (hboard : ScalarBoard m0)
    (hrw : ∀ q, canRead q 1 = true → RAMWindow q 1)
    (hpl : Lantern.RISCV64.lantern_get_block_root_at_slot.CodePlaced p c2Base s0.mem)
    (him : ∀ q, Within c2Base.toNat (Lantern.RISCV64.lantern_get_block_root_at_slot.fetchTextBytes p) q →
      canRead q 1 = true)
    (hpc : s0.pc = c2Base)
    (ha0 : s0.reg 10#5 = addr a2.state) (ha1 : s0.reg 11#5 = addr a2.slot) (ha2 : s0.reg 12#5 = addr a2.out)
    (hra : (s0.reg 1#5).toNat % 2 = 0)
    (hEnt : GetBlockRootAtSlot.spec.entry s0.mem a2)
    (hperm_state : ∀ j < GetBlockRootAtSlot.beaconStateMinBytes p, canRead (addr a2.state + BitVec.ofNat 64 j) 1 = true)
    (hperm_slot : ∀ j < 8, canRead (addr a2.slot + BitVec.ofNat 64 j) 1 = true)
    (hperm_out : ∀ j < 32, canRead (addr a2.out + BitVec.ofNat 64 j) 1 = true)
    (hDisjOut : ∀ q, Within c2Base.toNat (Lantern.RISCV64.lantern_get_block_root_at_slot.fetchTextBytes p) q →
      ¬Within a2.out 32 q) :
    let slotVal := u64At s0.mem a2.slot
    let stateSlot := u64At s0.mem (a2.state + GetBlockRootAtSlot.beaconStateSlotOffset)
    let inWin := slotVal < stateSlot ∧ stateSlot - slotVal ≤ GetBlockRootAtSlot.slotsPerHistoricalRoot p
    let srcNat := a2.state + GetBlockRootAtSlot.beaconStateBlockRootsOffset +
      32 * (slotVal % GetBlockRootAtSlot.slotsPerHistoricalRoot p)
    ∃ mc fc evsC,
      ScalarBoard mc ∧ StateAgrees canRead mc fc ∧
      Lantern.RISCV64.lantern_get_block_root_at_slot.SailWalk canRead m0 s0 mc fc evsC ∧
      (∀ mf f tail, SailDWalk canRead 0 mc fc mf f tail → SailDWalk canRead 1 m0 s0 mf f (evsC ++ tail)) ∧
      evsC.length = (if !(slotVal < stateSlot) then 5 else if inWin then C2Steps.off_c2_len p else 8) ∧
      (∀ ev ∈ evsC, ev.sp = s0.reg 2#5 ∧ ev.target = none) ∧
      ((evsC.flatMap (·.accesses)).filter (fun d => d.write == false)).flatMap DataAccess.addresses =
        (List.range 8).map (fun j => addr a2.slot + BitVec.ofNat 64 j) ++
        (List.range 8).map (fun j => addr (a2.state + GetBlockRootAtSlot.beaconStateSlotOffset) + BitVec.ofNat 64 j) ++
        (if inWin then (List.range 32).map (fun j => addr srcNat + BitVec.ofNat 64 j) else []) ∧
      ((evsC.flatMap (·.accesses)).filter (fun d => d.write == true)).flatMap DataAccess.addresses =
        (if inWin then (List.range 32).map (fun j => addr a2.out + BitVec.ofNat 64 j) else []) := by
  intro slotVal stateSlot inWin srcNat
  subst hp
  rcases hEnt with ⟨hAlState, hFitState, hAlSlot, hFitSlot, hAlOut, hFitOut, _⟩
  have hFitSSlot : Fits (a2.state + GetBlockRootAtSlot.beaconStateSlotOffset) 8 := by
    have hb : GetBlockRootAtSlot.beaconStateSlotOffset + 8 ≤ GetBlockRootAtSlot.beaconStateMinBytes a2.preset := by
      cases a2.preset <;> decide
    unfold Fits at hFitState ⊢; omega
  have hAlSSlot : (a2.state + GetBlockRootAtSlot.beaconStateSlotOffset) % 8 = 0 := by
    change (a2.state + 48) % 8 = 0; omega
  have hWinSlot := C2Steps.ramWindow_8_of_pointwise hrw a2.slot hFitSlot hperm_slot
  have hSpanSlot : canReadSpan canRead (addr a2.slot) 8 = true := canReadSpan_of 8 hperm_slot
  have hPermSSlot : ∀ j < 8, canRead (addr (a2.state + GetBlockRootAtSlot.beaconStateSlotOffset) + BitVec.ofNat 64 j) 1 = true := fun j hj => by
    rw [← addr_add_nat a2.state GetBlockRootAtSlot.beaconStateSlotOffset (by unfold Fits at hFitSSlot; omega),
      BitVec.add_assoc, ← BitVec.ofNat_add]
    apply hperm_state
    have hb : GetBlockRootAtSlot.beaconStateSlotOffset + 8 ≤ GetBlockRootAtSlot.beaconStateMinBytes a2.preset := by
      cases a2.preset <;> decide
    omega
  have hWinSSlot := C2Steps.ramWindow_8_of_pointwise hrw _ hFitSSlot hPermSSlot
  have hSpanSSlot : canReadSpan canRead (addr (a2.state + GetBlockRootAtSlot.beaconStateSlotOffset)) 8 = true :=
    canReadSpan_of 8 hPermSSlot
  obtain ⟨m1, hm0, hb1, hag1⟩ := C2Steps.step_iCldSlot a2.preset m0 s0 c2Base a2 hboard hagree hpl him
    (by simpa using hpc) ha1 hFitSlot hAlSlot hWinSlot hSpanSlot
  obtain ⟨s1, hs1_r⟩ : ∃ s1, s1 = cpuStep s0 C2Steps.iCldSlot := ⟨_, rfl⟩
  have hs1_eq : s1 = Lantern.RISCV64.lantern_get_block_root_at_slot.cpuStep s0 C2Steps.iCldSlot :=
    hs1_r.trans (c2_cpuStep_eq s0 C2Steps.iCldSlot).symm
  rw [← hs1_eq] at hag1
  have hs1_def : s1 = cpuPut (cpuAdvance s0 2) 14#5 (read64Mem s0.mem (s0.reg 11#5)) := by rw [hs1_eq, C2Steps.cpuStep_iCldSlot]
  have hs1_pc : s1.pc = c2Base + BitVec.ofNat 64 2 := by
    rw [hs1_def, cpuPut_pc]; simp [cpuAdvance, hpc]
  have hs1_mem : s1.mem = s0.mem := by rw [hs1_def, cpuPut_mem, cpuAdvance_mem]
  have hs1_14 : s1.reg 14#5 = BitVec.ofNat 64 slotVal := by
    rw [hs1_def, cpuPut_reg]; simp [ha1]; exact read64Mem_eq_ofNat_u64At s0.mem a2.slot hFitSlot
  have hs1_10 : s1.reg 10#5 = addr a2.state := by rw [hs1_def, cpuPut_reg]; simp [ha0]
  have hs1_12 : s1.reg 12#5 = addr a2.out := by rw [hs1_def, cpuPut_reg]; simp [ha2]
  have hs1_1 : s1.reg 1#5 = s0.reg 1#5 := by rw [hs1_def, cpuPut_reg]; simp
  have hs1_2 : s1.reg 2#5 = s0.reg 2#5 := by rw [hs1_def, cpuPut_reg]; simp
  have hs1_pl : Lantern.RISCV64.lantern_get_block_root_at_slot.CodePlaced a2.preset c2Base s1.mem := by simpa [hs1_mem] using hpl
  obtain ⟨m2, hm1, hb2, hag2⟩ := C2Steps.step_iCldSSlot a2.preset m1 s1 c2Base a2 hb1 hag1 hs1_pl him hs1_pc hs1_10 hFitSSlot hAlSSlot hWinSSlot hSpanSSlot
  obtain ⟨s2, hs2_r⟩ : ∃ s2, s2 = cpuStep s1 C2Steps.iCldSSlot := ⟨_, rfl⟩
  have hs2_eq : s2 = Lantern.RISCV64.lantern_get_block_root_at_slot.cpuStep s1 C2Steps.iCldSSlot :=
    hs2_r.trans (c2_cpuStep_eq s1 C2Steps.iCldSSlot).symm
  rw [← hs2_eq] at hag2
  have hs2_def : s2 = cpuPut (cpuAdvance s1 2) 15#5 (read64Mem s1.mem (s1.reg 10#5 + 48#64)) := by rw [hs2_eq, C2Steps.cpuStep_iCldSSlot]
  have hs2_pc : s2.pc = c2Base + BitVec.ofNat 64 4 := by
    rw [hs2_def, cpuPut_pc, cpuAdvance_pc, hs1_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs2_mem : s2.mem = s0.mem := by rw [hs2_def, cpuPut_mem, cpuAdvance_mem, hs1_mem]
  have hs2_15 : s2.reg 15#5 = BitVec.ofNat 64 stateSlot := by
    rw [hs2_def, cpuPut_reg]; simp [hs1_10, hs1_mem]
    have h48 : a2.state + 48 < 2 ^ 64 := by unfold Fits at hFitSSlot; change a2.state + 48 + 8 ≤ 2 ^ 64 at hFitSSlot; omega
    rw [addr_add_nat a2.state 48 h48]
    exact read64Mem_eq_ofNat_u64At s0.mem (a2.state + 48) hFitSSlot
  have hs2_14 : s2.reg 14#5 = BitVec.ofNat 64 slotVal := by rw [hs2_def, cpuPut_reg]; simp [hs1_14]
  have hs2_10 : s2.reg 10#5 = addr a2.state := by rw [hs2_def, cpuPut_reg]; simp [hs1_10]
  have hs2_12 : s2.reg 12#5 = addr a2.out := by rw [hs2_def, cpuPut_reg]; simp [hs1_12]
  have hs2_1 : s2.reg 1#5 = s0.reg 1#5 := by rw [hs2_def, cpuPut_reg]; simp [hs1_1]
  have hs2_2 : s2.reg 2#5 = s0.reg 2#5 := by rw [hs2_def, cpuPut_reg]; simp [hs1_2]
  have hs2_pl : Lantern.RISCV64.lantern_get_block_root_at_slot.CodePlaced a2.preset c2Base s2.mem := by simpa [hs2_mem] using hpl
  let iBgeu := match a2.preset with | .mainnet => C2Steps.imBgeu | .minimal => C2Steps.inBgeu
  have hstep2 : ∃ m3, stepScalar.run m2 = .ok (some iBgeu) m3 ∧
      ScalarBoard m3 ∧ StateAgrees canRead m3 (Lantern.RISCV64.lantern_get_block_root_at_slot.cpuStep s2 iBgeu) := by
    cases hp : a2.preset
    · simpa [iBgeu, hp] using C2Steps.step_bgeu .mainnet m2 s2 c2Base hb2 hag2 (hp ▸ hs2_pl) (hp ▸ him) hs2_pc
    · simpa [iBgeu, hp] using C2Steps.step_bgeu .minimal m2 s2 c2Base hb2 hag2 (hp ▸ hs2_pl) (hp ▸ him) hs2_pc
  obtain ⟨m3, hm2, hb3, hag3⟩ := hstep2
  obtain ⟨s3, hs3_r⟩ : ∃ s3, s3 = cpuStep s2 iBgeu := ⟨_, rfl⟩
  have hs3_eq : s3 = Lantern.RISCV64.lantern_get_block_root_at_slot.cpuStep s2 iBgeu :=
    hs3_r.trans (c2_cpuStep_eq s2 iBgeu (by dsimp [iBgeu]; split <;> simp)).symm
  rw [← hs3_eq] at hag3
  have hCond1 : (s2.reg 15#5).toNat ≤ (s2.reg 14#5).toNat ↔ ¬(slotVal < stateSlot) := by
    rw [hs2_15, hs2_14, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (u64At_lt s0.mem _), Nat.mod_eq_of_lt (u64At_lt s0.mem _)]
    omega
  have hda0 : dataAccessesAt s0 C2Steps.iCldSlot = [⟨false, addr a2.slot, 8⟩] := by simp [dataAccessesAt, C2Steps.iCldSlot, ha1]
  have hda1 : dataAccessesAt s1 C2Steps.iCldSSlot = [⟨false, addr (a2.state + GetBlockRootAtSlot.beaconStateSlotOffset), 8⟩] := by
    simp [dataAccessesAt, C2Steps.iCldSSlot, hs1_10]
    exact addr_add_nat a2.state GetBlockRootAtSlot.beaconStateSlotOffset (by unfold Fits at hFitSSlot; omega)
  have hda2 : dataAccessesAt s2 iBgeu = [] := by cases hp : a2.preset <;> simp [iBgeu, hp, dataAccessesAt]
  by_cases hlt : slotVal < stateSlot
  · have hnot1 : ¬((s2.reg 15#5).toNat ≤ (s2.reg 14#5).toNat) := fun h => hCond1.mp h hlt
    have hs3_val : s3 = cpuAdvance s2 4 := by
      rw [hs3_eq]; cases hp : a2.preset <;> simp [iBgeu, hp, C2Steps.cpuStep_imBgeu, C2Steps.cpuStep_inBgeu, hnot1]
    have hs3_pc : s3.pc = c2Base + BitVec.ofNat 64 8 := by
      rw [hs3_val]; simp [cpuAdvance, hs2_pc]; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have hs3_mem : s3.mem = s0.mem := by rw [hs3_val, cpuAdvance_mem, hs2_mem]
    have hs3_15 : s3.reg 15#5 = BitVec.ofNat 64 stateSlot := by rw [hs3_val]; exact hs2_15
    have hs3_14 : s3.reg 14#5 = BitVec.ofNat 64 slotVal := by rw [hs3_val]; exact hs2_14
    have hs3_10 : s3.reg 10#5 = addr a2.state := by rw [hs3_val]; exact hs2_10
    have hs3_12 : s3.reg 12#5 = addr a2.out := by rw [hs3_val]; exact hs2_12
    have hs3_1 : s3.reg 1#5 = s0.reg 1#5 := by rw [hs3_val]; exact hs2_1
    have hs3_2 : s3.reg 2#5 = s0.reg 2#5 := by rw [hs3_val]; exact hs2_2
    have hs3_pl : Lantern.RISCV64.lantern_get_block_root_at_slot.CodePlaced a2.preset c2Base s3.mem := by simpa [hs3_mem] using hpl
    obtain ⟨m4, hm3, hb4, hag4⟩ := C2Steps.step_iSub a2.preset m3 s3 c2Base hb3 hag3 hs3_pl him hs3_pc
    obtain ⟨s4, hs4_r⟩ : ∃ s4, s4 = cpuStep s3 C2Steps.iSub := ⟨_, rfl⟩
    have hs4_eq : s4 = Lantern.RISCV64.lantern_get_block_root_at_slot.cpuStep s3 C2Steps.iSub :=
      hs4_r.trans (c2_cpuStep_eq s3 C2Steps.iSub).symm
    rw [← hs4_eq] at hag4
    have hs4_def : s4 = cpuPut (cpuAdvance s3 4) 16#5 (s3.reg 15#5 - s3.reg 14#5) := by rw [hs4_eq, C2Steps.cpuStep_iSub]
    have hs4_pc : s4.pc = c2Base + BitVec.ofNat 64 12 := by
      rw [hs4_def, cpuPut_pc, cpuAdvance_pc, hs3_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hs4_mem : s4.mem = s0.mem := by rw [hs4_def, cpuPut_mem, cpuAdvance_mem, hs3_mem]
    have hs4_16 : s4.reg 16#5 = BitVec.ofNat 64 (stateSlot - slotVal) := by
      rw [hs4_def, cpuPut_reg]; simp [hs3_15, hs3_14]
      have hss : stateSlot < 2 ^ 64 := u64At_lt s0.mem (a2.state + GetBlockRootAtSlot.beaconStateSlotOffset)
      have hsv : slotVal < 2 ^ 64 := u64At_lt s0.mem a2.slot
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hss, Nat.mod_eq_of_lt hsv, Nat.mod_eq_of_lt (by omega : stateSlot - slotVal < 2 ^ 64)]
      omega
    have hs4_14 : s4.reg 14#5 = BitVec.ofNat 64 slotVal := by rw [hs4_def, cpuPut_reg]; simp [hs3_14]
    have hs4_10 : s4.reg 10#5 = addr a2.state := by rw [hs4_def, cpuPut_reg]; simp [hs3_10]
    have hs4_12 : s4.reg 12#5 = addr a2.out := by rw [hs4_def, cpuPut_reg]; simp [hs3_12]
    have hs4_1 : s4.reg 1#5 = s0.reg 1#5 := by rw [hs4_def, cpuPut_reg]; simp [hs3_1]
    have hs4_2 : s4.reg 2#5 = s0.reg 2#5 := by rw [hs4_def, cpuPut_reg]; simp [hs3_2]
    have hs4_pl : Lantern.RISCV64.lantern_get_block_root_at_slot.CodePlaced a2.preset c2Base s4.mem := by simpa [hs4_mem] using hpl
    let iLimit := match a2.preset with | .mainnet => C2Steps.imClui2 | .minimal => C2Steps.inAddi40
    have hstep4 : ∃ m5, stepScalar.run m4 = .ok (some iLimit) m5 ∧
        ScalarBoard m5 ∧ StateAgrees canRead m5 (Lantern.RISCV64.lantern_get_block_root_at_slot.cpuStep s4 iLimit) := by
      cases hp : a2.preset
      · simpa [iLimit, hp] using C2Steps.step_imClui2 m4 s4 c2Base 0x0c (Or.inl rfl) C2Steps.mh_0c hb4 hag4 (hp ▸ hs4_pl) (hp ▸ him) (by simpa [hp] using hs4_pc)
      · simpa [iLimit, hp] using C2Steps.step_inAddi40 m4 s4 c2Base hb4 hag4 (hp ▸ hs4_pl) (hp ▸ him) (by simpa [hp] using hs4_pc)
    obtain ⟨m5, hm4, hb5, hag5⟩ := hstep4
    obtain ⟨s5, hs5_r⟩ : ∃ s5, s5 = cpuStep s4 iLimit := ⟨_, rfl⟩
    have hs5_eq : s5 = Lantern.RISCV64.lantern_get_block_root_at_slot.cpuStep s4 iLimit :=
      hs5_r.trans (c2_cpuStep_eq s4 iLimit (by dsimp [iLimit]; split <;> simp)).symm
    rw [← hs5_eq] at hag5
    have hs5_pc : s5.pc = c2Base + BitVec.ofNat 64 (C2Steps.off_0e a2.preset) := by
      rw [hs5_eq]; cases hp : a2.preset
      · simp [iLimit, hp, C2Steps.cpuStep_imClui2, cpuPut_pc, cpuAdvance, hs4_pc]; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      · simp [iLimit, hp, C2Steps.cpuStep_inAddi40, cpuPut_pc, cpuAdvance, hs4_pc]; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have hs5_mem : s5.mem = s0.mem := by
      rw [hs5_eq]; cases hp : a2.preset <;> simp [iLimit, hp, C2Steps.cpuStep_imClui2, C2Steps.cpuStep_inAddi40, hs4_mem]
    have hs5_13 : s5.reg 13#5 = BitVec.ofNat 64 (GetBlockRootAtSlot.slotsPerHistoricalRoot a2.preset) := by
      rw [hs5_eq]; cases hp : a2.preset
      · simp [iLimit, hp, C2Steps.cpuStep_imClui2, cpuPut_reg]; rfl
      · simp [iLimit, hp, C2Steps.cpuStep_inAddi40, cpuPut_reg, show s4.reg 0#5 = 0#64 from rfl]; rfl
    have hs5_16 : s5.reg 16#5 = BitVec.ofNat 64 (stateSlot - slotVal) := by
      rw [hs5_eq]; cases hp : a2.preset <;> simp [iLimit, hp, C2Steps.cpuStep_imClui2, C2Steps.cpuStep_inAddi40, cpuPut_reg, hs4_16]
    have hs5_14 : s5.reg 14#5 = BitVec.ofNat 64 slotVal := by
      rw [hs5_eq]; cases hp : a2.preset <;> simp [iLimit, hp, C2Steps.cpuStep_imClui2, C2Steps.cpuStep_inAddi40, cpuPut_reg, hs4_14]
    have hs5_10 : s5.reg 10#5 = addr a2.state := by
      rw [hs5_eq]; cases hp : a2.preset <;> simp [iLimit, hp, C2Steps.cpuStep_imClui2, C2Steps.cpuStep_inAddi40, cpuPut_reg, hs4_10]
    have hs5_12 : s5.reg 12#5 = addr a2.out := by
      rw [hs5_eq]; cases hp : a2.preset <;> simp [iLimit, hp, C2Steps.cpuStep_imClui2, C2Steps.cpuStep_inAddi40, cpuPut_reg, hs4_12]
    have hs5_1 : s5.reg 1#5 = s0.reg 1#5 := by
      rw [hs5_eq]; cases hp : a2.preset <;> simp [iLimit, hp, C2Steps.cpuStep_imClui2, C2Steps.cpuStep_inAddi40, cpuPut_reg, hs4_1]
    have hs5_2 : s5.reg 2#5 = s0.reg 2#5 := by
      rw [hs5_eq]; cases hp : a2.preset <;> simp [iLimit, hp, C2Steps.cpuStep_imClui2, C2Steps.cpuStep_inAddi40, cpuPut_reg, hs4_2]
    have hs5_pl : Lantern.RISCV64.lantern_get_block_root_at_slot.CodePlaced a2.preset c2Base s5.mem := by simpa [hs5_mem] using hpl
    obtain ⟨m6, hm5, hb6, hag6⟩ := C2Steps.step_iBltu a2.preset m5 s5 c2Base hb5 hag5 hs5_pl him hs5_pc
    obtain ⟨s6, hs6_r⟩ : ∃ s6, s6 = cpuStep s5 C2Steps.iBltu := ⟨_, rfl⟩
    have hs6_eq : s6 = Lantern.RISCV64.lantern_get_block_root_at_slot.cpuStep s5 C2Steps.iBltu :=
      hs6_r.trans (c2_cpuStep_eq s5 C2Steps.iBltu).symm
    rw [← hs6_eq] at hag6
    have hs6_def : s6 = if (s5.reg 13#5).toNat < (s5.reg 16#5).toNat then { s5 with pc := s5.pc + 54#64 } else cpuAdvance s5 4 := by
      rw [hs6_eq, C2Steps.cpuStep_iBltu]
    have hCond2 : (s5.reg 13#5).toNat < (s5.reg 16#5).toNat ↔
        GetBlockRootAtSlot.slotsPerHistoricalRoot a2.preset < stateSlot - slotVal := by
      rw [hs5_13, hs5_16, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by cases a2.preset <;> decide : GetBlockRootAtSlot.slotsPerHistoricalRoot a2.preset < 2 ^ 64),
        Nat.mod_eq_of_lt (by have := u64At_lt s0.mem (a2.state + GetBlockRootAtSlot.beaconStateSlotOffset); omega)]
    have hda3 : dataAccessesAt s3 C2Steps.iSub = [] := rfl
    have hda4 : dataAccessesAt s4 iLimit = [] := by cases hp : a2.preset <;> simp [iLimit, hp, dataAccessesAt]
    have hda5 : dataAccessesAt s5 C2Steps.iBltu = [] := rfl
    by_cases hle : stateSlot - slotVal ≤ GetBlockRootAtSlot.slotsPerHistoricalRoot a2.preset
    · have hwin_true : inWin := ⟨hlt, hle⟩
      have hnot2 : ¬((s5.reg 13#5).toNat < (s5.reg 16#5).toNat) := fun h => by have := hCond2.mp h; omega
      have hs6_val : s6 = cpuAdvance s5 4 := by rw [hs6_def]; simp [hnot2]
      have hs6_pc : s6.pc = c2Base + BitVec.ofNat 64 (C2Steps.off_12 a2.preset) := by
        rw [hs6_val]; simp [cpuAdvance, hs5_pc]; rw [BitVec.add_assoc, ← BitVec.ofNat_add]; cases a2.preset <;> rfl
      have hs6_mem : s6.mem = s0.mem := by rw [hs6_val, cpuAdvance_mem, hs5_mem]
      have hs6_13 : s6.reg 13#5 = BitVec.ofNat 64 (GetBlockRootAtSlot.slotsPerHistoricalRoot a2.preset) := by rw [hs6_val]; exact hs5_13
      have hs6_14 : s6.reg 14#5 = BitVec.ofNat 64 slotVal := by rw [hs6_val]; exact hs5_14
      have hs6_10 : s6.reg 10#5 = addr a2.state := by rw [hs6_val]; exact hs5_10
      have hs6_12 : s6.reg 12#5 = addr a2.out := by rw [hs6_val]; exact hs5_12
      have hs6_1 : s6.reg 1#5 = s0.reg 1#5 := by rw [hs6_val]; exact hs5_1
      have hs6_2 : s6.reg 2#5 = s0.reg 2#5 := by rw [hs6_val]; exact hs5_2
      have hs6_pl : Lantern.RISCV64.lantern_get_block_root_at_slot.CodePlaced a2.preset c2Base s6.mem := by simpa [hs6_mem] using hpl
      have hbo := c2_tail_bounds a2.preset (slotVal % GetBlockRootAtSlot.slotsPerHistoricalRoot a2.preset)
        (Nat.mod_lt _ (by cases a2.preset <;> decide))
      have hFitSrcNat : Fits srcNat 32 := by unfold Fits at hFitState ⊢; omega
      have hAlSrcNat : srcNat % 8 = 0 := by
        change (a2.state + 184 + 32 * (slotVal % GetBlockRootAtSlot.slotsPerHistoricalRoot a2.preset)) % 8 = 0
        omega
      have hPermSrcNat : ∀ j < 32, canRead (addr srcNat + BitVec.ofNat 64 j) 1 = true := fun j hj => by
        rw [show srcNat = a2.state + (GetBlockRootAtSlot.beaconStateBlockRootsOffset +
              32 * (slotVal % GetBlockRootAtSlot.slotsPerHistoricalRoot a2.preset)) by omega,
          ← addr_add_nat a2.state _ (by unfold Fits at hFitState; omega), BitVec.add_assoc, ← BitVec.ofNat_add]
        apply hperm_state; omega
      have hsrcEq : srcNat = (srcNat - GetBlockRootAtSlot.beaconStateBlockRootsOffset -
          32 * (slotVal % GetBlockRootAtSlot.slotsPerHistoricalRoot a2.preset)) +
          GetBlockRootAtSlot.beaconStateBlockRootsOffset +
          32 * (slotVal % GetBlockRootAtSlot.slotsPerHistoricalRoot a2.preset) := by omega
      have hstEq : srcNat - GetBlockRootAtSlot.beaconStateBlockRootsOffset -
          32 * (slotVal % GetBlockRootAtSlot.slotsPerHistoricalRoot a2.preset) = a2.state := by omega
      obtain ⟨mt, ft, evsR, hbt, hagt, hwR, hdR, hlenR, hspR, hrdR, hwrR⟩ := eval_c2_index_walk a2.preset c2Base srcNat a2.out slotVal
        (u64At_lt s0.mem a2.slot) m6 s6 hag6 hb6 hrw hs6_pl him hs6_pc hs6_13 hs6_14
        (by rw [hstEq]; exact hs6_10) hs6_12 (hs6_1 ▸ hra) hsrcEq (by rw [hstEq]; exact hFitState)
        hFitSrcNat hAlSrcNat hPermSrcNat hFitOut hAlOut hperm_out hDisjOut
      let p6 := [mkEvent s0 C2Steps.iCldSlot, mkEvent s1 C2Steps.iCldSSlot, mkEvent s2 iBgeu,
        mkEvent s3 C2Steps.iSub, mkEvent s4 iLimit, mkEvent s5 C2Steps.iBltu]
      let cp6 : List Event := [
        ⟨s0.pc, s0.reg 2#5, Lantern.RISCV64.lantern_get_block_root_at_slot.dataAccessesAt s0 C2Steps.iCldSlot, none⟩,
        ⟨s1.pc, s1.reg 2#5, Lantern.RISCV64.lantern_get_block_root_at_slot.dataAccessesAt s1 C2Steps.iCldSSlot, none⟩,
        ⟨s2.pc, s2.reg 2#5, Lantern.RISCV64.lantern_get_block_root_at_slot.dataAccessesAt s2 iBgeu, none⟩,
        ⟨s3.pc, s3.reg 2#5, Lantern.RISCV64.lantern_get_block_root_at_slot.dataAccessesAt s3 C2Steps.iSub, none⟩,
        ⟨s4.pc, s4.reg 2#5, Lantern.RISCV64.lantern_get_block_root_at_slot.dataAccessesAt s4 iLimit, none⟩,
        ⟨s5.pc, s5.reg 2#5, Lantern.RISCV64.lantern_get_block_root_at_slot.dataAccessesAt s5 C2Steps.iBltu, none⟩]
      have hcp6 : cp6 = p6 := by
        dsimp only [cp6, p6]
        rw [c2_mkEvent_eq s0 C2Steps.iCldSlot, c2_mkEvent_eq s1 C2Steps.iCldSSlot,
          c2_mkEvent_eq s2 iBgeu (by dsimp [iBgeu]; split <;> simp), c2_mkEvent_eq s3 C2Steps.iSub,
          c2_mkEvent_eq s4 iLimit (by dsimp [iLimit]; split <;> simp), c2_mkEvent_eq s5 C2Steps.iBltu]
      refine ⟨mt, ft, p6 ++ evsR, hbt, hagt, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [← hcp6]
        exact .step (c2_instRet_false C2Steps.iCldSlot) hm0 hs1_eq hag1
          (.step (c2_instRet_false C2Steps.iCldSSlot) hm1 hs2_eq hag2
          (.step (c2_instRet_false iBgeu (by dsimp [iBgeu]; split <;> simp)) hm2 hs3_eq hag3
          (.step (c2_instRet_false C2Steps.iSub) hm3 hs4_eq hag4
          (.step (c2_instRet_false iLimit (by dsimp [iLimit]; split <;> simp)) hm4 hs5_eq hag5
          (.step (c2_instRet_false C2Steps.iBltu) hm5 hs6_eq hag6 hwR)))))
      · intro mf f tail hTail
        dsimp only [p6]
        simp only [List.cons_append, List.nil_append]
        exact .step (c2_isCall_false C2Steps.iCldSlot) (c2_isRet_false C2Steps.iCldSlot) hm0 hs1_r hag1
          (.step (c2_isCall_false C2Steps.iCldSSlot) (c2_isRet_false C2Steps.iCldSSlot) hm1 hs2_r hag2
          (.step (c2_isCall_false iBgeu (by dsimp [iBgeu]; split <;> simp)) (c2_isRet_false iBgeu (by dsimp [iBgeu]; split <;> simp)) hm2 hs3_r hag3
          (.step (c2_isCall_false C2Steps.iSub) (c2_isRet_false C2Steps.iSub) hm3 hs4_r hag4
          (.step (c2_isCall_false iLimit (by dsimp [iLimit]; split <;> simp)) (c2_isRet_false iLimit (by dsimp [iLimit]; split <;> simp)) hm4 hs5_r hag5
          (.step (c2_isCall_false C2Steps.iBltu) (c2_isRet_false C2Steps.iBltu) hm5 hs6_r hag6
          (hdR mf f tail hTail))))))
      · simp [p6, hlt, hwin_true, hlenR]; cases a2.preset <;> rfl
      · intro ev hev; simp only [List.mem_append, p6, List.mem_cons, List.not_mem_nil, or_false] at hev
        rcases hev with (rfl | rfl | rfl | rfl | rfl | rfl) | hev
        · exact ⟨rfl, rfl⟩
        · exact ⟨hs1_2, rfl⟩
        · exact ⟨hs2_2, by cases hp2 : a2.preset <;> simp [iBgeu, hp2, mkEvent, targetAt]⟩
        · exact ⟨hs3_2, rfl⟩
        · exact ⟨hs4_2, by cases hp2 : a2.preset <;> simp [iLimit, hp2, mkEvent, targetAt]⟩
        · exact ⟨hs5_2, rfl⟩
        · have h := hspR ev hev; rw [hs6_2] at h; exact h
      · simpa [p6, mkEvent, hlt, hwin_true, hda0, hda1, hda2, hda3, hda4, hda5, DataAccess.addresses] using hrdR
      · simpa [p6, mkEvent, hlt, hwin_true, hda0, hda1, hda2, hda3, hda4, hda5] using hwrR
    · have hgt : GetBlockRootAtSlot.slotsPerHistoricalRoot a2.preset < stateSlot - slotVal := by omega
      have hout : ¬inWin := fun h => hle h.2
      have htk2 : (s5.reg 13#5).toNat < (s5.reg 16#5).toNat := hCond2.mpr hgt
      have hs6_val : s6 = { s5 with pc := s5.pc + 54#64 } := by rw [hs6_def]; simp [htk2]
      have hs6_pc : s6.pc = c2Base + BitVec.ofNat 64 (Lantern.RISCV64.lantern_get_block_root_at_slot.errOff a2.preset) := by
        rw [hs6_val]; dsimp; rw [hs5_pc, BitVec.add_assoc, ← BitVec.ofNat_add]; cases a2.preset <;> rfl
      have hs6_mem : s6.mem = s0.mem := by rw [hs6_val]; exact hs5_mem
      have hs6_1 : s6.reg 1#5 = s0.reg 1#5 := by rw [hs6_val]; exact hs5_1
      have hs6_2 : s6.reg 2#5 = s0.reg 2#5 := by rw [hs6_val]; exact hs5_2
      have hs6_pl : Lantern.RISCV64.lantern_get_block_root_at_slot.CodePlaced a2.preset c2Base s6.mem := by simpa [hs6_mem] using hpl
      obtain ⟨m7, hm6, hb7, hag7⟩ := C2Steps.step_iErrLi a2.preset m6 s6 c2Base hb6 hag6 hs6_pl him hs6_pc
      obtain ⟨s7, hs7_r⟩ : ∃ s7, s7 = cpuStep s6 C2Steps.iErrLi := ⟨_, rfl⟩
      have hs7_eq : s7 = Lantern.RISCV64.lantern_get_block_root_at_slot.cpuStep s6 C2Steps.iErrLi :=
        hs7_r.trans (c2_cpuStep_eq s6 C2Steps.iErrLi).symm
      rw [← hs7_eq] at hag7
      have hs7_def : s7 = cpuPut (cpuAdvance s6 2) 10#5 2#64 := by rw [hs7_eq, C2Steps.cpuStep_iErrLi]
      have hs7_pc : s7.pc = c2Base + BitVec.ofNat 64 (Lantern.RISCV64.lantern_get_block_root_at_slot.errOff a2.preset + 2) := by
        rw [hs7_def, cpuPut_pc, cpuAdvance_pc, hs6_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
      have hs7_mem : s7.mem = s0.mem := by rw [hs7_def, cpuPut_mem, cpuAdvance_mem, hs6_mem]
      have hs7_1 : s7.reg 1#5 = s0.reg 1#5 := by rw [hs7_def, cpuPut_reg]; simp [hs6_1]
      have hs7_2 : s7.reg 2#5 = s0.reg 2#5 := by rw [hs7_def, cpuPut_reg]; simp [hs6_2]
      have hs7_pl : Lantern.RISCV64.lantern_get_block_root_at_slot.CodePlaced a2.preset c2Base s7.mem := by simpa [hs7_mem] using hpl
      obtain ⟨m8, hm7, hb8, hag8⟩ := C2Steps.step_jr_ret a2.preset m7 s7 c2Base
        (Lantern.RISCV64.lantern_get_block_root_at_slot.errOff a2.preset + 2) (Or.inr rfl) (C2Steps.th_err2 a2.preset)
        hb7 hag7 hs7_pl him hs7_pc (hs7_1 ▸ hra)
      obtain ⟨s8, hs8_r⟩ : ∃ s8, s8 = cpuStep s7 C2Steps.it9 := ⟨_, rfl⟩
      have hs8_eq : s8 = Lantern.RISCV64.lantern_get_block_root_at_slot.cpuStep s7 C2Steps.it9 :=
        hs8_r.trans (c2_cpuStep_eq s7 C2Steps.it9).symm
      rw [← hs8_eq] at hag8
      have hda6 : dataAccessesAt s6 C2Steps.iErrLi = [] := rfl
      have hda7 : dataAccessesAt s7 C2Steps.it9 = [] := rfl
      let evs := [mkEvent s0 C2Steps.iCldSlot, mkEvent s1 C2Steps.iCldSSlot, mkEvent s2 iBgeu,
        mkEvent s3 C2Steps.iSub, mkEvent s4 iLimit, mkEvent s5 C2Steps.iBltu,
        mkEvent s6 C2Steps.iErrLi, mkEvent s7 C2Steps.it9]
      refine ⟨m8, s8, evs, hb8, hag8, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · dsimp only [evs]
        rw [← c2_mkEvent_eq s0 C2Steps.iCldSlot, ← c2_mkEvent_eq s1 C2Steps.iCldSSlot,
          ← c2_mkEvent_eq s2 iBgeu (by dsimp [iBgeu]; split <;> simp), ← c2_mkEvent_eq s3 C2Steps.iSub,
          ← c2_mkEvent_eq s4 iLimit (by dsimp [iLimit]; split <;> simp), ← c2_mkEvent_eq s5 C2Steps.iBltu,
          ← c2_mkEvent_eq s6 C2Steps.iErrLi, ← c2_mkEvent_eq s7 C2Steps.it9]
        exact .step (c2_instRet_false C2Steps.iCldSlot) hm0 hs1_eq hag1
          (.step (c2_instRet_false C2Steps.iCldSSlot) hm1 hs2_eq hag2
          (.step (c2_instRet_false iBgeu (by dsimp [iBgeu]; split <;> simp)) hm2 hs3_eq hag3
          (.step (c2_instRet_false C2Steps.iSub) hm3 hs4_eq hag4
          (.step (c2_instRet_false iLimit (by dsimp [iLimit]; split <;> simp)) hm4 hs5_eq hag5
          (.step (c2_instRet_false C2Steps.iBltu) hm5 hs6_eq hag6
          (.step (c2_instRet_false C2Steps.iErrLi) hm6 hs7_eq hag7
          (.last rfl hm7 hs8_eq hag8)))))))
      · intro mf f tail hTail
        dsimp only [evs]
        exact .step (c2_isCall_false C2Steps.iCldSlot) (c2_isRet_false C2Steps.iCldSlot) hm0 hs1_r hag1
          (.step (c2_isCall_false C2Steps.iCldSSlot) (c2_isRet_false C2Steps.iCldSSlot) hm1 hs2_r hag2
          (.step (c2_isCall_false iBgeu (by dsimp [iBgeu]; split <;> simp)) (c2_isRet_false iBgeu (by dsimp [iBgeu]; split <;> simp)) hm2 hs3_r hag3
          (.step (c2_isCall_false C2Steps.iSub) (c2_isRet_false C2Steps.iSub) hm3 hs4_r hag4
          (.step (c2_isCall_false iLimit (by dsimp [iLimit]; split <;> simp)) (c2_isRet_false iLimit (by dsimp [iLimit]; split <;> simp)) hm4 hs5_r hag5
          (.step (c2_isCall_false C2Steps.iBltu) (c2_isRet_false C2Steps.iBltu) hm5 hs6_r hag6
          (.step (c2_isCall_false C2Steps.iErrLi) (c2_isRet_false C2Steps.iErrLi) hm6 hs7_r hag7
          (.ret rfl hm7 hs8_r hag8 hTail)))))))
      · simp [evs, hlt, hout]
      · intro ev hev; simp only [evs, List.mem_cons, List.not_mem_nil, or_false] at hev
        rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨rfl, rfl⟩
        · exact ⟨hs1_2, rfl⟩
        · exact ⟨hs2_2, by cases hp2 : a2.preset <;> simp [iBgeu, hp2, mkEvent, targetAt]⟩
        · exact ⟨hs3_2, rfl⟩
        · exact ⟨hs4_2, by cases hp2 : a2.preset <;> simp [iLimit, hp2, mkEvent, targetAt]⟩
        · exact ⟨hs5_2, rfl⟩
        · exact ⟨hs6_2, rfl⟩
        · exact ⟨hs7_2, rfl⟩
      · simp [evs, mkEvent, hout, hda0, hda1, hda2, hda3, hda4, hda5, hda6, hda7, DataAccess.addresses]
      · simp [evs, mkEvent, hout, hda0, hda1, hda2, hda3, hda4, hda5, hda6, hda7]
  · have hout : ¬inWin := fun h => hlt h.1
    have htk1 : (s2.reg 15#5).toNat ≤ (s2.reg 14#5).toNat := hCond1.mpr hlt
    have hs3_val : s3 = { s2 with pc := s2.pc + BitVec.ofNat 64 (match a2.preset with | .mainnet => 64 | .minimal => 66) } := by
      rw [hs3_eq]; cases hp : a2.preset <;> simp [iBgeu, hp, C2Steps.cpuStep_imBgeu, C2Steps.cpuStep_inBgeu, htk1]
    have hs3_pc : s3.pc = c2Base + BitVec.ofNat 64 (Lantern.RISCV64.lantern_get_block_root_at_slot.errOff a2.preset) := by
      rw [hs3_val]; dsimp; rw [hs2_pc, BitVec.add_assoc, ← BitVec.ofNat_add]; cases a2.preset <;> rfl
    have hs3_mem : s3.mem = s0.mem := by rw [hs3_val]; exact hs2_mem
    have hs3_1 : s3.reg 1#5 = s0.reg 1#5 := by rw [hs3_val]; exact hs2_1
    have hs3_2 : s3.reg 2#5 = s0.reg 2#5 := by rw [hs3_val]; exact hs2_2
    have hs3_pl : Lantern.RISCV64.lantern_get_block_root_at_slot.CodePlaced a2.preset c2Base s3.mem := by simpa [hs3_mem] using hpl
    obtain ⟨m4, hm3, hb4, hag4⟩ := C2Steps.step_iErrLi a2.preset m3 s3 c2Base hb3 hag3 hs3_pl him hs3_pc
    obtain ⟨s4, hs4_r⟩ : ∃ s4, s4 = cpuStep s3 C2Steps.iErrLi := ⟨_, rfl⟩
    have hs4_eq : s4 = Lantern.RISCV64.lantern_get_block_root_at_slot.cpuStep s3 C2Steps.iErrLi :=
      hs4_r.trans (c2_cpuStep_eq s3 C2Steps.iErrLi).symm
    rw [← hs4_eq] at hag4
    have hs4_def : s4 = cpuPut (cpuAdvance s3 2) 10#5 2#64 := by rw [hs4_eq, C2Steps.cpuStep_iErrLi]
    have hs4_pc : s4.pc = c2Base + BitVec.ofNat 64 (Lantern.RISCV64.lantern_get_block_root_at_slot.errOff a2.preset + 2) := by
      rw [hs4_def, cpuPut_pc, cpuAdvance_pc, hs3_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hs4_mem : s4.mem = s0.mem := by rw [hs4_def, cpuPut_mem, cpuAdvance_mem, hs3_mem]
    have hs4_1 : s4.reg 1#5 = s0.reg 1#5 := by rw [hs4_def, cpuPut_reg]; simp [hs3_1]
    have hs4_2 : s4.reg 2#5 = s0.reg 2#5 := by rw [hs4_def, cpuPut_reg]; simp [hs3_2]
    have hs4_pl : Lantern.RISCV64.lantern_get_block_root_at_slot.CodePlaced a2.preset c2Base s4.mem := by simpa [hs4_mem] using hpl
    obtain ⟨m5, hm4, hb5, hag5⟩ := C2Steps.step_jr_ret a2.preset m4 s4 c2Base
      (Lantern.RISCV64.lantern_get_block_root_at_slot.errOff a2.preset + 2) (Or.inr rfl) (C2Steps.th_err2 a2.preset)
      hb4 hag4 hs4_pl him hs4_pc (hs4_1 ▸ hra)
    obtain ⟨s5, hs5_r⟩ : ∃ s5, s5 = cpuStep s4 C2Steps.it9 := ⟨_, rfl⟩
    have hs5_eq : s5 = Lantern.RISCV64.lantern_get_block_root_at_slot.cpuStep s4 C2Steps.it9 :=
      hs5_r.trans (c2_cpuStep_eq s4 C2Steps.it9).symm
    rw [← hs5_eq] at hag5
    have hda3 : dataAccessesAt s3 C2Steps.iErrLi = [] := rfl
    have hda4 : dataAccessesAt s4 C2Steps.it9 = [] := rfl
    let evs := [mkEvent s0 C2Steps.iCldSlot, mkEvent s1 C2Steps.iCldSSlot, mkEvent s2 iBgeu,
      mkEvent s3 C2Steps.iErrLi, mkEvent s4 C2Steps.it9]
    refine ⟨m5, s5, evs, hb5, hag5, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [evs]
      rw [← c2_mkEvent_eq s0 C2Steps.iCldSlot, ← c2_mkEvent_eq s1 C2Steps.iCldSSlot,
        ← c2_mkEvent_eq s2 iBgeu (by dsimp [iBgeu]; split <;> simp), ← c2_mkEvent_eq s3 C2Steps.iErrLi, ← c2_mkEvent_eq s4 C2Steps.it9]
      exact .step (c2_instRet_false C2Steps.iCldSlot) hm0 hs1_eq hag1
        (.step (c2_instRet_false C2Steps.iCldSSlot) hm1 hs2_eq hag2
        (.step (c2_instRet_false iBgeu (by dsimp [iBgeu]; split <;> simp)) hm2 hs3_eq hag3
        (.step (c2_instRet_false C2Steps.iErrLi) hm3 hs4_eq hag4
        (.last rfl hm4 hs5_eq hag5))))
    · intro mf f tail hTail
      dsimp only [evs]
      exact .step (c2_isCall_false C2Steps.iCldSlot) (c2_isRet_false C2Steps.iCldSlot) hm0 hs1_r hag1
        (.step (c2_isCall_false C2Steps.iCldSSlot) (c2_isRet_false C2Steps.iCldSSlot) hm1 hs2_r hag2
        (.step (c2_isCall_false iBgeu (by dsimp [iBgeu]; split <;> simp)) (c2_isRet_false iBgeu (by dsimp [iBgeu]; split <;> simp)) hm2 hs3_r hag3
        (.step (c2_isCall_false C2Steps.iErrLi) (c2_isRet_false C2Steps.iErrLi) hm3 hs4_r hag4
        (.ret rfl hm4 hs5_r hag5 hTail))))
    · simp [evs, hlt]
    · intro ev hev; simp only [evs, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl | rfl | rfl
      · exact ⟨rfl, rfl⟩
      · exact ⟨hs1_2, rfl⟩
      · exact ⟨hs2_2, by cases hp2 : a2.preset <;> simp [iBgeu, hp2, mkEvent, targetAt]⟩
      · exact ⟨hs3_2, rfl⟩
      · exact ⟨hs4_2, rfl⟩
    · simp [evs, mkEvent, hout, hda0, hda1, hda2, hda3, hda4, DataAccess.addresses]
    · simp [evs, mkEvent, hout, hda0, hda1, hda2, hda3, hda4]

/-! ## Caller Prefix, Epilogue & Full Compositional Proof -/

private theorem bv_sub_stack48 (sp0 : Addr) (hram : 0x80000000 + 48 ≤ sp0.toNat ∧ sp0.toNat ≤ 0x100000000)
    (hal : sp0.toNat % 16 = 0) :
    (sp0 - 48#64).toNat = sp0.toNat - 48 ∧
    (sp0 - 48#64).toNat % 16 = 0 ∧
    (sp0 - 48#64) + 48#64 = sp0 := by
  have h1 : (sp0 - 48#64).toNat = sp0.toNat - 48 := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 48 < 2 ^ 64)]
    omega
  refine ⟨h1, by omega, ?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, h1, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

private theorem within_of_add {base n j : Nat} (hfit : Fits base n) (hj : j < n) :
    Within base n (addr base + BitVec.ofNat 64 j) := by
  unfold Within
  rw [addr_add_nat base j (by unfold Fits at hfit; omega), addr, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by unfold Fits at hfit; omega)]
  omega

private theorem apart_of_not_overlap {a n b k : Nat} (ha : Fits a n) (_hb : Fits b k)
    (hn : 0 < n) (hk : 0 < k)
    (hdisj : ∀ p, Within a n p → Within b k p → False) : Apart a n b k := by
  by_cases h : Apart a n b k
  · exact h
  · unfold Apart at h
    unfold Fits at ha _hb
    by_cases hab : a ≤ b
    · have hx_fit : b < 2 ^ 64 := by omega
      have hx1 : Within a n (addr b) := by
        unfold Within addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx_fit]; omega
      have hx2 : Within b k (addr b) := by
        unfold Within addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx_fit]; omega
      exact False.elim (hdisj (addr b) hx1 hx2)
    · have hx_fit : a < 2 ^ 64 := by omega
      have hx1 : Within a n (addr a) := by
        unfold Within addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx_fit]; omega
      have hx2 : Within b k (addr a) := by
        unfold Within addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx_fit]; omega
      exact False.elim (hdisj (addr a) hx1 hx2)

private theorem filter_ite_nil {α : Type} (p : α → Bool) (c : Prop) [Decidable c] (xs : List α) :
    (if c then xs else []).filter p = if c then xs.filter p else [] := by
  by_cases h : c <;> simp [h]

private theorem readLE_eq_of_bytes (m₁ m₂ : Lantern.Reference.Memory) (base w off : Nat)
    (h : ∀ j < w, byteAt m₁ (base + (off + j)) = byteAt m₂ (base + (off + j))) :
    readLE m₁ (base + off) w = readLE m₂ (base + off) w := by
  induction w generalizing off with
  | zero => rfl
  | succ w' ih =>
    unfold readLE
    have h0 := h 0 (by omega)
    simp only [Nat.add_zero] at h0
    have hrest : ∀ j < w', byteAt m₁ (base + (off + 1 + j)) = byteAt m₂ (base + (off + 1 + j)) := fun j hj => by
      have := h (1 + j) (by omega)
      rwa [show off + (1 + j) = off + 1 + j from by omega] at this
    have ih' := ih (off + 1) hrest
    rw [← Nat.add_assoc base off 1] at ih'
    rw [h0, ih']

private def pubFilter (e : Env) (p : Address) : Bool :=
  !decide (stack e p) && !decide (image e p)

private theorem dataBytes_eq_filter (e : Env) (w : Bool) (evs : List Event) :
    dataBytes e w evs =
      (((evs.flatMap Event.accesses).filter (fun d => d.write == w)).flatMap
        DataAccess.addresses).filter (pubFilter e) := rfl

private theorem dataBytes_append (e : Env) (w : Bool) (l₁ l₂ : List Event) :
    dataBytes e w (l₁ ++ l₂) = dataBytes e w l₁ ++ dataBytes e w l₂ := by
  simp only [dataBytes, List.flatMap_append, List.filter_append]

private theorem calls_append (e : Env) (l₁ l₂ : List Event) :
    calls e (l₁ ++ l₂) = calls e l₁ ++ calls e l₂ := by
  simp only [calls, List.filterMap_append]

private theorem dataBytes_filter_eq_empty_of_all_stack (e : Env) (evs : List Event) (w : Bool)
    (h : ∀ p ∈ (((evs.flatMap Event.accesses).filter (fun d => d.write == w)).flatMap
      DataAccess.addresses), stack e p) :
    dataBytes e w evs = [] := by
  rw [dataBytes_eq_filter, List.filter_eq_nil_iff]
  intro p hp
  simp [pubFilter, h p hp]

private theorem within_stack48 {eBound : Nat} {sp0 : Addr} (hbound : eBound = 48)
    (hram : 0x80000000 + 48 ≤ sp0.toNat ∧ sp0.toNat ≤ 0x100000000)
    (off : Nat) (hoff : off + 8 ≤ 48) (j : Nat) (hj : j < 8) :
    (sp0.toNat - eBound) ≤ ((sp0 - 48#64 + BitVec.ofNat 64 off) + BitVec.ofNat 64 j).toNat ∧
    ((sp0 - 48#64 + BitVec.ofNat 64 off) + BitVec.ofNat 64 j).toNat < sp0.toNat := by
  have hsub : (sp0 - 48#64).toNat = sp0.toNat - 48 := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 48 < 2 ^ 64)]
    omega
  have hlt : ((sp0 - 48#64 + BitVec.ofNat 64 off) + BitVec.ofNat 64 j).toNat = sp0.toNat - 48 + off + j := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, hsub,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.add_assoc]
  rw [hlt, hbound]
  omega

private theorem stack_slot_win_align {canRead : Addr → Nat → Bool} (sp0 : Addr)
    (hram : 0x80000000 + 48 ≤ sp0.toNat ∧ sp0.toNat ≤ 0x100000000)
    (hal : sp0.toNat % 16 = 0)
    (hrw : ∀ q, canRead q 1 = true → RAMWindow q 1)
    (off : Nat) (hoff : off + 8 ≤ 48) (hoff8 : off % 8 = 0)
    (hperm : ∀ j < 8, canRead ((sp0 - 48#64 + BitVec.ofNat 64 off) + BitVec.ofNat 64 j) 1 = true) :
    RAMWindow (sp0 - 48#64 + BitVec.ofNat 64 off) 8 ∧
    (sp0 - 48#64 + BitVec.ofNat 64 off).toNat % 8 = 0 := by
  have ⟨hsub, _, _⟩ := bv_sub_stack48 sp0 hram hal
  have hbase : (sp0 - 48#64 + BitVec.ofNat 64 off).toNat = sp0.toNat - 48 + off := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, hsub, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have h7 : ((sp0 - 48#64 + BitVec.ofNat 64 off) + 7#64).toNat = sp0.toNat - 48 + off + 7 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, hbase, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have w0 := hrw _ (hperm 0 (by omega))
  have w7 := hrw _ (hperm 7 (by omega))
  unfold RAMWindow at w0 w7
  rw [BitVec.add_zero] at w0
  rw [h7] at w7
  refine ⟨⟨w0.1, by omega⟩, by omega⟩

private theorem store64Mem_outside_stack (mem : Lantern.Reference.Memory) (sp0 : Addr)
    (hram : 0x80000000 + 48 ≤ sp0.toNat ∧ sp0.toNat ≤ 0x100000000)
    (off : Nat) (hoff : off + 8 ≤ 48) (val : BitVec 64)
    (q : Addr) (hq : ¬(sp0.toNat - 48 ≤ q.toNat ∧ q.toNat < sp0.toNat)) :
    store64Mem mem (sp0 - 48#64 + BitVec.ofNat 64 off) val q = mem q := by
  have hsub : (sp0 - 48#64).toNat = sp0.toNat - 48 := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 48 < 2 ^ 64)]; omega
  have hbase : (sp0 - 48#64 + BitVec.ofNat 64 off).toNat = sp0.toNat - 48 + off := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, hsub, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have heqAddr : sp0 - 48#64 + BitVec.ofNat 64 off = addr (sp0.toNat - 48 + off) := by
    apply BitVec.eq_of_toNat_eq; rw [hbase, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [heqAddr]
  apply store64Mem_outside
  · unfold Fits; omega
  · intro hw; apply hq; unfold Within at hw; omega

private theorem read64Mem_store64Mem_eq (mem : Lantern.Reference.Memory) (a : Nat) (v : BitVec 64)
    (hfit : Fits a 8) :
    read64Mem (store64Mem mem (addr a) v) (addr a) = v := by
  rw [read64Mem_eq_ofNat_u64At _ _ hfit, u64At_store64Mem mem a v hfit, BitVec.ofNat_toNat]
  simp

private theorem read64Mem_congr {m₁ m₂ : Lantern.Reference.Memory} {a : Addr}
    (h : ∀ j < 8, m₁ (a + BitVec.ofNat 64 j) = m₂ (a + BitVec.ofNat 64 j)) :
    read64Mem m₁ a = read64Mem m₂ a := by
  unfold read64Mem
  have h0 := h 0 (by omega); simp only [BitVec.add_zero] at h0
  rw [h0, h 1 (by omega), h 2 (by omega), h 3 (by omega),
    h 4 (by omega), h 5 (by omega), h 6 (by omega), h 7 (by omega)]

private theorem cpuPut_reg_eq {s : CPU} {d : Reg} (v : Addr) (hd : d ≠ 0#5) :
    (cpuPut s d v).reg d = v := by
  rw [cpuPut_reg]; split
  · exact absurd ‹_› hd
  · simp

private theorem cpuPut_reg_ne {s : CPU} {d r : Reg} (v : Addr) (hr0 : r ≠ 0#5) (hrd : r ≠ d) :
    (cpuPut s d v).reg r = s.reg r := by
  rw [cpuPut_reg]
  change (if r = 0#5 then 0#64 else if r = d then v else s.reg r) = s.reg r
  simp [hr0, hrd]

private theorem auipc_imm_eq (hi : BitVec 20) :
    (hi +++ 0#12).signExtend 64 = hi.signExtend 64 <<< 12 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  have hmsb : (hi +++ 0#12).msb = hi.msb := by
    simp only [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_append]
    simp
  simp only [BitVec.getLsbD_signExtend, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_append, hk,
    decide_true, Bool.true_and, hmsb]
  by_cases hk12 : k < 12
  · have hk32 : k < 32 := by omega
    simp [hk12, hk32]
  · have hm64 : k - 12 < 64 := by omega
    by_cases hk32 : k < 32
    · have h1 : k - 12 < 20 := by omega
      simp [hk12, hk32, hm64, h1]
    · have h1 : ¬(k - 12 < 20) := by omega
      simp [hk12, hk32, hm64, h1]

private theorem not_stack_code (e : Env) (hText : e.textBytes = 42)
    (hRAM : RAMWindow e.base fetchTextBytes)
    (hApart : ∀ q, stack e q → ¬image e q)
    (i : Nat) (hi : i < 42) : ¬stack e (e.base + BitVec.ofNat 64 i) := by
  intro hst
  apply hApart _ hst
  unfold image Within
  rw [hText]
  unfold RAMWindow fetchTextBytes at hRAM
  have hnat : (e.base + BitVec.ofNat 64 i).toNat = e.base.toNat + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [hnat]
  omega

private theorem bv_sub_sub_48 (x : Addr) : (x - (x - 48#64)).toNat ≤ 48 := by bv_omega



private theorem lp64d_preserved_ne_all {r : Nat} (hr : r ∈ lp64dPreservedRegs) :
    BitVec.ofNat 5 r ≠ 0#5 ∧ BitVec.ofNat 5 r ≠ 1#5 ∧ BitVec.ofNat 5 r ≠ 10#5 ∧
    BitVec.ofNat 5 r ≠ 11#5 ∧ BitVec.ofNat 5 r ≠ 12#5 ∧ BitVec.ofNat 5 r ≠ 13#5 ∧
    BitVec.ofNat 5 r ≠ 14#5 ∧ BitVec.ofNat 5 r ≠ 15#5 ∧ BitVec.ofNat 5 r ≠ 16#5 ∧
    BitVec.ofNat 5 r ≠ 17#5 ∧ (r ≠ 2 → BitVec.ofNat 5 r ≠ 2#5) := by
  simp only [lp64dPreservedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun hne2 => ?_⟩ <;>
    (intro h; have ht := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at ht; omega)



private theorem foldl_max_le (xs : List Nat) (init bound : Nat)
    (hi : init ≤ bound) (hx : ∀ x ∈ xs, x ≤ bound) :
    xs.foldl max init ≤ bound := by
  induction xs generalizing init with
  | nil => exact hi
  | cons x rest ih =>
    apply ih
    · exact Nat.max_le.mpr ⟨hi, hx x (by simp)⟩
    · intro y hy; exact hx y (by simp [hy])

private theorem eval_caller_prefix (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hCP : HasCalleePreset e a.preset)
    (hadm : Admissible (argsList a) (spec.stackBound .riscv64 m a) (spec.readable m a) (spec.writable m a) e m) :
    ∃ c1Base c2Base : Addr, ∃ hi1 hi2 : BitVec 20, ∃ lo1 lo2 : BitVec 12,
      e.calleeName c1Base = "lantern_compute_start_slot_at_epoch" ∧
      e.calleeName c2Base = "lantern_get_block_root_at_slot" ∧
      (e.base + 28#64 + (hi2.signExtend 64 <<< 12)) + lo2.signExtend 64 = c2Base ∧
      (∃ c1v ∈ Lantern.Models.RISCV64.lantern_compute_start_slot_at_epoch.variants, c1v.preset = a.preset) ∧
      RAMWindow c1Base (Lantern.Proofs.RISCV64.lantern_compute_start_slot_at_epoch.presetBytes a.preset).size ∧
      c1Base.toNat % 4 = 0 ∧
      (∀ q, Within c1Base.toNat (Lantern.Proofs.RISCV64.lantern_compute_start_slot_at_epoch.presetBytes a.preset).size q →
        e.canRead q 1 = true ∧ ¬stack e q ∧ ¬image e q ∧ ¬e.canWrite q 1 = true) ∧
      (∀ q, Within c2Base.toNat (Lantern.RISCV64.lantern_get_block_root_at_slot.fetchTextBytes a.preset) q →
        e.canRead q 1 = true ∧ ¬stack e q ∧ ¬image e q ∧ ¬e.canWrite q 1 = true) ∧
      ∃ m8 s8 evsPre,
        (∀ mf f tail, SailDWalk e.canRead 1 m8 s8 mf f tail → SailDWalk e.canRead 0 e.sail e.cpu mf f (evsPre ++ tail)) ∧
        evsPre.length = 8 ∧
        ScalarBoard m8 ∧
        StateAgrees e.canRead m8 s8 ∧
        s8.pc = c1Base ∧
        s8.reg 1#5 = e.base + 20#64 ∧
        s8.reg 2#5 = e.cpu.reg 2#5 - 48#64 ∧
        s8.reg 10#5 = addr a.epoch ∧
        s8.reg 11#5 = e.cpu.reg 2#5 - 32#64 ∧
        (∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s8.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
        read64Mem s8.mem (s8.reg 2#5 + 32#64) = e.cpu.reg 1#5 ∧
        read64Mem s8.mem (s8.reg 2#5) = addr a.state ∧
        read64Mem s8.mem (s8.reg 2#5 + 8#64) = addr a.out ∧
        (∀ i < bytes0.size, s8.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi1 lo1 hi2 lo2 i) ∧
        (∀ i < (Lantern.Proofs.RISCV64.lantern_compute_start_slot_at_epoch.presetBytes a.preset).size,
          s8.mem (c1Base + BitVec.ofNat 64 i) =
            Lantern.Proofs.RISCV64.lantern_compute_start_slot_at_epoch.linkedByte a.preset i) ∧
        Lantern.RISCV64.lantern_get_block_root_at_slot.CodePlaced a.preset c2Base s8.mem ∧
        (∀ q, ¬stack e q → s8.mem q = m q) ∧
        (∀ ev ∈ evsPre, (e.cpu.reg 2#5 - ev.sp).toNat ≤ 48) ∧
        ((evsPre.flatMap Event.accesses).filter (fun d => d.write == false)).flatMap DataAccess.addresses = [] ∧
        (∀ p ∈ ((evsPre.flatMap Event.accesses).filter (fun d => d.write == true)).flatMap DataAccess.addresses, stack e p) ∧
        calls e evsPre = ["lantern_compute_start_slot_at_epoch"] := by
  rcases hCP with ⟨hText, hEntryOff, hBoardEq, hViewEq, hImgReadEq, hRW, _, _,
    c1Base, c2Base, hi1, hi2, lo1, lo2, hC1Name, hTarg1, hC2Name, hTarg2, hPlacedEq,
    hc1v, hC1Win, hC1Al, hC1Img, hC1Props, hC2Pl, hC2Props⟩
  have hBoard0 : ScalarBoard e.sail := hBoardEq ▸ hadm.board
  have hAgree0 : StateAgrees e.canRead e.sail e.cpu := hViewEq ▸ hadm.view
  have hPlaced0 : RAMWindow e.base fetchTextBytes ∧ e.base.toNat % 4 = 0 ∧
      e.canRead (e.base + 42#64) 1 = true ∧ e.canRead (e.base + 43#64) 1 = true ∧
      ∀ i < bytes0.size, e.cpu.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi1 lo1 hi2 lo2 i :=
    hPlacedEq ▸ hadm.placed
  have hImgRead0 : ∀ q, Within e.base.toNat 42 q → e.canRead q 1 = true := by
    intro q hq; exact (hImgReadEq ▸ hadm.imageRead) q (by unfold image Within; rw [hText]; exact hq)
  have hCode0 : ∀ i < 42, e.cpu.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi1 lo1 hi2 lo2 i := hPlaced0.2.2.2.2
  have hPc0 : e.cpu.pc = e.base + BitVec.ofNat 64 0 := by rw [hadm.pc, hEntryOff]
  have hStackBound : e.bound = 48 := hadm.stackBound
  have hStackRAM : 0x80000000 + 48 ≤ (e.cpu.reg 2#5).toNat ∧ (e.cpu.reg 2#5).toNat ≤ 0x100000000 := by
    simpa [spec, GetBlockRoot.spec, stackBytes] using hadm.stackRAM
  have hSpAl : (e.cpu.reg 2#5).toNat % 16 = 0 := hadm.spAligned
  have hA0 : e.cpu.reg 10#5 = addr a.state := by
    have h := hadm.argRegs 0 (by simp [argsList])
    simpa [argsList, addr, Lantern.Reference.addr] using h
  have hA1 : e.cpu.reg 11#5 = addr a.epoch := by
    have h := hadm.argRegs 1 (by simp [argsList])
    simpa [argsList, addr, Lantern.Reference.addr] using h
  have hA2 : e.cpu.reg 12#5 = addr a.out := by
    have h := hadm.argRegs 2 (by simp [argsList])
    simpa [argsList, addr, Lantern.Reference.addr] using h
  have hStackPerm : ∀ off, off + 8 ≤ 48 →
      ∀ j < 8, e.canRead ((e.cpu.reg 2#5 - 48#64 + BitVec.ofNat 64 off) + BitVec.ofNat 64 j) 1 = true := by
    intro off hoff j hj
    exact (hadm.stackPerm _ (within_stack48 hStackBound hStackRAM off hoff j hj)).1
  have ⟨hSp1Win32, hSp1Al32⟩ := stack_slot_win_align (e.cpu.reg 2#5) hStackRAM hSpAl hRW 32 (by omega) (by omega) (hStackPerm 32 (by omega))
  have ⟨hSp1Win0, hSp1Al0⟩ := stack_slot_win_align (e.cpu.reg 2#5) hStackRAM hSpAl hRW 0 (by omega) (by omega) (hStackPerm 0 (by omega))
  have ⟨hSp1Win8, hSp1Al8⟩ := stack_slot_win_align (e.cpu.reg 2#5) hStackRAM hSpAl hRW 8 (by omega) (by omega) (hStackPerm 8 (by omega))
  have hSp1Win0' : RAMWindow (e.cpu.reg 2#5 - 48#64) 8 := by simpa using hSp1Win0
  have hSp1Al0' : (e.cpu.reg 2#5 - 48#64).toNat % 8 = 0 := by simpa using hSp1Al0
  -- Step 0: 0x00 c.addi16sp -48
  obtain ⟨m1, hm0, hb1, hag1⟩ := step_00 e.sail e.cpu e.base hi1 lo1 hi2 lo2
    hBoard0 hAgree0 hPlaced0.1 hPlaced0.2.1 hImgRead0 hPlaced0.2.2.1 hPlaced0.2.2.2.1 hCode0 hPc0
  obtain ⟨s1, hs1_r⟩ : ∃ s1, s1 = cpuStep e.cpu inst00 := ⟨_, rfl⟩
  rw [← hs1_r] at hag1
  have hs1_def : s1 = cpuPut (cpuAdvance e.cpu 2) 2#5 (e.cpu.reg 2#5 - 48#64) := by
    rw [hs1_r, cpuStep_inst00, show (0xfd0#12 : BitVec 12).signExtend 64 = -48#64 from by decide,
      ← BitVec.sub_eq_add_neg]
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 2 := by
    rw [hs1_def, cpuPut_pc, cpuAdvance_pc, hPc0, BitVec.add_assoc, BitVec.zero_add]
  have hs1_2 : s1.reg 2#5 = e.cpu.reg 2#5 - 48#64 := by rw [hs1_def, cpuPut_reg_eq _ (by decide)]
  have hs1_1 : s1.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs1_def, cpuPut_reg_ne _ (by decide) (by decide)]; rfl
  have hs1_10 : s1.reg 10#5 = addr a.state := by
    rw [hs1_def, cpuPut_reg_ne _ (by decide) (by decide)]; exact hA0
  have hs1_11 : s1.reg 11#5 = addr a.epoch := by
    rw [hs1_def, cpuPut_reg_ne _ (by decide) (by decide)]; exact hA1
  have hs1_12 : s1.reg 12#5 = addr a.out := by
    rw [hs1_def, cpuPut_reg_ne _ (by decide) (by decide)]; exact hA2
  have hs1_pr : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s1.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr hne2; have hp := lp64d_preserved_ne_all hr
    rw [hs1_def, cpuPut_reg_ne _ hp.1 (hp.2.2.2.2.2.2.2.2.2.2 hne2)]; rfl
  have hs1_mem : s1.mem = e.cpu.mem := by rw [hs1_def, cpuPut_mem, cpuAdvance_mem]
  have hs1_code : ∀ i < 42, s1.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi1 lo1 hi2 lo2 i := by
    simpa [hs1_mem] using hCode0
  -- Step 1: 0x02 c.sdsp ra, 32(sp)
  have hexp02 : (executeSupported inst02).run (setNextPC m1 (cpuAdvance s1 2).pc) =
      .ok (.ExecuteAs (.Make_instruction_S (.STORE (0x020#12, .Regidx 1#5, .Regidx 2#5, 8))))
        (setNextPC m1 (cpuAdvance s1 2).pc) := by dsimp [executeSupported, executeScalar]; rfl
  obtain ⟨m2, hm1, hb2, hag2⟩ := step_sdsp_at m1 s1 e.base hi1 lo1 hi2 lo2 hb1 hag1
    hPlaced0.1 hPlaced0.2.1 hImgRead0 hPlaced0.2.2.1 hPlaced0.2.2.2.1 hs1_code
    2 (by decide) (by decide) (by decide) hs1_pc 0xf006#16 (by simp [linkedByte]; decide)
    inst02 (dec02 m1 hb1) (by decide) 1#5 4#6 0x020#12 rfl hexp02
    (by rw [hs1_2]; exact hSp1Win32) (by rw [hs1_2]; exact hSp1Al32) rfl
  obtain ⟨s2, hs2_r⟩ : ∃ s2, s2 = cpuStep s1 inst02 := ⟨_, rfl⟩
  rw [← hs2_r] at hag2
  have hs2_def : s2 = { cpuAdvance s1 2 with mem := store64Mem s1.mem (s1.reg 2#5 + 32#64) (s1.reg 1#5) } := by
    rw [hs2_r, cpuStep_inst02]
  have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 4 := by
    rw [hs2_def]; dsimp [cpuAdvance]; rw [hs1_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs2_2 : s2.reg 2#5 = e.cpu.reg 2#5 - 48#64 := by rw [hs2_def]; exact hs1_2
  have hs2_10 : s2.reg 10#5 = addr a.state := by rw [hs2_def]; exact hs1_10
  have hs2_11 : s2.reg 11#5 = addr a.epoch := by rw [hs2_def]; exact hs1_11
  have hs2_12 : s2.reg 12#5 = addr a.out := by rw [hs2_def]; exact hs1_12
  have hs2_pr : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s2.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr hne2; rw [hs2_def]; exact hs1_pr r hr hne2
  have hs2_out_stack : ∀ q, ¬stack e q → s2.mem q = s1.mem q := fun q hq => by
    rw [hs2_def, hs1_2]; exact store64Mem_outside_stack s1.mem (e.cpu.reg 2#5) hStackRAM 32 (by omega) _ q (by simpa [stack, hStackBound] using hq)
  have hs2_code : ∀ i < 42, s2.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi1 lo1 hi2 lo2 i := fun i hi => by
    rw [hs2_out_stack _ (not_stack_code e hText hPlaced0.1 (fun q hq => (hadm.stackApart q hq).1) i hi)]; exact hs1_code i hi
  -- Step 2: 0x04 c.sdsp a0, 0(sp)
  have hexp04 : (executeSupported inst04).run (setNextPC m2 (cpuAdvance s2 2).pc) =
      .ok (.ExecuteAs (.Make_instruction_S (.STORE (0#12, .Regidx 10#5, .Regidx 2#5, 8))))
        (setNextPC m2 (cpuAdvance s2 2).pc) := by dsimp [executeSupported, executeScalar]; rfl
  obtain ⟨m3, hm2, hb3, hag3⟩ := step_sdsp_at m2 s2 e.base hi1 lo1 hi2 lo2 hb2 hag2
    hPlaced0.1 hPlaced0.2.1 hImgRead0 hPlaced0.2.2.1 hPlaced0.2.2.2.1 hs2_code
    4 (by decide) (by decide) (by decide) hs2_pc 0xe02a#16 (by simp [linkedByte]; decide)
    inst04 (dec04 m2 hb2) (by decide) 10#5 0#6 0#12 rfl hexp04
    (by simpa [hs2_2] using hSp1Win0') (by simpa [hs2_2] using hSp1Al0') (by rw [cpuStep_inst04]; simp)
  obtain ⟨s3, hs3_r⟩ : ∃ s3, s3 = cpuStep s2 inst04 := ⟨_, rfl⟩
  rw [← hs3_r] at hag3
  have hs3_def : s3 = { cpuAdvance s2 2 with mem := store64Mem s2.mem (s2.reg 2#5) (s2.reg 10#5) } := by
    rw [hs3_r, cpuStep_inst04]
  have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 6 := by
    rw [hs3_def]; dsimp [cpuAdvance]; rw [hs2_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs3_2 : s3.reg 2#5 = e.cpu.reg 2#5 - 48#64 := by rw [hs3_def]; exact hs2_2
  have hs3_11 : s3.reg 11#5 = addr a.epoch := by rw [hs3_def]; exact hs2_11
  have hs3_12 : s3.reg 12#5 = addr a.out := by rw [hs3_def]; exact hs2_12
  have hs3_pr : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s3.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr hne2; rw [hs3_def]; exact hs2_pr r hr hne2
  have hs3_out_stack : ∀ q, ¬stack e q → s3.mem q = s2.mem q := fun q hq => by
    rw [hs3_def, hs2_2]; simpa using store64Mem_outside_stack s2.mem (e.cpu.reg 2#5) hStackRAM 0 (by omega) _ q (by simpa [stack, hStackBound] using hq)
  have hs3_code : ∀ i < 42, s3.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi1 lo1 hi2 lo2 i := fun i hi => by
    rw [hs3_out_stack _ (not_stack_code e hText hPlaced0.1 (fun q hq => (hadm.stackApart q hq).1) i hi)]; exact hs2_code i hi
  -- Step 3: 0x06 c.sdsp a2, 8(sp)
  have hexp06 : (executeSupported inst06).run (setNextPC m3 (cpuAdvance s3 2).pc) =
      .ok (.ExecuteAs (.Make_instruction_S (.STORE (0x008#12, .Regidx 12#5, .Regidx 2#5, 8))))
        (setNextPC m3 (cpuAdvance s3 2).pc) := by dsimp [executeSupported, executeScalar]; rfl
  obtain ⟨m4, hm3, hb4, hag4⟩ := step_sdsp_at m3 s3 e.base hi1 lo1 hi2 lo2 hb3 hag3
    hPlaced0.1 hPlaced0.2.1 hImgRead0 hPlaced0.2.2.1 hPlaced0.2.2.2.1 hs3_code
    6 (by decide) (by decide) (by decide) hs3_pc 0xe432#16 (by simp [linkedByte]; decide)
    inst06 (dec06 m3 hb3) (by decide) 12#5 1#6 0x008#12 rfl hexp06
    (by rw [hs3_2]; exact hSp1Win8) (by rw [hs3_2]; exact hSp1Al8) rfl
  obtain ⟨s4, hs4_r⟩ : ∃ s4, s4 = cpuStep s3 inst06 := ⟨_, rfl⟩
  rw [← hs4_r] at hag4
  have hs4_def : s4 = { cpuAdvance s3 2 with mem := store64Mem s3.mem (s3.reg 2#5 + 8#64) (s3.reg 12#5) } := by
    rw [hs4_r, cpuStep_inst06]
  have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 8 := by
    rw [hs4_def]; dsimp [cpuAdvance]; rw [hs3_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs4_2 : s4.reg 2#5 = e.cpu.reg 2#5 - 48#64 := by rw [hs4_def]; exact hs3_2
  have hs4_11 : s4.reg 11#5 = addr a.epoch := by rw [hs4_def]; exact hs3_11
  have hs4_pr : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s4.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr hne2; rw [hs4_def]; exact hs3_pr r hr hne2
  have hs4_out_stack : ∀ q, ¬stack e q → s4.mem q = s3.mem q := fun q hq => by
    rw [hs4_def, hs3_2]; exact store64Mem_outside_stack s3.mem (e.cpu.reg 2#5) hStackRAM 8 (by omega) _ q (by simpa [stack, hStackBound] using hq)
  have hs4_code : ∀ i < 42, s4.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi1 lo1 hi2 lo2 i := fun i hi => by
    rw [hs4_out_stack _ (not_stack_code e hText hPlaced0.1 (fun q hq => (hadm.stackApart q hq).1) i hi)]; exact hs3_code i hi
  -- Step 4: 0x08 c.mv a0, a1
  obtain ⟨m5, hm4, hb5, hag5⟩ := step_08 m4 s4 e.base hi1 lo1 hi2 lo2
    hb4 hag4 hPlaced0.1 hPlaced0.2.1 hImgRead0 hPlaced0.2.2.1 hPlaced0.2.2.2.1 hs4_code hs4_pc
  obtain ⟨s5, hs5_r⟩ : ∃ s5, s5 = cpuStep s4 inst08 := ⟨_, rfl⟩
  rw [← hs5_r] at hag5
  have hs5_def : s5 = cpuPut (cpuAdvance s4 2) 10#5 (s4.reg 11#5) := by rw [hs5_r, cpuStep_inst08]
  have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 10 := by
    rw [hs5_def, cpuPut_pc, cpuAdvance_pc, hs4_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs5_mem : s5.mem = s4.mem := by rw [hs5_def, cpuPut_mem, cpuAdvance_mem]
  have hs5_10 : s5.reg 10#5 = addr a.epoch := by rw [hs5_def, cpuPut_reg_eq _ (by decide)]; exact hs4_11
  have hs5_2 : s5.reg 2#5 = e.cpu.reg 2#5 - 48#64 := by
    rw [hs5_def, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs4_2
  have hs5_pr : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s5.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr hne2; have hp := lp64d_preserved_ne_all hr
    rw [hs5_def, cpuPut_reg_ne _ hp.1 hp.2.2.1]; exact hs4_pr r hr hne2
  have hs5_code : ∀ i < 42, s5.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi1 lo1 hi2 lo2 i := by
    simpa [hs5_mem] using hs4_code
  -- Step 5: 0x0a c.addi4spn a1, sp, 16
  obtain ⟨m6, hm5, hb6, hag6⟩ := step_addi4spn_at m5 s5 e.base hi1 lo1 hi2 lo2 hb5 hag5
    hPlaced0.1 hPlaced0.2.1 hImgRead0 hPlaced0.2.2.1 hPlaced0.2.2.2.1 hs5_code 10 (by decide) (by decide) (by decide)
    hs5_pc (by simp [linkedByte]; decide)
  obtain ⟨s6, hs6_r⟩ : ∃ s6, s6 = cpuStep s5 inst0a := ⟨_, rfl⟩
  rw [← hs6_r] at hag6
  have hs6_def : s6 = cpuPut (cpuAdvance s5 2) 11#5 (s5.reg 2#5 + 16#64) := by rw [hs6_r, cpuStep_inst0a]
  have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 12 := by
    rw [hs6_def, cpuPut_pc, cpuAdvance_pc, hs5_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs6_mem : s6.mem = s4.mem := by rw [hs6_def, cpuPut_mem, cpuAdvance_mem, hs5_mem]
  have hs6_10 : s6.reg 10#5 = addr a.epoch := by
    rw [hs6_def, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs5_10
  have hs6_11 : s6.reg 11#5 = e.cpu.reg 2#5 - 32#64 := by
    rw [hs6_def, cpuPut_reg_eq _ (by decide), hs5_2]
    have ⟨hsub, _, _⟩ := bv_sub_stack48 (e.cpu.reg 2#5) hStackRAM hSpAl
    have hsub32 : (e.cpu.reg 2#5 - 32#64).toNat = (e.cpu.reg 2#5).toNat - 32 := by
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 32 < 2 ^ 64)]; omega
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, hsub, hsub32, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  have hs6_2 : s6.reg 2#5 = e.cpu.reg 2#5 - 48#64 := by
    rw [hs6_def, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs5_2
  have hs6_pr : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s6.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr hne2; have hp := lp64d_preserved_ne_all hr
    rw [hs6_def, cpuPut_reg_ne _ hp.1 hp.2.2.2.1]; exact hs5_pr r hr hne2
  have hs6_code : ∀ i < 42, s6.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi1 lo1 hi2 lo2 i := by
    simpa [hs6_mem] using hs4_code
  -- Step 6: 0x0c auipc ra, hi1
  have hw_auipc1 : readValue s6.mem s6.pc 4 = auipcWord hi1 := by
    rw [hs6_pc, read32_linked s6 e.base hi1 lo1 hi2 lo2 12 (by decide) hs6_code]
    exact word32_bytes_roundtrip (auipcWord hi1)
  have hnrvc_auipc1 : isRVC (readValue s6.mem s6.pc 2) = false := by
    rw [hs6_pc, read16_linked s6 e.base hi1 lo1 hi2 lo2 12 (by decide) hs6_code]
    simp [linkedByte]
    exact isRVC_of_low3 _ _ (auipc_low_mod4 hi1)
  obtain ⟨m7, hm6, hb7, hag7⟩ := step_auipc_at m6 s6 e.base hi1 lo1 hi2 lo2 hb6 hag6
    hPlaced0.1 hPlaced0.2.1 hImgRead0 hPlaced0.2.2.1 hPlaced0.2.2.2.1 hs6_code 12 (by decide) (by decide)
    hs6_pc hi1 hw_auipc1 hnrvc_auipc1
  obtain ⟨s7, hs7_r⟩ : ∃ s7, s7 = cpuStep s6 (instAuipc hi1) := ⟨_, rfl⟩
  rw [← hs7_r] at hag7
  have hs7_def : s7 = cpuPut (cpuAdvance s6 4) 1#5 (s6.pc + (hi1 +++ 0#12).signExtend 64) := by
    rw [hs7_r, cpuStep_instAuipc]
  have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 16 := by
    rw [hs7_def, cpuPut_pc, cpuAdvance_pc, hs6_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs7_mem : s7.mem = s4.mem := by rw [hs7_def, cpuPut_mem, cpuAdvance_mem, hs6_mem]
  have hs7_1 : s7.reg 1#5 = e.base + 12#64 + (hi1.signExtend 64 <<< 12) := by
    rw [hs7_def, cpuPut_reg_eq _ (by decide), hs6_pc]
    rw [auipc_imm_eq hi1]
  have hs7_10 : s7.reg 10#5 = addr a.epoch := by
    rw [hs7_def, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs6_10
  have hs7_11 : s7.reg 11#5 = e.cpu.reg 2#5 - 32#64 := by
    rw [hs7_def, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs6_11
  have hs7_2 : s7.reg 2#5 = e.cpu.reg 2#5 - 48#64 := by
    rw [hs7_def, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs6_2
  have hs7_pr : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s7.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr hne2; have hp := lp64d_preserved_ne_all hr
    rw [hs7_def, cpuPut_reg_ne _ hp.1 hp.2.1]; exact hs6_pr r hr hne2
  have hs7_code : ∀ i < 42, s7.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi1 lo1 hi2 lo2 i := by
    simpa [hs7_mem] using hs4_code
  -- Step 7: 0x10 jalr ra, ra, lo1
  have hw_jalr1 : readValue s7.mem s7.pc 4 = jalrWord lo1 := by
    rw [hs7_pc, read32_linked s7 e.base hi1 lo1 hi2 lo2 16 (by decide) hs7_code]
    exact word32_bytes_roundtrip (jalrWord lo1)
  have hnrvc_jalr1 : isRVC (readValue s7.mem s7.pc 2) = false := by
    rw [hs7_pc, read16_linked s7 e.base hi1 lo1 hi2 lo2 16 (by decide) hs7_code]
    simp [linkedByte]
    exact isRVC_of_low3 _ _ (jalr_low_mod4 lo1)
  have hTarg1Mod : (s7.reg 1#5 + lo1.signExtend 64).toNat % 2 = 0 := by
    rw [hs7_1, hTarg1]; exact (by have := hC1Al; omega)
  obtain ⟨m8, hm7, hb8, hag8⟩ := step_jalr_at m7 s7 e.base hi1 lo1 hi2 lo2 hb7 hag7
    hPlaced0.1 hPlaced0.2.1 hImgRead0 hPlaced0.2.2.1 hPlaced0.2.2.2.1 hs7_code 16 (by decide) (by decide)
    hs7_pc lo1 hw_jalr1 hnrvc_jalr1 hTarg1Mod
  obtain ⟨s8, hs8_r⟩ : ∃ s8, s8 = cpuStep s7 (instJalr lo1) := ⟨_, rfl⟩
  rw [← hs8_r] at hag8
  have hs8_def : s8 = cpuPut { s7 with pc := Sail.BitVec.update (s7.reg 1#5 + lo1.signExtend 64) 0 0#1 } 1#5 (cpuAdvance s7 4).pc := by
    rw [hs8_r, cpuStep_instJalr]
  have hs8_pc : s8.pc = c1Base := by
    rw [hs8_def, cpuPut_pc]; dsimp; rw [sail_update_even _ hTarg1Mod, hs7_1, hTarg1]
  have hs8_1 : s8.reg 1#5 = e.base + 20#64 := by
    rw [hs8_def, cpuPut_reg_eq _ (by decide), cpuAdvance_pc, hs7_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs8_2 : s8.reg 2#5 = e.cpu.reg 2#5 - 48#64 := by
    rw [hs8_def, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs7_2
  have hs8_10 : s8.reg 10#5 = addr a.epoch := by
    rw [hs8_def, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs7_10
  have hs8_11 : s8.reg 11#5 = e.cpu.reg 2#5 - 32#64 := by
    rw [hs8_def, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs7_11
  have hs8_pr : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s8.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr hne2; have hp := lp64d_preserved_ne_all hr
    rw [hs8_def, cpuPut_reg_ne _ hp.1 hp.2.1]; exact hs7_pr r hr hne2
  have hs8_mem : s8.mem = s4.mem := by rw [hs8_def, cpuPut_mem]; exact hs7_mem
  have hs8_out_stack : ∀ q, ¬stack e q → s8.mem q = m q := fun q hq => by
    rw [hs8_mem, hs4_out_stack q hq, hs3_out_stack q hq, hs2_out_stack q hq, hs1_mem, hadm.memory q]
  have hs8_code : ∀ i < bytes0.size, s8.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi1 lo1 hi2 lo2 i := by
    intro i hi
    have hbl : bytes0.size = 42 := rfl
    rw [hs8_out_stack _ (not_stack_code e hText hPlaced0.1 (fun q hq => (hadm.stackApart q hq).1) i (hbl ▸ hi)),
      ← hadm.memory]
    exact hPlaced0.2.2.2.2 i hi
  have hs8_c1_code : ∀ i < (Lantern.Proofs.RISCV64.lantern_compute_start_slot_at_epoch.presetBytes a.preset).size,
      s8.mem (c1Base + BitVec.ofNat 64 i) =
        Lantern.Proofs.RISCV64.lantern_compute_start_slot_at_epoch.linkedByte a.preset i := by
    intro i hi
    have hwin : Within c1Base.toNat (Lantern.Proofs.RISCV64.lantern_compute_start_slot_at_epoch.presetBytes a.preset).size
        (c1Base + BitVec.ofNat 64 i) := by
      have hcw := hC1Win; unfold RAMWindow at hcw
      unfold Within; rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [hs8_out_stack _ (hC1Props _ hwin).2.1, ← hadm.memory]; exact hC1Img i hi
  have hs8_c2_code : Lantern.RISCV64.lantern_get_block_root_at_slot.CodePlaced a.preset c2Base s8.mem := by
    refine ⟨hC2Pl.1, hC2Pl.2.1, fun i hi => ?_⟩
    have hle : Lantern.RISCV64.lantern_get_block_root_at_slot.presetTextBytes a.preset ≤
        Lantern.RISCV64.lantern_get_block_root_at_slot.fetchTextBytes a.preset := by cases a.preset <;> decide
    have hwin : Within c2Base.toNat (Lantern.RISCV64.lantern_get_block_root_at_slot.fetchTextBytes a.preset)
        (c2Base + BitVec.ofNat 64 i) := by
      have hcw := hC2Pl.1; unfold RAMWindow at hcw
      unfold Within; rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [hs8_out_stack _ (hC2Props _ hwin).2.1, ← hadm.memory]; exact hC2Pl.2.2 i hi
  have ⟨hsub, _, _⟩ := bv_sub_stack48 (e.cpu.reg 2#5) hStackRAM hSpAl
  have hslot_addr : ∀ (off : Nat) (hoff : off + 8 ≤ 48),
      s8.reg 2#5 + BitVec.ofNat 64 off = addr ((e.cpu.reg 2#5).toNat - 48 + off) := fun off hoff => by
    rw [hs8_2]; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, hsub, addr, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hfit_slot : ∀ (off : Nat) (hoff : off + 8 ≤ 48), Fits ((e.cpu.reg 2#5).toNat - 48 + off) 8 := fun off hoff => by
    unfold Fits; omega
  have hs8_ra_saved : read64Mem s8.mem (s8.reg 2#5 + 32#64) = e.cpu.reg 1#5 := by
    rw [hslot_addr 32 (by omega), hs8_mem]
    have ha8 : addr ((e.cpu.reg 2#5).toNat - 48 + 8) = e.cpu.reg 2#5 - 48#64 + 8#64 := by
      rw [← hs8_2]; exact (hslot_addr 8 (by omega)).symm
    have ha0 : addr ((e.cpu.reg 2#5).toNat - 48 + 0) = e.cpu.reg 2#5 - 48#64 := by
      rw [← hs8_2]; have h := (hslot_addr 0 (by omega)).symm; simp only [BitVec.add_zero] at h; exact h
    have hcongr1 : read64Mem s4.mem (addr ((e.cpu.reg 2#5).toNat - 48 + 32)) =
        read64Mem s3.mem (addr ((e.cpu.reg 2#5).toNat - 48 + 32)) := by
      apply read64Mem_congr; intro j hj
      rw [hs4_def, hs3_2, ← ha8]
      exact store64Mem_outside s3.mem ((e.cpu.reg 2#5).toNat - 48 + 8) (s3.reg 12#5)
        (hfit_slot 8 (by omega)) (addr ((e.cpu.reg 2#5).toNat - 48 + 32) + BitVec.ofNat 64 j)
        (by rw [addr_add_nat _ _ (by omega)]; unfold Within; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
    have hcongr2 : read64Mem s3.mem (addr ((e.cpu.reg 2#5).toNat - 48 + 32)) =
        read64Mem s2.mem (addr ((e.cpu.reg 2#5).toNat - 48 + 32)) := by
      apply read64Mem_congr; intro j hj
      rw [hs3_def, hs2_2, ← ha0]
      exact store64Mem_outside s2.mem ((e.cpu.reg 2#5).toNat - 48 + 0) (s2.reg 10#5)
        (hfit_slot 0 (by omega)) (addr ((e.cpu.reg 2#5).toNat - 48 + 32) + BitVec.ofNat 64 j)
        (by rw [addr_add_nat _ _ (by omega)]; unfold Within; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
    have hcongr : read64Mem s4.mem (addr ((e.cpu.reg 2#5).toNat - 48 + 32)) =
        read64Mem s2.mem (addr ((e.cpu.reg 2#5).toNat - 48 + 32)) := hcongr1.trans hcongr2
    rw [hcongr, hs2_def, hs1_2, show (e.cpu.reg 2#5 - 48#64 + 32#64) = addr ((e.cpu.reg 2#5).toNat - 48 + 32) from hs8_2 ▸ hslot_addr 32 (by omega), hs1_1]
    exact read64Mem_store64Mem_eq s1.mem _ (e.cpu.reg 1#5) (hfit_slot 32 (by omega))
  have hs8_state_saved : read64Mem s8.mem (s8.reg 2#5) = addr a.state := by
    have h0 := hslot_addr 0 (by omega); simp only [BitVec.add_zero, Nat.add_zero] at h0
    rw [h0, hs8_mem]
    have hcongr : read64Mem s4.mem (addr ((e.cpu.reg 2#5).toNat - 48)) =
        read64Mem s3.mem (addr ((e.cpu.reg 2#5).toNat - 48)) := by
      apply read64Mem_congr; intro j hj
      rw [hs4_def, hs3_2]
      have ha8 : addr ((e.cpu.reg 2#5).toNat - 48 + 8) = e.cpu.reg 2#5 - 48#64 + 8#64 := by
        rw [← hs8_2]; exact (hslot_addr 8 (by omega)).symm
      rw [← ha8]
      exact store64Mem_outside s3.mem ((e.cpu.reg 2#5).toNat - 48 + 8) (s3.reg 12#5)
        (hfit_slot 8 (by omega)) (addr ((e.cpu.reg 2#5).toNat - 48) + BitVec.ofNat 64 j)
        (by rw [addr_add_nat _ _ (by omega)]; unfold Within; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
    rw [hcongr, hs3_def, hs2_2, show (e.cpu.reg 2#5 - 48#64) = addr ((e.cpu.reg 2#5).toNat - 48) from by
      simpa using (hs8_2 ▸ h0), hs2_10]
    exact read64Mem_store64Mem_eq s2.mem _ (addr a.state) (by simpa using hfit_slot 0 (by omega))
  have hs8_out_saved : read64Mem s8.mem (s8.reg 2#5 + 8#64) = addr a.out := by
    rw [hslot_addr 8 (by omega), hs8_mem, hs4_def, hs3_2,
      show (e.cpu.reg 2#5 - 48#64 + 8#64) = addr ((e.cpu.reg 2#5).toNat - 48 + 8) from hs8_2 ▸ hslot_addr 8 (by omega), hs3_12]
    exact read64Mem_store64Mem_eq s3.mem _ (addr a.out) (hfit_slot 8 (by omega))
  let evsPre := [mkEvent e.cpu inst00, mkEvent s1 inst02, mkEvent s2 inst04, mkEvent s3 inst06,
    mkEvent s4 inst08, mkEvent s5 inst0a, mkEvent s6 (instAuipc hi1), mkEvent s7 (instJalr lo1)]
  refine ⟨c1Base, c2Base, hi1, hi2, lo1, lo2, hC1Name, hC2Name, hTarg2, hc1v, hC1Win, hC1Al, hC1Props, hC2Props,
    m8, s8, evsPre, ?_, rfl, hb8, hag8, hs8_pc, hs8_1, hs8_2, hs8_10, hs8_11, hs8_pr,
    hs8_ra_saved, hs8_state_saved, hs8_out_saved, hs8_code, hs8_c1_code, hs8_c2_code, hs8_out_stack, ?_, ?_, ?_, ?_⟩
  · intro mf f tail hTail
    dsimp only [evsPre]
    exact .step rfl rfl hm0 hs1_r hag1
      (.step rfl rfl hm1 hs2_r hag2
      (.step rfl rfl hm2 hs3_r hag3
      (.step rfl rfl hm3 hs4_r hag4
      (.step rfl rfl hm4 hs5_r hag5
      (.step rfl rfl hm5 hs6_r hag6
      (.step rfl rfl hm6 hs7_r hag7
      (.call rfl hm7 hs8_r hag8 hTail)))))))
  · intro ev hev; simp only [evsPre, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [mkEvent]
    · simp
    · rw [hs1_2]; exact bv_sub_sub_48 _
    · rw [hs2_2]; exact bv_sub_sub_48 _
    · rw [hs3_2]; exact bv_sub_sub_48 _
    · rw [hs4_2]; exact bv_sub_sub_48 _
    · rw [hs5_2]; exact bv_sub_sub_48 _
    · rw [hs6_2]; exact bv_sub_sub_48 _
    · rw [hs7_2]; exact bv_sub_sub_48 _
  · have hda0 : dataAccessesAt e.cpu inst00 = [] := rfl
    have hda1 : dataAccessesAt s1 inst02 = [⟨true, s1.reg 2#5 + 32#64, 8⟩] := rfl
    have hda2 : dataAccessesAt s2 inst04 = [⟨true, s2.reg 2#5, 8⟩] := rfl
    have hda3 : dataAccessesAt s3 inst06 = [⟨true, s3.reg 2#5 + 8#64, 8⟩] := rfl
    have hda4 : dataAccessesAt s4 inst08 = [] := rfl
    have hda5 : dataAccessesAt s5 inst0a = [] := rfl
    have hda6 : dataAccessesAt s6 (instAuipc hi1) = [] := rfl
    have hda7 : dataAccessesAt s7 (instJalr lo1) = [] := rfl
    simp [evsPre, mkEvent, hda0, hda1, hda2, hda3, hda4, hda5, hda6, hda7]
  · intro p hp
    have hda0 : dataAccessesAt e.cpu inst00 = [] := rfl
    have hda1 : dataAccessesAt s1 inst02 = [⟨true, s1.reg 2#5 + 32#64, 8⟩] := rfl
    have hda2 : dataAccessesAt s2 inst04 = [⟨true, s2.reg 2#5, 8⟩] := rfl
    have hda3 : dataAccessesAt s3 inst06 = [⟨true, s3.reg 2#5 + 8#64, 8⟩] := rfl
    have hda4 : dataAccessesAt s4 inst08 = [] := rfl
    have hda5 : dataAccessesAt s5 inst0a = [] := rfl
    have hda6 : dataAccessesAt s6 (instAuipc hi1) = [] := rfl
    have hda7 : dataAccessesAt s7 (instJalr lo1) = [] := rfl
    have hmem : p ∈ (DataAccess.addresses ⟨true, s1.reg 2#5 + 32#64, 8⟩) ++
        (DataAccess.addresses ⟨true, s2.reg 2#5, 8⟩) ++
        (DataAccess.addresses ⟨true, s3.reg 2#5 + 8#64, 8⟩) := by
      simpa [evsPre, mkEvent, hda0, hda1, hda2, hda3, hda4, hda5, hda6, hda7] using hp
    simp only [List.mem_append, DataAccess.addresses, List.mem_map, List.mem_range] at hmem
    rcases hmem with (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩
    · have hw := within_stack48 hStackBound hStackRAM 32 (by omega) j hj
      rw [hs1_2]; unfold stack; omega
    · have hw := within_stack48 hStackBound hStackRAM 0 (by omega) j hj
      rw [BitVec.add_zero] at hw; rw [hs2_2]; unfold stack; omega
    · have hw := within_stack48 hStackBound hStackRAM 8 (by omega) j hj
      rw [hs3_2]; unfold stack; omega
  · simp [calls, evsPre, mkEvent, targetAt]
    rw [sail_update_even _ hTarg1Mod, hs7_1, hTarg1, hC1Name]

private theorem eval_epilogue (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hadm : Admissible (argsList a) (spec.stackBound .riscv64 m a) (spec.readable m a) (spec.writable m a) e m)
    (hRW : ∀ a, e.canRead a 1 = true → RAMWindow a 1)
    (hPlacedWin : RAMWindow e.base fetchTextBytes) (hBase4 : e.base.toNat % 4 = 0)
    (hImgRead0 : ∀ q, Within e.base.toNat 42 q → e.canRead q 1 = true)
    (hPad42 : e.canRead (e.base + 42#64) 1 = true) (hPad43 : e.canRead (e.base + 43#64) 1 = true)
    (hi1 hi2 : BitVec 20) (lo1 lo2 : BitVec 12)
    (m0 : SailMachine) (s0 : CPU)
    (hb0 : ScalarBoard m0) (hag0 : StateAgrees e.canRead m0 s0)
    (hpc : s0.pc = e.base + BitVec.ofNat 64 36)
    (hsp : s0.reg 2#5 = e.cpu.reg 2#5 - 48#64)
    (hpr : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s0.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r))
    (hra_saved : read64Mem s0.mem (s0.reg 2#5 + 32#64) = e.cpu.reg 1#5)
    (hcode : ∀ i < 42, s0.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi1 lo1 hi2 lo2 i) :
    ∃ mf f evsEnd,
      SailDWalk e.canRead 0 m0 s0 mf f evsEnd ∧
      evsEnd.length = 3 ∧
      f.pc = e.cpu.reg 1#5 ∧
      f.reg 10#5 = s0.reg 10#5 ∧
      (∀ r ∈ lp64dPreservedRegs, f.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
      f.mem = s0.mem ∧
      (∀ ev ∈ evsEnd, (e.cpu.reg 2#5 - ev.sp).toNat ≤ 48) ∧
      (∀ p ∈ ((evsEnd.flatMap Event.accesses).filter (fun d => d.write == false)).flatMap DataAccess.addresses, stack e p) ∧
      ((evsEnd.flatMap Event.accesses).filter (fun d => d.write == true)).flatMap DataAccess.addresses = [] ∧
      calls e evsEnd = [] := by
  have hStackBound : e.bound = 48 := hadm.stackBound
  have hStackRAM : 0x80000000 + 48 ≤ (e.cpu.reg 2#5).toNat ∧ (e.cpu.reg 2#5).toNat ≤ 0x100000000 := by
    simpa [spec, GetBlockRoot.spec, stackBytes] using hadm.stackRAM
  have hSpAl : (e.cpu.reg 2#5).toNat % 16 = 0 := hadm.spAligned
  have hStackPerm32 : ∀ j < 8, e.canRead ((s0.reg 2#5 + 32#64) + BitVec.ofNat 64 j) 1 = true := fun j hj => by
    rw [hsp]; exact (hadm.stackPerm _ (within_stack48 hStackBound hStackRAM 32 (by omega) j hj)).1
  have ⟨hWin32, hAl32⟩ := stack_slot_win_align (e.cpu.reg 2#5) hStackRAM hSpAl hRW 32 (by omega) (by omega) (fun j hj => by
    rw [← hsp]; exact hStackPerm32 j hj)
  have hSpan32 : canReadSpan e.canRead (s0.reg 2#5 + 32#64) 8 = true := canReadSpan_of 8 hStackPerm32
  -- Step 0x24: c.ldsp ra, 32(sp)
  have hexp24 : (executeSupported inst24).run (setNextPC m0 (cpuAdvance s0 2).pc) =
      .ok (.ExecuteAs (.Make_instruction_L (.LOAD (0x020#12, .Regidx 2#5, .Regidx 1#5, false, 8))))
        (setNextPC m0 (cpuAdvance s0 2).pc) := by dsimp [executeSupported, executeScalar]; rfl
  obtain ⟨m1, hm0, hb1, hag1⟩ := step_ldsp_at m0 s0 e.base hi1 lo1 hi2 lo2 hb0 hag0
    hPlacedWin hBase4 hImgRead0 hPad42 hPad43 hcode 36 (by decide) (by decide) (by decide)
    hpc 0x7082#16 (by simp [linkedByte]; decide) inst24 (dec24 m0 hb0) (by decide) 1#5 4#6 0x020#12 rfl hexp24
    (by rw [hsp]; exact hWin32) (by rw [hsp]; exact hAl32) hSpan32 rfl
  obtain ⟨s1, hs1_r⟩ : ∃ s1, s1 = cpuStep s0 inst24 := ⟨_, rfl⟩
  rw [← hs1_r] at hag1
  have hs1_def : s1 = cpuPut (cpuAdvance s0 2) 1#5 (read64Mem s0.mem (s0.reg 2#5 + 32#64)) := by
    rw [hs1_r, cpuStep_inst24]
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 38 := by
    rw [hs1_def, cpuPut_pc, cpuAdvance_pc, hpc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs1_1 : s1.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs1_def, cpuPut_reg_eq _ (by decide)]; exact hra_saved
  have hs1_2 : s1.reg 2#5 = e.cpu.reg 2#5 - 48#64 := by
    rw [hs1_def, cpuPut_reg_ne _ (by decide) (by decide)]; exact hsp
  have hs1_10 : s1.reg 10#5 = s0.reg 10#5 := by
    rw [hs1_def, cpuPut_reg_ne _ (by decide) (by decide)]; rfl
  have hs1_pr : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s1.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr hne2; have hp := lp64d_preserved_ne_all hr
    rw [hs1_def, cpuPut_reg_ne _ hp.1 hp.2.1]; exact hpr r hr hne2
  have hs1_mem : s1.mem = s0.mem := by rw [hs1_def, cpuPut_mem, cpuAdvance_mem]
  have hs1_code : ∀ i < 42, s1.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi1 lo1 hi2 lo2 i := by
    simpa [hs1_mem] using hcode
  -- Step 0x26: c.addi16sp 48
  obtain ⟨m2, hm1, hb2, hag2⟩ := step_26 m1 s1 e.base hi1 lo1 hi2 lo2 hb1 hag1
    hPlacedWin hBase4 hImgRead0 hPad42 hPad43 hs1_code hs1_pc
  obtain ⟨s2, hs2_r⟩ : ∃ s2, s2 = cpuStep s1 inst26 := ⟨_, rfl⟩
  rw [← hs2_r] at hag2
  have hs2_def : s2 = cpuPut (cpuAdvance s1 2) 2#5 (s1.reg 2#5 + 48#64) := by
    rw [hs2_r, cpuStep_inst26, show (0x030#12 : BitVec 12).signExtend 64 = 48#64 from by decide]
  have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 40 := by
    rw [hs2_def, cpuPut_pc, cpuAdvance_pc, hs1_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs2_1 : s2.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs2_def, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs1_1
  have hs2_2 : s2.reg 2#5 = e.cpu.reg 2#5 := by
    rw [hs2_def, cpuPut_reg_eq _ (by decide), hs1_2]
    exact (bv_sub_stack48 (e.cpu.reg 2#5) hStackRAM hSpAl).2.2
  have hs2_10 : s2.reg 10#5 = s0.reg 10#5 := by
    rw [hs2_def, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs1_10
  have hs2_pr : ∀ r ∈ lp64dPreservedRegs, s2.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr
    by_cases h2 : r = 2
    · subst h2; exact hs2_2
    · have hp := lp64d_preserved_ne_all hr
      rw [hs2_def, cpuPut_reg_ne _ hp.1 (hp.2.2.2.2.2.2.2.2.2.2 h2)]; exact hs1_pr r hr h2
  have hs2_mem : s2.mem = s0.mem := by rw [hs2_def, cpuPut_mem, cpuAdvance_mem, hs1_mem]
  have hs2_code : ∀ i < 42, s2.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi1 lo1 hi2 lo2 i := by
    simpa [hs2_mem] using hcode
  -- Step 0x28: c.jr ra
  have hra2 : (s2.reg 1#5).toNat % 2 = 0 := by rw [hs2_1]; exact hadm.raEven
  obtain ⟨m3, hm2, hb3, hag3⟩ := step_28 m2 s2 e.base hi1 lo1 hi2 lo2 hb2 hag2
    hPlacedWin hBase4 hImgRead0 hPad42 hPad43 hs2_code hs2_pc hra2
  obtain ⟨s3, hs3_r⟩ : ∃ s3, s3 = cpuStep s2 inst28 := ⟨_, rfl⟩
  rw [← hs3_r] at hag3
  have hs3_pc : s3.pc = e.cpu.reg 1#5 := by
    rw [hs3_r, cpuStep_inst28]; change s2.reg 1#5 &&& ~~~(1 : Addr) = e.cpu.reg 1#5
    rw [hs2_1]; exact mask1_eq_of_even_local (e.cpu.reg 1#5) hadm.raEven
  have hs3_10 : s3.reg 10#5 = s0.reg 10#5 := by rw [hs3_r, cpuStep_inst28]; exact hs2_10
  have hs3_pr : ∀ r ∈ lp64dPreservedRegs, s3.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; rw [hs3_r, cpuStep_inst28]; exact hs2_pr r hr
  have hs3_mem : s3.mem = s0.mem := by rw [hs3_r, cpuStep_inst28]; exact hs2_mem
  let evsEnd := [mkEvent s0 inst24, mkEvent s1 inst26, mkEvent s2 inst28]
  refine ⟨m3, s3, evsEnd, ?_, rfl, hs3_pc, hs3_10, hs3_pr, hs3_mem, ?_, ?_, ?_, ?_⟩
  · dsimp only [evsEnd]
    exact .step rfl rfl hm0 hs1_r hag1 (.step rfl rfl hm1 hs2_r hag2 (.done rfl hm2 hs3_r hag3))
  · intro ev hev; simp only [evsEnd, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl <;> dsimp only [mkEvent]
    · rw [hsp]; exact bv_sub_sub_48 _
    · rw [hs1_2]; exact bv_sub_sub_48 _
    · rw [hs2_2, BitVec.sub_self]; decide
  · intro p hp
    have hda0 : dataAccessesAt s0 inst24 = [⟨false, s0.reg 2#5 + 32#64, 8⟩] := rfl
    have hda1 : dataAccessesAt s1 inst26 = [] := rfl
    have hda2 : dataAccessesAt s2 inst28 = [] := rfl
    have hmem : p ∈ DataAccess.addresses ⟨false, s0.reg 2#5 + 32#64, 8⟩ := by
      simpa [evsEnd, mkEvent, hda0, hda1, hda2] using hp
    simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hmem
    rcases hmem with ⟨j, hj, rfl⟩
    have hw := within_stack48 hStackBound hStackRAM 32 (by omega) j hj
    rw [hsp]; unfold stack; omega
  · have hda0 : dataAccessesAt s0 inst24 = [⟨false, s0.reg 2#5 + 32#64, 8⟩] := rfl
    have hda1 : dataAccessesAt s1 inst26 = [] := rfl
    have hda2 : dataAccessesAt s2 inst28 = [] := rfl
    simp [evsEnd, mkEvent, hda0, hda1, hda2]
  · simp [calls, evsEnd, mkEvent, targetAt]

private theorem hasCalleePreset_placed {e : Env} {p : Preset} (hCP : HasCalleePreset e p)
    (hPlaced : e.placed) :
    RAMWindow e.base fetchTextBytes ∧ e.base.toNat % 4 = 0 ∧
      e.canRead (e.base + 42#64) 1 = true ∧ e.canRead (e.base + 43#64) 1 = true := by
  rcases hCP.2.2.2.2.2.2.2.2 with ⟨_, _, _, _, _, _, _, _, _, _, hEq, _⟩
  rw [hEq] at hPlaced
  exact ⟨hPlaced.1, hPlaced.2.1, hPlaced.2.2.1, hPlaced.2.2.2.1⟩

private theorem eval_fn_c2_tail (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hadm : Admissible (argsList a) (spec.stackBound .riscv64 m a) (spec.readable m a) (spec.writable m a) e m)
    (hEnt : spec.entry m a)
    (hText : e.textBytes = bytes0.size)
    (hRW : ∀ a, e.canRead a 1 = true → RAMWindow a 1)
    (hPlaced0 : RAMWindow e.base fetchTextBytes ∧ e.base.toNat % 4 = 0 ∧
      e.canRead (e.base + 42#64) 1 = true ∧ e.canRead (e.base + 43#64) 1 = true)
    (hImgRead0 : ∀ q, Within e.base.toNat 42 q → e.canRead q 1 = true)
    (hStackBound : e.bound = 48)
    (hStackRAM : 0x80000000 + 48 ≤ (e.cpu.reg 2#5).toNat ∧ (e.cpu.reg 2#5).toNat ≤ 0x100000000)
    (hSpAl : (e.cpu.reg 2#5).toNat % 16 = 0)
    (c2Base : Addr) (hi1 hi2 : BitVec 20) (lo1 lo2 : BitVec 12)
    (hC2Name : e.calleeName c2Base = "lantern_get_block_root_at_slot")
    (hTarg2 : (e.base + 28#64 + (hi2.signExtend 64 <<< 12)) + lo2.signExtend 64 = c2Base)
    (hC2Props : ∀ q, Within c2Base.toNat (Lantern.RISCV64.lantern_get_block_root_at_slot.fetchTextBytes a.preset) q →
      e.canRead q 1 = true ∧ ¬stack e q ∧ ¬image e q ∧ ¬e.canWrite q 1 = true)
    (slotAddr : Nat) (hSlotNat : slotAddr = (e.cpu.reg 2#5).toNat - 32)
    (hSlotAddrEq : e.cpu.reg 2#5 - 32#64 = addr slotAddr)
    (hFitSlot : Fits slotAddr 8) (hAlSlot : slotAddr % 8 = 0)
    (hSlotInStack : ∀ j < 8, stack e (addr slotAddr + BitVec.ofNat 64 j))
    (hWithinSlotToStack : ∀ q, Within slotAddr 8 q → stack e q)
    (hPermSlot : ∀ j < 8, e.canRead (addr slotAddr + BitVec.ofNat 64 j) 1 = true)
    (hStackPermOff : ∀ off, off + 8 ≤ 48 →
      ∀ j < 8, e.canRead ((e.cpu.reg 2#5 - 48#64 + BitVec.ofNat 64 off) + BitVec.ofNat 64 j) 1 = true)
    (hSp1Win0 : RAMWindow (e.cpu.reg 2#5 - 48#64 + 0#64) 8)
    (hSp1Al0 : (e.cpu.reg 2#5 - 48#64 + 0#64).toNat % 8 = 0)
    (hSp1Win8 : RAMWindow (e.cpu.reg 2#5 - 48#64 + 8#64) 8)
    (hSp1Al8 : (e.cpu.reg 2#5 - 48#64 + 8#64).toNat % 8 = 0)
    (mc1 : SailMachine) (fc1 : CPU)
    (hfc1_2 : fc1.reg 2#5 = e.cpu.reg 2#5 - 48#64)
    (_hfc1_pr : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → fc1.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r))
    (hfc1_out_stack : ∀ q, ¬stack e q → fc1.mem q = m q)
    (hfc1_code : ∀ i < 42, fc1.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi1 lo1 hi2 lo2 i)
    (hfc1_ra_saved : read64Mem fc1.mem (fc1.reg 2#5 + 32#64) = e.cpu.reg 1#5)
    (hfc1_state_saved : read64Mem fc1.mem (fc1.reg 2#5) = addr a.state)
    (hfc1_out_saved : read64Mem fc1.mem (fc1.reg 2#5 + 8#64) = addr a.out)
    (hfc1_c2_code : Lantern.RISCV64.lantern_get_block_root_at_slot.CodePlaced a.preset c2Base fc1.mem)
    (m9 : SailMachine) (s9 : CPU)
    (hm8 : stepScalar.run mc1 = .ok (some inst14) m9)
    (hb9 : ScalarBoard m9) (hag9 : StateAgrees e.canRead m9 s9)
    (hs9_r : s9 = cpuStep fc1 inst14)
    (hda14 : dataAccessesAt fc1 inst14 = [])
    (hs9_pc : s9.pc = e.base + BitVec.ofNat 64 22)
    (hs9_2 : s9.reg 2#5 = e.cpu.reg 2#5 - 48#64)
    (hs9_pr : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s9.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r))
    (hs9_mem : s9.mem = fc1.mem)
    (slotVal : Nat) (hRef : ComputeStartSlotAtEpoch.ref a.preset (u64At m a.epoch) = some slotVal)
    (hSlotEq0 : u64At fc1.mem slotAddr = slotVal) :
    ∃ mf f evsTail,
      SailDWalk e.canRead 0 mc1 fc1 mf f evsTail ∧
      evsTail.length = (
        let stateSlot := u64At m (a.state + GetBlockRootAtSlot.beaconStateSlotOffset)
        let inWin := slotVal < stateSlot ∧ stateSlot - slotVal ≤ GetBlockRootAtSlot.slotsPerHistoricalRoot a.preset
        6 + (if !(slotVal < stateSlot) then 5 else if inWin then C2Steps.off_c2_len a.preset else 8) + 3) ∧
      (∀ ev ∈ evsTail, (e.cpu.reg 2#5 - ev.sp).toNat ≤ 48) ∧
      f.pc = e.cpu.reg 1#5 ∧
      (∀ r ∈ lp64dPreservedRegs, f.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
      spec.result m a (f.reg 10#5).toNat f.mem ∧
      (∀ p, ¬Within a.out 32 p → ¬stack e p → f.mem p = m p) ∧
      dataBytes e false evsTail = (
        let stateSlot := u64At m (a.state + GetBlockRootAtSlot.beaconStateSlotOffset)
        let inWin := slotVal < stateSlot ∧ stateSlot - slotVal ≤ GetBlockRootAtSlot.slotsPerHistoricalRoot a.preset
        let srcNat := a.state + GetBlockRootAtSlot.beaconStateBlockRootsOffset +
          32 * (slotVal % GetBlockRootAtSlot.slotsPerHistoricalRoot a.preset)
        ((List.range 8).map (fun j => addr (a.state + GetBlockRootAtSlot.beaconStateSlotOffset) + BitVec.ofNat 64 j)).filter (pubFilter e) ++
          (if inWin then ((List.range 32).map (fun j => addr srcNat + BitVec.ofNat 64 j)).filter (pubFilter e) else [])) ∧
      dataBytes e true evsTail = (
        let stateSlot := u64At m (a.state + GetBlockRootAtSlot.beaconStateSlotOffset)
        let inWin := slotVal < stateSlot ∧ stateSlot - slotVal ≤ GetBlockRootAtSlot.slotsPerHistoricalRoot a.preset
        if inWin then ((List.range 32).map (fun j => addr a.out + BitVec.ofNat 64 j)).filter (pubFilter e) else []) ∧
      calls e evsTail = ["lantern_get_block_root_at_slot"] := by
  have hSpan0 : canReadSpan e.canRead (s9.reg 2#5) 8 = true := by
    rw [hs9_2]; apply canReadSpan_of 8; simpa using hStackPermOff 0 (by omega)
  have hSpan8 : canReadSpan e.canRead (s9.reg 2#5 + 8#64) 8 = true := by
    rw [hs9_2]; apply canReadSpan_of 8 (hStackPermOff 8 (by omega))
  -- Step 0x16: c.ldsp a0, 0(sp)
  have hexp16 : (executeSupported inst16).run (setNextPC m9 (cpuAdvance s9 2).pc) =
      .ok (.ExecuteAs (.Make_instruction_L (.LOAD (0#12, .Regidx 2#5, .Regidx 10#5, false, 8))))
        (setNextPC m9 (cpuAdvance s9 2).pc) := by dsimp [executeSupported, executeScalar]; rfl
  obtain ⟨m10, hm9, hb10, hag10⟩ := step_ldsp_at m9 s9 e.base hi1 lo1 hi2 lo2 hb9 hag9
    hPlaced0.1 hPlaced0.2.1 hImgRead0 hPlaced0.2.2.1 hPlaced0.2.2.2 (hs9_mem ▸ hfc1_code)
    22 (by decide) (by decide) (by decide) hs9_pc 0x6502#16 (by simp [linkedByte]; decide)
    inst16 (dec16 m9 hb9) (by decide) 10#5 0#6 0#12 rfl hexp16
    (by simpa [hs9_2] using hSp1Win0) (by simpa [hs9_2] using hSp1Al0) (by simpa using hSpan0)
    (by rw [cpuStep_inst16]; simp)
  obtain ⟨s10, hs10_r⟩ : ∃ s10, s10 = cpuStep s9 inst16 := ⟨_, rfl⟩
  rw [← hs10_r] at hag10
  have hs10_def : s10 = cpuPut (cpuAdvance s9 2) 10#5 (read64Mem s9.mem (s9.reg 2#5)) := by
    rw [hs10_r, cpuStep_inst16]
  have hs10_pc : s10.pc = e.base + BitVec.ofNat 64 24 := by
    rw [hs10_def, cpuPut_pc, cpuAdvance_pc, hs9_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs10_10 : s10.reg 10#5 = addr a.state := by
    rw [hs10_def, cpuPut_reg_eq _ (by decide), hs9_mem, hs9_2, ← hfc1_2]; exact hfc1_state_saved
  have hs10_2 : s10.reg 2#5 = e.cpu.reg 2#5 - 48#64 := by
    rw [hs10_def, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs9_2
  have hs10_pr : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s10.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr hne2; have hp := lp64d_preserved_ne_all hr
    rw [hs10_def, cpuPut_reg_ne _ hp.1 hp.2.2.1]; exact hs9_pr r hr hne2
  have hs10_mem : s10.mem = fc1.mem := by rw [hs10_def, cpuPut_mem, cpuAdvance_mem, hs9_mem]
  -- Step 0x18: c.addi4spn a1, sp, 16
  obtain ⟨m11, hm10, hb11, hag11⟩ := step_addi4spn_at m10 s10 e.base hi1 lo1 hi2 lo2 hb10 hag10
    hPlaced0.1 hPlaced0.2.1 hImgRead0 hPlaced0.2.2.1 hPlaced0.2.2.2 (hs10_mem ▸ hfc1_code)
    24 (by decide) (by decide) (by decide) hs10_pc (by simp [linkedByte]; decide)
  obtain ⟨s11, hs11_r⟩ : ∃ s11, s11 = cpuStep s10 inst0a := ⟨_, rfl⟩
  rw [← hs11_r] at hag11
  have hs11_def : s11 = cpuPut (cpuAdvance s10 2) 11#5 (s10.reg 2#5 + 16#64) := by
    rw [hs11_r, cpuStep_inst0a]
  have hs11_pc : s11.pc = e.base + BitVec.ofNat 64 26 := by
    rw [hs11_def, cpuPut_pc, cpuAdvance_pc, hs10_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs11_10 : s11.reg 10#5 = addr a.state := by
    rw [hs11_def, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs10_10
  have hs11_11 : s11.reg 11#5 = addr slotAddr := by
    rw [hs11_def, cpuPut_reg_eq _ (by decide), hs10_2, ← hSlotAddrEq]
    have ⟨hsub, _, _⟩ := bv_sub_stack48 (e.cpu.reg 2#5) hStackRAM hSpAl
    have hge32 : 32 ≤ (e.cpu.reg 2#5).toNat := by omega
    have hsub32 : (e.cpu.reg 2#5 - 32#64).toNat = (e.cpu.reg 2#5).toNat - 32 := by bv_omega
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, hsub, hsub32, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  have hs11_2 : s11.reg 2#5 = e.cpu.reg 2#5 - 48#64 := by
    rw [hs11_def, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs10_2
  have hs11_pr : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s11.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr hne2; have hp := lp64d_preserved_ne_all hr
    rw [hs11_def, cpuPut_reg_ne _ hp.1 hp.2.2.2.1]; exact hs10_pr r hr hne2
  have hs11_mem : s11.mem = fc1.mem := by rw [hs11_def, cpuPut_mem, cpuAdvance_mem, hs10_mem]
  -- Step 0x1a: c.ldsp a2, 8(sp)
  have hexp1a : (executeSupported inst1a).run (setNextPC m11 (cpuAdvance s11 2).pc) =
      .ok (.ExecuteAs (.Make_instruction_L (.LOAD (0x008#12, .Regidx 2#5, .Regidx 12#5, false, 8))))
        (setNextPC m11 (cpuAdvance s11 2).pc) := by dsimp [executeSupported, executeScalar]; rfl
  obtain ⟨m12, hm11, hb12, hag12⟩ := step_ldsp_at m11 s11 e.base hi1 lo1 hi2 lo2 hb11 hag11
    hPlaced0.1 hPlaced0.2.1 hImgRead0 hPlaced0.2.2.1 hPlaced0.2.2.2 (hs11_mem ▸ hfc1_code)
    26 (by decide) (by decide) (by decide) hs11_pc 0x6622#16 (by simp [linkedByte]; decide)
    inst1a (dec1a m11 hb11) (by decide) 12#5 1#6 0x008#12 rfl hexp1a
    (by rw [hs11_2]; exact hSp1Win8) (by rw [hs11_2]; exact hSp1Al8) (by rw [hs11_2, ← hs9_2]; exact hSpan8) rfl
  obtain ⟨s12, hs12_r⟩ : ∃ s12, s12 = cpuStep s11 inst1a := ⟨_, rfl⟩
  rw [← hs12_r] at hag12
  have hs12_def : s12 = cpuPut (cpuAdvance s11 2) 12#5 (read64Mem s11.mem (s11.reg 2#5 + 8#64)) := by
    rw [hs12_r, cpuStep_inst1a]
  have hs12_pc : s12.pc = e.base + BitVec.ofNat 64 28 := by
    rw [hs12_def, cpuPut_pc, cpuAdvance_pc, hs11_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs12_10 : s12.reg 10#5 = addr a.state := by
    rw [hs12_def, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs11_10
  have hs12_11 : s12.reg 11#5 = addr slotAddr := by
    rw [hs12_def, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs11_11
  have hs12_12 : s12.reg 12#5 = addr a.out := by
    rw [hs12_def, cpuPut_reg_eq _ (by decide), hs11_mem, hs11_2, ← hfc1_2]; exact hfc1_out_saved
  have hs12_2 : s12.reg 2#5 = e.cpu.reg 2#5 - 48#64 := by
    rw [hs12_def, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs11_2
  have hs12_pr : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s12.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr hne2; have hp := lp64d_preserved_ne_all hr
    rw [hs12_def, cpuPut_reg_ne _ hp.1 hp.2.2.2.2.1]; exact hs11_pr r hr hne2
  have hs12_mem : s12.mem = fc1.mem := by rw [hs12_def, cpuPut_mem, cpuAdvance_mem, hs11_mem]
  -- Step 0x1c: auipc ra, hi2
  have hw_auipc2 : readValue s12.mem s12.pc 4 = auipcWord hi2 := by
    rw [hs12_pc, read32_linked s12 e.base hi1 lo1 hi2 lo2 28 (by decide) (hs12_mem ▸ hfc1_code)]
    exact word32_bytes_roundtrip (auipcWord hi2)
  have hnrvc_auipc2 : isRVC (readValue s12.mem s12.pc 2) = false := by
    rw [hs12_pc, read16_linked s12 e.base hi1 lo1 hi2 lo2 28 (by decide) (hs12_mem ▸ hfc1_code)]
    simp [linkedByte]
    exact isRVC_of_low3 _ _ (auipc_low_mod4 hi2)
  obtain ⟨m13, hm12, hb13, hag13⟩ := step_auipc_at m12 s12 e.base hi1 lo1 hi2 lo2 hb12 hag12
    hPlaced0.1 hPlaced0.2.1 hImgRead0 hPlaced0.2.2.1 hPlaced0.2.2.2 (hs12_mem ▸ hfc1_code)
    28 (by decide) (by decide) hs12_pc hi2 hw_auipc2 hnrvc_auipc2
  obtain ⟨s13, hs13_r⟩ : ∃ s13, s13 = cpuStep s12 (instAuipc hi2) := ⟨_, rfl⟩
  rw [← hs13_r] at hag13
  have hs13_def : s13 = cpuPut (cpuAdvance s12 4) 1#5 (s12.pc + (hi2 +++ 0#12).signExtend 64) := by
    rw [hs13_r, cpuStep_instAuipc]
  have hs13_pc : s13.pc = e.base + BitVec.ofNat 64 32 := by
    rw [hs13_def, cpuPut_pc, cpuAdvance_pc, hs12_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs13_1 : s13.reg 1#5 = e.base + 28#64 + (hi2.signExtend 64 <<< 12) := by
    rw [hs13_def, cpuPut_reg_eq _ (by decide), hs12_pc]
    rw [auipc_imm_eq hi2]
  have hs13_10 : s13.reg 10#5 = addr a.state := by
    rw [hs13_def, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs12_10
  have hs13_11 : s13.reg 11#5 = addr slotAddr := by
    rw [hs13_def, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs12_11
  have hs13_12 : s13.reg 12#5 = addr a.out := by
    rw [hs13_def, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs12_12
  have hs13_2 : s13.reg 2#5 = e.cpu.reg 2#5 - 48#64 := by
    rw [hs13_def, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs12_2
  have hs13_pr : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s13.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr hne2; have hp := lp64d_preserved_ne_all hr
    rw [hs13_def, cpuPut_reg_ne _ hp.1 hp.2.1]; exact hs12_pr r hr hne2
  have hs13_mem : s13.mem = fc1.mem := by rw [hs13_def, cpuPut_mem, cpuAdvance_mem, hs12_mem]
  -- Step 0x20: jalr ra, ra, lo2
  have hw_jalr2 : readValue s13.mem s13.pc 4 = jalrWord lo2 := by
    rw [hs13_pc, read32_linked s13 e.base hi1 lo1 hi2 lo2 32 (by decide) (hs13_mem ▸ hfc1_code)]
    exact word32_bytes_roundtrip (jalrWord lo2)
  have hnrvc_jalr2 : isRVC (readValue s13.mem s13.pc 2) = false := by
    rw [hs13_pc, read16_linked s13 e.base hi1 lo1 hi2 lo2 32 (by decide) (hs13_mem ▸ hfc1_code)]
    simp [linkedByte]
    exact isRVC_of_low3 _ _ (jalr_low_mod4 lo2)
  have hTarg2Mod : (s13.reg 1#5 + lo2.signExtend 64).toNat % 2 = 0 := by
    have h4 := hfc1_c2_code.2.1
    rw [hs13_1, hTarg2]; omega
  obtain ⟨m14, hm13, hb14, hag14⟩ := step_jalr_at m13 s13 e.base hi1 lo1 hi2 lo2 hb13 hag13
    hPlaced0.1 hPlaced0.2.1 hImgRead0 hPlaced0.2.2.1 hPlaced0.2.2.2 (hs13_mem ▸ hfc1_code)
    32 (by decide) (by decide) hs13_pc lo2 hw_jalr2 hnrvc_jalr2 hTarg2Mod
  obtain ⟨s14, hs14_r⟩ : ∃ s14, s14 = cpuStep s13 (instJalr lo2) := ⟨_, rfl⟩
  rw [← hs14_r] at hag14
  have hs14_def : s14 = cpuPut { s13 with pc := Sail.BitVec.update (s13.reg 1#5 + lo2.signExtend 64) 0 0#1 } 1#5 (cpuAdvance s13 4).pc := by
    rw [hs14_r, cpuStep_instJalr]
  have hs14_pc : s14.pc = c2Base := by
    rw [hs14_def, cpuPut_pc]; dsimp; rw [sail_update_even _ hTarg2Mod, hs13_1, hTarg2]
  have hs14_1 : s14.reg 1#5 = e.base + 36#64 := by
    rw [hs14_def, cpuPut_reg_eq _ (by decide), cpuAdvance_pc, hs13_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs14_10 : s14.reg 10#5 = addr a.state := by
    rw [hs14_def, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs13_10
  have hs14_11 : s14.reg 11#5 = addr slotAddr := by
    rw [hs14_def, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs13_11
  have hs14_12 : s14.reg 12#5 = addr a.out := by
    rw [hs14_def, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs13_12
  have hs14_2 : s14.reg 2#5 = e.cpu.reg 2#5 - 48#64 := by
    rw [hs14_def, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs13_2
  have hs14_pr : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s14.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr hne2; have hp := lp64d_preserved_ne_all hr
    rw [hs14_def, cpuPut_reg_ne _ hp.1 hp.2.1]; exact hs13_pr r hr hne2
  have hs14_mem : s14.mem = fc1.mem := by rw [hs14_def, cpuPut_mem]; exact hs13_mem
  -- Compose Callee 2: `lantern_get_block_root_at_slot`
  let a2 : GetBlockRootAtSlot.Args := ⟨a.preset, a.state, slotAddr, a.out⟩
  have hApartOutState2 : Apart a.out 32 a.state (GetBlockRootAtSlot.beaconStateMinBytes a.preset) :=
    hEnt.2.2.2.2.2.2.1
  have hApartOutSlot2 : Apart a.out 32 slotAddr 8 :=
    apart_of_not_overlap hEnt.2.2.2.2.2.1 hFitSlot (by omega) (by omega) fun q hq1 hq2 =>
      (hadm.stackApart q (hWithinSlotToStack q hq2)).2.2 hq1
  have hEnt2 : GetBlockRootAtSlot.spec.entry s14.mem a2 :=
    ⟨hEnt.1, hEnt.2.1, hAlSlot, hFitSlot, hEnt.2.2.2.2.1, hEnt.2.2.2.2.2.1, hApartOutState2, hApartOutSlot2⟩
  have hPermState2 : ∀ j < GetBlockRootAtSlot.beaconStateMinBytes a.preset,
      e.canRead (addr a.state + BitVec.ofNat 64 j) 1 = true := fun j hj =>
    hadm.readPerm _ (Or.inl (within_of_add hEnt.2.1 hj))
  have hPermOut2 : ∀ j < 32, e.canRead (addr a.out + BitVec.ofNat 64 j) 1 = true := fun j hj =>
    (hadm.writePerm _ (within_of_add hEnt.2.2.2.2.2.1 hj)).1
  have hC2DisjOut : ∀ q, Within c2Base.toNat (Lantern.RISCV64.lantern_get_block_root_at_slot.fetchTextBytes a.preset) q →
      ¬Within a.out 32 q := fun q hq hw =>
    (hC2Props q hq).2.2.2 (hadm.writePerm q hw).2
  have hC2RaEven : (s14.reg 1#5).toNat % 2 = 0 := by
    have hpw := hPlaced0.1; unfold RAMWindow fetchTextBytes at hpw
    have hmod : (e.base + 36#64).toNat = e.base.toNat + 36 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 36 < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
    rw [hs14_1, hmod]; have h4 := hPlaced0.2.1; omega
  obtain ⟨mc2, fc2, evsC2, hbc2, hagc2, hwC2, hdC2, hLenC2, hSpC2, hRdC2, hWrC2⟩ :=
    eval_c2_walk a.preset c2Base a2 rfl m14 s14 hag14 hb14 hRW (hs14_mem ▸ hfc1_c2_code)
      (fun q hq => (hC2Props q hq).1) hs14_pc hs14_10 hs14_11 hs14_12 hC2RaEven hEnt2
      hPermState2 hPermSlot hPermOut2 hC2DisjOut
  let e2 : Env :=
    { sail := m14
      cpu := s14
      base := c2Base
      textBytes := Lantern.RISCV64.lantern_get_block_root_at_slot.presetTextBytes a.preset
      entryOffset := 0
      bound := 0
      calleeName := fun _ => ""
      view := StateAgrees e.canRead m14 s14
      board := ScalarBoard m14 ∧ ∀ q, e.canRead q 1 = true → RAMWindow q 1
      placed := Lantern.RISCV64.lantern_get_block_root_at_slot.CodePlaced a.preset c2Base s14.mem
      imageRead := ∀ q, Within c2Base.toNat (Lantern.RISCV64.lantern_get_block_root_at_slot.fetchTextBytes a.preset) q →
        e.canRead q 1 = true
      canRead := e.canRead
      canWrite := e.canWrite
      execRun := Lantern.RISCV64.lantern_get_block_root_at_slot.SailWalk e.canRead }
  have hAdm2 : Lantern.RISCV64.lantern_get_block_root_at_slot.machine.admissible e2 s14.mem a2 := by
    refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
    refine
      { board := ⟨hb14, hRW⟩
        view := hag14
        placed := by dsimp only [e2]; rw [hs14_mem]; exact hfc1_c2_code
        imageRead := fun q hq => (hC2Props q hq).1
        memory := fun _ => rfl
        pc := by simpa [e2] using hs14_pc
        argCount := by simp [GetBlockRootAtSlot.argsList]
        argRegs := fun i hi => by
          simp only [GetBlockRootAtSlot.argsList, List.length_cons, List.length_nil] at hi
          rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
          · simpa [e2, GetBlockRootAtSlot.argsList, addr, Lantern.Reference.addr] using hs14_10
          · simpa [e2, GetBlockRootAtSlot.argsList, addr, Lantern.Reference.addr] using hs14_11
          · simpa [e2, GetBlockRootAtSlot.argsList, addr, Lantern.Reference.addr] using hs14_12
        argFit := fun x hx => by
          simp only [GetBlockRootAtSlot.argsList, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with h | h | h
          · rw [h]; have hf := hEnt.2.1; unfold Fits at hf; have hpos : 0 < GetBlockRootAtSlot.beaconStateMinBytes a.preset := by cases a.preset <;> decide
            change a.state < 2 ^ 64; omega
          · rw [h]; unfold Fits at hFitSlot; change slotAddr < 2 ^ 64; omega
          · rw [h]; have := hEnt.2.2.2.2.2.1; unfold Fits at this; change a.out < 2 ^ 64; omega
        spAligned := by
          change (s14.reg 2#5).toNat % 16 = 0
          rw [hs14_2]; exact (bv_sub_stack48 (e.cpu.reg 2#5) hStackRAM hSpAl).2.1
        stackBound := rfl
        stackRAM := by
          change 0x80000000 + 0 ≤ (s14.reg 2#5).toNat ∧ (s14.reg 2#5).toNat ≤ 0x100000000
          rw [hs14_2, (bv_sub_stack48 (e.cpu.reg 2#5) hStackRAM hSpAl).1]; omega
        raEven := hC2RaEven
        stackApart := fun q hq => by
          have hs : (s14.reg 2#5).toNat ≤ q.toNat ∧ q.toNat < (s14.reg 2#5).toNat := by
            simpa [e2, stack] using hq
          omega
        dataApart := fun q hq him => by
          have hle : Lantern.RISCV64.lantern_get_block_root_at_slot.presetTextBytes a.preset ≤
              Lantern.RISCV64.lantern_get_block_root_at_slot.fetchTextBytes a.preset := by cases a.preset <;> decide
          have him' : Within c2Base.toNat (Lantern.RISCV64.lantern_get_block_root_at_slot.fetchTextBytes a.preset) q := by
            change Within c2Base.toNat (Lantern.RISCV64.lantern_get_block_root_at_slot.presetTextBytes a.preset) q at him
            unfold Within at him ⊢; omega
          exact (hC2Props q him').2.2.2 (hadm.writePerm q hq).2
        stackPerm := fun q hq => by
          have hs : (s14.reg 2#5).toNat ≤ q.toNat ∧ q.toNat < (s14.reg 2#5).toNat := by
            simpa [e2, stack] using hq
          omega
        readPerm := fun q hq => by
          rcases hq with hSt | hSl
          · exact hadm.readPerm q (Or.inl hSt)
          · exact (hadm.stackPerm q (hWithinSlotToStack q hSl)).1
        writePerm := fun q hq => hadm.writePerm q hq }
  have hC2Eq := Lantern.RISCV64.lantern_get_block_root_at_slot.equal e2 s14.mem a2 hEnt2 hAdm2
  have hC2Exec : Lantern.RISCV64.lantern_get_block_root_at_slot.machine.exec e2 ⟨mc2, fc2⟩ (Contract.project e2 fc2 evsC2) :=
    ⟨evsC2, hwC2, rfl⟩
  obtain ⟨hC2Guar, hC2Ret⟩ := hC2Eq.2 ⟨mc2, fc2⟩ (Contract.project e2 fc2 evsC2) hC2Exec
  have hfc2_pc : fc2.pc = e.base + BitVec.ofNat 64 36 := by simpa [e2, hs14_1] using hC2Ret.1
  have hfc2_2 : fc2.reg 2#5 = e.cpu.reg 2#5 - 48#64 := by
    have h := hC2Ret.2 2 (by simp [lp64dPreservedRegs])
    simpa [e2, hs14_2] using h
  have hfc2_pr : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → fc2.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr hne2
    have h := hC2Ret.2 r hr
    dsimp only [e2] at h
    rw [h, hs14_pr r hr hne2]
  have hfc2_unch : ∀ q, ¬Within a.out 32 q → fc2.mem q = fc1.mem q := fun q hq => by
    rw [← hs14_mem]
    exact hC2Guar.unchanged q hq (by simp [GetBlockRootAtSlot.spec]) (by change ¬stack e2 q; simp [e2, stack])
  have hfc2_out_stack : ∀ q, ¬Within a.out 32 q → ¬stack e q → fc2.mem q = m q := fun q hnw hns => by
    rw [hfc2_unch q hnw, hfc1_out_stack q hns]
  have hfc2_code : ∀ i < 42, fc2.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi1 lo1 hi2 lo2 i := fun i hi => by
    have hloc : e.base + BitVec.ofNat 64 i = e.base + BitVec.ofNat 64 i := rfl
    have hnw : ¬Within a.out 32 (e.base + BitVec.ofNat 64 i) := fun hw =>
      hadm.dataApart _ hw (by unfold image Within; rw [hText]; have hpw := hPlaced0.1; unfold RAMWindow fetchTextBytes at hpw; have hbl : bytes0.size = 42 := rfl; rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega)
    rw [hfc2_unch _ hnw]; exact hfc1_code i hi
  have hfc2_ra_saved : read64Mem fc2.mem (fc2.reg 2#5 + 32#64) = e.cpu.reg 1#5 := by
    rw [hfc2_2, ← hfc1_2]; apply Eq.trans _ hfc1_ra_saved; apply read64Mem_congr; intro j hj
    apply hfc2_unch; intro hw
    have hst : stack e ((fc1.reg 2#5 + 32#64) + BitVec.ofNat 64 j) := by
      rw [hfc1_2]; exact within_stack48 hStackBound hStackRAM 32 (by omega) j hj
    exact (hadm.stackApart _ hst).2.2 hw
  -- Epilogue 0x24..0x28
  obtain ⟨mf, f, evsEnd, hwEnd, hLenEnd, hf_pc, hf_10, hf_pr, hf_mem, hEndSp, hEndRd, hEndWr, hEndCalls⟩ :=
    eval_epilogue e m a hadm hRW hPlaced0.1 hPlaced0.2.1 hImgRead0 hPlaced0.2.2.1 hPlaced0.2.2.2 hi1 hi2 lo1 lo2 mc2 fc2 hbc2 hagc2 hfc2_pc hfc2_2 hfc2_pr hfc2_ra_saved hfc2_code
  let evsMid := [mkEvent fc1 inst14, mkEvent s9 inst16, mkEvent s10 inst0a, mkEvent s11 inst1a,
    mkEvent s12 (instAuipc hi2), mkEvent s13 (instJalr lo2)]
  have hdMid : ∀ mf f tail, SailDWalk e.canRead 1 m14 s14 mf f tail →
      SailDWalk e.canRead 0 mc1 fc1 mf f (evsMid ++ tail) := by
    intro mf' f' tail' hTail'
    dsimp only [evsMid]
    exact .step rfl rfl hm8 hs9_r hag9
      (.step rfl rfl hm9 hs10_r hag10
      (.step rfl rfl hm10 hs11_r hag11
      (.step rfl rfl hm11 hs12_r hag12
      (.step rfl rfl hm12 hs13_r hag13
      (.call rfl hm13 hs14_r hag14 hTail')))))
  let evsTail := evsMid ++ evsC2 ++ evsEnd
  have hTailWalk : SailDWalk e.canRead 0 mc1 fc1 mf f evsTail := by
    dsimp only [evsTail]
    rw [List.append_assoc]
    exact hdMid mf f _ (hdC2 mf f _ hwEnd)
  have hMidSp : ∀ ev ∈ evsMid, (e.cpu.reg 2#5 - ev.sp).toNat ≤ 48 := by
    intro ev hev; simp only [evsMid, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [mkEvent]
    · rw [hfc1_2]; exact bv_sub_sub_48 _
    · rw [hs9_2]; exact bv_sub_sub_48 _
    · rw [hs10_2]; exact bv_sub_sub_48 _
    · rw [hs11_2]; exact bv_sub_sub_48 _
    · rw [hs12_2]; exact bv_sub_sub_48 _
    · rw [hs13_2]; exact bv_sub_sub_48 _
  have hC2Sp : ∀ ev ∈ evsC2, (e.cpu.reg 2#5 - ev.sp).toNat ≤ 48 := fun ev hev => by
    rw [(hSpC2 ev hev).1, hs14_2]; exact bv_sub_sub_48 _
  have hMidRd : dataBytes e false evsMid = [] := by
    apply dataBytes_filter_eq_empty_of_all_stack
    intro p hp
    have hd9 : dataAccessesAt s9 inst16 = [⟨false, s9.reg 2#5, 8⟩] := rfl
    have hd10 : dataAccessesAt s10 inst0a = [] := rfl
    have hd11 : dataAccessesAt s11 inst1a = [⟨false, s11.reg 2#5 + 8#64, 8⟩] := rfl
    have hd12 : dataAccessesAt s12 (instAuipc hi2) = [] := rfl
    have hd13 : dataAccessesAt s13 (instJalr lo2) = [] := rfl
    have hmem : p ∈ (DataAccess.addresses ⟨false, s9.reg 2#5, 8⟩) ++
        (DataAccess.addresses ⟨false, s11.reg 2#5 + 8#64, 8⟩) := by
      simpa [evsMid, mkEvent, hda14, hd9, hd10, hd11, hd12, hd13] using hp
    simp only [List.mem_append, DataAccess.addresses, List.mem_map, List.mem_range] at hmem
    rcases hmem with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
    · have hw := within_stack48 hStackBound hStackRAM 0 (by omega) j hj
      rw [BitVec.add_zero] at hw; rw [hs9_2]; unfold stack; omega
    · have hw := within_stack48 hStackBound hStackRAM 8 (by omega) j hj
      rw [hs11_2]; unfold stack; omega
  have hMidWr : dataBytes e true evsMid = [] := by
    have hd9 : dataAccessesAt s9 inst16 = [⟨false, s9.reg 2#5, 8⟩] := rfl
    have hd10 : dataAccessesAt s10 inst0a = [] := rfl
    have hd11 : dataAccessesAt s11 inst1a = [⟨false, s11.reg 2#5 + 8#64, 8⟩] := rfl
    have hd12 : dataAccessesAt s12 (instAuipc hi2) = [] := rfl
    have hd13 : dataAccessesAt s13 (instJalr lo2) = [] := rfl
    simp [dataBytes, evsMid, mkEvent, hda14, hd9, hd10, hd11, hd12, hd13]
  have hMidCalls : calls e evsMid = ["lantern_get_block_root_at_slot"] := by
    simp [calls, evsMid, mkEvent, targetAt]
    rw [sail_update_even _ hTarg2Mod, hs13_1, hTarg2, hC2Name]
  have hC2Calls : calls e evsC2 = [] := by
    unfold calls; apply List.filterMap_eq_nil_iff.mpr; intro ev hev
    rw [(hSpC2 ev hev).2]; rfl
  have hSlotEq : u64At s14.mem slotAddr = slotVal := by
    rw [hs14_mem]; exact hSlotEq0
  have hStateEqMem : ∀ q, Within a.state (GetBlockRootAtSlot.beaconStateMinBytes a.preset) q → s14.mem q = m q := fun q hq => by
    rw [hs14_mem]; exact hfc1_out_stack q (fun hst => (hadm.stackApart q hst).2.1 (Or.inl hq))
  have hSSlotEq : u64At s14.mem (a.state + GetBlockRootAtSlot.beaconStateSlotOffset) =
      u64At m (a.state + GetBlockRootAtSlot.beaconStateSlotOffset) := by
    unfold u64At; apply readLE_eq_of_bytes s14.mem m a.state 8 GetBlockRootAtSlot.beaconStateSlotOffset
    intro j hj
    have hbounds : GetBlockRootAtSlot.beaconStateSlotOffset + 8 ≤ GetBlockRootAtSlot.beaconStateMinBytes a.preset := by
      cases a.preset <;> decide
    have hlt : GetBlockRootAtSlot.beaconStateSlotOffset + j < GetBlockRootAtSlot.beaconStateMinBytes a.preset := by
      unfold GetBlockRootAtSlot.beaconStateSlotOffset at hbounds ⊢; omega
    have hfitS : a.state + (GetBlockRootAtSlot.beaconStateSlotOffset + j) < 2 ^ 64 := by
      have := hEnt.2.1; unfold Fits at this; unfold GetBlockRootAtSlot.beaconStateSlotOffset at hbounds ⊢; omega
    rw [byteAt, byteAt, ← addr_add_nat a.state _ hfitS, hStateEqMem _ (within_of_add hEnt.2.1 hlt)]
  have hC2Rd' : dataBytes e false evsC2 =
      ((List.range 8).map (fun j => addr (a.state + GetBlockRootAtSlot.beaconStateSlotOffset) + BitVec.ofNat 64 j)).filter (pubFilter e) ++
      (if slotVal < u64At m (a.state + GetBlockRootAtSlot.beaconStateSlotOffset) ∧
          u64At m (a.state + GetBlockRootAtSlot.beaconStateSlotOffset) - slotVal ≤
            GetBlockRootAtSlot.slotsPerHistoricalRoot a.preset then
        ((List.range 32).map (fun j => addr (a.state + GetBlockRootAtSlot.beaconStateBlockRootsOffset +
          32 * (slotVal % GetBlockRootAtSlot.slotsPerHistoricalRoot a.preset)) + BitVec.ofNat 64 j)).filter (pubFilter e)
       else []) := by
    rw [dataBytes_eq_filter, hRdC2, hSlotEq, hSSlotEq]
    simp only [a2, List.filter_append]
    have hSlotNil : ((List.range 8).map (fun j => addr slotAddr + BitVec.ofNat 64 j)).filter (pubFilter e) = [] := by
      apply List.filter_eq_nil_iff.mpr; intro q hq
      simp only [List.mem_map, List.mem_range] at hq
      rcases hq with ⟨j, hj, rfl⟩
      simp [pubFilter, hSlotInStack j hj]
    rw [hSlotNil, List.nil_append]
    rw [filter_ite_nil]
  have hC2Wr' : dataBytes e true evsC2 =
      (if slotVal < u64At m (a.state + GetBlockRootAtSlot.beaconStateSlotOffset) ∧
          u64At m (a.state + GetBlockRootAtSlot.beaconStateSlotOffset) - slotVal ≤
            GetBlockRootAtSlot.slotsPerHistoricalRoot a.preset then
        ((List.range 32).map (fun j => addr a.out + BitVec.ofNat 64 j)).filter (pubFilter e)
       else []) := by
    rw [dataBytes_eq_filter, hWrC2, hSlotEq, hSSlotEq]
    dsimp only [a2]
    rw [filter_ite_nil]
  have hf_res : spec.result m a (f.reg 10#5).toNat f.mem := by
    have hOutEqMem : ∀ q, Within a.out 32 q → s14.mem q = m q := fun q hq => by
      rw [hs14_mem]; exact hfc1_out_stack q (fun hst => (hadm.stackApart q hst).2.2 hq)
    have hC2Res : GetBlockRootAtSlot.result s14.mem ⟨a.preset, a.state, slotAddr, a.out⟩ (fc2.reg 10#5).toNat fc2.mem := by
      have h := hC2Guar.result
      dsimp only [Lantern.RISCV64.lantern_get_block_root_at_slot.spec, GetBlockRootAtSlot.spec, Contract.project] at h
      have h10 : (10 : BitVec 5) = 10#5 := rfl
      have ha2 : a2 = ⟨a.preset, a.state, slotAddr, a.out⟩ := rfl
      rw [h10, ha2] at h
      with_reducible exact h
    dsimp only [spec, GetBlockRoot.spec]
    rw [hf_10, hf_mem]
    with_reducible refine GetBlockRoot.result_of_getBlockRootAtSlot m s14.mem fc2.mem a slotAddr slotVal (fc2.reg 10#5).toNat ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact hRef
    · exact hSlotEq
    · exact hStateEqMem
    · exact hOutEqMem
    · exact hEnt.2.1
    · exact hEnt.2.2.2.2.2.1
    · with_reducible exact hC2Res
  refine ⟨mf, f, evsTail, hTailWalk, ?_, ?_, hf_pc, hf_pr, hf_res, fun q hnw hns => hf_mem ▸ hfc2_out_stack q hnw hns, ?_, ?_, ?_⟩
  · simp only [evsTail, a2, List.length_append, hLenC2, hSlotEq, hSSlotEq, hLenEnd]
    dsimp only [evsMid]; simp only [List.length_cons, List.length_nil]
  · intro ev hev; simp only [evsTail, List.mem_append] at hev
    rcases hev with (hev | hev) | hev
    · exact hMidSp ev hev
    · exact hC2Sp ev hev
    · exact hEndSp ev hev
  · have hEndRd' : dataBytes e false evsEnd = [] := dataBytes_filter_eq_empty_of_all_stack e evsEnd false hEndRd
    simp only [evsTail, dataBytes_append, hMidRd, hC2Rd', hEndRd', List.nil_append, List.append_nil]
  · have hEndWr' : dataBytes e true evsEnd = [] := by rw [dataBytes_eq_filter, hEndWr]; rfl
    simp only [evsTail, dataBytes_append, hMidWr, hC2Wr', hEndWr', List.nil_append, List.append_nil]
  · simp only [evsTail, calls_append, hMidCalls, hC2Calls, hEndCalls, List.append_nil]

private theorem eval_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hCP : HasCalleePreset e a.preset)
    (hadm : Admissible (argsList a) (spec.stackBound .riscv64 m a) (spec.readable m a) (spec.writable m a) e m)
    (hEnt : spec.entry m a) :
    ∃ ms f evs,
      SailDWalk e.canRead 0 e.sail e.cpu ms f evs ∧
      evs.length = (match ComputeStartSlotAtEpoch.ref a.preset (u64At m a.epoch) with
        | none => 17
        | some slotVal =>
          if !(slotVal < u64At m (a.state + GetBlockRootAtSlot.beaconStateSlotOffset)) then 29
          else if slotVal < u64At m (a.state + GetBlockRootAtSlot.beaconStateSlotOffset) ∧
              u64At m (a.state + GetBlockRootAtSlot.beaconStateSlotOffset) - slotVal ≤
                GetBlockRootAtSlot.slotsPerHistoricalRoot a.preset then
            (match a.preset with | .mainnet => 46 | .minimal => 45)
          else 32) ∧
      (∀ ev ∈ evs, (e.cpu.reg 2#5 - ev.sp).toNat ≤ 48) ∧
      f.pc = e.cpu.reg 1#5 ∧
      (∀ r ∈ lp64dPreservedRegs, f.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
      spec.result m a (f.reg 10#5).toNat f.mem ∧
      (∀ p ∈ dataBytes e false evs, spec.readable m a p) ∧
      (∀ p ∈ dataBytes e true evs, spec.writable m a p) ∧
      (∀ p, ¬Within a.out 32 p → ¬stack e p → f.mem p = m p) ∧
      dataBytes e false evs =
        (let epReads := ((List.range 8).map (fun j => addr a.epoch + BitVec.ofNat 64 j)).filter (pubFilter e)
         match ComputeStartSlotAtEpoch.ref a.preset (u64At m a.epoch) with
         | none => epReads
         | some slotVal =>
           let stateSlot := u64At m (a.state + GetBlockRootAtSlot.beaconStateSlotOffset)
           let inWin := slotVal < stateSlot ∧ stateSlot - slotVal ≤ GetBlockRootAtSlot.slotsPerHistoricalRoot a.preset
           let srcNat := a.state + GetBlockRootAtSlot.beaconStateBlockRootsOffset +
             32 * (slotVal % GetBlockRootAtSlot.slotsPerHistoricalRoot a.preset)
           epReads ++
             ((List.range 8).map (fun j => addr (a.state + GetBlockRootAtSlot.beaconStateSlotOffset) + BitVec.ofNat 64 j)).filter (pubFilter e) ++
             (if inWin then ((List.range 32).map (fun j => addr srcNat + BitVec.ofNat 64 j)).filter (pubFilter e) else [])) ∧
      dataBytes e true evs =
        (match ComputeStartSlotAtEpoch.ref a.preset (u64At m a.epoch) with
         | none => []
         | some slotVal =>
           let stateSlot := u64At m (a.state + GetBlockRootAtSlot.beaconStateSlotOffset)
           let inWin := slotVal < stateSlot ∧ stateSlot - slotVal ≤ GetBlockRootAtSlot.slotsPerHistoricalRoot a.preset
           if inWin then ((List.range 32).map (fun j => addr a.out + BitVec.ofNat 64 j)).filter (pubFilter e) else []) ∧
      calls e evs =
        (match ComputeStartSlotAtEpoch.ref a.preset (u64At m a.epoch) with
         | none => ["lantern_compute_start_slot_at_epoch"]
         | some _ => ["lantern_compute_start_slot_at_epoch", "lantern_get_block_root_at_slot"]) := by
  have hCP_save := hCP
  have hText : e.textBytes = bytes0.size := hCP.1
  have hImgReadEq : e.imageRead = ∀ q, image e q → e.canRead q 1 = true := hCP.2.2.2.2.1
  have hRW : ∀ a, e.canRead a 1 = true → RAMWindow a 1 := hCP.2.2.2.2.2.1
  obtain ⟨c1Base, c2Base, hi1, hi2, lo1, lo2, hC1Name, hC2Name, hTarg2, hc1v, hC1Win, hC1Al, hC1Props, hC2Props,
    m8, s8, evsPre, hdPre, hLenPre, hb8, hag8, hs8_pc, hs8_1, hs8_2, hs8_10, hs8_11, hs8_pr,
    hs8_ra_saved, hs8_state_saved, hs8_out_saved, hs8_code, hs8_c1_code, hs8_c2_code, hs8_out_stack,
    hPreSp, hPreRd, hPreWr, hPreCalls⟩ := eval_caller_prefix e m a hCP_save hadm
  have hPlaced0 := hasCalleePreset_placed hCP_save hadm.placed
  have hImgRead0 : ∀ q, Within e.base.toNat 42 q → e.canRead q 1 = true := by
    intro q hq; exact (hImgReadEq ▸ hadm.imageRead) q (by unfold image Within; rw [hText]; exact hq)
  have hStackBound : e.bound = 48 := hadm.stackBound
  have hStackRAM : 0x80000000 + 48 ≤ (e.cpu.reg 2#5).toNat ∧ (e.cpu.reg 2#5).toNat ≤ 0x100000000 := by
    simpa [spec, GetBlockRoot.spec, stackBytes] using hadm.stackRAM
  have hSpAl : (e.cpu.reg 2#5).toNat % 16 = 0 := hadm.spAligned
  let slotAddr : Nat := (e.cpu.reg 2#5).toNat - 32
  have hSlotNat : slotAddr = (e.cpu.reg 2#5).toNat - 32 := rfl
  have hSlotAddrEq : e.cpu.reg 2#5 - 32#64 = addr slotAddr := by
    have hge32 : 32 ≤ (e.cpu.reg 2#5).toNat := by omega
    have hsub32 : (e.cpu.reg 2#5 - 32#64).toNat = (e.cpu.reg 2#5).toNat - 32 := by bv_omega
    apply BitVec.eq_of_toNat_eq
    rw [hsub32, addr, BitVec.toNat_ofNat, hSlotNat, Nat.mod_eq_of_lt (by omega)]
  have hFitSlot : Fits slotAddr 8 := by unfold Fits; rw [hSlotNat]; omega
  have hAlSlot : slotAddr % 8 = 0 := by rw [hSlotNat]; omega
  have hSlotInStack : ∀ j < 8, stack e (addr slotAddr + BitVec.ofNat 64 j) := fun j hj => by
    have h16 : addr slotAddr = e.cpu.reg 2#5 - 48#64 + 16#64 := by
      rw [← hSlotAddrEq]; apply BitVec.eq_of_toNat_eq
      have ⟨hsub, _, _⟩ := bv_sub_stack48 (e.cpu.reg 2#5) hStackRAM hSpAl
      have hge32 : 32 ≤ (e.cpu.reg 2#5).toNat := by omega
      have hsub32 : (e.cpu.reg 2#5 - 32#64).toNat = (e.cpu.reg 2#5).toNat - 32 := by bv_omega
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, hsub, hsub32,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    rw [h16]
    have hw := within_stack48 hStackBound hStackRAM 16 (by omega) j hj
    unfold stack; omega
  have hWithinSlotToStack : ∀ q, Within slotAddr 8 q → stack e q := fun q hw => by
    unfold Within at hw
    have hq' : q = addr slotAddr + BitVec.ofNat 64 (q.toNat - slotAddr) := by
      apply BitVec.eq_of_toNat_eq
      rw [addr_add_nat slotAddr _ (by unfold Fits at hFitSlot; omega), addr, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by unfold Fits at hFitSlot; omega)]
      omega
    rw [hq']; exact hSlotInStack _ (by omega)
  have hApartOutSlot : Apart a.epoch 8 slotAddr 8 :=
    apart_of_not_overlap hEnt.2.2.2.1 hFitSlot (by omega) (by omega) fun q hq1 hq2 =>
      (hadm.stackApart q (hWithinSlotToStack q hq2)).2.1 (Or.inr hq1)
  let a1 : ComputeStartSlotAtEpoch.Args := ⟨a.preset, a.epoch, slotAddr⟩
  have hEnt1 : ComputeStartSlotAtEpoch.spec.entry s8.mem a1 :=
    ⟨hEnt.2.2.1, hAlSlot, hEnt.2.2.2.1, hFitSlot, hApartOutSlot⟩
  have hPermEp : ∀ j < 8, e.canRead (addr a.epoch + BitVec.ofNat 64 j) 1 = true := fun j hj =>
    hadm.readPerm _ (Or.inr (within_of_add hEnt.2.2.2.1 hj))
  have hPermSlot : ∀ j < 8, e.canRead (addr slotAddr + BitVec.ofNat 64 j) 1 = true := fun j hj =>
    (hadm.stackPerm _ (hSlotInStack j hj)).1
  have hC1DisjOut : ∀ q, Within c1Base.toNat (Lantern.Proofs.RISCV64.lantern_compute_start_slot_at_epoch.presetBytes a.preset).size q →
      ¬Within slotAddr 8 q := fun q hq hw => (hC1Props q hq).2.1 (hWithinSlotToStack q hw)
  have hc1ImgRead : ∀ q, Within c1Base.toNat (Lantern.Proofs.RISCV64.lantern_compute_start_slot_at_epoch.presetBytes a.preset).size q →
      e.canRead q 1 = true := fun q hq => (hC1Props q hq).1
  let e1 : Env :=
    { sail := m8
      cpu := s8
      base := c1Base
      textBytes := (Lantern.Proofs.RISCV64.lantern_compute_start_slot_at_epoch.presetBytes a.preset).size
      entryOffset := 0
      bound := 0
      calleeName := fun _ => ""
      view := StateAgrees e.canRead m8 s8
      board := ScalarBoard m8
      placed := RAMWindow c1Base (Lantern.Proofs.RISCV64.lantern_compute_start_slot_at_epoch.presetBytes a.preset).size ∧
        c1Base.toNat % 4 = 0 ∧
        ∀ i < (Lantern.Proofs.RISCV64.lantern_compute_start_slot_at_epoch.presetBytes a.preset).size,
          s8.mem (c1Base + BitVec.ofNat 64 i) =
            Lantern.Proofs.RISCV64.lantern_compute_start_slot_at_epoch.linkedByte a.preset i
      imageRead := ∀ q, Within c1Base.toNat (Lantern.Proofs.RISCV64.lantern_compute_start_slot_at_epoch.presetBytes a.preset).size q →
        e.canRead q 1 = true
      canRead := e.canRead
      canWrite := e.canWrite
      execRun := Lantern.Proofs.RISCV64.lantern_compute_start_slot_at_epoch.SailWalk e.canRead }
  have hC1RaEven : (s8.reg 1#5).toNat % 2 = 0 := by
    have hpw := hPlaced0.1; unfold RAMWindow fetchTextBytes at hpw
    have hmod : (e.base + 20#64).toNat = e.base.toNat + 20 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 20 < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
    rw [hs8_1, hmod]; have h4 := hPlaced0.2.1; omega
  obtain ⟨mc1, fc1, evsC1, hbc1, hagc1, hwC1, hdC1, hLenC1, hSpC1, hRdC1, hWrC1⟩ := eval_c1_walk a.preset c1Base a1 rfl
    m8 s8 hag8 hb8 hRW hC1Win hC1Al hs8_c1_code hc1ImgRead hs8_pc hs8_10 (by rw [hs8_11, hSlotAddrEq])
    hC1RaEven hEnt.2.2.2.1 hEnt.2.2.1 hPermEp hFitSlot hAlSlot hPermSlot hC1DisjOut
  have hAdm1 : Lantern.RISCV64.lantern_compute_start_slot_at_epoch.machine.admissible e1 s8.mem a1 := by
    rcases hc1v with ⟨v1, hv1_mem, hv1_pr⟩
    have himg1 : Lantern.Proofs.RISCV64.lantern_compute_start_slot_at_epoch.HasImage e1 v1 := by
      rw [Lantern.Proofs.RISCV64.lantern_compute_start_slot_at_epoch.HasImage, hv1_pr]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, hRW, rfl⟩
    have hpm : Lantern.Proofs.RISCV64.lantern_compute_start_slot_at_epoch.PresetMatch e1 a1.preset :=
      ⟨v1, hv1_mem, hv1_pr, himg1⟩
    refine ⟨⟨⟨v1, hv1_mem, himg1⟩, ?_⟩, hpm⟩
    refine
      { board := hb8
        view := hag8
        placed := ⟨hC1Win, hC1Al, hs8_c1_code⟩
        imageRead := fun q hq => hc1ImgRead q hq
        memory := fun _ => rfl
        pc := by simpa [e1] using hs8_pc
        argCount := by simp [ComputeStartSlotAtEpoch.argList]
        argRegs := fun i hi => by
          simp only [ComputeStartSlotAtEpoch.argList, List.length_cons, List.length_nil] at hi
          rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
          · simpa [e1, ComputeStartSlotAtEpoch.argList, addr, Lantern.Reference.addr] using hs8_10
          · simpa [e1, ComputeStartSlotAtEpoch.argList, addr, Lantern.Reference.addr, hSlotAddrEq] using hs8_11
        argFit := fun x hx => by
          simp only [ComputeStartSlotAtEpoch.argList, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · have := hEnt.2.2.2.1; unfold Fits at this; dsimp only [a1]; omega
          · unfold Fits at hFitSlot; dsimp only [a1]; omega
        spAligned := by
          change (s8.reg 2#5).toNat % 16 = 0
          rw [hs8_2]; exact (bv_sub_stack48 (e.cpu.reg 2#5) hStackRAM hSpAl).2.1
        stackBound := rfl
        stackRAM := by
          change 0x80000000 + 0 ≤ (s8.reg 2#5).toNat ∧ (s8.reg 2#5).toNat ≤ 0x100000000
          rw [hs8_2, (bv_sub_stack48 (e.cpu.reg 2#5) hStackRAM hSpAl).1]; omega
        raEven := hC1RaEven
        stackApart := fun q hq => by simp [e1, stack] at hq; omega
        dataApart := fun q hq him => (hC1Props q him).2.1 (hWithinSlotToStack q hq)
        stackPerm := fun q hq => by simp [e1, stack] at hq; omega
        readPerm := fun q hq => hadm.readPerm q (Or.inr hq)
        writePerm := fun q hq => hadm.stackPerm q (hWithinSlotToStack q hq) }
  have hC1Eq := Lantern.RISCV64.lantern_compute_start_slot_at_epoch.equal e1 s8.mem a1 hEnt1 hAdm1
  have hC1Exec : Lantern.RISCV64.lantern_compute_start_slot_at_epoch.machine.exec e1 ⟨mc1, fc1⟩ (Contract.project e1 fc1 evsC1) :=
    ⟨evsC1, hwC1, rfl⟩
  obtain ⟨hC1Guar, hC1Ret⟩ := hC1Eq.2 ⟨mc1, fc1⟩ (Contract.project e1 fc1 evsC1) hC1Exec
  have hfc1_pc : fc1.pc = e.base + BitVec.ofNat 64 20 := by simpa [e1, hs8_1] using hC1Ret.1
  have hfc1_2 : fc1.reg 2#5 = e.cpu.reg 2#5 - 48#64 := by
    have h := hC1Ret.2 2 (by simp [lp64dPreservedRegs])
    simpa [e1, hs8_2] using h
  have hfc1_pr : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → fc1.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr hne2
    have h := hC1Ret.2 r hr
    dsimp only [e1] at h
    rw [h, hs8_pr r hr hne2]
  have hfc1_unch : ∀ q, ¬Within slotAddr 8 q → fc1.mem q = s8.mem q := fun q hq =>
    hC1Guar.unchanged q hq (by simp [ComputeStartSlotAtEpoch.spec]) (by change ¬stack e1 q; simp [e1, stack])
  have hfc1_out_stack : ∀ q, ¬stack e q → fc1.mem q = m q := fun q hq => by
    rw [hfc1_unch q (fun hw => hq (hWithinSlotToStack q hw)), hs8_out_stack q hq]
  have hfc1_code : ∀ i < 42, fc1.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi1 lo1 hi2 lo2 i := fun i hi => by
    have hns : ¬Within slotAddr 8 (e.base + BitVec.ofNat 64 i) := fun hw =>
      not_stack_code e hText hPlaced0.1 (fun q hq => (hadm.stackApart q hq).1) i hi (hWithinSlotToStack _ hw)
    rw [hfc1_unch _ hns]; exact hs8_code i hi
  have hfc1_ra_saved : read64Mem fc1.mem (fc1.reg 2#5 + 32#64) = e.cpu.reg 1#5 := by
    rw [hfc1_2, ← hs8_2]; apply Eq.trans _ hs8_ra_saved; apply read64Mem_congr; intro j hj
    apply hfc1_unch; intro hw; unfold Within at hw
    have ⟨hsub, _, _⟩ := bv_sub_stack48 (e.cpu.reg 2#5) hStackRAM hSpAl
    have hlt : ((s8.reg 2#5 + 32#64) + BitVec.ofNat 64 j).toNat = (e.cpu.reg 2#5).toNat - 48 + 32 + j := by
      rw [hs8_2, BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, hsub,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [hlt, hSlotNat] at hw; omega
  have hfc1_c2_code : Lantern.RISCV64.lantern_get_block_root_at_slot.CodePlaced a.preset c2Base fc1.mem := by
    refine ⟨hs8_c2_code.1, hs8_c2_code.2.1, fun i hi => ?_⟩
    have hle : Lantern.RISCV64.lantern_get_block_root_at_slot.presetTextBytes a.preset ≤
        Lantern.RISCV64.lantern_get_block_root_at_slot.fetchTextBytes a.preset := by cases a.preset <;> decide
    have hwin : Within c2Base.toNat (Lantern.RISCV64.lantern_get_block_root_at_slot.fetchTextBytes a.preset)
        (c2Base + BitVec.ofNat 64 i) := by
      have := hs8_c2_code.1.noWrap
      unfold Within; rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [hfc1_unch _ (fun hw => (hC2Props _ hwin).2.1 (hWithinSlotToStack _ hw))]
    exact hs8_c2_code.2.2 i hi
  have hEpEq : u64At s8.mem a.epoch = u64At m a.epoch := by
    unfold u64At; apply readLE_eq_of_bytes s8.mem m a.epoch 8 0; intro j hj
    have hns : ¬stack e (addr (a.epoch + (0 + j))) := fun hst => by
      have hj' : addr (a.epoch + (0 + j)) = addr a.epoch + BitVec.ofNat 64 j := by
        rw [Nat.zero_add, addr_add_nat _ _ (by have := hEnt.2.2.2.1; unfold Fits at this; omega)]
      rw [hj'] at hst
      exact (hadm.stackApart _ hst).2.1 (Or.inr (within_of_add hEnt.2.2.2.1 hj))
    rw [byteAt, byteAt, hs8_out_stack _ hns]
  have hC1Sp : ∀ ev ∈ evsC1, (e.cpu.reg 2#5 - ev.sp).toNat ≤ 48 := fun ev hev => by
    rw [(hSpC1 ev hev).1, hs8_2]; exact bv_sub_sub_48 _
  have hC1Calls : calls e evsC1 = [] := by
    unfold calls; apply List.filterMap_eq_nil_iff.mpr; intro ev hev
    rw [(hSpC1 ev hev).2]; rfl
  have hC1Rd : dataBytes e false evsC1 =
      ((List.range 8).map (fun j => addr a.epoch + BitVec.ofNat 64 j)).filter (pubFilter e) := by
    rw [dataBytes_eq_filter, hRdC1]
  -- Step 0x14: c.bnez a0, +16
  obtain ⟨m9, hm8, hb9, hag9⟩ := step_14 mc1 fc1 e.base hi1 lo1 hi2 lo2 hbc1 hagc1
    hPlaced0.1 hPlaced0.2.1 hImgRead0 hPlaced0.2.2.1 hPlaced0.2.2.2 hfc1_code hfc1_pc
  obtain ⟨s9, hs9_r⟩ : ∃ s9, s9 = cpuStep fc1 inst14 := ⟨_, rfl⟩
  rw [← hs9_r] at hag9
  have hs9_def : s9 = if fc1.reg 10#5 ≠ 0#64 then { fc1 with pc := fc1.pc + 16#64 } else cpuAdvance fc1 2 := by
    rw [hs9_r, cpuStep_inst14]
  have hda14 : dataAccessesAt fc1 inst14 = [] := rfl
  have hC1Res := hC1Guar.result
  dsimp only [ComputeStartSlotAtEpoch.spec, Contract.project, a1] at hC1Res
  have hShEq : (u64At s8.mem a.epoch >>> ComputeStartSlotAtEpoch.shiftLimit a.preset = 0) ↔
      (ComputeStartSlotAtEpoch.ref a.preset (u64At m a.epoch) ≠ none) := by
    rw [hEpEq, ComputeStartSlotAtEpoch.ref_eq_if a.preset (u64At m a.epoch) (ComputeStartSlotAtEpoch.u64At_lt m a.epoch)]
    split <;> simp_all
  by_cases hOv : ComputeStartSlotAtEpoch.ref a.preset (u64At m a.epoch) = none
  · -- Overflow branch!
    have hShNz : ¬(u64At s8.mem a.epoch >>> ComputeStartSlotAtEpoch.shiftLimit a.preset = 0) := fun h => hShEq.mp h hOv
    have hA0_4 : (fc1.reg 10#5).toNat = 4 := by
      have h := hC1Res; rw [hEpEq, hOv] at h; exact h
    have hNe0 : fc1.reg 10#5 ≠ 0#64 := fun heq => by
      have := congrArg BitVec.toNat heq; rw [hA0_4] at this; exact absurd this (by decide)
    have hs9_val : s9 = { fc1 with pc := fc1.pc + 16#64 } := by rw [hs9_def]; simp [hNe0]
    have hs9_pc : s9.pc = e.base + BitVec.ofNat 64 36 := by
      rw [hs9_val]; dsimp; rw [hfc1_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hs9_2 : s9.reg 2#5 = e.cpu.reg 2#5 - 48#64 := by rw [hs9_val]; exact hfc1_2
    have hs9_10 : s9.reg 10#5 = fc1.reg 10#5 := by rw [hs9_val]; rfl
    have hs9_pr : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s9.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr hne2; rw [hs9_val]; exact hfc1_pr r hr hne2
    have hs9_mem : s9.mem = fc1.mem := by rw [hs9_val]
    obtain ⟨mf, f, evsEnd, hwEnd, hLenEnd, hf_pc, hf_10, hf_pr, hf_mem, hEndSp, hEndRd, hEndWr, hEndCalls⟩ :=
      eval_epilogue e m a hadm hRW hPlaced0.1 hPlaced0.2.1 hImgRead0 hPlaced0.2.2.1 hPlaced0.2.2.2 hi1 hi2 lo1 lo2 m9 s9 hb9 hag9 hs9_pc hs9_2 hs9_pr
        (hs9_mem ▸ hs9_2 ▸ hfc1_2 ▸ hfc1_ra_saved) (hs9_mem ▸ hfc1_code)
    let evs := evsPre ++ evsC1 ++ [mkEvent fc1 inst14] ++ evsEnd
    have hWalk : SailDWalk e.canRead 0 e.sail e.cpu mf f evs := by
      dsimp only [evs]
      rw [List.append_assoc, List.append_assoc]
      exact hdPre mf f _ (hdC1 mf f _ (.step rfl rfl hm8 hs9_r hag9 hwEnd))
    have hC1Wr : dataBytes e true evsC1 = [] := by
      rw [dataBytes_eq_filter, hWrC1]; dsimp only [a1]; simp [hShNz]
    have hf_mem_out : ∀ q, ¬stack e q → f.mem q = m q := fun q hq => by
      rw [hf_mem, hs9_mem, hfc1_out_stack q hq]
    have hf_res : spec.result m a (f.reg 10#5).toNat f.mem := by
      change GetBlockRoot.result m a (f.reg 10#5).toNat f.mem
      rw [GetBlockRoot.result_overflow_iff m a _ f.mem hOv]
      refine ⟨by rw [hf_10, hs9_10, hA0_4]; rfl, ?_⟩
      intro j hj
      have hj' : addr (a.out + j) = addr a.out + BitVec.ofNat 64 j :=
        (addr_add_nat a.out j (by have := hEnt.2.2.2.2.2.1; unfold Fits at this; omega)).symm
      have hns : ¬stack e (addr (a.out + j)) := fun hst => by
        rw [hj'] at hst
        exact (hadm.stackApart _ hst).2.2 (within_of_add hEnt.2.2.2.2.2.1 hj)
      exact hf_mem_out _ hns
    refine ⟨mf, f, evs, hWalk, ?_, ?_, hf_pc, hf_pr, hf_res, ?_, ?_, fun q _ hns => hf_mem_out q hns, ?_, ?_, ?_⟩
    · simp only [evs, List.length_append, List.length_cons, List.length_nil, hLenPre, hLenC1, a1, hShNz, ↓reduceIte, hLenEnd, hOv]
    · intro ev hev; simp only [evs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with ((hev | hev) | rfl) | hev
      · exact hPreSp ev hev
      · exact hC1Sp ev hev
      · dsimp only [mkEvent]; rw [hfc1_2]; exact bv_sub_sub_48 _
      · exact hEndSp ev hev
    · have hPreRd' : dataBytes e false evsPre = [] := by rw [dataBytes_eq_filter, hPreRd]; rfl
      have hEndRd' : dataBytes e false evsEnd = [] := dataBytes_filter_eq_empty_of_all_stack e evsEnd false hEndRd
      have hMidRd14 : dataBytes e false [mkEvent fc1 inst14] = [] := by simp [dataBytes, mkEvent, hda14]
      simp only [evs, dataBytes_append, hPreRd', hC1Rd, hMidRd14, hEndRd', List.nil_append, List.append_nil]
      intro p hp; simp only [List.mem_filter, List.mem_map, List.mem_range] at hp
      rcases hp with ⟨⟨j, hj, rfl⟩, _⟩
      exact Or.inr (within_of_add hEnt.2.2.2.1 hj)
    · have hPreWr' : dataBytes e true evsPre = [] := dataBytes_filter_eq_empty_of_all_stack e evsPre true hPreWr
      have hEndWr' : dataBytes e true evsEnd = [] := by rw [dataBytes_eq_filter, hEndWr]; rfl
      have hMidWr14 : dataBytes e true [mkEvent fc1 inst14] = [] := by simp [dataBytes, mkEvent, hda14]
      simp only [evs, dataBytes_append, hPreWr', hC1Wr, hMidWr14, hEndWr', List.nil_append]
      intro p hp; simp at hp
    · have hPreRd' : dataBytes e false evsPre = [] := by rw [dataBytes_eq_filter, hPreRd]; rfl
      have hEndRd' : dataBytes e false evsEnd = [] := dataBytes_filter_eq_empty_of_all_stack e evsEnd false hEndRd
      have hMidRd14 : dataBytes e false [mkEvent fc1 inst14] = [] := by simp [dataBytes, mkEvent, hda14]
      simp only [evs, dataBytes_append, hPreRd', hC1Rd, hMidRd14, hEndRd', hOv, List.nil_append, List.append_nil]
    · have hPreWr' : dataBytes e true evsPre = [] := dataBytes_filter_eq_empty_of_all_stack e evsPre true hPreWr
      have hEndWr' : dataBytes e true evsEnd = [] := by rw [dataBytes_eq_filter, hEndWr]; rfl
      have hMidWr14 : dataBytes e true [mkEvent fc1 inst14] = [] := by simp [dataBytes, mkEvent, hda14]
      simp only [evs, dataBytes_append, hPreWr', hC1Wr, hMidWr14, hEndWr', hOv, List.nil_append]
    · have hMidCalls14 : calls e [mkEvent fc1 inst14] = [] := by
        simp [calls, mkEvent, targetAt]
      simp only [evs, calls_append, hPreCalls, hC1Calls, hMidCalls14, hEndCalls, hOv, List.append_nil]
  · -- Non-overflow branch: `ComputeStartSlotAtEpoch.ref a.preset (u64At m a.epoch) = some slotVal`
    cases hRef : ComputeStartSlotAtEpoch.ref a.preset (u64At m a.epoch) with
    | none => exact absurd hRef hOv
    | some slotVal =>
      have hShZero : u64At s8.mem a.epoch >>> ComputeStartSlotAtEpoch.shiftLimit a.preset = 0 :=
        hShEq.mpr (by rw [hRef]; simp)
      have hC1Res' := hC1Res
      rw [hEpEq, hRef] at hC1Res'
      have hA0_0 : fc1.reg 10#5 = 0#64 := by
        apply BitVec.eq_of_toNat_eq; simpa [Status.OK] using hC1Res'.1
      have hNotBnez : ¬(fc1.reg 10#5 ≠ 0#64) := fun h => h hA0_0
      have hs9_val : s9 = cpuAdvance fc1 2 := by rw [hs9_def]; simp [hNotBnez]
      have hs9_pc : s9.pc = e.base + BitVec.ofNat 64 22 := by
        rw [hs9_val, cpuAdvance_pc, hfc1_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
      have hs9_2 : s9.reg 2#5 = e.cpu.reg 2#5 - 48#64 := by rw [hs9_val]; exact hfc1_2
      have hs9_pr : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s9.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
        intro r hr hne2; rw [hs9_val]; exact hfc1_pr r hr hne2
      have hs9_mem : s9.mem = fc1.mem := by rw [hs9_val, cpuAdvance_mem]
      have hfc1_state_saved : read64Mem fc1.mem (fc1.reg 2#5) = addr a.state := by
        rw [hfc1_2, ← hs8_2]; apply Eq.trans _ hs8_state_saved; apply read64Mem_congr; intro j hj
        apply hfc1_unch; intro hw; unfold Within at hw
        have ⟨hsub, _, _⟩ := bv_sub_stack48 (e.cpu.reg 2#5) hStackRAM hSpAl
        have hlt : (s8.reg 2#5 + BitVec.ofNat 64 j).toNat = (e.cpu.reg 2#5).toNat - 48 + j := by
          rw [hs8_2, BitVec.toNat_add, BitVec.toNat_ofNat, hsub, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hlt, hSlotNat] at hw; omega
      have hfc1_out_saved : read64Mem fc1.mem (fc1.reg 2#5 + 8#64) = addr a.out := by
        rw [hfc1_2, ← hs8_2]; apply Eq.trans _ hs8_out_saved; apply read64Mem_congr; intro j hj
        apply hfc1_unch; intro hw; unfold Within at hw
        have ⟨hsub, _, _⟩ := bv_sub_stack48 (e.cpu.reg 2#5) hStackRAM hSpAl
        have hlt : ((s8.reg 2#5 + 8#64) + BitVec.ofNat 64 j).toNat = (e.cpu.reg 2#5).toNat - 48 + 8 + j := by
          rw [hs8_2, BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, hsub,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        rw [hlt, hSlotNat] at hw; omega
      have hStackPermOff : ∀ off, off + 8 ≤ 48 →
          ∀ j < 8, e.canRead ((e.cpu.reg 2#5 - 48#64 + BitVec.ofNat 64 off) + BitVec.ofNat 64 j) 1 = true :=
        fun off hoff j hj => (hadm.stackPerm _ (within_stack48 hStackBound hStackRAM off hoff j hj)).1
      have ⟨hSp1Win0, hSp1Al0⟩ := stack_slot_win_align (e.cpu.reg 2#5) hStackRAM hSpAl hRW 0 (by omega) (by omega) (hStackPermOff 0 (by omega))
      have ⟨hSp1Win8, hSp1Al8⟩ := stack_slot_win_align (e.cpu.reg 2#5) hStackRAM hSpAl hRW 8 (by omega) (by omega) (hStackPermOff 8 (by omega))
      have hSpan0 : canReadSpan e.canRead (s9.reg 2#5) 8 = true := by
        rw [hs9_2]; apply canReadSpan_of 8; simpa using hStackPermOff 0 (by omega)
      have hSpan8 : canReadSpan e.canRead (s9.reg 2#5 + 8#64) 8 = true := by
        rw [hs9_2]; apply canReadSpan_of 8 (hStackPermOff 8 (by omega))
      have hC1Wr : dataBytes e true evsC1 = [] := by
        rw [dataBytes_eq_filter, hWrC1]
        dsimp only [a1]
        simp only [hShZero, ↓reduceIte]
        apply List.filter_eq_nil_iff.mpr; intro q hq
        simp only [List.mem_map, List.mem_range] at hq
        rcases hq with ⟨j, hj, rfl⟩
        simp [pubFilter, hSlotInStack j hj]
      obtain ⟨mf, f, evsTail, hTailWalk, hLenTail, hTailSp, hf_pc, hf_pr, hf_res, hf_unch,
          hTailRd, hTailWr, hTailCalls⟩ :=
        eval_fn_c2_tail e m a hadm hEnt hText hRW hPlaced0 hImgRead0 hStackBound hStackRAM hSpAl
          c2Base hi1 hi2 lo1 lo2 hC2Name hTarg2 hC2Props slotAddr hSlotNat hSlotAddrEq hFitSlot hAlSlot
          hSlotInStack hWithinSlotToStack hPermSlot hStackPermOff hSp1Win0 hSp1Al0 hSp1Win8 hSp1Al8
          mc1 fc1 hfc1_2 hfc1_pr hfc1_out_stack hfc1_code hfc1_ra_saved hfc1_state_saved hfc1_out_saved
          hfc1_c2_code m9 s9 hm8 hb9 hag9 hs9_r hda14 hs9_pc hs9_2 hs9_pr hs9_mem slotVal hRef hC1Res'.2.2
      let evs := evsPre ++ evsC1 ++ evsTail
      have hWalk : SailDWalk e.canRead 0 e.sail e.cpu mf f evs := by
        dsimp only [evs]
        rw [List.append_assoc]
        exact hdPre mf f _ (hdC1 mf f _ hTailWalk)
      refine ⟨mf, f, evs, hWalk, ?_, ?_, hf_pc, hf_pr, hf_res, ?_, ?_, hf_unch, ?_, ?_, ?_⟩
      · simp only [evs, List.length_append, hLenPre, hLenC1, a1, hShZero, ↓reduceIte, hLenTail]
        by_cases h1 : slotVal < u64At m (a.state + GetBlockRootAtSlot.beaconStateSlotOffset) <;>
          cases a.preset <;> simp [h1, C2Steps.off_c2_len]
        all_goals split <;> rfl
      · intro ev hev; simp only [evs, List.mem_append] at hev
        rcases hev with (hev | hev) | hev
        · exact hPreSp ev hev
        · exact hC1Sp ev hev
        · exact hTailSp ev hev
      · have hPreRd' : dataBytes e false evsPre = [] := by rw [dataBytes_eq_filter, hPreRd]; rfl
        simp only [evs, dataBytes_append, hPreRd', hC1Rd, hTailRd, List.nil_append, List.append_assoc]
        intro p hp
        simp only [List.mem_append, List.mem_filter, List.mem_map, List.mem_range] at hp
        rcases hp with ⟨⟨j, hj, rfl⟩, _⟩ | ⟨⟨j, hj, rfl⟩, _⟩ | htail
        · exact Or.inr (within_of_add hEnt.2.2.2.1 hj)
        · have hbounds : GetBlockRootAtSlot.beaconStateSlotOffset + 8 ≤ GetBlockRootAtSlot.beaconStateMinBytes a.preset := by
            cases a.preset <;> decide
          have hltS : a.state + GetBlockRootAtSlot.beaconStateSlotOffset < 2 ^ 64 := by
            have := hEnt.2.1; unfold Fits at this; omega
          rw [← addr_add_nat a.state _ hltS, BitVec.add_assoc, ← BitVec.ofNat_add]
          exact Or.inl (within_of_add hEnt.2.1 (by unfold GetBlockRootAtSlot.beaconStateSlotOffset at hbounds ⊢; omega))
        · split at htail
          · rename_i hwin
            simp only [List.mem_filter, List.mem_map, List.mem_range] at htail
            rcases htail with ⟨⟨j, hj, rfl⟩, _⟩
            have hidx_lt : slotVal % GetBlockRootAtSlot.slotsPerHistoricalRoot a.preset <
                GetBlockRootAtSlot.slotsPerHistoricalRoot a.preset :=
              Nat.mod_lt _ (by cases a.preset <;> decide)
            have hbounds : GetBlockRootAtSlot.beaconStateBlockRootsOffset +
                32 * GetBlockRootAtSlot.slotsPerHistoricalRoot a.preset ≤
                GetBlockRootAtSlot.beaconStateMinBytes a.preset := by cases a.preset <;> decide
            have hlt2 : a.state + (GetBlockRootAtSlot.beaconStateBlockRootsOffset +
                32 * (slotVal % GetBlockRootAtSlot.slotsPerHistoricalRoot a.preset)) < 2 ^ 64 := by
              have := hEnt.2.1; unfold Fits at this; omega
            rw [Nat.add_assoc a.state, ← addr_add_nat a.state _ hlt2, BitVec.add_assoc, ← BitVec.ofNat_add]
            exact Or.inl (within_of_add hEnt.2.1 (by unfold GetBlockRootAtSlot.beaconStateBlockRootsOffset at hbounds ⊢; omega))
          · simp at htail
      · have hPreWr' : dataBytes e true evsPre = [] := dataBytes_filter_eq_empty_of_all_stack e evsPre true hPreWr
        simp only [evs, dataBytes_append, hPreWr', hC1Wr, hTailWr, List.nil_append]
        intro p hp
        split at hp
        · simp only [List.mem_filter, List.mem_map, List.mem_range] at hp
          rcases hp with ⟨⟨j, hj, rfl⟩, _⟩
          exact within_of_add hEnt.2.2.2.2.2.1 hj
        · simp at hp
      · have hPreRd' : dataBytes e false evsPre = [] := by rw [dataBytes_eq_filter, hPreRd]; rfl
        simp only [evs, dataBytes_append, hPreRd', hC1Rd, hTailRd, List.nil_append, List.append_assoc]
      · have hPreWr' : dataBytes e true evsPre = [] := dataBytes_filter_eq_empty_of_all_stack e evsPre true hPreWr
        simp only [evs, dataBytes_append, hPreWr', hC1Wr, hTailWr, List.nil_append]
      · simp only [evs, calls_append, hPreCalls, hC1Calls, hTailCalls]; rfl

theorem equal : spec.Equal .riscv64 stepBound machine := by
  intro e m a hEnt hadm
  change Lantern.Proofs.RISCV64.Contract.Env at e
  rcases hadm with ⟨⟨⟨_, _⟩, hadmBase⟩, hCP⟩
  obtain ⟨ms, f, evs, hWalk, hLen, hStkLe, hf_pc, hf_pr, hf_res, hReads, hWrites,
    hf_unch, _, _, hCalls⟩ := eval_fn e m a hCP hadmBase hEnt
  have hExecEq : e.execRun = SailDWalk e.canRead 0 := hCP.2.2.2.2.2.2.1
  refine ⟨⟨⟨ms, f⟩, project e f evs, evs, by rw [hExecEq]; exact hWalk, rfl⟩, ?_⟩
  intro f' run' hexec'
  rcases hexec' with ⟨evs', hWalk', rfl⟩
  rw [hExecEq] at hWalk'
  obtain ⟨rfl, rfl, rfl⟩ := SailDWalk.unique hWalk' hWalk
  refine ⟨?_, ⟨hf_pc, hf_pr⟩⟩
  refine ⟨hf_res, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp; exact Or.inl (hWrites p hp)
  · intro p hp; exact Or.inl (hReads p hp)
  · intro p hnw _ hns; exact hf_unch p hnw hns
  · intro _ p hst; cases hst
  · intro _; rfl
  · intro c hc; dsimp only [project] at hc; rw [hCalls] at hc
    cases hRefC : ComputeStartSlotAtEpoch.ref a.preset (u64At m a.epoch) <;> rw [hRefC] at hc
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; simp [spec, GetBlockRoot.spec]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;> simp [spec, GetBlockRoot.spec]
  · simp only [project, stackUse, spec]
    apply foldl_max_le _ 0 48 (by omega)
    intro x hx; simp only [List.mem_map] at hx; rcases hx with ⟨ev, hev, rfl⟩; exact hStkLe ev hev
  · dsimp only [project]; rw [hLen]; dsimp only [stepBound]
    split
    · cases a.preset <;> decide
    · split
      · cases a.preset <;> decide
      · split
        · cases a.preset <;> omega
        · cases a.preset <;> decide
  · simp only [project]; trivial

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ he1 he2 hadm1 hadm2 hpub hmemPub hex1 hex2
  change Lantern.Proofs.RISCV64.Contract.Env at e₁ e₂
  rcases hadm1 with ⟨⟨_, hadm1_base⟩, hCP1⟩
  rcases hadm2 with ⟨⟨_, hadm2_base⟩, hCP2⟩
  obtain ⟨ms1, f1', evs1, hw1, hlen1, _, _, _, _, _, _, _, hreads1, hwrites1, hcalls1⟩ :=
    eval_fn e₁ m₁ a hCP1 hadm1_base he1
  obtain ⟨ms2, f2', evs2, hw2, hlen2, _, _, _, _, _, _, _, hreads2, hwrites2, hcalls2⟩ :=
    eval_fn e₂ m₂ a hCP2 hadm2_base he2
  rcases hex1 with ⟨evs1', hw1', rfl⟩
  rcases hex2 with ⟨evs2', hw2', rfl⟩
  have hExecEq1 : e₁.execRun = SailDWalk e₁.canRead 0 := hCP1.2.2.2.2.2.2.1
  have hExecEq2 : e₂.execRun = SailDWalk e₂.canRead 0 := hCP2.2.2.2.2.2.2.1
  rw [hExecEq1] at hw1'
  rw [hExecEq2] at hw2'
  obtain ⟨rfl, rfl, rfl⟩ := SailDWalk.unique hw1' hw1
  obtain ⟨rfl, rfl, rfl⟩ := SailDWalk.unique hw2' hw2
  have hepoch_eq : u64At m₁ a.epoch = u64At m₂ a.epoch := by
    unfold u64At
    suffices ∀ w off, off + w ≤ 8 → readLE m₁ (a.epoch + off) w = readLE m₂ (a.epoch + off) w by
      simpa using this 8 0 (by omega)
    intro w; induction w with
    | zero => intro _ _; rfl
    | succ w ih =>
      intro off hw; unfold readLE
      have hb : byteAt m₁ (a.epoch + off) = byteAt m₂ (a.epoch + off) := by
        have hwithin : Within a.epoch 8 (addr (a.epoch + off)) := by
          have hlt : a.epoch + off < 2 ^ 64 := by have := he1.2.2.2.1; unfold Fits at this; omega
          simp only [Within, addr, Lantern.Reference.addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; omega
        have hmem := hmemPub (addr (a.epoch + off)) (Or.inr hwithin) (fun h => False.elim h)
        simp only [byteAt, hmem]
      rw [hb, show a.epoch + off + 1 = a.epoch + (off + 1) from by omega, ih (off + 1) (by omega)]
  have hslot_eq : u64At m₁ (a.state + GetBlockRootAtSlot.beaconStateSlotOffset) =
      u64At m₂ (a.state + GetBlockRootAtSlot.beaconStateSlotOffset) := by
    unfold u64At
    suffices ∀ w off, off + w ≤ 8 →
        readLE m₁ (a.state + GetBlockRootAtSlot.beaconStateSlotOffset + off) w =
        readLE m₂ (a.state + GetBlockRootAtSlot.beaconStateSlotOffset + off) w by
      simpa using this 8 0 (by omega)
    intro w; induction w with
    | zero => intro _ _; rfl
    | succ w ih =>
      intro off hw; unfold readLE
      have hbounds : GetBlockRootAtSlot.beaconStateSlotOffset + 8 ≤
          GetBlockRootAtSlot.beaconStateMinBytes a.preset := by cases a.preset <;> decide
      have hb : byteAt m₁ (a.state + GetBlockRootAtSlot.beaconStateSlotOffset + off) =
          byteAt m₂ (a.state + GetBlockRootAtSlot.beaconStateSlotOffset + off) := by
        have hwithin : Within a.state (GetBlockRootAtSlot.beaconStateMinBytes a.preset)
            (addr (a.state + GetBlockRootAtSlot.beaconStateSlotOffset + off)) := by
          have hlt : a.state + GetBlockRootAtSlot.beaconStateSlotOffset + off < 2 ^ 64 := by
            have := he1.2.1; unfold Fits at this; omega
          simp only [Within, addr, Lantern.Reference.addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
          unfold GetBlockRootAtSlot.beaconStateSlotOffset at hbounds ⊢; omega
        have hmem := hmemPub (addr (a.state + GetBlockRootAtSlot.beaconStateSlotOffset + off)) (Or.inl hwithin) (fun h => False.elim h)
        simp only [byteAt, hmem]
      rw [hb, show a.state + GetBlockRootAtSlot.beaconStateSlotOffset + off + 1 =
        a.state + GetBlockRootAtSlot.beaconStateSlotOffset + (off + 1) from by omega, ih (off + 1) (by omega)]
  rcases hpub with ⟨hbase, htext, _, hbound, _, _, hsp, _⟩
  have hsp' : e₁.cpu.reg 2#5 = e₂.cpu.reg 2#5 := hsp
  have hpub_eq : ∀ p, pubFilter e₁ p = pubFilter e₂ p := fun p => by
    simp only [pubFilter, stack, hbound, image, hbase, htext]
    rw [show e₁.cpu.reg 2 = e₂.cpu.reg 2 from hsp']
  have hf : ∀ (l : List Addr), l.filter (pubFilter e₁) = l.filter (pubFilter e₂) := fun l =>
    List.filter_congr (fun p _ => hpub_eq p)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [project, hreads1, hreads2, hepoch_eq, hslot_eq]
    cases hRef : ComputeStartSlotAtEpoch.ref a.preset (u64At m₂ a.epoch) with
    | none => exact hf _
    | some slotVal =>
      by_cases hwin : slotVal < u64At m₂ (a.state + GetBlockRootAtSlot.beaconStateSlotOffset) ∧
          u64At m₂ (a.state + GetBlockRootAtSlot.beaconStateSlotOffset) - slotVal ≤
            GetBlockRootAtSlot.slotsPerHistoricalRoot a.preset <;>
        simp only [hwin, ↓reduceIte, hf]
  · simp only [project, hwrites1, hwrites2, hepoch_eq, hslot_eq]
    cases hRef : ComputeStartSlotAtEpoch.ref a.preset (u64At m₂ a.epoch) with
    | none => rfl
    | some slotVal =>
      by_cases hwin : slotVal < u64At m₂ (a.state + GetBlockRootAtSlot.beaconStateSlotOffset) ∧
          u64At m₂ (a.state + GetBlockRootAtSlot.beaconStateSlotOffset) - slotVal ≤
            GetBlockRootAtSlot.slotsPerHistoricalRoot a.preset <;>
        simp only [hwin, ↓reduceIte, hf]
  · simp only [project, hcalls1, hcalls2, hepoch_eq]
  · rfl
  · simp only [project, hlen1, hlen2, hepoch_eq, hslot_eq]

section Witness

private def fillZeros (acc : Std.ExtHashMap Nat (BitVec 8)) (base : Nat) :
    Nat → Std.ExtHashMap Nat (BitVec 8)
  | 0 => acc
  | n + 1 => (fillZeros acc base n).insert (base + n) 0#8

private theorem fillZeros_get? (acc : Std.ExtHashMap Nat (BitVec 8)) (base n k : Nat)
    (hk : base ≤ k ∧ k < base + n) :
    (fillZeros acc base n).get? k = some 0#8 := by
  induction n with
  | zero => omega
  | succ n' ih =>
    simp only [fillZeros, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert]
    by_cases heq : base + n' = k
    · simp [heq]
    · simp [heq]; exact ih (by omega)

private def fillBytes (acc : Std.ExtHashMap Nat (BitVec 8)) (base : Nat) :
    List (BitVec 8) → Std.ExtHashMap Nat (BitVec 8)
  | [] => acc
  | b :: rest => (fillBytes acc (base + 1) rest).insert base b

private theorem fillBytes_get?_hit (acc : Std.ExtHashMap Nat (BitVec 8)) (base : Nat)
    (bs : List (BitVec 8)) (i : Nat) (hi : i < bs.length) :
    (fillBytes acc base bs).get? (base + i) = some (bs[i]'hi) := by
  induction bs generalizing base i with
  | nil => simp at hi
  | cons b rest ih =>
    cases i with
    | zero => simp [fillBytes, Std.ExtHashMap.get?_eq_getElem?]
    | succ i' =>
      simp only [fillBytes, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert]
      have hne : ¬(base = base + (i' + 1)) := by omega
      simp only [beq_iff_eq, hne, ↓reduceIte]
      have hlen : i' < rest.length := by simp at hi; omega
      have ih' := ih (base + 1) i' hlen
      rw [show base + 1 + i' = base + (i' + 1) by omega] at ih'
      simpa [Std.ExtHashMap.get?_eq_getElem?] using ih'

private theorem fillBytes_get?_miss (acc : Std.ExtHashMap Nat (BitVec 8)) (base : Nat)
    (bs : List (BitVec 8)) (k : Nat) (hk : k < base ∨ base + bs.length ≤ k) :
    (fillBytes acc base bs).get? k = acc.get? k := by
  induction bs generalizing base with
  | nil => rfl
  | cons b rest ih =>
    simp only [fillBytes, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert]
    have hne : ¬(base = k) := by simp at hk; omega
    simp only [beq_iff_eq, hne, ↓reduceIte]
    have hk' : k < base + 1 ∨ base + 1 + rest.length ≤ k := by simp at hk; omega
    simpa [Std.ExtHashMap.get?_eq_getElem?] using ih (base + 1) hk'

private def nvHi1 : BitVec 20 := 0#20
private def nvLo1 : BitVec 12 := 0x0f4#12
private def nvHi2 : BitVec 20 := 0#20
private def nvLo2 : BitVec 12 := 0x1e4#12

private def nvCallerBytes : List (BitVec 8) :=
  List.ofFn (fun i : Fin 42 => linkedByte nvHi1 nvLo1 nvHi2 nvLo2 i.1)

private def nvC1Bytes : List (BitVec 8) :=
  List.ofFn (fun i : Fin 20 => Lantern.Proofs.RISCV64.lantern_compute_start_slot_at_epoch.linkedByte .minimal i.1)

private def nvC2Bytes : List (BitVec 8) :=
  List.ofFn (fun i : Fin 74 => Lantern.RISCV64.lantern_get_block_root_at_slot.rawByte .minimal i.1)

private def nvBase : Addr := 0x80000000#64
private def nvC1Base : Addr := 0x80000100#64
private def nvC2Base : Addr := 0x80000200#64
private def nvSp : Addr := 0x90000000#64
private def nvRa : Addr := 0x80001000#64
private def nvArgs : Args := ⟨.minimal, 0x81000000, 0x82000000, 0x83000000⟩

private def nvMem : Lantern.Reference.Memory := fun p =>
  if 0x80000000 ≤ p.toNat ∧ p.toNat < 0x80000000 + 42 then
    linkedByte nvHi1 nvLo1 nvHi2 nvLo2 (p.toNat - 0x80000000)
  else if 0x80000100 ≤ p.toNat ∧ p.toNat < 0x80000100 + 20 then
    Lantern.Proofs.RISCV64.lantern_compute_start_slot_at_epoch.linkedByte .minimal (p.toNat - 0x80000100)
  else if 0x80000200 ≤ p.toNat ∧ p.toNat < 0x80000200 + 74 then
    Lantern.RISCV64.lantern_get_block_root_at_slot.rawByte .minimal (p.toNat - 0x80000200)
  else
    0#8

private def nvSailMem : Std.ExtHashMap Nat (BitVec 8) :=
  fillBytes (fillBytes (fillBytes (fillZeros ∅ 0x80000000 0x80000000) 0x80000000 nvCallerBytes)
    0x80000100 nvC1Bytes) 0x80000200 nvC2Bytes

private def nvCpu : CPU :=
  { pc := nvBase
    regs := fun r =>
      if r = 1#5 then nvRa
      else if r = 2#5 then nvSp
      else if r = 10#5 then addr nvArgs.state
      else if r = 11#5 then addr nvArgs.epoch
      else if r = 12#5 then addr nvArgs.out
      else 0#64
    mem := nvMem }

private def nvSail : SailMachine :=
  scalarStateInit nvCpu.pc nvCpu.reg nvSailMem

private theorem nvSail_board : ScalarBoard nvSail :=
  scalarStateInit_board nvCpu.pc nvCpu.reg nvSailMem

private theorem nvSail_view : StateAgrees (fun a n => decide (RAMWindow a n)) nvSail nvCpu := by
  refine ⟨scalarStateInit_regsAgree nvCpu nvSailMem, ?_⟩
  intro p hp
  have hwin : RAMWindow p 1 := of_decide_eq_true hp
  change nvSailMem.get? p.toNat = some (nvMem p)
  dsimp only [nvSailMem]
  have hL2 : nvC2Bytes.length = 74 := by simp [nvC2Bytes]
  have hL1 : nvC1Bytes.length = 20 := by simp [nvC1Bytes]
  have hL0 : nvCallerBytes.length = 42 := by simp [nvCallerBytes]
  let acc0 := fillZeros ∅ 0x80000000 0x80000000
  let acc1 := fillBytes acc0 0x80000000 nvCallerBytes
  let acc2 := fillBytes acc1 0x80000100 nvC1Bytes
  by_cases hc2 : 0x80000200 ≤ p.toNat ∧ p.toNat < 0x80000200 + 74
  · have hlen : p.toNat - 0x80000200 < nvC2Bytes.length := by rw [hL2]; omega
    have hhit := fillBytes_get?_hit acc2 0x80000200 nvC2Bytes (p.toNat - 0x80000200) hlen
    rw [show 0x80000200 + (p.toNat - 0x80000200) = p.toNat by omega] at hhit
    change (fillBytes acc2 0x80000200 nvC2Bytes).get? p.toNat = some (nvMem p)
    rw [hhit]
    dsimp only [nvMem]
    have hnc0 : ¬(0x80000000 ≤ p.toNat ∧ p.toNat < 0x80000000 + 42) := by omega
    have hnc1 : ¬(0x80000100 ≤ p.toNat ∧ p.toNat < 0x80000100 + 20) := by omega
    simp only [hnc0, hnc1, hc2, and_self, ↓reduceIte, nvC2Bytes, List.getElem_ofFn]
  · have hmiss2 := fillBytes_get?_miss acc2 0x80000200 nvC2Bytes p.toNat (by rw [hL2]; omega)
    change (fillBytes acc2 0x80000200 nvC2Bytes).get? p.toNat = some (nvMem p)
    rw [hmiss2]
    by_cases hc1 : 0x80000100 ≤ p.toNat ∧ p.toNat < 0x80000100 + 20
    · have hlen : p.toNat - 0x80000100 < nvC1Bytes.length := by rw [hL1]; omega
      have hhit := fillBytes_get?_hit acc1 0x80000100 nvC1Bytes (p.toNat - 0x80000100) hlen
      rw [show 0x80000100 + (p.toNat - 0x80000100) = p.toNat by omega] at hhit
      change (fillBytes acc1 0x80000100 nvC1Bytes).get? p.toNat = some (nvMem p)
      rw [hhit]
      dsimp only [nvMem]
      have hnc0 : ¬(0x80000000 ≤ p.toNat ∧ p.toNat < 0x80000000 + 42) := by omega
      simp only [hnc0, hc1, and_self, ↓reduceIte, nvC1Bytes, List.getElem_ofFn]
    · have hmiss1 := fillBytes_get?_miss acc1 0x80000100 nvC1Bytes p.toNat (by rw [hL1]; omega)
      change (fillBytes acc1 0x80000100 nvC1Bytes).get? p.toNat = some (nvMem p)
      rw [hmiss1]
      by_cases hc0 : 0x80000000 ≤ p.toNat ∧ p.toNat < 0x80000000 + 42
      · have hlen : p.toNat - 0x80000000 < nvCallerBytes.length := by rw [hL0]; omega
        have hhit := fillBytes_get?_hit acc0 0x80000000 nvCallerBytes (p.toNat - 0x80000000) hlen
        rw [show 0x80000000 + (p.toNat - 0x80000000) = p.toNat by omega] at hhit
        change (fillBytes acc0 0x80000000 nvCallerBytes).get? p.toNat = some (nvMem p)
        rw [hhit]
        dsimp only [nvMem]
        simp only [hc0, and_self, ↓reduceIte, nvCallerBytes, List.getElem_ofFn]
      · have hmiss0 := fillBytes_get?_miss acc0 0x80000000 nvCallerBytes p.toNat (by rw [hL0]; have := hwin.1; right; omega)
        change (fillBytes acc0 0x80000000 nvCallerBytes).get? p.toNat = some (nvMem p)
        rw [hmiss0]
        change acc0.get? p.toNat = some (nvMem p)
        rw [fillZeros_get? ∅ 0x80000000 0x80000000 p.toNat ⟨hwin.1, by have := hwin.2; omega⟩]
        simp [nvMem, hc0, hc1, hc2]

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  have hnvBase : nvBase.toNat = 0x80000000 := rfl
  have hnvC1Base : nvC1Base.toNat = 0x80000100 := rfl
  have hnvC2Base : nvC2Base.toNat = 0x80000200 := rfl
  have hnvSp : nvSp.toNat = 0x90000000 := rfl
  have hnvReg2 : nvCpu.reg 2 = nvSp := rfl
  have hBytesLen : bytes0.size = 42 := rfl
  have hC1BytesLen : (Lantern.Proofs.RISCV64.lantern_compute_start_slot_at_epoch.presetBytes .minimal).size = 20 := by decide
  have hC2TextLen : Lantern.RISCV64.lantern_get_block_root_at_slot.fetchTextBytes .minimal = 76 := rfl
  let canWritePred : Addr → Nat → Bool := fun a n =>
    decide (RAMWindow a n ∧ ∀ k < n, ¬Within nvBase.toNat 44 (a + BitVec.ofNat 64 k) ∧
      ¬Within nvC1Base.toNat 20 (a + BitVec.ofNat 64 k) ∧
      ¬Within nvC2Base.toNat 76 (a + BitVec.ofNat 64 k))
  let e : Env :=
    { sail := nvSail
      cpu := nvCpu
      base := nvBase
      textBytes := bytes0.size
      entryOffset := 0
      bound := 48
      calleeName := fun a =>
        if a = nvC1Base then "lantern_compute_start_slot_at_epoch"
        else if a = nvC2Base then "lantern_get_block_root_at_slot"
        else ""
      view := StateAgrees (fun a n => decide (RAMWindow a n)) nvSail nvCpu
      board := ScalarBoard nvSail
      placed := RAMWindow nvBase fetchTextBytes ∧ nvBase.toNat % 4 = 0 ∧
        decide (RAMWindow (nvBase + 42#64) 1) = true ∧
        decide (RAMWindow (nvBase + 43#64) 1) = true ∧
        ∀ i < bytes0.size, nvCpu.mem (nvBase + BitVec.ofNat 64 i) = linkedByte nvHi1 nvLo1 nvHi2 nvLo2 i
      imageRead := ∀ p, Within nvBase.toNat bytes0.size p → decide (RAMWindow p 1) = true
      canRead := fun a n => decide (RAMWindow a n)
      canWrite := canWritePred
      execRun := SailDWalk (fun a n => decide (RAMWindow a n)) 0 }
  have hentry : spec.entry nvMem nvArgs := by
    change GetBlockRoot.entry nvMem nvArgs
    unfold GetBlockRoot.entry Fits Apart nvArgs GetBlockRootAtSlot.beaconStateMinBytes
    decide
  have hCP : HasCalleePreset e .minimal := by
    refine ⟨rfl, rfl, rfl, rfl, rfl, fun _ h => of_decide_eq_true h, rfl, rfl,
      nvC1Base, nvC2Base, nvHi1, nvHi2, nvLo1, nvLo2,
      by simp [e, nvC1Base], by decide,
      by simp [e, nvC1Base, nvC2Base], by decide,
      rfl,
      ⟨⟨none, .minimal, some .phase0, 1⟩, by decide, rfl⟩,
      by rw [hC1BytesLen]; unfold RAMWindow; rw [hnvC1Base]; omega,
      by decide,
      fun i hi => by
        have hi' : i < 20 := by simpa [hC1BytesLen] using hi
        change nvMem (nvC1Base + BitVec.ofNat 64 i) =
          Lantern.Proofs.RISCV64.lantern_compute_start_slot_at_epoch.linkedByte .minimal i
        have hnat : (nvC1Base + BitVec.ofNat 64 i).toNat = 0x80000100 + i := by simp [nvC1Base]; omega
        have hnc0 : ¬(0x80000000 ≤ 0x80000100 + i ∧ 0x80000100 + i < 0x80000000 + 42) := by omega
        have hc1 : 0x80000100 ≤ 0x80000100 + i ∧ 0x80000100 + i < 0x80000100 + 20 := by omega
        dsimp only [nvMem]; rw [hnat]; simp [hnc0, hc1],
      fun p hp => by
        rw [hC1BytesLen] at hp; unfold Within at hp; rw [hnvC1Base] at hp
        refine ⟨decide_eq_true (by unfold RAMWindow; omega), ?_, ?_, ?_⟩
        · simp only [e, stack, hnvReg2]; rw [hnvSp]; omega
        · simp only [e, image, Within, hBytesLen]; rw [hnvBase]; omega
        · simp only [e, canWritePred, decide_eq_true_eq]
          intro ⟨_, h⟩; have h0 := h 0 (by omega); simp only [BitVec.add_zero] at h0
          apply h0.2.1; unfold Within; rw [hnvC1Base]; exact hp,
      ⟨by unfold RAMWindow; rw [hnvC2Base, hC2TextLen]; omega, by decide, fun i hi => by
        have hi' : i < 74 := hi
        change nvMem (nvC2Base + BitVec.ofNat 64 i) =
          Lantern.RISCV64.lantern_get_block_root_at_slot.rawByte .minimal i
        have hnat : (nvC2Base + BitVec.ofNat 64 i).toNat = 0x80000200 + i := by simp [nvC2Base]; omega
        have hnc0 : ¬(0x80000000 ≤ 0x80000200 + i ∧ 0x80000200 + i < 0x80000000 + 42) := by omega
        have hnc1 : ¬(0x80000100 ≤ 0x80000200 + i ∧ 0x80000200 + i < 0x80000100 + 20) := by omega
        have hc2 : 0x80000200 ≤ 0x80000200 + i ∧ 0x80000200 + i < 0x80000200 + 74 := by omega
        dsimp only [nvMem]; rw [hnat]; simp [hnc0, hnc1, hc2]⟩,
      fun p hp => by
        rw [hC2TextLen] at hp; unfold Within at hp; rw [hnvC2Base] at hp
        refine ⟨decide_eq_true (by unfold RAMWindow; omega), ?_, ?_, ?_⟩
        · simp only [e, stack, hnvReg2]; rw [hnvSp]; omega
        · simp only [e, image, Within, hBytesLen]; rw [hnvBase]; omega
        · simp only [e, canWritePred, decide_eq_true_eq]
          intro ⟨_, h⟩; have h0 := h 0 (by omega); simp only [BitVec.add_zero] at h0
          apply h0.2.2; unfold Within; rw [hnvC2Base]; exact hp⟩
  refine ⟨e, nvMem, nvArgs, hentry, ⟨⟨⟨.minimal, hCP⟩, ?_⟩, hCP⟩⟩
  refine ⟨nvSail_board, nvSail_view,
    ⟨by unfold RAMWindow fetchTextBytes; rw [hnvBase]; omega, by decide,
     by decide, by decide, ?_⟩,
    ?_, fun _ => rfl, by simp [e, nvCpu, nvBase], by decide, ?_, ?_, by decide, rfl, ?_,
    by decide, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have hi' : i < 42 := by simpa [hBytesLen] using hi
    change nvMem (nvBase + BitVec.ofNat 64 i) = linkedByte nvHi1 nvLo1 nvHi2 nvLo2 i
    have hnat : (nvBase + BitVec.ofNat 64 i).toNat = 0x80000000 + i := by simp [nvBase]; omega
    have hk : 0x80000000 ≤ 0x80000000 + i ∧ 0x80000000 + i < 0x80000000 + 42 := by omega
    dsimp only [nvMem]; rw [hnat]; simp [hk]
  · intro p hp; simp only [Within, hBytesLen] at hp; rw [hnvBase] at hp
    exact decide_eq_true (by unfold RAMWindow; omega)
  · intro i hi; simp [argsList] at hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> rfl
  · intro x hx; simp [argsList, nvArgs] at hx
    rcases hx with rfl | rfl | rfl <;> omega
  · simp only [spec, GetBlockRoot.spec, stackBytes]
    change 0x80000000 + 48 ≤ (nvCpu.reg 2).toNat ∧ (nvCpu.reg 2).toNat ≤ 0x100000000
    rw [hnvReg2, hnvSp]; omega
  · intro p hst
    simp only [e, stack, hnvReg2, nvArgs, spec, GetBlockRoot.spec, GetBlockRoot.readable, GetBlockRoot.writable,
      Within, image, hBytesLen, GetBlockRootAtSlot.beaconStateMinBytes] at hst ⊢
    rw [hnvBase]; refine ⟨by omega, by omega, by omega⟩
  · intro p hw
    simp only [spec, GetBlockRoot.spec, GetBlockRoot.writable, Within, nvArgs, image, e, hBytesLen] at hw ⊢
    rw [hnvBase]; omega
  · intro p hst
    simp only [e, stack, hnvReg2] at hst; rw [hnvSp] at hst
    refine ⟨decide_eq_true (by unfold RAMWindow; omega), ?_⟩
    simp only [e, canWritePred, decide_eq_true_eq]
    refine ⟨by unfold RAMWindow; omega, ?_⟩
    intro k hk; unfold Within
    have hpk : (p + BitVec.ofNat 64 k).toNat = p.toNat + k := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hpk, hnvBase, hnvC1Base, hnvC2Base]; omega
  · intro p hr
    simp only [spec, GetBlockRoot.spec, GetBlockRoot.readable, Within, nvArgs, GetBlockRootAtSlot.beaconStateMinBytes] at hr
    exact decide_eq_true (by unfold RAMWindow; omega)
  · intro p hw
    simp only [spec, GetBlockRoot.spec, GetBlockRoot.writable, Within, nvArgs] at hw
    refine ⟨decide_eq_true (by unfold RAMWindow; omega), ?_⟩
    simp only [e, canWritePred, decide_eq_true_eq]
    refine ⟨by unfold RAMWindow; omega, ?_⟩
    intro k hk; unfold Within
    have hpk : (p + BitVec.ofNat 64 k).toNat = p.toNat + k := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hpk, hnvBase, hnvC1Base, hnvC2Base]; omega

end Witness

end Lantern.Proofs.RISCV64.lantern_get_block_root

namespace Lantern.RISCV64.lantern_get_block_root

abbrev machine := Lantern.Proofs.RISCV64.lantern_get_block_root.machine
abbrev stepBound := Lantern.Proofs.RISCV64.lantern_get_block_root.stepBound

theorem equal : Lantern.Reference.GetBlockRoot.spec.Equal .riscv64 stepBound machine :=
  Lantern.Proofs.RISCV64.lantern_get_block_root.equal

theorem publicTrace : Lantern.Reference.GetBlockRoot.spec.PublicTrace machine :=
  Lantern.Proofs.RISCV64.lantern_get_block_root.publicTrace

theorem nonVacuity : ∃ e m a,
    Lantern.Reference.GetBlockRoot.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.RISCV64.lantern_get_block_root.nonVacuity

end Lantern.RISCV64.lantern_get_block_root

end
