import LanternReference.HasFlag
import LanternModels.RISCV64
import LanternModels.RISCV64.lantern_has_flagImage
import LanternProofs.RISCV64.Contract
import LanternProofs.RISCV64.Helpers
import LanternProofs.RISCV64.SailDataHelpers

/-!
Formal verification of `lantern_has_flag` on RISC-V (`RV64GC`, LP64D) across forks
`altair`..`gloas` and presets `mainnet`/`minimal` over the pinned `LeanRV64D` Sail model,
covering all 7 guarantee groups of `ARCHITECTURE.md` section 8.

Built-code instructions (`bytes0`, 18 bytes):
- `0x00` (4B): `0x00054683` — `lbu a3, 0(a0)`
- `0x04` (2B): `0x6198`     — `c.ld a4, 0(a1)`
- `0x06` (4B): `0x00e6d6b3` — `srl a3, a3, a4`
- `0x0a` (2B): `0x8a85`     — `c.andi a3, 1`
- `0x0c` (2B): `0xe214`     — `c.sd a3, 0(a2)`
- `0x0e` (2B): `0x4501`     — `c.li a0, 0`
- `0x10` (2B): `0x8082`     — `c.jr ra`
-/
noncomputable section

namespace Lantern.RISCV64.lantern_has_flag

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models.RISCV64
open Lantern.Models.RISCV64.lantern_has_flag
open Lantern.Reference
open Lantern.Reference.HasFlag
open Lantern.Contract
open Lantern.Proofs.RISCV64
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.SailData.Mem

abbrev spec := Lantern.Reference.HasFlag.spec

abbrev argsList := Lantern.Reference.HasFlag.argsList

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 7

private theorem bytes0_size : bytes0.size = 18 := by decide

def linkedByte (i : Nat) : BitVec 8 :=
  BitVec.ofNat 8 bytes0[i]!.toNat

private theorem linkedByte_val_0  : linkedByte 0  = 0x83#8 := by decide
private theorem linkedByte_val_1  : linkedByte 1  = 0x46#8 := by decide
private theorem linkedByte_val_2  : linkedByte 2  = 0x05#8 := by decide
private theorem linkedByte_val_3  : linkedByte 3  = 0x00#8 := by decide
private theorem linkedByte_val_4  : linkedByte 4  = 0x98#8 := by decide
private theorem linkedByte_val_5  : linkedByte 5  = 0x61#8 := by decide
private theorem linkedByte_val_6  : linkedByte 6  = 0xb3#8 := by decide
private theorem linkedByte_val_7  : linkedByte 7  = 0xd6#8 := by decide
private theorem linkedByte_val_8  : linkedByte 8  = 0xe6#8 := by decide
private theorem linkedByte_val_9  : linkedByte 9  = 0x00#8 := by decide
private theorem linkedByte_val_10 : linkedByte 10 = 0x85#8 := by decide
private theorem linkedByte_val_11 : linkedByte 11 = 0x8a#8 := by decide
private theorem linkedByte_val_12 : linkedByte 12 = 0x14#8 := by decide
private theorem linkedByte_val_13 : linkedByte 13 = 0xe2#8 := by decide
private theorem linkedByte_val_14 : linkedByte 14 = 0x01#8 := by decide
private theorem linkedByte_val_15 : linkedByte 15 = 0x45#8 := by decide
private theorem linkedByte_val_16 : linkedByte 16 = 0x82#8 := by decide
private theorem linkedByte_val_17 : linkedByte 17 = 0x80#8 := by decide

private abbrev i0 : instruction := .Make_instruction_L (.LOAD (0#12, .Regidx 10#5, .Regidx 13#5, true, 1))
private abbrev i1 : instruction := .Make_instruction_C (.C_LD (0#5, .Cregidx 3#3, .Cregidx 6#3))
private abbrev i2 : instruction := .Make_instruction_R (.RTYPE (.Regidx 14#5, .Regidx 13#5, .Regidx 13#5, .SRL))
private abbrev i3 : instruction := .Make_instruction_C (.C_ANDI (1#6, .Cregidx 5#3))
private abbrev i4 : instruction := .Make_instruction_C (.C_SD (0#5, .Cregidx 4#3, .Cregidx 5#3))
private abbrev i5 : instruction := .Make_instruction_C (.C_LI (0#6, .Regidx 10#5))
private abbrev i6 : instruction := .Make_instruction_C (.C_JR (.Regidx 1#5))

abbrev Board (_base : Addr) (m : SailMachine) : Prop :=
  ScalarBoard m

def Loaded (base : Addr) (s : CPU) : Prop :=
  RAMWindow base (bytes0.size + 2) ∧ base.toNat % 4 = 0 ∧
  ∀ i < bytes0.size, s.mem (base + BitVec.ofNat 64 i) = linkedByte i

def instRet (ins : instruction) : Bool :=
  isRetIns ins

def dataAccessesAt (s : CPU) : instruction → List DataAccess
  | .Make_instruction_L (.LOAD (0#12, .Regidx 10#5, .Regidx 13#5, true, 1)) =>
      [⟨false, s.reg 10#5, 1⟩]
  | .Make_instruction_C (.C_LD (0#5, .Cregidx 3#3, .Cregidx 6#3)) =>
      [⟨false, s.reg 11#5, 8⟩]
  | .Make_instruction_C (.C_SD (0#5, .Cregidx 4#3, .Cregidx 5#3)) =>
      [⟨true, s.reg 12#5, 8⟩]
  | _ => []

def cpuStep (s : CPU) : instruction → CPU
  | .Make_instruction_L (.LOAD (0#12, .Regidx 10#5, .Regidx 13#5, true, 1)) =>
      writeRegCpu (cpuAdvance s 4) 13#5 ((s.mem (s.reg 10#5)).zeroExtend 64)
  | .Make_instruction_C (.C_LD (0#5, .Cregidx 3#3, .Cregidx 6#3)) =>
      writeRegCpu (cpuAdvance s 2) 14#5 (read64Mem s.mem (s.reg 11#5))
  | .Make_instruction_R (.RTYPE (.Regidx 14#5, .Regidx 13#5, .Regidx 13#5, .SRL)) =>
      writeRegCpu (cpuAdvance s 4) 13#5 (s.reg 13#5 >>> ((s.reg 14#5).setWidth 6).toNat)
  | .Make_instruction_C (.C_ANDI (1#6, .Cregidx 5#3)) =>
      writeRegCpu (cpuAdvance s 2) 13#5 (s.reg 13#5 &&& 1#64)
  | .Make_instruction_C (.C_SD (0#5, .Cregidx 4#3, .Cregidx 5#3)) =>
      { cpuAdvance s 2 with mem := store64Mem s.mem (s.reg 12#5) (s.reg 13#5) }
  | .Make_instruction_C (.C_LI (0#6, .Regidx 10#5)) =>
      writeRegCpu (cpuAdvance s 2) 10#5 0#64
  | .Make_instruction_C (.C_JR (.Regidx 1#5)) =>
      { s with pc := s.reg 1#5 }
  | _ => s

private theorem writeRegCpu_pc (s : CPU) (r : Reg) (v : Addr) : (writeRegCpu s r v).pc = s.pc := by
  by_cases h : r = 0#5 <;> simp [writeRegCpu, h]

private theorem cpuStep_i0 (s : CPU) :
    cpuStep s i0 = writeRegCpu (cpuAdvance s 4) 13#5 ((s.mem (s.reg 10#5)).zeroExtend 64) := rfl
private theorem cpuStep_i1 (s : CPU) :
    cpuStep s i1 = writeRegCpu (cpuAdvance s 2) 14#5 (read64Mem s.mem (s.reg 11#5)) := rfl
private theorem cpuStep_i2 (s : CPU) :
    cpuStep s i2 = writeRegCpu (cpuAdvance s 4) 13#5 (s.reg 13#5 >>> ((s.reg 14#5).setWidth 6).toNat) := rfl
private theorem cpuStep_i3 (s : CPU) :
    cpuStep s i3 = writeRegCpu (cpuAdvance s 2) 13#5 (s.reg 13#5 &&& 1#64) := rfl
private theorem cpuStep_i4 (s : CPU) :
    cpuStep s i4 = { cpuAdvance s 2 with mem := store64Mem s.mem (s.reg 12#5) (s.reg 13#5) } := rfl
private theorem cpuStep_i4_reg (s : CPU) (r : Reg) : (cpuStep s i4).reg r = s.reg r := rfl
private theorem cpuStep_i5 (s : CPU) :
    cpuStep s i5 = writeRegCpu (cpuAdvance s 2) 10#5 0#64 := rfl
private theorem cpuStep_i6 (s : CPU) :
    cpuStep s i6 = { s with pc := s.reg 1#5 } := rfl

abbrev SailWalk := GenericSailWalk instRet dataAccessesAt cpuStep

private theorem SailWalk.unique {canRead : Addr → Nat → Bool}
    {m m₁' m₂' : SailMachine} {s s₁' s₂' : CPU} {evs₁ evs₂ : List Event}
    (w₁ : SailWalk canRead m s m₁' s₁' evs₁)
    (w₂ : SailWalk canRead m s m₂' s₂' evs₂) :
    m₁' = m₂' ∧ s₁' = s₂' ∧ evs₁ = evs₂ :=
  GenericSailWalk.unique w₁ w₂

def fixEnv (e : Env) : Prop :=
  e.textBytes = bytes0.size ∧
  e.entryOffset = 0 ∧
  e.view = StateAgrees e.canRead e.sail e.cpu ∧
  e.board = Board e.base e.sail ∧
  e.placed = Loaded e.base e.cpu ∧
  e.imageRead = (∀ p, Within e.base.toNat (bytes0.size + 2) p → e.canRead p 1 = true) ∧
  (∀ a, e.canRead a 1 = true → RAMWindow a 1) ∧
  e.execRun = SailWalk e.canRead

def machine : Lantern.Contract.Machine Args :=
  Lantern.Proofs.RISCV64.Contract.machine spec argsList fixEnv

/-! ## Concrete Decode Lemmas -/

private theorem run_currentlyEnabled_pause (s : SailMachine) :
    (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
  simp [currentlyEnabled, hartSupports]

private theorem run_decode_register (word : BitVec 5) (s : SailMachine) :
    (encdec_reg_backwards word).run s = .ok (.Regidx (Sail.BitVec.extractLsb word 4 0)) s := rfl

private theorem decode_zero_reg : zreg = .Regidx 0#5 := rfl
private theorem decode_reg_bne (r q : BitVec 5) : ((.Regidx r : regidx) != .Regidx q) = (r != q) := rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec0 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode 0x00054683#32).run s = .ok i0 s := by
  unfold ext_decode encdec_backwards i0
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure,
    run_currentlyEnabled_pause, run_zicfilp_off s b.bare,
    run_decode_register, Sail.BitVec.extractLsb, BitVec.extractLsb,
    ite_false, ite_true]
  congr

private theorem dec1 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x6198#16).run s = .ok i1 s := by
  unfold ext_decode_compressed encdec_compressed_backwards i1
  simp (config := {decide := true}) [run_andM, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare, encdec_creg_backwards]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec2 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode 0x00e6d6b3#32).run s = .ok i2 s := by
  unfold ext_decode encdec_backwards i2
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure,
    run_currentlyEnabled_pause, run_zicfilp_off s b.bare,
    run_decode_register, Sail.BitVec.extractLsb, BitVec.extractLsb,
    ite_false, ite_true]
  congr

private theorem dec3 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x8a85#16).run s = .ok i3 s := by
  unfold ext_decode_compressed encdec_compressed_backwards i3
  simp (config := {decide := true}) [run_andM, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare, encdec_creg_backwards]

private theorem dec4 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0xe214#16).run s = .ok i4 s := by
  unfold ext_decode_compressed encdec_compressed_backwards i4
  simp (config := {decide := true}) [run_andM, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare, encdec_creg_backwards]

private theorem dec5 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x4501#16).run s = .ok i5 s := by
  unfold ext_decode_compressed encdec_compressed_backwards i5
  simp (config := {decide := true}) [run_andM, run_decode_register, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec6 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x8082#16).run s = .ok i6 s := by
  unfold ext_decode_compressed encdec_compressed_backwards i6
  simp (config := {decide := true}) [run_andM, run_decode_register, decode_zero_reg,
    decode_reg_bne, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb,
    run_zca_ok s b.bare]

/-! ## Code & Memory Helpers -/

private theorem canReadSpan_of {canRead : Addr → Nat → Bool} {a : Addr} {k : Nat}
    (h : ∀ j < k, canRead (a + BitVec.ofNat 64 j) 1 = true) :
    canReadSpan canRead a k = true := by
  induction k generalizing a with
  | zero => rfl
  | succ k' ih =>
    simp only [canReadSpan, Bool.and_eq_true]
    refine ⟨?_, ih ?_⟩
    · simpa using h 0 (Nat.zero_lt_succ k')
    · intro j hj
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 1 + j = j + 1 by omega]
      exact h (j + 1) (Nat.succ_lt_succ hj)

private theorem ramWindow_of_canRead8 (canRead : Addr → Nat → Bool)
    (hCR : ∀ a, canRead a 1 = true → RAMWindow a 1)
    {base : Nat} (hfit : Fits base 8)
    (hperm : ∀ j < 8, canRead (addr base + BitVec.ofNat 64 j) 1 = true) :
    RAMWindow (addr base) 8 := by
  have h0 := hCR _ (hperm 0 (by omega))
  have h7 := hCR _ (hperm 7 (by omega))
  simp only [BitVec.add_zero] at h0
  have hb8 : base + 8 ≤ 2 ^ 64 := hfit
  have h7nat : (addr base + BitVec.ofNat 64 7).toNat = base + 7 := by
    simp only [addr, BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : base < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 7 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : base + 7 < 2 ^ 64)]
  have hbnat : (addr base).toNat = base := by
    rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : base < 2 ^ 64)]
  unfold RAMWindow at h0 h7 ⊢
  rw [h7nat] at h7
  exact ⟨h0.1, by rw [hbnat]; omega⟩

private theorem ramWindow_sub {base : Addr} {len off k : Nat}
    (hwin : RAMWindow base len) (hoff : off + k ≤ len) :
    RAMWindow (base + BitVec.ofNat 64 off) k := by
  unfold RAMWindow at hwin ⊢
  have hbase : base.toNat + off < 2 ^ 64 := by omega
  have heq : (base + BitVec.ofNat 64 off).toNat = base.toNat + off := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
      Nat.mod_eq_of_lt hbase]
  rw [heq]; omega

private theorem within_code_sub {base : Addr} {off k : Nat} (hwin : RAMWindow base 20)
    (hoff : off + k ≤ 20) (himg : ∀ p, Within base.toNat 20 p → canRead p 1 = true) :
    canReadSpan canRead (base + BitVec.ofNat 64 off) k = true := by
  apply canReadSpan_of
  intro j hj
  apply himg
  unfold RAMWindow at hwin
  have hsum : base.toNat + off + j < 2 ^ 64 := by omega
  have heq : ((base + BitVec.ofNat 64 off) + BitVec.ofNat 64 j).toNat = base.toNat + off + j := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off + j < 2 ^ 64), ← Nat.add_assoc, Nat.mod_eq_of_lt hsum]
  unfold Within
  rw [heq]; omega

private theorem pc_mod2_at (base : Addr) (off : Nat) (hwin : RAMWindow base 20)
    (h4 : base.toNat % 4 = 0) (hoff : off ≤ 20) (heven : off % 2 = 0) :
    (base + BitVec.ofNat 64 off).toNat % 2 = 0 := by
  unfold RAMWindow at hwin
  have hsum : base.toNat + off < 2 ^ 64 := by omega
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
    Nat.mod_eq_of_lt hsum]
  omega

private theorem pc_advance_eq (base : Addr) (off d : Nat) :
    (base + BitVec.ofNat 64 off) + BitVec.ofNat 64 d = base + BitVec.ofNat 64 (off + d) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-! ## Opaque Per-Instruction Step Lemmas -/

private theorem step_0 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hload : Loaded base s)
    (himg : ∀ p, Within base.toNat 20 p → canRead p 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 0)
    (hwinD : RAMWindow (s.reg 10#5) 1) (hcrD : canReadSpan canRead (s.reg 10#5) 1 = true) :
    ∃ m', stepScalar.run m = .ok (some i0) m' ∧
      StateAgrees canRead m' (cpuStep s i0) ∧ ScalarBoard m' := by
  have hw := readValue_code_4 s base bytes0.size linkedByte 0 (by rw [bytes0_size]; decide) hload.2.2
  have hval : ((((linkedByte 3).append (linkedByte 2)).append (linkedByte 1)).append (linkedByte 0)) =
      0x00054683#32 := by
    rw [linkedByte_val_0, linkedByte_val_1, linkedByte_val_2, linkedByte_val_3]; decide
  have hrvc : isRVC (readValue s.mem s.pc 2) = false := by
    have h2 := readValue_code_2 s base bytes0.size linkedByte 0 (by rw [bytes0_size]; decide) hload.2.2
    rw [hpc, h2, linkedByte_val_0, linkedByte_val_1]; decide
  have hwinP : RAMWindow base 20 := by simpa [bytes0_size] using hload.1
  let fall := (cpuAdvance s 4).pc
  have hexec := execute_LOAD1_RAM (setNextPC m fall) s 10#5 13#5 0#12 true
    (hboard.of_system (SystemRegistersAgree.setNextPC m fall))
    (hagree.regs.next fall) (hagree.ram.of_mem_eq rfl)
  rw [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero] at hexec
  simp only [↓reduceIte] at hexec
  obtain ⟨m', hret, hbd', hag'⟩ := retire_gpr m s hagree hboard 4 i0 13#5
    ((s.mem (s.reg 10#5)).zeroExtend 64) (hexec hwinD hcrD)
  have hstep := stepScalar_base m m' s hagree hboard
    (hpc ▸ pc_mod2_at base 0 hwinP hload.2.1 (by decide) (by decide))
    (hpc ▸ ramWindow_sub hwinP (by decide))
    (fun _ => hpc ▸ within_code_sub hwinP (by decide) himg)
    (fun _ => hpc ▸ within_code_sub hwinP (by decide) himg)
    (fun _ => by
      rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact within_code_sub hwinP (by decide) himg)
    0x00054683#32 (hpc ▸ hw.trans hval) hrvc i0 (dec0 m hboard) hret
  exact ⟨m', hstep, by simpa [cpuStep_i0] using hag', hbd'⟩

private theorem step_1 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hload : Loaded base s)
    (himg : ∀ p, Within base.toNat 20 p → canRead p 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 4)
    (hwinD : RAMWindow (s.reg 11#5) 8) (halD : (s.reg 11#5).toNat % 8 = 0)
    (hcrD : canReadSpan canRead (s.reg 11#5) 8 = true) :
    ∃ m', stepScalar.run m = .ok (some i1) m' ∧
      StateAgrees canRead m' (cpuStep s i1) ∧ ScalarBoard m' := by
  have hw := readValue_code_2 s base bytes0.size linkedByte 4 (by rw [bytes0_size]; decide) hload.2.2
  have hval : ((linkedByte 5).append (linkedByte 4)) = 0x6198#16 := by
    rw [linkedByte_val_4, linkedByte_val_5]; decide
  have hwinP : RAMWindow base 20 := by simpa [bytes0_size] using hload.1
  have hexpand : ∀ ms, (executeSupported i1).run ms =
      .ok (.ExecuteAs (.Make_instruction_L (.LOAD (0#12, .Regidx 11#5, .Regidx 14#5, false, 8)))) ms := by
    intro ms; dsimp only [executeSupported, executeScalar]
    simp [creg2reg_idx, zero_extend]
    decide
  let fall := (cpuAdvance s 2).pc
  have hag_next := hagree.regs.next fall
  have hboard_next := hboard.of_system (SystemRegistersAgree.setNextPC m fall)
  have hexec := execute_LOAD8_RAM (setNextPC m fall) s 11#5 14#5 0#12 hboard_next hag_next
    (hagree.ram.of_mem_eq rfl)
  rw [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero] at hexec
  obtain ⟨m', hret, hbd', hag'⟩ := retire_gpr_expanded m s hagree hboard 2 i1
    (.Make_instruction_L (.LOAD (0#12, .Regidx 11#5, .Regidx 14#5, false, 8)))
    14#5 (read64Mem s.mem (s.reg 11#5)) (hexpand _) (hexec hwinD halD hcrD)
  have hstep := stepScalar_rvc m m' s hagree hboard
    (hpc ▸ pc_mod2_at base 4 hwinP hload.2.1 (by decide) (by decide))
    (hpc ▸ ramWindow_sub hwinP (by decide))
    (fun _ => hpc ▸ ramWindow_sub hwinP (by decide))
    (fun _ => hpc ▸ within_code_sub hwinP (by decide) himg)
    (fun _ => hpc ▸ within_code_sub hwinP (by decide) himg)
    0x6198#16 (hpc ▸ hw.trans hval) (by decide) i1 (dec1 m hboard) hret
  exact ⟨m', hstep, by simpa [cpuStep_i1] using hag', hbd'⟩

private theorem step_2 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hload : Loaded base s)
    (himg : ∀ p, Within base.toNat 20 p → canRead p 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 6) :
    ∃ m', stepScalar.run m = .ok (some i2) m' ∧
      StateAgrees canRead m' (cpuStep s i2) ∧ ScalarBoard m' := by
  have hw := readValue_code_4 s base bytes0.size linkedByte 6 (by rw [bytes0_size]; decide) hload.2.2
  have hval : ((((linkedByte 9).append (linkedByte 8)).append (linkedByte 7)).append (linkedByte 6)) =
      0x00e6d6b3#32 := by
    rw [linkedByte_val_6, linkedByte_val_7, linkedByte_val_8, linkedByte_val_9]; decide
  have hrvc : isRVC (readValue s.mem s.pc 2) = false := by
    have h2 := readValue_code_2 s base bytes0.size linkedByte 6 (by rw [bytes0_size]; decide) hload.2.2
    rw [hpc, h2, linkedByte_val_6, linkedByte_val_7]; decide
  have hwinP : RAMWindow base 20 := by simpa [bytes0_size] using hload.1
  let fall := (cpuAdvance s 4).pc
  have hexec := exec_RTYPE (setNextPC m fall) s (hagree.regs.next fall) 14#5 13#5 13#5 .SRL
  obtain ⟨m', hret, hbd', hag'⟩ := retire_gpr m s hagree hboard 4 i2 13#5
    (s.reg 13#5 >>> ((s.reg 14#5).setWidth 6).toNat) hexec
  have hstep := stepScalar_base m m' s hagree hboard
    (hpc ▸ pc_mod2_at base 6 hwinP hload.2.1 (by decide) (by decide))
    (hpc ▸ ramWindow_sub hwinP (by decide))
    (fun _ => hpc ▸ within_code_sub hwinP (by decide) himg)
    (fun _ => hpc ▸ within_code_sub hwinP (by decide) himg)
    (fun _ => by
      rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact within_code_sub hwinP (by decide) himg)
    0x00e6d6b3#32 (hpc ▸ hw.trans hval) hrvc i2 (dec2 m hboard) hret
  exact ⟨m', hstep, by simpa [cpuStep_i2] using hag', hbd'⟩

private theorem step_3 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hload : Loaded base s)
    (himg : ∀ p, Within base.toNat 20 p → canRead p 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 10) :
    ∃ m', stepScalar.run m = .ok (some i3) m' ∧
      StateAgrees canRead m' (cpuStep s i3) ∧ ScalarBoard m' := by
  have hw := readValue_code_2 s base bytes0.size linkedByte 10 (by rw [bytes0_size]; decide) hload.2.2
  have hval : ((linkedByte 11).append (linkedByte 10)) = 0x8a85#16 := by
    rw [linkedByte_val_10, linkedByte_val_11]; decide
  have hwinP : RAMWindow base 20 := by simpa [bytes0_size] using hload.1
  have hexpand : ∀ ms, (executeSupported i3).run ms =
      .ok (.ExecuteAs (.Make_instruction_I (.ITYPE (1#12, .Regidx 13#5, .Regidx 13#5, .ANDI)))) ms := by
    intro ms; dsimp only [executeSupported, executeScalar]
    simp [creg2reg_idx, sign_extend, zero_extend]
    decide
  let fall := (cpuAdvance s 2).pc
  have hexec := exec_ITYPE (setNextPC m fall) s (hagree.regs.next fall) 1#12 13#5 13#5 .ANDI
  have h1_12 : (1#12 : BitVec 12).signExtend 64 = 1#64 := by decide
  rw [h1_12] at hexec
  obtain ⟨m', hret, hbd', hag'⟩ := retire_gpr_expanded m s hagree hboard 2 i3
    (.Make_instruction_I (.ITYPE (1#12, .Regidx 13#5, .Regidx 13#5, .ANDI)))
    13#5 (s.reg 13#5 &&& 1#64) (hexpand _) hexec
  have hstep := stepScalar_rvc m m' s hagree hboard
    (hpc ▸ pc_mod2_at base 10 hwinP hload.2.1 (by decide) (by decide))
    (hpc ▸ ramWindow_sub hwinP (by decide))
    (fun _ => hpc ▸ ramWindow_sub hwinP (by decide))
    (fun _ => hpc ▸ within_code_sub hwinP (by decide) himg)
    (fun _ => hpc ▸ within_code_sub hwinP (by decide) himg)
    0x8a85#16 (hpc ▸ hw.trans hval) (by decide) i3 (dec3 m hboard) hret
  exact ⟨m', hstep, by simpa [cpuStep_i3] using hag', hbd'⟩

private theorem step_4 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hload : Loaded base s)
    (himg : ∀ p, Within base.toNat 20 p → canRead p 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 12)
    (hwinD : RAMWindow (s.reg 12#5) 8) (halD : (s.reg 12#5).toNat % 8 = 0) :
    ∃ m', stepScalar.run m = .ok (some i4) m' ∧
      StateAgrees canRead m' (cpuStep s i4) ∧ ScalarBoard m' := by
  have hw := readValue_code_2 s base bytes0.size linkedByte 12 (by rw [bytes0_size]; decide) hload.2.2
  have hval : ((linkedByte 13).append (linkedByte 12)) = 0xe214#16 := by
    rw [linkedByte_val_12, linkedByte_val_13]; decide
  have hwinP : RAMWindow base 20 := by simpa [bytes0_size] using hload.1
  have hexpand : ∀ ms, (executeSupported i4).run ms =
      .ok (.ExecuteAs (.Make_instruction_S (.STORE (0#12, .Regidx 13#5, .Regidx 12#5, 8)))) ms := by
    intro ms; dsimp only [executeSupported, executeScalar]
    simp [creg2reg_idx, zero_extend]
    decide
  let fall := (cpuAdvance s 2).pc
  have hboard_next := hboard.of_system (SystemRegistersAgree.setNextPC m fall)
  have hag_next : RegistersAgree (setNextPC m fall) s := hagree.regs.next fall
  have hram_next : RAMAgrees canRead s.mem (setNextPC m fall) := hagree.ram.of_mem_eq rfl
  have h0_12 : (0#12 : BitVec 12).signExtend 64 = 0#64 := rfl
  obtain ⟨m_s, hexec, hms_regs, hms_ram⟩ := execute_STORE8_RAM (setNextPC m fall) s 13#5 12#5 0#12
    hboard_next hag_next hram_next (by simpa [h0_12] using hwinD) (by simpa [h0_12] using halD)
  rw [h0_12, BitVec.add_zero] at hms_ram
  have hboard_s : ScalarBoard m_s := hboard_next.of_regs_eq hms_regs
  have hregs_s : RegistersAgree m_s s := SailData.RegistersAgree.of_regs_eq hag_next hms_regs
  have hs_next : RegistersAgree (setPC m_s fall) { s with pc := fall } := hregs_s.setPC fall
  have hret : (retireScalar 2 i4).run m = .ok true (setPC m_s fall) := by
    dsimp only [fall] at hexec
    simp only [retireScalar, run_bind, run_get_arch_pc m s hagree.regs, run_set_next_pc, ← cpuAdvance_pc]
    simp only [hexpand, hexec, run_bind, run_pure]
    dsimp only [fall]
    rw [run_tick_pc _ (cpuAdvance s 2).pc (by rw [hms_regs]; exact lookup_setNextPC m _)]
  have hstep := stepScalar_rvc m (setPC m_s fall) s hagree hboard
    (hpc ▸ pc_mod2_at base 12 hwinP hload.2.1 (by decide) (by decide))
    (hpc ▸ ramWindow_sub hwinP (by decide))
    (fun _ => hpc ▸ ramWindow_sub hwinP (by decide))
    (fun _ => hpc ▸ within_code_sub hwinP (by decide) himg)
    (fun _ => hpc ▸ within_code_sub hwinP (by decide) himg)
    0xe214#16 (hpc ▸ hw.trans hval) (by decide) i4 (dec4 m hboard) hret
  have hcpu_eq : cpuStep s i4 = { s with pc := fall, mem := store64Mem s.mem (s.reg 12#5) (s.reg 13#5) } := rfl
  refine ⟨setPC m_s fall, hstep, ?_, hboard_s.of_system (SystemRegistersAgree.setPC m_s fall)⟩
  rw [hcpu_eq]
  refine ⟨⟨hs_next.pc, hs_next.gprs⟩, ?_⟩
  have hram_eq : store64Mem s.mem (s.reg 12#5) (s.reg 13#5) =
      (fun p =>
        if p = s.reg 12#5 + 7#64 then (s.reg 13#5).extractLsb' 56 8
        else if p = s.reg 12#5 + 6#64 then (s.reg 13#5).extractLsb' 48 8
        else if p = s.reg 12#5 + 5#64 then (s.reg 13#5).extractLsb' 40 8
        else if p = s.reg 12#5 + 4#64 then (s.reg 13#5).extractLsb' 32 8
        else if p = s.reg 12#5 + 3#64 then (s.reg 13#5).extractLsb' 24 8
        else if p = s.reg 12#5 + 2#64 then (s.reg 13#5).extractLsb' 16 8
        else if p = s.reg 12#5 + 1#64 then (s.reg 13#5).extractLsb' 8 8
        else if p = s.reg 12#5 then (s.reg 13#5).extractLsb' 0 8
        else s.mem p) := rfl
  rw [hram_eq]
  exact hms_ram.of_mem_eq rfl

private theorem step_5 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hload : Loaded base s)
    (himg : ∀ p, Within base.toNat 20 p → canRead p 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 14) :
    ∃ m', stepScalar.run m = .ok (some i5) m' ∧
      StateAgrees canRead m' (cpuStep s i5) ∧ ScalarBoard m' := by
  have hw := readValue_code_2 s base bytes0.size linkedByte 14 (by rw [bytes0_size]; decide) hload.2.2
  have hval : ((linkedByte 15).append (linkedByte 14)) = 0x4501#16 := by
    rw [linkedByte_val_14, linkedByte_val_15]; decide
  have hwinP : RAMWindow base 20 := by simpa [bytes0_size] using hload.1
  have hexpand : ∀ ms, (executeSupported i5).run ms =
      .ok (.ExecuteAs (.Make_instruction_I (.ITYPE (0#12, .Regidx 0#5, .Regidx 10#5, .ADDI)))) ms := by
    intro ms; dsimp only [executeSupported, executeScalar]
    simp [sign_extend, zreg]
    decide
  let fall := (cpuAdvance s 2).pc
  have hexec := exec_ITYPE (setNextPC m fall) s (hagree.regs.next fall) 0#12 0#5 10#5 .ADDI
  have h0_eq : s.reg 0#5 + BitVec.signExtend 64 0#12 = 0#64 := by
    simp [CPU.reg]
  dsimp only at hexec
  rw [h0_eq] at hexec
  obtain ⟨m', hret, hbd', hag'⟩ := retire_gpr_expanded m s hagree hboard 2 i5
    (.Make_instruction_I (.ITYPE (0#12, .Regidx 0#5, .Regidx 10#5, .ADDI)))
    10#5 0#64 (hexpand _) hexec
  have hstep := stepScalar_rvc m m' s hagree hboard
    (hpc ▸ pc_mod2_at base 14 hwinP hload.2.1 (by decide) (by decide))
    (hpc ▸ ramWindow_sub hwinP (by decide))
    (fun _ => hpc ▸ ramWindow_sub hwinP (by decide))
    (fun _ => hpc ▸ within_code_sub hwinP (by decide) himg)
    (fun _ => hpc ▸ within_code_sub hwinP (by decide) himg)
    0x4501#16 (hpc ▸ hw.trans hval) (by decide) i5 (dec5 m hboard) hret
  exact ⟨m', hstep, by simpa [cpuStep_i5] using hag', hbd'⟩

private theorem step_6 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hload : Loaded base s)
    (himg : ∀ p, Within base.toNat 20 p → canRead p 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 16)
    (hra : (s.reg 1#5).toNat % 2 = 0) :
    ∃ m', stepScalar.run m = .ok (some i6) m' ∧
      StateAgrees canRead m' (cpuStep s i6) ∧ ScalarBoard m' := by
  have hw := readValue_code_2 s base bytes0.size linkedByte 16 (by rw [bytes0_size]; decide) hload.2.2
  have hval : ((linkedByte 17).append (linkedByte 16)) = 0x8082#16 := by
    rw [linkedByte_val_16, linkedByte_val_17]; decide
  have hwinP : RAMWindow base 20 := by simpa [bytes0_size] using hload.1
  have hexpand : ∀ ms, (executeSupported i6).run ms =
      .ok (.ExecuteAs (.Make_instruction_J (.JALR (0#12, .Regidx 1#5, .Regidx 0#5)))) ms := by
    intro ms; dsimp only [executeSupported, executeScalar]; rfl
  let fall := (cpuAdvance s 2).pc
  have hexec := run_JALR_zero (setNextPC m fall) s (hagree.regs.next fall)
    (hboard.of_system (SystemRegistersAgree.setNextPC m fall)) 1#5 0#5 fall
    (lookup_setNextPC m fall) hra
  obtain ⟨m', hret, hbd', hag'⟩ := retire_jump_expanded m s hagree hboard 2 i6
    (.Make_instruction_J (.JALR (0#12, .Regidx 1#5, .Regidx 0#5))) (s.reg 1#5) (hexpand _) hexec
  have hstep := stepScalar_rvc m m' s hagree hboard
    (hpc ▸ pc_mod2_at base 16 hwinP hload.2.1 (by decide) (by decide))
    (hpc ▸ ramWindow_sub hwinP (by decide))
    (fun _ => hpc ▸ ramWindow_sub hwinP (by decide))
    (fun _ => hpc ▸ within_code_sub hwinP (by decide) himg)
    (fun _ => hpc ▸ within_code_sub hwinP (by decide) himg)
    0x8082#16 (hpc ▸ hw.trans hval) (by decide) i6 (dec6 m hboard) hret
  exact ⟨m', hstep, by simpa [cpuStep_i6] using hag', hbd'⟩

/-! ## Value Equality -/

private theorem out_val_eq (b : BitVec 8) (k : Nat) (hk : k < 8) :
    (((b.zeroExtend 64 >>> ((BitVec.ofNat 64 k).setWidth 6).toNat) &&& 1#64)) =
      BitVec.ofNat 64 (if decide (((b.toNat >>> k) &&& 1) = 1) then 1 else 0) := by
  have hb : b.toNat < 256 := b.isLt
  have hsh : ((BitVec.ofNat 64 k).setWidth 6).toNat = k := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : k < 2 ^ 6)]
  rw [hsh]
  have hz : (b.zeroExtend 64).toNat = b.toNat := by
    change (b.setWidth 64).toNat = b.toNat
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, hz,
    show (1#64 : Addr).toNat = 1 from rfl, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by split <;> decide)]
  have hmod1 : ((b.toNat >>> k) &&& 1) < 2 := by
    rw [Nat.and_one_is_mod]; exact Nat.mod_lt _ (by decide)
  by_cases hbit : ((b.toNat >>> k) &&& 1) = 1
  · simp [hbit]
  · have hz0 : ((b.toNat >>> k) &&& 1) = 0 := by omega
    simp [hz0]

/-! ## Equivalence, PublicTrace, and Non-Vacuity Proofs -/

private theorem eval_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hfix : fixEnv e)
    (hadm : Admissible (argsList a) (spec.stackBound .riscv64 m a) (spec.readable m a) (spec.writable m a) e m) :
    ∃ fSail fCpu evs, SailWalk e.canRead e.sail e.cpu fSail fCpu evs ∧
      spec.Guarantees .riscv64 stepBound (stack e) m a (project e fCpu evs) ∧
      Returned e ⟨fSail, fCpu⟩ ∧
      (project e fCpu evs).reads =
        ([addr a.flags] ++ (List.range 8).map fun j => addr a.flagIndex + BitVec.ofNat 64 j).filter
          (fun p => !(decide (stack e p)) && !(decide (image e p))) ∧
      (project e fCpu evs).writes =
        ((List.range 8).map fun j => addr a.out + BitVec.ofNat 64 j).filter
          (fun p => !(decide (stack e p)) && !(decide (image e p))) ∧
      (project e fCpu evs).calls = [] ∧
      (project e fCpu evs).steps = 7 := by
  rcases hfix with ⟨htext, heoff, hview, hboard, hplaced, himgRead, hcrWin, _⟩
  rcases hent with ⟨hfitF, halignI, hfitI, hidxLt, halignO, hfitO, hapF, hapI⟩
  have hview0 : StateAgrees e.canRead e.sail e.cpu := Eq.mp hview hadm.view
  have hboard0 : ScalarBoard e.sail := Eq.mp hboard hadm.board
  have hload0 : Loaded e.base e.cpu := Eq.mp hplaced hadm.placed
  have himg0 : ∀ p, Within e.base.toNat 20 p → e.canRead p 1 = true := by
    simpa [bytes0_size] using (himgRead.symm ▸ hadm.imageRead)
  have hpc0 : e.cpu.pc = e.base + BitVec.ofNat 64 0 := by rw [hadm.pc, heoff]
  have ha0 : e.cpu.reg 10#5 = addr a.flags := by
    simpa [argsList, HasFlag.argsList] using hadm.argRegs 0 (by simp [argsList, HasFlag.argsList])
  have ha1 : e.cpu.reg 11#5 = addr a.flagIndex := by
    simpa [argsList, HasFlag.argsList] using hadm.argRegs 1 (by simp [argsList, HasFlag.argsList])
  have ha2 : e.cpu.reg 12#5 = addr a.out := by
    simpa [argsList, HasFlag.argsList] using hadm.argRegs 2 (by simp [argsList, HasFlag.argsList])
  have hflagsWithin : Within a.flags 1 (addr a.flags) := by
    dsimp only [Within, addr, Lantern.Reference.addr]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfitF; omega)]
    omega
  have hcrF : canReadSpan e.canRead (addr a.flags) 1 = true := by
    apply canReadSpan_of
    intro j hj
    have hj0 : j = 0 := by omega
    subst hj0; rw [BitVec.add_zero]
    exact hadm.readPerm _ (Or.inl hflagsWithin)
  have hwinF : RAMWindow (addr a.flags) 1 :=
    hcrWin _ (by simpa [canReadSpan] using hcrF)
  have hpermI : ∀ j < 8, e.canRead (addr a.flagIndex + BitVec.ofNat 64 j) 1 = true := by
    intro j hj
    exact hadm.readPerm _ (Or.inr (addr_within_sub hfitI (off := 0) (by decide) hj))
  have hcrI : canReadSpan e.canRead (addr a.flagIndex) 8 = true := canReadSpan_of hpermI
  have hwinI : RAMWindow (addr a.flagIndex) 8 := ramWindow_of_canRead8 e.canRead hcrWin hfitI hpermI
  have halI : (addr a.flagIndex).toNat % 8 = 0 := by
    unfold Fits at hfitI
    change (BitVec.ofNat 64 a.flagIndex).toNat % 8 = 0
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a.flagIndex < 2 ^ 64)]
    exact halignI
  have hpermO : ∀ j < 8, e.canRead (addr a.out + BitVec.ofNat 64 j) 1 = true := by
    intro j hj
    exact (hadm.writePerm _ (addr_within_sub hfitO (off := 0) (by decide) hj)).1
  have hwinO : RAMWindow (addr a.out) 8 := ramWindow_of_canRead8 e.canRead hcrWin hfitO hpermO
  have halO : (addr a.out).toNat % 8 = 0 := by
    unfold Fits at hfitO
    change (BitVec.ofNat 64 a.out).toNat % 8 = 0
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a.out < 2 ^ 64)]
    exact halignO
  have hwinP : RAMWindow e.base 20 := by simpa [bytes0_size] using hload0.1
  -- Step 0: lbu a3, 0(a0)
  obtain ⟨m1, hstep0, hag1, hbd1⟩ :=
    step_0 e.sail e.cpu e.base hview0 hboard0 hload0 himg0 hpc0 (ha0 ▸ hwinF) (ha0 ▸ hcrF)
  obtain ⟨s1, hs1_eq⟩ : ∃ s1 : CPU, s1 = cpuStep e.cpu i0 := ⟨_, rfl⟩
  rw [← hs1_eq] at hag1
  have hload1 : Loaded e.base s1 := by
    refine ⟨hload0.1, hload0.2.1, fun i hi => ?_⟩
    rw [hs1_eq, cpuStep_i0]; exact hload0.2.2 i hi
  have hpc1 : s1.pc = e.base + BitVec.ofNat 64 4 := by
    rw [hs1_eq, cpuStep_i0, writeRegCpu_pc, cpuAdvance_pc, hpc0]
    exact pc_advance_eq e.base 0 4
  have ha1_1 : s1.reg 11#5 = addr a.flagIndex := by
    rw [hs1_eq, cpuStep_i0, reg_writeRegCpu_other _ (by decide)]; exact ha1
  have ha2_1 : s1.reg 12#5 = addr a.out := by
    rw [hs1_eq, cpuStep_i0, reg_writeRegCpu_other _ (by decide)]; exact ha2
  have ha3_1 : s1.reg 13#5 = (m (addr a.flags)).zeroExtend 64 := by
    rw [hs1_eq, cpuStep_i0, reg_writeRegCpu_self _ (by decide), ha0, hadm.memory (addr a.flags)]
  have hmem1 : s1.mem = e.cpu.mem := by rw [hs1_eq, cpuStep_i0]; rfl
  -- Step 1: c.ld a4, 0(a1)
  obtain ⟨m2, hstep1, hag2, hbd2⟩ :=
    step_1 m1 s1 e.base hag1 hbd1 hload1 himg0 hpc1 (ha1_1 ▸ hwinI) (ha1_1 ▸ halI) (ha1_1 ▸ hcrI)
  obtain ⟨s2, hs2_eq⟩ : ∃ s2 : CPU, s2 = cpuStep s1 i1 := ⟨_, rfl⟩
  rw [← hs2_eq] at hag2
  have hload2 : Loaded e.base s2 := by
    refine ⟨hload1.1, hload1.2.1, fun i hi => ?_⟩
    rw [hs2_eq, cpuStep_i1]; exact hload1.2.2 i hi
  have hpc2 : s2.pc = e.base + BitVec.ofNat 64 6 := by
    rw [hs2_eq, cpuStep_i1, writeRegCpu_pc, cpuAdvance_pc, hpc1]
    exact pc_advance_eq e.base 4 2
  have ha3_2 : s2.reg 13#5 = (m (addr a.flags)).zeroExtend 64 := by
    rw [hs2_eq, cpuStep_i1, reg_writeRegCpu_other _ (by decide)]; exact ha3_1
  have ha4_2 : s2.reg 14#5 = BitVec.ofNat 64 (u64At m a.flagIndex) := by
    rw [hs2_eq, cpuStep_i1, reg_writeRegCpu_self _ (by decide), ha1_1, hmem1]
    have hmem_eq : e.cpu.mem = m := funext hadm.memory
    rw [hmem_eq]
    exact read64Mem_eq_ofNat_u64At m a.flagIndex hfitI
  have ha2_2 : s2.reg 12#5 = addr a.out := by
    rw [hs2_eq, cpuStep_i1, reg_writeRegCpu_other _ (by decide)]; exact ha2_1
  have hmem2 : s2.mem = e.cpu.mem := by rw [hs2_eq, cpuStep_i1]; exact hmem1
  -- Step 2: srl a3, a3, a4
  obtain ⟨m3, hstep2, hag3, hbd3⟩ := step_2 m2 s2 e.base hag2 hbd2 hload2 himg0 hpc2
  obtain ⟨s3, hs3_eq⟩ : ∃ s3 : CPU, s3 = cpuStep s2 i2 := ⟨_, rfl⟩
  rw [← hs3_eq] at hag3
  have hload3 : Loaded e.base s3 := by
    refine ⟨hload2.1, hload2.2.1, fun i hi => ?_⟩
    rw [hs3_eq, cpuStep_i2]; exact hload2.2.2 i hi
  have hpc3 : s3.pc = e.base + BitVec.ofNat 64 10 := by
    rw [hs3_eq, cpuStep_i2, writeRegCpu_pc, cpuAdvance_pc, hpc2]
    exact pc_advance_eq e.base 6 4
  have ha3_3 : s3.reg 13#5 =
      ((m (addr a.flags)).zeroExtend 64 >>> ((BitVec.ofNat 64 (u64At m a.flagIndex)).setWidth 6).toNat) := by
    rw [hs3_eq, cpuStep_i2, reg_writeRegCpu_self _ (by decide), ha3_2, ha4_2]
  have ha2_3 : s3.reg 12#5 = addr a.out := by
    rw [hs3_eq, cpuStep_i2, reg_writeRegCpu_other _ (by decide)]; exact ha2_2
  have hmem3 : s3.mem = e.cpu.mem := by rw [hs3_eq, cpuStep_i2]; exact hmem2
  -- Step 3: c.andi a3, 1
  obtain ⟨m4, hstep3, hag4, hbd4⟩ := step_3 m3 s3 e.base hag3 hbd3 hload3 himg0 hpc3
  obtain ⟨s4, hs4_eq⟩ : ∃ s4 : CPU, s4 = cpuStep s3 i3 := ⟨_, rfl⟩
  rw [← hs4_eq] at hag4
  have hload4 : Loaded e.base s4 := by
    refine ⟨hload3.1, hload3.2.1, fun i hi => ?_⟩
    rw [hs4_eq, cpuStep_i3]; exact hload3.2.2 i hi
  have hpc4 : s4.pc = e.base + BitVec.ofNat 64 12 := by
    rw [hs4_eq, cpuStep_i3, writeRegCpu_pc, cpuAdvance_pc, hpc3]
    exact pc_advance_eq e.base 10 2
  let outVal : Addr := BitVec.ofNat 64 (if hasFlagBool m a then 1 else 0)
  have ha3_4 : s4.reg 13#5 = outVal := by
    rw [hs4_eq, cpuStep_i3, reg_writeRegCpu_self _ (by decide), ha3_3]
    dsimp only [outVal]
    rw [hasFlagBool_eq m a hidxLt]
    exact out_val_eq (m (addr a.flags)) (u64At m a.flagIndex) hidxLt
  have ha2_4 : s4.reg 12#5 = addr a.out := by
    rw [hs4_eq, cpuStep_i3, reg_writeRegCpu_other _ (by decide)]; exact ha2_3
  have hmem4 : s4.mem = e.cpu.mem := by rw [hs4_eq, cpuStep_i3]; exact hmem3
  -- Step 4: c.sd a3, 0(a2)
  obtain ⟨m5, hstep4, hag5, hbd5⟩ :=
    step_4 m4 s4 e.base hag4 hbd4 hload4 himg0 hpc4 (ha2_4 ▸ hwinO) (ha2_4 ▸ halO)
  obtain ⟨s5, hs5_eq⟩ : ∃ s5 : CPU, s5 = cpuStep s4 i4 := ⟨_, rfl⟩
  rw [← hs5_eq] at hag5
  have hmem5 : s5.mem = store64Mem e.cpu.mem (addr a.out) outVal := by
    rw [hs5_eq, cpuStep_i4, ha2_4, ha3_4, hmem4]
  have hload5 : Loaded e.base s5 := by
    refine ⟨hload4.1, hload4.2.1, fun i hi => ?_⟩
    have hs5m : s5.mem = store64Mem e.cpu.mem (addr a.out) outVal := hmem5
    have hload0_mem : e.cpu.mem (e.base + BitVec.ofNat 64 i) = linkedByte i := hload0.2.2 i hi
    rw [hs5m]
    rw [store64Mem_outside e.cpu.mem a.out outVal hfitO _ (by
      intro hw
      apply hadm.dataApart _ hw
      unfold image Within
      rw [htext, BitVec.toNat_add, BitVec.toNat_ofNat]
      unfold RAMWindow at hwinP
      rw [Nat.mod_eq_of_lt (by rw [bytes0_size] at hi; omega : i < 2 ^ 64),
        Nat.mod_eq_of_lt (by rw [bytes0_size] at hi; omega : e.base.toNat + i < 2 ^ 64)]
      exact ⟨Nat.le_add_right _ _, by omega⟩)]
    exact hload0_mem
  have hpc5 : s5.pc = e.base + BitVec.ofNat 64 14 := by
    rw [hs5_eq, cpuStep_i4, cpuAdvance_pc, hpc4]
    exact pc_advance_eq e.base 12 2
  -- Step 5: c.li a0, 0
  obtain ⟨m6, hstep5, hag6, hbd6⟩ := step_5 m5 s5 e.base hag5 hbd5 hload5 himg0 hpc5
  obtain ⟨s6, hs6_eq⟩ : ∃ s6 : CPU, s6 = cpuStep s5 i5 := ⟨_, rfl⟩
  rw [← hs6_eq] at hag6
  have hload6 : Loaded e.base s6 := by
    refine ⟨hload5.1, hload5.2.1, fun i hi => ?_⟩
    rw [hs6_eq, cpuStep_i5]; exact hload5.2.2 i hi
  have hpc6 : s6.pc = e.base + BitVec.ofNat 64 16 := by
    rw [hs6_eq, cpuStep_i5, writeRegCpu_pc, cpuAdvance_pc, hpc5]
    exact pc_advance_eq e.base 14 2
  -- Preserved registers check
  have hkeep1 : ∀ r : Reg, r ≠ 10#5 → r ≠ 13#5 → r ≠ 14#5 → s1.reg r = e.cpu.reg r := by
    intro r _ h13 _; rw [hs1_eq, cpuStep_i0, reg_writeRegCpu_other _ h13, cpuAdvance_reg]
  have hkeep2 : ∀ r : Reg, r ≠ 10#5 → r ≠ 13#5 → r ≠ 14#5 → s2.reg r = e.cpu.reg r := by
    intro r h10 h13 h14
    rw [hs2_eq, cpuStep_i1, reg_writeRegCpu_other _ h14, cpuAdvance_reg]
    exact hkeep1 r h10 h13 h14
  have hkeep3 : ∀ r : Reg, r ≠ 10#5 → r ≠ 13#5 → r ≠ 14#5 → s3.reg r = e.cpu.reg r := by
    intro r h10 h13 h14
    rw [hs3_eq, cpuStep_i2, reg_writeRegCpu_other _ h13, cpuAdvance_reg]
    exact hkeep2 r h10 h13 h14
  have hkeep4 : ∀ r : Reg, r ≠ 10#5 → r ≠ 13#5 → r ≠ 14#5 → s4.reg r = e.cpu.reg r := by
    intro r h10 h13 h14
    rw [hs4_eq, cpuStep_i3, reg_writeRegCpu_other _ h13, cpuAdvance_reg]
    exact hkeep3 r h10 h13 h14
  have hkeep5 : ∀ r : Reg, r ≠ 10#5 → r ≠ 13#5 → r ≠ 14#5 → s5.reg r = e.cpu.reg r := by
    intro r h10 h13 h14
    rw [hs5_eq, cpuStep_i4_reg]
    exact hkeep4 r h10 h13 h14
  have hreg_keep : ∀ r : Reg, r ≠ 10#5 → r ≠ 13#5 → r ≠ 14#5 →
      s6.reg r = e.cpu.reg r := by
    intro r h10 h13 h14
    rw [hs6_eq, cpuStep_i5, reg_writeRegCpu_other _ h10, cpuAdvance_reg]
    exact hkeep5 r h10 h13 h14
  have hra6 : (s6.reg 1#5).toNat % 2 = 0 := by
    rw [hreg_keep 1#5 (by decide) (by decide) (by decide)]; exact hadm.raEven
  -- Step 6: c.jr ra
  obtain ⟨m7, hstep6, hag7, _⟩ := step_6 m6 s6 e.base hag6 hbd6 hload6 himg0 hpc6 hra6
  obtain ⟨s7, hs7_eq⟩ : ∃ s7 : CPU, s7 = cpuStep s6 i6 := ⟨_, rfl⟩
  rw [← hs7_eq] at hag7
  let evs : List Event :=
    [⟨e.cpu.pc, e.cpu.reg 2#5, dataAccessesAt e.cpu i0, none⟩,
     ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 i1, none⟩,
     ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 i2, none⟩,
     ⟨s3.pc, s3.reg 2#5, dataAccessesAt s3 i3, none⟩,
     ⟨s4.pc, s4.reg 2#5, dataAccessesAt s4 i4, none⟩,
     ⟨s5.pc, s5.reg 2#5, dataAccessesAt s5 i5, none⟩,
     ⟨s6.pc, s6.reg 2#5, dataAccessesAt s6 i6, none⟩]
  have hwalk : SailWalk e.canRead e.sail e.cpu m7 s7 evs :=
    .step (by decide) hstep0 hs1_eq hag1
      (.step (by decide) hstep1 hs2_eq hag2
        (.step (by decide) hstep2 hs3_eq hag3
          (.step (by decide) hstep3 hs4_eq hag4
            (.step (by decide) hstep4 hs5_eq hag5
              (.step (by decide) hstep5 hs6_eq hag6
                (.last (by decide) hstep6 hs7_eq hag7))))))
  have hstatus : (s7.reg 10#5).toNat = Status.OK := by
    rw [hs7_eq, cpuStep_i6]
    change (s6.reg 10#5).toNat = Status.OK
    rw [hs6_eq, cpuStep_i5, reg_writeRegCpu_self _ (by decide)]
    rfl
  have hmem7 : s7.mem = store64Mem e.cpu.mem (addr a.out) outVal := by
    rw [hs7_eq, cpuStep_i6]
    change s6.mem = _
    rw [hs6_eq, cpuStep_i5]
    exact hmem5
  have hres : spec.result m a (s7.reg 10#5).toNat s7.mem := by
    refine ⟨hstatus, by split <;> decide, ?_⟩
    rw [hmem7]
    exact u64At_store64Mem e.cpu.mem a.out outVal hfitO |> fun h => by
      rw [h]; dsimp only [outVal]
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by split <;> decide)]
  have hframe : ∀ p, ¬spec.writable m a p → ¬spec.resourceFootprint m a p → ¬stack e p → s7.mem p = m p := by
    intro p hnw _ _
    rw [hmem7, store64Mem_outside e.cpu.mem a.out outVal hfitO p hnw, hadm.memory p]
  have ha0_acc : dataAccessesAt e.cpu i0 = [⟨false, addr a.flags, 1⟩] := by
    simp [dataAccessesAt, ha0]
  have ha1_acc : dataAccessesAt s1 i1 = [⟨false, addr a.flagIndex, 8⟩] := by
    simp [dataAccessesAt, ha1_1]
  have ha4_acc : dataAccessesAt s4 i4 = [⟨true, addr a.out, 8⟩] := by
    simp [dataAccessesAt, ha2_4]
  have hreads_eq : (project e s7 evs).reads =
      ([addr a.flags] ++ (List.range 8).map fun j => addr a.flagIndex + BitVec.ofNat 64 j).filter
        (fun p => !(decide (stack e p)) && !(decide (image e p))) := by
    dsimp only [project, dataBytes, evs]
    rw [List.flatMap_cons, List.flatMap_cons, List.flatMap_cons, List.flatMap_cons,
      List.flatMap_cons, List.flatMap_cons, List.flatMap_cons, List.flatMap_nil,
      ha0_acc, ha1_acc, ha4_acc]
    simp [dataAccessesAt, DataAccess.addresses]
  have hwrites_eq : (project e s7 evs).writes =
      ((List.range 8).map fun j => addr a.out + BitVec.ofNat 64 j).filter
        (fun p => !(decide (stack e p)) && !(decide (image e p))) := by
    dsimp only [project, dataBytes, evs]
    rw [List.flatMap_cons, List.flatMap_cons, List.flatMap_cons, List.flatMap_cons,
      List.flatMap_cons, List.flatMap_cons, List.flatMap_cons, List.flatMap_nil,
      ha0_acc, ha1_acc, ha4_acc]
    simp [dataAccessesAt, DataAccess.addresses]
  have hcalls_nil : (project e s7 evs).calls = [] := rfl
  have hsp_eq : ∀ ev ∈ evs, ev.sp = e.cpu.reg 2#5 := by
    intro ev hev
    simp only [evs, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rfl
    · exact hkeep1 2#5 (by decide) (by decide) (by decide)
    · exact hkeep2 2#5 (by decide) (by decide) (by decide)
    · exact hkeep3 2#5 (by decide) (by decide) (by decide)
    · exact hkeep4 2#5 (by decide) (by decide) (by decide)
    · exact hkeep5 2#5 (by decide) (by decide) (by decide)
    · exact hreg_keep 2#5 (by decide) (by decide) (by decide)
  have hstack0 : (project e s7 evs).stack = 0 := by
    dsimp only [project]; exact stackUse_eq_zero_of_sp e evs hsp_eq
  have hreads_mem : ∀ p ∈ (project e s7 evs).reads,
      spec.readable m a p ∨ spec.writable m a p ∨ spec.resourceFootprint m a p := by
    intro p hp
    rw [hreads_eq] at hp
    simp only [List.mem_filter, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map, List.mem_range] at hp
    rcases hp.1 with rfl | ⟨j, hj, rfl⟩
    · left; left; exact hflagsWithin
    · left; right; exact addr_within_sub hfitI (off := 0) (by decide) hj
  have hwrites_mem : ∀ p ∈ (project e s7 evs).writes,
      spec.writable m a p ∨ spec.resourceFootprint m a p := by
    intro p hp
    rw [hwrites_eq] at hp
    simp only [List.mem_filter, List.mem_map, List.mem_range] at hp
    rcases hp.1 with ⟨j, hj, rfl⟩
    exact Or.inl (addr_within_sub hfitO (off := 0) (by decide) hj)
  have hret : Returned e ⟨m7, s7⟩ := by
    refine ⟨?_, ?_⟩
    · rw [hs7_eq, cpuStep_i6]
      exact hreg_keep 1#5 (by decide) (by decide) (by decide)
    · intro r hr
      simp only [lp64dPreservedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
      have hne : BitVec.ofNat 5 r ≠ 10#5 ∧ BitVec.ofNat 5 r ≠ 13#5 ∧ BitVec.ofNat 5 r ≠ 14#5 := by
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [hs7_eq, cpuStep_i6]
      exact hreg_keep _ hne.1 hne.2.1 hne.2.2
  refine ⟨m7, s7, evs, hwalk,
    { result := hres
      writes := hwrites_mem
      reads := hreads_mem
      unchanged := hframe
      rollback := fun _ _ hs => False.elim hs
      noFailedEffects := fun hne => by exfalso; exact hne hstatus
      calls := fun c hc => by cases hc
      stack := by rw [hstack0]; exact Nat.zero_le _
      steps := by dsimp [project, stepBound, evs]; exact Nat.le_refl 7
      effects := rfl },
    hret, hreads_eq, hwrites_eq, hcalls_nil, rfl⟩

theorem equal : spec.Equal .riscv64 stepBound machine := by
  intro e m a hent ⟨hfix, hadm⟩
  obtain ⟨fSail, fCpu, evs, hwalk, hguar, hret, _, _, _, _⟩ := eval_fn e m a hent hfix hadm
  refine ⟨⟨⟨fSail, fCpu⟩, project e fCpu evs, evs, ?_, rfl⟩, ?_⟩
  · rw [hfix.2.2.2.2.2.2.2]; exact hwalk
  · intro f' run' ⟨evs', hw', hproj⟩
    dsimp only [machine, Contract.machine] at f' hw' hproj ⊢
    rw [hfix.2.2.2.2.2.2.2] at hw'
    obtain ⟨rfl, hcpu, rfl⟩ := SailWalk.unique hwalk hw'
    rw [hproj]
    refine ⟨?_, ?_⟩
    · simpa [hcpu] using hguar
    · obtain ⟨fs', fc'⟩ := f'
      dsimp at hcpu
      subst hcpu
      exact hret

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hent1 hent2 ⟨hfix1, hadm1⟩ ⟨hfix2, hadm2⟩
    hpub _ ⟨evs₁, hw₁, hproj₁⟩ ⟨evs₂, hw₂, hproj₂⟩
  dsimp only [machine, Contract.machine] at e₁ e₂ f₁ f₂ hfix1 hadm1 hfix2 hadm2 hpub hw₁ hproj₁ hw₂ hproj₂ ⊢
  obtain ⟨fSail₁, fCpu₁, evs₁', hwalk₁, _, _, hreads₁, hwrites₁, hcalls₁, hsteps₁⟩ :=
    eval_fn e₁ m₁ a hent1 hfix1 hadm1
  obtain ⟨fSail₂, fCpu₂, evs₂', hwalk₂, _, _, hreads₂, hwrites₂, hcalls₂, hsteps₂⟩ :=
    eval_fn e₂ m₂ a hent2 hfix2 hadm2
  rw [hfix1.2.2.2.2.2.2.2] at hw₁
  rw [hfix2.2.2.2.2.2.2.2] at hw₂
  obtain ⟨rfl, hcpu₁, rfl⟩ := SailWalk.unique hw₁ hwalk₁
  obtain ⟨rfl, hcpu₂, rfl⟩ := SailWalk.unique hw₂ hwalk₂
  have hstk_eq : ∀ p, stack e₁ p ↔ stack e₂ p := by
    intro p
    dsimp only [stack]
    rw [hpub.2.2.2.2.2.2.1, hpub.2.2.2.1]
  have himg_eq : ∀ p, image e₁ p ↔ image e₂ p := by
    intro p
    dsimp only [image]
    rw [hpub.1, hpub.2.1]
  have hfilt : (fun p => !(decide (stack e₁ p)) && !(decide (image e₁ p))) =
      (fun p => !(decide (stack e₂ p)) && !(decide (image e₂ p))) := by
    funext p
    congr 1
    · exact congrArg (fun b => !b) (decide_eq_decide.mpr (hstk_eq p))
    · exact congrArg (fun b => !b) (decide_eq_decide.mpr (himg_eq p))
  rw [hproj₁, hproj₂]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hcpu₁, hreads₁, hcpu₂, hreads₂, hfilt]
  · rw [hcpu₁, hwrites₁, hcpu₂, hwrites₂, hfilt]
  · rw [hcpu₁, hcalls₁, hcpu₂, hcalls₂]
  · rfl
  · rw [hcpu₁, hsteps₁, hcpu₂, hsteps₂]

private theorem readLE_zero_of (m : Lantern.Reference.Memory) (a : Nat) :
    ∀ n, (∀ j < n, m (addr (a + j)) = 0#8) → readLE m a n = 0
  | 0, _ => rfl
  | n + 1, h => by
    have h0 : (byteAt m a).toNat = 0 := by
      have hm0 := h 0 (Nat.zero_lt_succ n)
      simp only [Nat.add_zero] at hm0
      simp [byteAt, hm0]
    have hrest : readLE m (a + 1) n = 0 :=
      readLE_zero_of m (a + 1) n fun j hj => by
        rw [Nat.add_assoc]; exact h (1 + j) (by omega)
    simp [readLE, h0, hrest]

private def nvBase : Addr := 0x80000000#64
private def nvSp : Addr := 0x80040000#64
private def nvRa : Addr := 0x80001000#64
private def nvArgs : Args := ⟨0x80010000, 0x80020000, 0x80030000⟩

private def nvMem : Lantern.Reference.Memory := fun p =>
  if (p - nvBase).toNat < bytes0.size then linkedByte (p - nvBase).toNat else 0#8

private def nvRegs : Reg → Addr := fun r =>
  if r = 1#5 then nvRa
  else if r = 2#5 then nvSp
  else if r = 10#5 then addr nvArgs.flags
  else if r = 11#5 then addr nvArgs.flagIndex
  else if r = 12#5 then addr nvArgs.out
  else 0#64

private def nvCpu : CPU := { pc := nvBase, regs := nvRegs, mem := nvMem }

private def nvAddrs : List Nat :=
  ((List.range 20).map (0x80000000 + ·)) ++
  [0x80010000] ++
  ((List.range 8).map (0x80020000 + ·)) ++
  ((List.range 8).map (0x80030000 + ·))

private def nvMemMap : Std.ExtHashMap Nat (BitVec 8) :=
  Std.ExtHashMap.ofList (nvAddrs.map fun q => (q, nvMem (BitVec.ofNat 64 q)))

private def nvSail : SailMachine :=
  scalarStateInit nvCpu.pc nvCpu.reg nvMemMap

private def nvCanRead : Addr → Nat → Bool := fun a n =>
  decide (
    (0x80000000 ≤ a.toNat ∧ a.toNat + n ≤ 0x80000014) ∨
    (0x80010000 ≤ a.toNat ∧ a.toNat + n ≤ 0x80010001) ∨
    (0x80020000 ≤ a.toNat ∧ a.toNat + n ≤ 0x80020008) ∨
    (0x80030000 ≤ a.toNat ∧ a.toNat + n ≤ 0x80030008))

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  have hboard : ScalarBoard nvSail := scalarStateInit_board nvCpu.pc nvCpu.reg nvMemMap
  have hregs : RegistersAgree nvSail nvCpu := scalarStateInit_regsAgree nvCpu nvMemMap
  have hnodup : nvAddrs.Pairwise (fun x y => (x == y) = false) := by decide
  have hram : RAMAgrees nvCanRead nvCpu.mem nvSail := by
    intro p hp
    have hp' : (0x80000000 ≤ p.toNat ∧ p.toNat ≤ 0x80000013) ∨
        (0x80010000 ≤ p.toNat ∧ p.toNat ≤ 0x80010000) ∨
        (0x80020000 ≤ p.toNat ∧ p.toNat ≤ 0x80020007) ∨
        (0x80030000 ≤ p.toNat ∧ p.toNat ≤ 0x80030007) := by
      simpa [nvCanRead] using hp
    have hmem_in : p.toNat ∈ nvAddrs := by
      simp only [nvAddrs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_map, List.mem_range]
      rcases hp' with h | h | h | h
      · left; left; left; exact ⟨p.toNat - 0x80000000, by omega, by omega⟩
      · left; left; right; omega
      · left; right; exact ⟨p.toNat - 0x80020000, by omega, by omega⟩
      · right; exact ⟨p.toNat - 0x80030000, by omega, by omega⟩
    have hkv : (p.toNat, nvMem p) ∈ nvAddrs.map fun q => (q, nvMem (BitVec.ofNat 64 q)) :=
      List.mem_map.mpr ⟨p.toNat, hmem_in, by simp⟩
    have hpair : (nvAddrs.map fun q => (q, nvMem (BitVec.ofNat 64 q))).Pairwise
        (fun x y => (x.1 == y.1) = false) := by
      rw [List.pairwise_map]; exact hnodup
    have hmap : nvSail.mem.get? p.toNat =
        (Std.ExtHashMap.ofList (nvAddrs.map fun q => (q, nvMem (BitVec.ofNat 64 q))))[p.toNat]? := rfl
    rw [hmap]
    exact Std.ExtHashMap.getElem?_ofList_of_mem (beq_self_eq_true p.toNat) hpair hkv
  let e : Env :=
    { sail := nvSail
      cpu := nvCpu
      base := nvBase
      textBytes := bytes0.size
      entryOffset := 0
      bound := 0
      calleeName := fun _ => ""
      view := StateAgrees nvCanRead nvSail nvCpu
      board := Board nvBase nvSail
      placed := Loaded nvBase nvCpu
      imageRead := ∀ p, Within nvBase.toNat (bytes0.size + 2) p → nvCanRead p 1 = true
      canRead := nvCanRead
      canWrite := nvCanRead
      execRun := SailWalk nvCanRead }
  have hflag0 : u64At nvMem nvArgs.flagIndex = 0 := by
    apply readLE_zero_of nvMem nvArgs.flagIndex 8
    intro j hj
    have hnot : ¬((addr (nvArgs.flagIndex + j) - nvBase).toNat < bytes0.size) := by
      rw [bytes0_size]
      change ¬(addr (0x80020000 + j) - 0x80000000#64).toNat < 18
      bv_omega
    simp only [nvMem, hnot, ite_false]
  have hplaced : Loaded nvBase nvCpu := by
    refine ⟨by decide, by decide, fun i hi => ?_⟩
    have hlt : i < 2 ^ 64 := by rw [bytes0_size] at hi; omega
    have hsub : ((nvBase + BitVec.ofNat 64 i) - nvBase).toNat = i := by
      rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    simp only [nvCpu, nvMem, hsub, hi, ite_true]
  refine ⟨e, nvMem, nvArgs,
    ⟨by unfold Fits nvArgs; decide, by decide, by unfold Fits nvArgs; decide,
     by rw [hflag0]; decide, by decide, by unfold Fits nvArgs; decide,
     by unfold Apart nvArgs; decide, by unfold Apart nvArgs; decide⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun a ha => by
      have ha' : (0x80000000 ≤ a.toNat ∧ a.toNat ≤ 0x80000013) ∨
          (0x80010000 ≤ a.toNat ∧ a.toNat ≤ 0x80010000) ∨
          (0x80020000 ≤ a.toNat ∧ a.toNat ≤ 0x80020007) ∨
          (0x80030000 ≤ a.toNat ∧ a.toNat ≤ 0x80030007) := by
        simpa [e, nvCanRead] using ha
      rcases ha' with h | h | h | h <;> exact ⟨by omega, by omega⟩, rfl⟩,
    { board := hboard
      view := ⟨hregs, hram⟩
      placed := hplaced
      imageRead := fun p ⟨h1, h2⟩ => by
        rw [bytes0_size] at h2
        have hb0 : (nvBase).toNat = 0x80000000 := rfl
        rw [hb0] at h1 h2
        exact decide_eq_true (Or.inl ⟨h1, by omega⟩)
      memory := fun _ => rfl
      pc := rfl
      argCount := by decide
      argRegs := fun i hi => by
        match i with
        | 0 => rfl
        | 1 => rfl
        | 2 => rfl
        | n + 3 => simp [argsList, HasFlag.argsList] at hi; omega
      argFit := fun x hx => by
        unfold argsList HasFlag.argsList at hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> decide
      spAligned := by decide
      stackBound := rfl
      stackRAM := by decide
      raEven := by decide
      stackApart := fun p hp => by
        simp only [stack, e] at hp
        have hsp0 : (nvCpu.reg 2).toNat = 0x80040000 := rfl
        rw [hsp0] at hp; omega
      dataApart := fun p ⟨h1, h2⟩ => by
        simp only [image, Within, e] at *
        have hb0 : nvBase.toNat = 0x80000000 := rfl
        rw [hb0, bytes0_size]; dsimp [nvArgs] at h1 h2; omega
      stackPerm := fun p hp => by
        simp only [stack, e] at hp
        have hsp0 : (nvCpu.reg 2).toNat = 0x80040000 := rfl
        rw [hsp0] at hp; omega
      readPerm := fun p hp => by
        rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · dsimp only [nvArgs] at h1 h2; exact decide_eq_true (Or.inr (Or.inl ⟨h1, by omega⟩))
        · dsimp only [nvArgs] at h1 h2; exact decide_eq_true (Or.inr (Or.inr (Or.inl ⟨h1, by omega⟩)))
      writePerm := fun p ⟨h1, h2⟩ => by
        dsimp only [nvArgs] at h1 h2
        exact ⟨decide_eq_true (Or.inr (Or.inr (Or.inr ⟨h1, by omega⟩))),
          decide_eq_true (Or.inr (Or.inr (Or.inr ⟨h1, by omega⟩)))⟩ }⟩

end Lantern.RISCV64.lantern_has_flag
end
