import LanternReference.AddFlag
import LanternModels.RISCV64
import LanternModels.RISCV64.lantern_add_flagImage
import LanternProofs.RISCV64.Contract
import LanternProofs.RISCV64.Helpers
import LanternProofs.RISCV64.SailDataHelpers

/-!
RISC-V (`RV64GC`, LP64D) formal equivalence, public-trace non-interference, and
non-vacuity proofs for `lantern_add_flag` (`altair`..`gloas` × `mainnet`/`minimal`,
22 bytes, padded to the 24-byte `Ext_Ziccif` fetch granule).
-/
noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_add_flag

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models.RISCV64
open Lantern.Models.RISCV64.lantern_add_flag
open Lantern.Reference
open Lantern.Reference.AddFlag
open Lantern.Contract
open Lantern.Proofs.RISCV64
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.SailData.Mem

abbrev spec := Lantern.Reference.AddFlag.spec

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 8

private theorem bytes0_size : bytes0.size = 22 := by decide

def linkedByte (i : Nat) : BitVec 8 :=
  if h : i < bytes0.size then BitVec.ofNat 8 bytes0[i].toNat else 0#8

private def inst0 : instruction := .Make_instruction_L (.LOAD (0#12, .Regidx 10#5, .Regidx 13#5, true, 1))
private def inst1 : instruction := .Make_instruction_C (.C_LD (0#5, .Cregidx 3#3, .Cregidx 6#3))
private def inst2 : instruction := .Make_instruction_C (.C_LI (1#6, .Regidx 15#5))
private def inst3 : instruction := .Make_instruction_R (.RTYPE (.Regidx 14#5, .Regidx 15#5, .Regidx 15#5, .SLL))
private def inst4 : instruction := .Make_instruction_C (.C_OR (.Cregidx 5#3, .Cregidx 7#3))
private def inst5 : instruction := .Make_instruction_S (.STORE (0#12, .Regidx 13#5, .Regidx 12#5, 1))
private def inst6 : instruction := .Make_instruction_C (.C_LI (0#6, .Regidx 10#5))
private def inst7 : instruction := .Make_instruction_C (.C_JR (.Regidx 1#5))

def instRet (ins : instruction) : Bool :=
  isRetIns ins

def dataAccessesAt (s : CPU) : instruction → List DataAccess
  | .Make_instruction_L (.LOAD (0#12, .Regidx 10#5, .Regidx 13#5, true, 1)) =>
      [⟨false, s.reg 10#5, 1⟩]
  | .Make_instruction_C (.C_LD (0#5, .Cregidx 3#3, .Cregidx 6#3)) =>
      [⟨false, s.reg 11#5, 8⟩]
  | .Make_instruction_S (.STORE (0#12, .Regidx 13#5, .Regidx 12#5, 1)) =>
      [⟨true, s.reg 12#5, 1⟩]
  | _ => []

def cpuStep (s : CPU) : instruction → CPU
  | .Make_instruction_L (.LOAD (0#12, .Regidx 10#5, .Regidx 13#5, true, 1)) =>
      cpuPut (cpuAdvance s 4) 13#5 ((s.mem (s.reg 10#5)).zeroExtend 64)
  | .Make_instruction_C (.C_LD (0#5, .Cregidx 3#3, .Cregidx 6#3)) =>
      cpuPut (cpuAdvance s 2) 14#5 (read64Mem s.mem (s.reg 11#5))
  | .Make_instruction_C (.C_LI (imm, .Regidx rd)) =>
      cpuPut (cpuAdvance s 2) rd (imm.signExtend 64)
  | .Make_instruction_R (.RTYPE (.Regidx 14#5, .Regidx 15#5, .Regidx 15#5, .SLL)) =>
      cpuPut (cpuAdvance s 4) 15#5 (s.reg 15#5 <<< ((s.reg 14#5).setWidth 6).toNat)
  | .Make_instruction_C (.C_OR (.Cregidx 5#3, .Cregidx 7#3)) =>
      cpuPut (cpuAdvance s 2) 13#5 (s.reg 13#5 ||| s.reg 15#5)
  | .Make_instruction_S (.STORE (0#12, .Regidx 13#5, .Regidx 12#5, 1)) =>
      { s with pc := (cpuAdvance s 4).pc, mem := writeMem1 s.mem (s.reg 12#5) ((s.reg 13#5).setWidth 8) }
  | .Make_instruction_C (.C_JR (.Regidx 1#5)) =>
      { s with pc := s.reg 1#5 &&& ~~~(1 : Addr) }
  | _ => s

private theorem cpuStep_i0 (s : CPU) :
    cpuStep s inst0 = cpuPut (cpuAdvance s 4) 13#5 ((s.mem (s.reg 10#5)).zeroExtend 64) := rfl
private theorem cpuStep_i1 (s : CPU) :
    cpuStep s inst1 = cpuPut (cpuAdvance s 2) 14#5 (read64Mem s.mem (s.reg 11#5)) := rfl
private theorem cpuStep_i2 (s : CPU) :
    cpuStep s inst2 = cpuPut (cpuAdvance s 2) 15#5 1#64 := rfl
private theorem cpuStep_i3 (s : CPU) :
    cpuStep s inst3 = cpuPut (cpuAdvance s 4) 15#5 (s.reg 15#5 <<< ((s.reg 14#5).setWidth 6).toNat) := rfl
private theorem cpuStep_i4 (s : CPU) :
    cpuStep s inst4 = cpuPut (cpuAdvance s 2) 13#5 (s.reg 13#5 ||| s.reg 15#5) := rfl
private theorem cpuStep_i5 (s : CPU) :
    cpuStep s inst5 =
      { s with pc := (cpuAdvance s 4).pc, mem := writeMem1 s.mem (s.reg 12#5) ((s.reg 13#5).setWidth 8) } := rfl
private theorem cpuStep_i6 (s : CPU) :
    cpuStep s inst6 = cpuPut (cpuAdvance s 2) 10#5 0#64 := rfl
private theorem cpuStep_i7 (s : CPU) :
    cpuStep s inst7 = { s with pc := s.reg 1#5 &&& ~~~(1 : Addr) } := rfl

abbrev SailWalk := GenericSailWalk instRet dataAccessesAt cpuStep

private theorem SailWalk.unique {canRead : Addr → Nat → Bool}
    {m m₁' m₂' : SailMachine} {s s₁' s₂' : CPU} {evs₁ evs₂ : List Event}
    (w₁ : SailWalk canRead m s m₁' s₁' evs₁)
    (w₂ : SailWalk canRead m s m₂' s₂' evs₂) :
    m₁' = m₂' ∧ s₁' = s₂' ∧ evs₁ = evs₂ :=
  GenericSailWalk.unique w₁ w₂

def Board (_base : Addr) (m : SailMachine) : Prop :=
  ScalarBoard m

def Loaded (base : Addr) (s : CPU) : Prop :=
  RAMWindow base 24 ∧ base.toNat % 4 = 0 ∧
  ∀ i < bytes0.size, s.mem (base + BitVec.ofNat 64 i) = linkedByte i

def fixEnv (e : Env) : Prop :=
  e.textBytes = 24 ∧
  e.entryOffset = 0 ∧
  e.bound = 0 ∧
  e.view = StateAgrees e.canRead e.sail e.cpu ∧
  e.board = Board e.base e.sail ∧
  e.placed = Loaded e.base e.cpu ∧
  e.imageRead = (∀ p, Within e.base.toNat 24 p → e.canRead p 1 = true) ∧
  (∀ a, e.canRead a 1 = true → RAMWindow a 1) ∧
  e.execRun = SailWalk e.canRead

def machine : Lantern.Contract.Machine Args :=
  Lantern.Proofs.RISCV64.Contract.machine spec argsList fixEnv

/-! ## Concrete Decode Proofs -/

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec0 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode 0x00054683#32).run s = .ok inst0 s := by
  unfold ext_decode encdec_backwards inst0
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure,
    run_pause_ok, run_zicfilp_off s b.bare, run_encdec_reg_ok,
    Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec1 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x6198#16).run s = .ok inst1 s := by
  unfold ext_decode_compressed encdec_compressed_backwards inst1
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec2 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x4785#16).run s = .ok inst2 s := by
  unfold ext_decode_compressed encdec_compressed_backwards inst2
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec3 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode 0x00e797b3#32).run s = .ok inst3 s := by
  unfold ext_decode encdec_backwards inst3
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure,
    run_pause_ok, run_zicfilp_off s b.bare, run_encdec_reg_ok,
    Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec4 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x8edd#16).run s = .ok inst4 s := by
  unfold ext_decode_compressed encdec_compressed_backwards inst4
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec5 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode 0x00d60023#32).run s = .ok inst5 s := by
  unfold ext_decode encdec_backwards inst5
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure,
    run_pause_ok, run_zicfilp_off s b.bare, run_encdec_reg_ok,
    Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec6 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x4501#16).run s = .ok inst6 s := by
  unfold ext_decode_compressed encdec_compressed_backwards inst6
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec7 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x8082#16).run s = .ok inst7 s := by
  unfold ext_decode_compressed encdec_compressed_backwards inst7
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx,
    zreg, zero_extend, Sail.BitVec.zeroExtend, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

/-! ## Memory & BitVec Helpers -/

private theorem cpuPut_reg_eq (s : CPU) (d : Reg) (v : Addr) (hd : d ≠ 0#5) :
    (cpuPut s d v).reg d = v := by
  rw [cpuPut_reg]; simp [hd]

private theorem cpuPut_reg_ne (s : CPU) (d r : Reg) (v : Addr) (hne : r ≠ d) :
    (cpuPut s d v).reg r = s.reg r := by
  rw [cpuPut_reg]
  by_cases h0 : r = 0#5
  · subst h0; rfl
  · simp [h0, hne]

private theorem shift64_1_eq (k : Nat) (hk : k < 8) :
    (1#64 <<< k).toNat = (1#8 <<< k).toNat ∧ (1#8 <<< k).toNat < 256 := by
  refine ⟨?_, (1#8 <<< k).isLt⟩
  have hk8 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases hk8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem within_singleton {a : Nat} (hfit : Fits a 1) : Within a 1 (addr a) := by
  unfold Within
  dsimp only [addr, Lantern.Reference.addr]
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit; omega)]
  omega

private theorem canReadSpan_of {canRead : Addr → Nat → Bool} {a : Addr} :
    ∀ n : Nat, (∀ j < n, canRead (a + BitVec.ofNat 64 j) 1 = true) → canReadSpan canRead a n = true
  | 0, _ => rfl
  | n + 1, h => by
    simp only [canReadSpan, Bool.and_eq_true]
    refine ⟨by simpa using h 0 (by omega), canReadSpan_of n fun j hj => ?_⟩
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm 1 j]
    exact h (j + 1) (by omega)

private theorem ramWindow8_of {canRead : Addr → Nat → Bool} {a : Addr}
    (hNoWrap : a.toNat + 8 ≤ 2 ^ 64)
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

private theorem mod2_base_add (base : Addr) (off : Nat) (halign : base.toNat % 4 = 0)
    (heven : off % 2 = 0) (hfit : base.toNat + off < 2 ^ 64) :
    (base + BitVec.ofNat 64 off).toNat % 2 = 0 := by
  have hlt : off < 2 ^ 64 := by omega
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hfit]
  omega

private theorem map_code_span {canRead : Addr → Nat → Bool} (base : Addr) (off n : Nat)
    (hoff : off + n ≤ 24)
    (himg : ∀ p, Within base.toNat 24 p → canRead p 1 = true)
    (hfit : base.toNat + 24 ≤ 2 ^ 64) :
    canReadSpan canRead (base + BitVec.ofNat 64 off) n = true := by
  apply canReadSpan_of
  intro j hj
  apply himg
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  unfold Within
  rw [BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : off + j < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : base.toNat + (off + j) < 2 ^ 64)]
  omega

private theorem mask1_eq_of_even (a : Addr) (heven : a.toNat % 2 = 0) :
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

private def nonStackImageFilter (e : Contract.Env) (p : Lantern.Reference.Address) : Bool :=
  !decide (Contract.stack e p) && !decide (Contract.image e p)

private theorem nonStackImageFilter_eq {e₁ e₂ : Contract.Env} (hpub : Contract.SamePublic e₁ e₂) :
    nonStackImageFilter e₁ = nonStackImageFilter e₂ := by
  funext p
  rcases hpub with ⟨hbase, htext, _hent, hbound, _hpc, _hra, hsp, _harg⟩
  simp only [nonStackImageFilter, Contract.stack, Contract.image, Within, hbase, htext, hbound, hsp]

/-! ## Opaque Per-Instruction Step Lemmas (`step_0`..`step_7`) -/

private theorem step_0 (e : Env) (m : SailMachine) (s : CPU)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees e.canRead m s)
    (hBaseAlign : e.base.toNat % 4 = 0) (hWinCode : RAMWindow e.base 24)
    (hImgRead : ∀ p, Within e.base.toNat 24 p → e.canRead p 1 = true)
    (hPc : s.pc = e.base + BitVec.ofNat 64 0)
    (hCode : ∀ i < 22, s.mem (e.base + BitVec.ofNat 64 i) = linkedByte i)
    (hCanFlags : e.canRead (s.reg 10#5) 1 = true)
    (hWinFlags : RAMWindow (s.reg 10#5) 1) :
    ∃ m', stepScalar.run m = .ok (some inst0) m' ∧
      ScalarBoard m' ∧ StateAgrees e.canRead m' (cpuStep s inst0) := by
  have hmod2 : s.pc.toNat % 2 = 0 := by
    rw [hPc]; exact mod2_base_add e.base 0 hBaseAlign (by decide) (by have := hWinCode.2; omega)
  have hwin4 : RAMWindow s.pc 4 := by
    rw [hPc]; exact hWinCode.offset (k := 0) (size := 4) (by omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan e.canRead s.pc 4 = true := by
    intro _; rw [hPc]; exact map_code_span e.base 0 4 (by omega) hImgRead hWinCode.noWrap
  have hmap2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan e.canRead s.pc 2 = true := by
    intro _; rw [hPc]; exact map_code_span e.base 0 2 (by omega) hImgRead hWinCode.noWrap
  have hmap2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan e.canRead (s.pc + 2#64) 2 = true := by
    intro _; rw [hPc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact map_code_span e.base 2 2 (by omega) hImgRead hWinCode.noWrap
  have hread4 : readValue s.mem s.pc 4 = 0x00054683#32 := by
    rw [hPc, readValue_code_4 s e.base 22 linkedByte 0 (by omega) hCode]; decide
  have hrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hPc, readValue_code_2 s e.base 22 linkedByte 0 (by omega) hCode]; decide
  let fall := (cpuAdvance s 4).pc
  let next := setNextPC m fall
  have hbn := hBoard.of_system (SystemRegistersAgree.setNextPC m fall)
  have hrn := hAgree.regs.next fall
  have hramn := hAgree.ram.of_mem_eq (after := next) rfl
  have hwin' : RAMWindow (s.reg 10#5 + (0#12 : BitVec 12).signExtend 64) 1 := by simpa using hWinFlags
  have hcan' : canReadSpan e.canRead (s.reg 10#5 + (0#12 : BitVec 12).signExtend 64) 1 = true := by
    simpa [canReadSpan] using hCanFlags
  have hexec := execute_LOAD1_RAM next s 10#5 13#5 0#12 true hbn hrn hramn hwin' hcan'
  have hexec' : (executeSupported inst0).run next =
      .ok (.Retire_Success ()) (writeGpr next 13#5 ((s.mem (s.reg 10#5)).zeroExtend 64)) := by
    simpa [inst0] using hexec
  obtain ⟨m', hret, hbm', hvm'⟩ :=
    retire_gpr m s hAgree hBoard 4 inst0 13#5 ((s.mem (s.reg 10#5)).zeroExtend 64) hexec'
  have hstep := stepScalar_base m m' s hAgree hBoard hmod2 hwin4 hmap4 hmap2a hmap2b
    0x00054683#32 hread4 hrvc inst0 (dec0 m hBoard) hret
  exact ⟨m', hstep, hbm', hvm'⟩

private theorem step_1 (e : Env) (m : SailMachine) (s : CPU)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees e.canRead m s)
    (hBaseAlign : e.base.toNat % 4 = 0) (hWinCode : RAMWindow e.base 24)
    (hImgRead : ∀ p, Within e.base.toNat 24 p → e.canRead p 1 = true)
    (hPc : s.pc = e.base + BitVec.ofNat 64 4)
    (hCode : ∀ i < 22, s.mem (e.base + BitVec.ofNat 64 i) = linkedByte i)
    (hCanIdx : canReadSpan e.canRead (s.reg 11#5) 8 = true)
    (hWinIdx : RAMWindow (s.reg 11#5) 8)
    (hAlignIdx : (s.reg 11#5).toNat % 8 = 0) :
    ∃ m', stepScalar.run m = .ok (some inst1) m' ∧
      ScalarBoard m' ∧ StateAgrees e.canRead m' (cpuStep s inst1) := by
  have hmod2 : s.pc.toNat % 2 = 0 := by
    rw [hPc]; exact mod2_base_add e.base 4 hBaseAlign (by decide) (by have := hWinCode.2; omega)
  have hwin2 : RAMWindow s.pc 2 := by
    rw [hPc]; exact hWinCode.offset (k := 4) (size := 2) (by omega)
  have hwin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := by
    intro _; rw [hPc]; exact hWinCode.offset (k := 4) (size := 4) (by omega)
  have hmap2 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan e.canRead s.pc 2 = true := by
    intro _; rw [hPc]; exact map_code_span e.base 4 2 (by omega) hImgRead hWinCode.noWrap
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan e.canRead s.pc 4 = true := by
    intro _; rw [hPc]; exact map_code_span e.base 4 4 (by omega) hImgRead hWinCode.noWrap
  have hread2 : readValue s.mem s.pc 2 = 0x6198#16 := by
    rw [hPc, readValue_code_2 s e.base 22 linkedByte 4 (by omega) hCode]; decide
  have hrvc : isRVC (0x6198#16 : BitVec 16) = true := by decide
  let fall := (cpuAdvance s 2).pc
  let next := setNextPC m fall
  have hbn := hBoard.of_system (SystemRegistersAgree.setNextPC m fall)
  have hrn := hAgree.regs.next fall
  have hramn := hAgree.ram.of_mem_eq (after := next) rfl
  have hexp : (executeSupported inst1).run next =
      .ok (.ExecuteAs (.Make_instruction_L (.LOAD (0#12, .Regidx 11#5, .Regidx 14#5, false, 8)))) next := by
    dsimp only [executeSupported, executeScalar, inst1]; rfl
  have hwin' : RAMWindow (s.reg 11#5 + (0#12 : BitVec 12).signExtend 64) 8 := by simpa using hWinIdx
  have halign' : (s.reg 11#5 + (0#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by simpa using hAlignIdx
  have hcan' : canReadSpan e.canRead (s.reg 11#5 + (0#12 : BitVec 12).signExtend 64) 8 = true := by
    simpa using hCanIdx
  have hexec := execute_LOAD8_RAM next s 11#5 14#5 0#12 hbn hrn hramn hwin' halign' hcan'
  have hexec' : (executeSupported (.Make_instruction_L (.LOAD (0#12, .Regidx 11#5, .Regidx 14#5, false, 8)))).run next =
      .ok (.Retire_Success ()) (writeGpr next 14#5 (read64Mem s.mem (s.reg 11#5))) := by
    simpa using hexec
  obtain ⟨m', hret, hbm', hvm'⟩ :=
    retire_gpr_expanded m s hAgree hBoard 2 inst1
      (.Make_instruction_L (.LOAD (0#12, .Regidx 11#5, .Regidx 14#5, false, 8)))
      14#5 (read64Mem s.mem (s.reg 11#5)) hexp hexec'
  have hstep := stepScalar_rvc m m' s hAgree hBoard hmod2 hwin2 hwin4 hmap2 hmap4
    0x6198#16 hread2 hrvc inst1 (dec1 m hBoard) hret
  exact ⟨m', hstep, hbm', hvm'⟩

private theorem step_2 (e : Env) (m : SailMachine) (s : CPU)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees e.canRead m s)
    (hBaseAlign : e.base.toNat % 4 = 0) (hWinCode : RAMWindow e.base 24)
    (hImgRead : ∀ p, Within e.base.toNat 24 p → e.canRead p 1 = true)
    (hPc : s.pc = e.base + BitVec.ofNat 64 6)
    (hCode : ∀ i < 22, s.mem (e.base + BitVec.ofNat 64 i) = linkedByte i) :
    ∃ m', stepScalar.run m = .ok (some inst2) m' ∧
      ScalarBoard m' ∧ StateAgrees e.canRead m' (cpuStep s inst2) := by
  have hmod2 : s.pc.toNat % 2 = 0 := by
    rw [hPc]; exact mod2_base_add e.base 6 hBaseAlign (by decide) (by have := hWinCode.2; omega)
  have hwin2 : RAMWindow s.pc 2 := by
    rw [hPc]; exact hWinCode.offset (k := 6) (size := 2) (by omega)
  have hwin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := by
    intro h; exfalso
    have hpcNat : s.pc.toNat = e.base.toNat + 6 := by
      rw [hPc, BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : 6 < 2 ^ 64),
        Nat.mod_eq_of_lt (by have := hWinCode.2; omega)]
    have hal : (s.pc.toNat : Int).tmod 4 = 0 := by
      simpa [is_aligned_vaddr, is_aligned_paddr, Sail.BitVec.toNatInt] using h
    have ht : (Int.ofNat s.pc.toNat).tmod (↑(4 : Nat) : Int) = Int.ofNat (s.pc.toNat % 4) :=
      Int.ofNat_tmod s.pc.toNat 4
    change (Int.ofNat s.pc.toNat).tmod (↑(4 : Nat) : Int) = 0 at hal
    rw [ht] at hal
    have hmod4 : s.pc.toNat % 4 = 0 := Int.ofNat.inj hal
    omega
  have hmap2 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan e.canRead s.pc 2 = true := by
    intro _; rw [hPc]; exact map_code_span e.base 6 2 (by omega) hImgRead hWinCode.noWrap
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan e.canRead s.pc 4 = true := by
    intro h; exfalso
    have hpcNat : s.pc.toNat = e.base.toNat + 6 := by
      rw [hPc, BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : 6 < 2 ^ 64),
        Nat.mod_eq_of_lt (by have := hWinCode.2; omega)]
    have hal : (s.pc.toNat : Int).tmod 4 = 0 := by
      simpa [is_aligned_vaddr, is_aligned_paddr, Sail.BitVec.toNatInt] using h
    have ht : (Int.ofNat s.pc.toNat).tmod (↑(4 : Nat) : Int) = Int.ofNat (s.pc.toNat % 4) :=
      Int.ofNat_tmod s.pc.toNat 4
    change (Int.ofNat s.pc.toNat).tmod (↑(4 : Nat) : Int) = 0 at hal
    rw [ht] at hal
    have hmod4 : s.pc.toNat % 4 = 0 := Int.ofNat.inj hal
    omega
  have hread2 : readValue s.mem s.pc 2 = 0x4785#16 := by
    rw [hPc, readValue_code_2 s e.base 22 linkedByte 6 (by omega) hCode]; decide
  have hrvc : isRVC (0x4785#16 : BitVec 16) = true := by decide
  let fall := (cpuAdvance s 2).pc
  let next := setNextPC m fall
  have hrn := hAgree.regs.next fall
  have hexp : (executeSupported inst2).run next =
      .ok (.ExecuteAs (.Make_instruction_I (.ITYPE (1#12, .Regidx 0#5, .Regidx 15#5, .ADDI)))) next := by
    dsimp only [executeSupported, executeScalar, inst2]; rfl
  have hexec := exec_ITYPE next s hrn 1#12 0#5 15#5 .ADDI
  have hreg0 : s.reg 0#5 = 0#64 := rfl
  have hexec' : (executeSupported (.Make_instruction_I (.ITYPE (1#12, .Regidx 0#5, .Regidx 15#5, .ADDI)))).run next =
      .ok (.Retire_Success ()) (writeGpr next 15#5 1#64) := by
    simpa [hreg0, show (1#12 : BitVec 12).signExtend 64 = 1#64 by decide] using hexec
  obtain ⟨m', hret, hbm', hvm'⟩ :=
    retire_gpr_expanded m s hAgree hBoard 2 inst2
      (.Make_instruction_I (.ITYPE (1#12, .Regidx 0#5, .Regidx 15#5, .ADDI)))
      15#5 1#64 hexp hexec'
  have hstep := stepScalar_rvc m m' s hAgree hBoard hmod2 hwin2 hwin4 hmap2 hmap4
    0x4785#16 hread2 hrvc inst2 (dec2 m hBoard) hret
  exact ⟨m', hstep, hbm', hvm'⟩

private theorem step_3 (e : Env) (m : SailMachine) (s : CPU)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees e.canRead m s)
    (hBaseAlign : e.base.toNat % 4 = 0) (hWinCode : RAMWindow e.base 24)
    (hImgRead : ∀ p, Within e.base.toNat 24 p → e.canRead p 1 = true)
    (hPc : s.pc = e.base + BitVec.ofNat 64 8)
    (hCode : ∀ i < 22, s.mem (e.base + BitVec.ofNat 64 i) = linkedByte i) :
    ∃ m', stepScalar.run m = .ok (some inst3) m' ∧
      ScalarBoard m' ∧ StateAgrees e.canRead m' (cpuStep s inst3) := by
  have hmod2 : s.pc.toNat % 2 = 0 := by
    rw [hPc]; exact mod2_base_add e.base 8 hBaseAlign (by decide) (by have := hWinCode.2; omega)
  have hwin4 : RAMWindow s.pc 4 := by
    rw [hPc]; exact hWinCode.offset (k := 8) (size := 4) (by omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan e.canRead s.pc 4 = true := by
    intro _; rw [hPc]; exact map_code_span e.base 8 4 (by omega) hImgRead hWinCode.noWrap
  have hmap2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan e.canRead s.pc 2 = true := by
    intro _; rw [hPc]; exact map_code_span e.base 8 2 (by omega) hImgRead hWinCode.noWrap
  have hmap2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan e.canRead (s.pc + 2#64) 2 = true := by
    intro _; rw [hPc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact map_code_span e.base 10 2 (by omega) hImgRead hWinCode.noWrap
  have hread4 : readValue s.mem s.pc 4 = 0x00e797b3#32 := by
    rw [hPc, readValue_code_4 s e.base 22 linkedByte 8 (by omega) hCode]; decide
  have hrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hPc, readValue_code_2 s e.base 22 linkedByte 8 (by omega) hCode]; decide
  let fall := (cpuAdvance s 4).pc
  let next := setNextPC m fall
  have hrn := hAgree.regs.next fall
  have hexec := exec_RTYPE next s hrn 14#5 15#5 15#5 .SLL
  have hexec' : (executeSupported inst3).run next =
      .ok (.Retire_Success ()) (writeGpr next 15#5 (s.reg 15#5 <<< ((s.reg 14#5).setWidth 6).toNat)) := by
    simpa [inst3] using hexec
  obtain ⟨m', hret, hbm', hvm'⟩ :=
    retire_gpr m s hAgree hBoard 4 inst3 15#5 (s.reg 15#5 <<< ((s.reg 14#5).setWidth 6).toNat) hexec'
  have hstep := stepScalar_base m m' s hAgree hBoard hmod2 hwin4 hmap4 hmap2a hmap2b
    0x00e797b3#32 hread4 hrvc inst3 (dec3 m hBoard) hret
  exact ⟨m', hstep, hbm', hvm'⟩

private theorem step_4 (e : Env) (m : SailMachine) (s : CPU)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees e.canRead m s)
    (hBaseAlign : e.base.toNat % 4 = 0) (hWinCode : RAMWindow e.base 24)
    (hImgRead : ∀ p, Within e.base.toNat 24 p → e.canRead p 1 = true)
    (hPc : s.pc = e.base + BitVec.ofNat 64 12)
    (hCode : ∀ i < 22, s.mem (e.base + BitVec.ofNat 64 i) = linkedByte i) :
    ∃ m', stepScalar.run m = .ok (some inst4) m' ∧
      ScalarBoard m' ∧ StateAgrees e.canRead m' (cpuStep s inst4) := by
  have hmod2 : s.pc.toNat % 2 = 0 := by
    rw [hPc]; exact mod2_base_add e.base 12 hBaseAlign (by decide) (by have := hWinCode.2; omega)
  have hwin2 : RAMWindow s.pc 2 := by
    rw [hPc]; exact hWinCode.offset (k := 12) (size := 2) (by omega)
  have hwin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := by
    intro _; rw [hPc]; exact hWinCode.offset (k := 12) (size := 4) (by omega)
  have hmap2 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan e.canRead s.pc 2 = true := by
    intro _; rw [hPc]; exact map_code_span e.base 12 2 (by omega) hImgRead hWinCode.noWrap
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan e.canRead s.pc 4 = true := by
    intro _; rw [hPc]; exact map_code_span e.base 12 4 (by omega) hImgRead hWinCode.noWrap
  have hread2 : readValue s.mem s.pc 2 = 0x8edd#16 := by
    rw [hPc, readValue_code_2 s e.base 22 linkedByte 12 (by omega) hCode]; decide
  have hrvc : isRVC (0x8edd#16 : BitVec 16) = true := by decide
  let fall := (cpuAdvance s 2).pc
  let next := setNextPC m fall
  have hrn := hAgree.regs.next fall
  have hexp : (executeSupported inst4).run next =
      .ok (.ExecuteAs (.Make_instruction_R (.RTYPE (.Regidx 15#5, .Regidx 13#5, .Regidx 13#5, .OR)))) next := by
    dsimp only [executeSupported, executeScalar, inst4]; rfl
  have hexec := exec_RTYPE next s hrn 15#5 13#5 13#5 .OR
  have hexec' : (executeSupported (.Make_instruction_R (.RTYPE (.Regidx 15#5, .Regidx 13#5, .Regidx 13#5, .OR)))).run next =
      .ok (.Retire_Success ()) (writeGpr next 13#5 (s.reg 13#5 ||| s.reg 15#5)) := by
    simpa using hexec
  obtain ⟨m', hret, hbm', hvm'⟩ :=
    retire_gpr_expanded m s hAgree hBoard 2 inst4
      (.Make_instruction_R (.RTYPE (.Regidx 15#5, .Regidx 13#5, .Regidx 13#5, .OR)))
      13#5 (s.reg 13#5 ||| s.reg 15#5) hexp hexec'
  have hstep := stepScalar_rvc m m' s hAgree hBoard hmod2 hwin2 hwin4 hmap2 hmap4
    0x8edd#16 hread2 hrvc inst4 (dec4 m hBoard) hret
  exact ⟨m', hstep, hbm', hvm'⟩

private theorem step_5 (e : Env) (m : SailMachine) (s : CPU)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees e.canRead m s)
    (hBaseAlign : e.base.toNat % 4 = 0) (hWinCode : RAMWindow e.base 24)
    (hImgRead : ∀ p, Within e.base.toNat 24 p → e.canRead p 1 = true)
    (hPc : s.pc = e.base + BitVec.ofNat 64 14)
    (hCode : ∀ i < 22, s.mem (e.base + BitVec.ofNat 64 i) = linkedByte i)
    (hWinOut : RAMWindow (s.reg 12#5) 1) :
    ∃ m', stepScalar.run m = .ok (some inst5) m' ∧
      ScalarBoard m' ∧ StateAgrees e.canRead m' (cpuStep s inst5) := by
  have hmod2 : s.pc.toNat % 2 = 0 := by
    rw [hPc]; exact mod2_base_add e.base 14 hBaseAlign (by decide) (by have := hWinCode.2; omega)
  have hwin4 : RAMWindow s.pc 4 := by
    rw [hPc]; exact hWinCode.offset (k := 14) (size := 4) (by omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan e.canRead s.pc 4 = true := by
    intro _; rw [hPc]; exact map_code_span e.base 14 4 (by omega) hImgRead hWinCode.noWrap
  have hmap2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan e.canRead s.pc 2 = true := by
    intro _; rw [hPc]; exact map_code_span e.base 14 2 (by omega) hImgRead hWinCode.noWrap
  have hmap2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan e.canRead (s.pc + 2#64) 2 = true := by
    intro _; rw [hPc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact map_code_span e.base 16 2 (by omega) hImgRead hWinCode.noWrap
  have hread4 : readValue s.mem s.pc 4 = 0x00d60023#32 := by
    rw [hPc, readValue_code_4 s e.base 22 linkedByte 14 (by omega) hCode]; decide
  have hrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hPc, readValue_code_2 s e.base 22 linkedByte 14 (by omega) hCode]; decide
  have hwin' : RAMWindow (s.reg 12#5 + (0#12 : BitVec 12).signExtend 64) 1 := by simpa using hWinOut
  obtain ⟨m', hret, hbm', hvm'⟩ := retire_store_byte m s hAgree hBoard 12#5 13#5 0#12 hwin'
  have hvm'' : StateAgrees e.canRead m' (cpuStep s inst5) := by
    have hs0 : (0#12 : BitVec 12).signExtend 64 = 0#64 := by decide
    rw [cpuStep_i5]
    simpa [hs0, BitVec.add_zero] using hvm'
  have hstep := stepScalar_base m m' s hAgree hBoard hmod2 hwin4 hmap4 hmap2a hmap2b
    0x00d60023#32 hread4 hrvc inst5 (dec5 m hBoard) hret
  exact ⟨m', hstep, hbm', hvm''⟩

private theorem step_6 (e : Env) (m : SailMachine) (s : CPU)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees e.canRead m s)
    (hBaseAlign : e.base.toNat % 4 = 0) (hWinCode : RAMWindow e.base 24)
    (hImgRead : ∀ p, Within e.base.toNat 24 p → e.canRead p 1 = true)
    (hPc : s.pc = e.base + BitVec.ofNat 64 18)
    (hCode : ∀ i < 22, s.mem (e.base + BitVec.ofNat 64 i) = linkedByte i) :
    ∃ m', stepScalar.run m = .ok (some inst6) m' ∧
      ScalarBoard m' ∧ StateAgrees e.canRead m' (cpuStep s inst6) := by
  have hmod2 : s.pc.toNat % 2 = 0 := by
    rw [hPc]; exact mod2_base_add e.base 18 hBaseAlign (by decide) (by have := hWinCode.2; omega)
  have hwin2 : RAMWindow s.pc 2 := by
    rw [hPc]; exact hWinCode.offset (k := 18) (size := 2) (by omega)
  have hwin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := by
    intro h; exfalso
    have hpcNat : s.pc.toNat = e.base.toNat + 18 := by
      rw [hPc, BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : 18 < 2 ^ 64),
        Nat.mod_eq_of_lt (by have := hWinCode.2; omega)]
    have hal : (s.pc.toNat : Int).tmod 4 = 0 := by
      simpa [is_aligned_vaddr, is_aligned_paddr, Sail.BitVec.toNatInt] using h
    have ht : (Int.ofNat s.pc.toNat).tmod (↑(4 : Nat) : Int) = Int.ofNat (s.pc.toNat % 4) :=
      Int.ofNat_tmod s.pc.toNat 4
    change (Int.ofNat s.pc.toNat).tmod (↑(4 : Nat) : Int) = 0 at hal
    rw [ht] at hal
    have hmod4 : s.pc.toNat % 4 = 0 := Int.ofNat.inj hal
    omega
  have hmap2 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan e.canRead s.pc 2 = true := by
    intro _; rw [hPc]; exact map_code_span e.base 18 2 (by omega) hImgRead hWinCode.noWrap
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan e.canRead s.pc 4 = true := by
    intro h; exfalso
    have hpcNat : s.pc.toNat = e.base.toNat + 18 := by
      rw [hPc, BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : 18 < 2 ^ 64),
        Nat.mod_eq_of_lt (by have := hWinCode.2; omega)]
    have hal : (s.pc.toNat : Int).tmod 4 = 0 := by
      simpa [is_aligned_vaddr, is_aligned_paddr, Sail.BitVec.toNatInt] using h
    have ht : (Int.ofNat s.pc.toNat).tmod (↑(4 : Nat) : Int) = Int.ofNat (s.pc.toNat % 4) :=
      Int.ofNat_tmod s.pc.toNat 4
    change (Int.ofNat s.pc.toNat).tmod (↑(4 : Nat) : Int) = 0 at hal
    rw [ht] at hal
    have hmod4 : s.pc.toNat % 4 = 0 := Int.ofNat.inj hal
    omega
  have hread2 : readValue s.mem s.pc 2 = 0x4501#16 := by
    rw [hPc, readValue_code_2 s e.base 22 linkedByte 18 (by omega) hCode]; decide
  have hrvc : isRVC (0x4501#16 : BitVec 16) = true := by decide
  let fall := (cpuAdvance s 2).pc
  let next := setNextPC m fall
  have hrn := hAgree.regs.next fall
  have hexp : (executeSupported inst6).run next =
      .ok (.ExecuteAs (.Make_instruction_I (.ITYPE (0#12, .Regidx 0#5, .Regidx 10#5, .ADDI)))) next := by
    dsimp only [executeSupported, executeScalar, inst6]; rfl
  have hexec := exec_ITYPE next s hrn 0#12 0#5 10#5 .ADDI
  have hreg0 : s.reg 0#5 = 0#64 := rfl
  have hexec' : (executeSupported (.Make_instruction_I (.ITYPE (0#12, .Regidx 0#5, .Regidx 10#5, .ADDI)))).run next =
      .ok (.Retire_Success ()) (writeGpr next 10#5 0#64) := by
    simpa [hreg0, show (0#12 : BitVec 12).signExtend 64 = 0#64 by decide] using hexec
  obtain ⟨m', hret, hbm', hvm'⟩ :=
    retire_gpr_expanded m s hAgree hBoard 2 inst6
      (.Make_instruction_I (.ITYPE (0#12, .Regidx 0#5, .Regidx 10#5, .ADDI)))
      10#5 0#64 hexp hexec'
  have hstep := stepScalar_rvc m m' s hAgree hBoard hmod2 hwin2 hwin4 hmap2 hmap4
    0x4501#16 hread2 hrvc inst6 (dec6 m hBoard) hret
  exact ⟨m', hstep, hbm', hvm'⟩

private theorem step_7 (e : Env) (m : SailMachine) (s : CPU)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees e.canRead m s)
    (hBaseAlign : e.base.toNat % 4 = 0) (hWinCode : RAMWindow e.base 24)
    (hImgRead : ∀ p, Within e.base.toNat 24 p → e.canRead p 1 = true)
    (hPc : s.pc = e.base + BitVec.ofNat 64 20)
    (hCode : ∀ i < 22, s.mem (e.base + BitVec.ofNat 64 i) = linkedByte i)
    (hRaEven : (s.reg 1#5).toNat % 2 = 0) :
    ∃ m', stepScalar.run m = .ok (some inst7) m' ∧
      ScalarBoard m' ∧ StateAgrees e.canRead m' (cpuStep s inst7) := by
  have hmod2 : s.pc.toNat % 2 = 0 := by
    rw [hPc]; exact mod2_base_add e.base 20 hBaseAlign (by decide) (by have := hWinCode.2; omega)
  have hwin2 : RAMWindow s.pc 2 := by
    rw [hPc]; exact hWinCode.offset (k := 20) (size := 2) (by omega)
  have hwin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := by
    intro _; rw [hPc]; exact hWinCode.offset (k := 20) (size := 4) (by omega)
  have hmap2 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan e.canRead s.pc 2 = true := by
    intro _; rw [hPc]; exact map_code_span e.base 20 2 (by omega) hImgRead hWinCode.noWrap
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan e.canRead s.pc 4 = true := by
    intro _; rw [hPc]; exact map_code_span e.base 20 4 (by omega) hImgRead hWinCode.noWrap
  have hread2 : readValue s.mem s.pc 2 = 0x8082#16 := by
    rw [hPc, readValue_code_2 s e.base 22 linkedByte 20 (by omega) hCode]; decide
  have hrvc : isRVC (0x8082#16 : BitVec 16) = true := by decide
  let fall := (cpuAdvance s 2).pc
  let next := setNextPC m fall
  have hbn := hBoard.of_system (SystemRegistersAgree.setNextPC m fall)
  have hrn := hAgree.regs.next fall
  have hexp : (executeSupported inst7).run next =
      .ok (.ExecuteAs (.Make_instruction_J (.JALR (0#12, .Regidx 1#5, .Regidx 0#5)))) next := by
    dsimp only [executeSupported, executeScalar, inst7]; rfl
  have hexec := run_JALR_zero next s hrn hbn 1#5 0#5 fall (lookup_setNextPC m fall) hRaEven
  have hexec' : (executeSupported (.Make_instruction_J (.JALR (0#12, .Regidx 1#5, .Regidx 0#5)))).run next =
      .ok (.Retire_Success ()) (writeGpr (setNextPC next (s.reg 1#5)) 0#5 fall) := hexec
  obtain ⟨m', hret, hbm', hvm'⟩ :=
    retire_jump_expanded m s hAgree hBoard 2 inst7
      (.Make_instruction_J (.JALR (0#12, .Regidx 1#5, .Regidx 0#5)))
      (s.reg 1#5) hexp hexec'
  have hvm'' : StateAgrees e.canRead m' (cpuStep s inst7) := by
    rw [cpuStep_i7, mask1_eq_of_even _ hRaEven]
    exact hvm'
  have hstep := stepScalar_rvc m m' s hAgree hBoard hmod2 hwin2 hwin4 hmap2 hmap4
    0x8082#16 hread2 hrvc inst7 (dec7 m hBoard) hret
  exact ⟨m', hstep, hbm', hvm''⟩

/-! ## Symbolic Execution & Trace Projection -/

private theorem eval_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hfix : fixEnv e)
    (hadm : Admissible (argsList a) (spec.stackBound .riscv64 m a) (spec.readable m a) (spec.writable m a) e m) :
    ∃ fSail fCpu evs, SailWalk e.canRead e.sail e.cpu fSail fCpu evs ∧
      spec.Guarantees .riscv64 stepBound (stack e) m a (project e fCpu evs) ∧
      Returned e ⟨fSail, fCpu⟩ ∧
      ((project e fCpu evs).reads =
        ([addr a.flags] ++ (List.range 8).map fun j => addr a.flag_index + BitVec.ofNat 64 j).filter
          (nonStackImageFilter e) ∧
       (project e fCpu evs).writes = [addr a.out] ∧
       (project e fCpu evs).calls = [] ∧
       (project e fCpu evs).effects = [] ∧
       (project e fCpu evs).steps = 8) := by
  rcases hfix with ⟨htext, hentOff, hbound0, hview, hboard, hplaced, himgRead, hrw, _⟩
  have hBoard0 : Board e.base e.sail := hboard ▸ hadm.board
  have hAgree0 : StateAgrees e.canRead e.sail e.cpu := hview ▸ hadm.view
  have hPlaced0 : Loaded e.base e.cpu := hplaced ▸ hadm.placed
  rcases hPlaced0 with ⟨hWinCode, hBaseAlign, hCode22⟩
  have hCode : ∀ i < 22, e.cpu.mem (e.base + BitVec.ofNat 64 i) = linkedByte i := by
    intro i hi; exact hCode22 i (by rw [bytes0_size]; exact hi)
  have hImgRead0 : ∀ p, Within e.base.toNat 24 p → e.canRead p 1 = true :=
    himgRead ▸ hadm.imageRead
  have hpc0 : e.cpu.pc = e.base + BitVec.ofNat 64 0 := by rw [hadm.pc, hentOff]
  have hpc_add : ∀ k n : Nat,
      (e.base + BitVec.ofNat 64 k) + BitVec.ofNat 64 n = e.base + BitVec.ofNat 64 (k + n) := by
    intro k n; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have ha0 : e.cpu.reg 10#5 = addr a.flags := by
    simpa [argsList] using hadm.argRegs 0 (by simp [argsList])
  have ha1 : e.cpu.reg 11#5 = addr a.flag_index := by
    simpa [argsList] using hadm.argRegs 1 (by simp [argsList])
  have ha2 : e.cpu.reg 12#5 = addr a.out := by
    simpa [argsList] using hadm.argRegs 2 (by simp [argsList])
  rcases hent with ⟨hFlagsFit, hIdxAlign, hIdxFit, hIdxLt, hOutFit, _hOutApartFlags, _hOutApartIdx⟩
  have hCanFlags : e.canRead (addr a.flags) 1 = true :=
    hadm.readPerm _ (Or.inl (within_singleton hFlagsFit))
  have hWinFlags : RAMWindow (addr a.flags) 1 := hrw _ hCanFlags
  have hCanIdx : canReadSpan e.canRead (addr a.flag_index) 8 = true := by
    apply canReadSpan_of
    intro j hj
    exact hadm.readPerm _ (Or.inr (by
      change Within a.flag_index 8 (addr a.flag_index + BitVec.ofNat 64 j)
      simpa using addr_within_sub hIdxFit (off := 0) (by omega) hj))
  have hWinIdx : RAMWindow (addr a.flag_index) 8 :=
    ramWindow8_of (by
      unfold Fits at hIdxFit
      dsimp only [addr, Lantern.Reference.addr]
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      exact hIdxFit)
      hrw (fun j hj => hadm.readPerm _ (Or.inr (by
        change Within a.flag_index 8 (addr a.flag_index + BitVec.ofNat 64 j)
        simpa using addr_within_sub hIdxFit (off := 0) (by omega) hj)))
  have hIdxMod8 : (addr a.flag_index).toNat % 8 = 0 := by
    have hlt : a.flag_index < 2 ^ 64 := by unfold Fits at hIdxFit; omega
    dsimp only [addr, Lantern.Reference.addr]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    exact hIdxAlign
  have hOutWr : spec.writable m a (addr a.out) := within_singleton hOutFit
  have hCanOut : e.canRead (addr a.out) 1 = true := (hadm.writePerm _ hOutWr).1
  have hWinOut : RAMWindow (addr a.out) 1 := hrw _ hCanOut
  -- Step 0: inst0 (lbu a3, 0(a0))
  obtain ⟨m1, hstep0, hBoard1, hAgree1⟩ :=
    step_0 e e.sail e.cpu hBoard0 hAgree0 hBaseAlign hWinCode hImgRead0 hpc0 hCode
      (by rw [ha0]; exact hCanFlags) (by rw [ha0]; exact hWinFlags)
  obtain ⟨s1, hs1_eq⟩ : ∃ s1 : CPU, s1 = cpuStep e.cpu inst0 := ⟨_, rfl⟩
  rw [← hs1_eq] at hAgree1
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 4 := by
    rw [hs1_eq, cpuStep_i0, cpuPut_pc, cpuAdvance_pc, hpc0, hpc_add]
  have hs1_mem : s1.mem = e.cpu.mem := by rw [hs1_eq, cpuStep_i0, cpuPut_mem, cpuAdvance_mem]
  have hs1_reg : ∀ r : Reg, r ≠ 13#5 → s1.reg r = e.cpu.reg r := fun r hr => by
    rw [hs1_eq, cpuStep_i0, cpuPut_reg_ne _ _ _ _ hr, cpuAdvance_reg]
  have hs1_a3 : s1.reg 13#5 = (m (addr a.flags)).zeroExtend 64 := by
    rw [hs1_eq, cpuStep_i0, cpuPut_reg_eq _ _ _ (by decide), ha0, hadm.memory]
  have hs1_code : ∀ i < 22, s1.mem (e.base + BitVec.ofNat 64 i) = linkedByte i := by
    rw [hs1_mem]; exact hCode
  -- Step 1: inst1 (c.ld a4, 0(a1))
  obtain ⟨m2, hstep1, hBoard2, hAgree2⟩ :=
    step_1 e m1 s1 hBoard1 hAgree1 hBaseAlign hWinCode hImgRead0 hs1_pc hs1_code
      (by rw [hs1_reg 11#5 (by decide), ha1]; exact hCanIdx)
      (by rw [hs1_reg 11#5 (by decide), ha1]; exact hWinIdx)
      (by rw [hs1_reg 11#5 (by decide), ha1]; exact hIdxMod8)
  obtain ⟨s2, hs2_eq⟩ : ∃ s2 : CPU, s2 = cpuStep s1 inst1 := ⟨_, rfl⟩
  rw [← hs2_eq] at hAgree2
  have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 6 := by
    rw [hs2_eq, cpuStep_i1, cpuPut_pc, cpuAdvance_pc, hs1_pc, hpc_add]
  have hs2_mem : s2.mem = e.cpu.mem := by rw [hs2_eq, cpuStep_i1, cpuPut_mem, cpuAdvance_mem, hs1_mem]
  have hs2_reg : ∀ r : Reg, r ≠ 14#5 → s2.reg r = s1.reg r := fun r hr => by
    rw [hs2_eq, cpuStep_i1, cpuPut_reg_ne _ _ _ _ hr, cpuAdvance_reg]
  have hs2_a4_toNat : (s2.reg 14#5).toNat = u64At m a.flag_index := by
    rw [hs2_eq, cpuStep_i1, cpuPut_reg_eq _ _ _ (by decide),
      hs1_reg 11#5 (by decide), ha1, hs1_mem]
    have hmeq : e.cpu.mem = m := funext hadm.memory
    rw [hmeq, read64Mem_eq_u64At m a.flag_index hIdxFit]
  have hs2_code : ∀ i < 22, s2.mem (e.base + BitVec.ofNat 64 i) = linkedByte i := by
    rw [hs2_mem]; exact hCode
  -- Step 2: inst2 (c.li a5, 1)
  obtain ⟨m3, hstep2, hBoard3, hAgree3⟩ :=
    step_2 e m2 s2 hBoard2 hAgree2 hBaseAlign hWinCode hImgRead0 hs2_pc hs2_code
  obtain ⟨s3, hs3_eq⟩ : ∃ s3 : CPU, s3 = cpuStep s2 inst2 := ⟨_, rfl⟩
  rw [← hs3_eq] at hAgree3
  have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 8 := by
    rw [hs3_eq, cpuStep_i2, cpuPut_pc, cpuAdvance_pc, hs2_pc, hpc_add]
  have hs3_mem : s3.mem = e.cpu.mem := by rw [hs3_eq, cpuStep_i2, cpuPut_mem, cpuAdvance_mem, hs2_mem]
  have hs3_reg : ∀ r : Reg, r ≠ 15#5 → s3.reg r = s2.reg r := fun r hr => by
    rw [hs3_eq, cpuStep_i2, cpuPut_reg_ne _ _ _ _ hr, cpuAdvance_reg]
  have hs3_a5 : s3.reg 15#5 = 1#64 := by
    rw [hs3_eq, cpuStep_i2, cpuPut_reg_eq _ _ _ (by decide)]
  have hs3_code : ∀ i < 22, s3.mem (e.base + BitVec.ofNat 64 i) = linkedByte i := by
    rw [hs3_mem]; exact hCode
  -- Step 3: inst3 (sll a5, a5, a4)
  obtain ⟨m4, hstep3, hBoard4, hAgree4⟩ :=
    step_3 e m3 s3 hBoard3 hAgree3 hBaseAlign hWinCode hImgRead0 hs3_pc hs3_code
  obtain ⟨s4, hs4_eq⟩ : ∃ s4 : CPU, s4 = cpuStep s3 inst3 := ⟨_, rfl⟩
  rw [← hs4_eq] at hAgree4
  have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 12 := by
    rw [hs4_eq, cpuStep_i3, cpuPut_pc, cpuAdvance_pc, hs3_pc, hpc_add]
  have hs4_mem : s4.mem = e.cpu.mem := by rw [hs4_eq, cpuStep_i3, cpuPut_mem, cpuAdvance_mem, hs3_mem]
  have hs4_reg : ∀ r : Reg, r ≠ 15#5 → s4.reg r = s3.reg r := fun r hr => by
    rw [hs4_eq, cpuStep_i3, cpuPut_reg_ne _ _ _ _ hr, cpuAdvance_reg]
  have hs4_a5 : s4.reg 15#5 = 1#64 <<< u64At m a.flag_index := by
    rw [hs4_eq, cpuStep_i3, cpuPut_reg_eq _ _ _ (by decide), hs3_a5,
      hs3_reg 14#5 (by decide)]
    have hsh : ((s2.reg 14#5).setWidth 6).toNat = u64At m a.flag_index := by
      rw [BitVec.toNat_setWidth, hs2_a4_toNat, Nat.mod_eq_of_lt (by omega)]
    rw [hsh]
  have hs4_code : ∀ i < 22, s4.mem (e.base + BitVec.ofNat 64 i) = linkedByte i := by
    rw [hs4_mem]; exact hCode
  -- Step 4: inst4 (c.or a3, a5)
  obtain ⟨m5, hstep4, hBoard5, hAgree5⟩ :=
    step_4 e m4 s4 hBoard4 hAgree4 hBaseAlign hWinCode hImgRead0 hs4_pc hs4_code
  obtain ⟨s5, hs5_eq⟩ : ∃ s5 : CPU, s5 = cpuStep s4 inst4 := ⟨_, rfl⟩
  rw [← hs5_eq] at hAgree5
  have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 14 := by
    rw [hs5_eq, cpuStep_i4, cpuPut_pc, cpuAdvance_pc, hs4_pc, hpc_add]
  have hs5_mem : s5.mem = e.cpu.mem := by rw [hs5_eq, cpuStep_i4, cpuPut_mem, cpuAdvance_mem, hs4_mem]
  have hs5_reg : ∀ r : Reg, r ≠ 13#5 → s5.reg r = s4.reg r := fun r hr => by
    rw [hs5_eq, cpuStep_i4, cpuPut_reg_ne _ _ _ _ hr, cpuAdvance_reg]
  let expByte : BitVec 8 := m (addr a.flags) ||| (1#8 <<< u64At m a.flag_index)
  have hs5_a3_low : (s5.reg 13#5).setWidth 8 = expByte := by
    rw [hs5_eq, cpuStep_i4, cpuPut_reg_eq _ _ _ (by decide),
      hs4_reg 13#5 (by decide), hs3_reg 13#5 (by decide), hs2_reg 13#5 (by decide), hs1_a3, hs4_a5]
    apply BitVec.eq_of_toNat_eq
    have hf_lt : (m (addr a.flags)).toNat < 256 := (m (addr a.flags)).isLt
    obtain ⟨hlt1, hlt2⟩ := shift64_1_eq (u64At m a.flag_index) hIdxLt
    have hlt_or : ((m (addr a.flags)).toNat ||| (1#8 <<< u64At m a.flag_index).toNat) < 2 ^ 8 :=
      Nat.or_lt_two_pow (n := 8) hf_lt hlt2
    simp only [expByte, BitVec.toNat_setWidth, BitVec.toNat_or, BitVec.zeroExtend]
    rw [Nat.mod_eq_of_lt (by omega : (m (addr a.flags)).toNat < 2 ^ 64), hlt1,
      Nat.mod_eq_of_lt hlt_or]
  have hs5_code : ∀ i < 22, s5.mem (e.base + BitVec.ofNat 64 i) = linkedByte i := by
    rw [hs5_mem]; exact hCode
  have hs5_a2 : s5.reg 12#5 = addr a.out := by
    rw [hs5_reg 12#5 (by decide), hs4_reg 12#5 (by decide), hs3_reg 12#5 (by decide),
      hs2_reg 12#5 (by decide), hs1_reg 12#5 (by decide), ha2]
  -- Step 5: inst5 (sb a3, 0(a2))
  obtain ⟨m6, hstep5, hBoard6, hAgree6⟩ :=
    step_5 e m5 s5 hBoard5 hAgree5 hBaseAlign hWinCode hImgRead0 hs5_pc hs5_code
      (by rw [hs5_a2]; exact hWinOut)
  obtain ⟨s6, hs6_eq⟩ : ∃ s6 : CPU, s6 = cpuStep s5 inst5 := ⟨_, rfl⟩
  rw [← hs6_eq] at hAgree6
  have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 18 := by
    rw [hs6_eq, cpuStep_i5]; dsimp only; rw [cpuAdvance_pc, hs5_pc, hpc_add]
  have hs6_mem : s6.mem = writeMem1 e.cpu.mem (addr a.out) expByte := by
    rw [hs6_eq, cpuStep_i5]; dsimp only; rw [hs5_mem, hs5_a2, hs5_a3_low]
  have hs6_reg : ∀ r : Reg, s6.reg r = s5.reg r := fun r => by
    rw [hs6_eq, cpuStep_i5]; rfl
  have hs6_code : ∀ i < 22, s6.mem (e.base + BitVec.ofNat 64 i) = linkedByte i := by
    intro i hi
    rw [hs6_mem]
    have hne : e.base + BitVec.ofNat 64 i ≠ addr a.out := by
      intro heq
      have himg : Contract.image e (addr a.out) := by
        rw [← heq]
        change Within e.base.toNat e.textBytes (e.base + BitVec.ofNat 64 i)
        have hi64 : i < 2 ^ 64 := by omega
        unfold Within
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi64,
          Nat.mod_eq_of_lt (by have := hWinCode.noWrap; omega), htext]
        omega
      exact hadm.dataApart (addr a.out) hOutWr himg
    change (if e.base + BitVec.ofNat 64 i = addr a.out then expByte else e.cpu.mem (e.base + BitVec.ofNat 64 i)) = _
    simp only [hne, ↓reduceIte]
    exact hCode i hi
  -- Step 6: inst6 (c.li a0, 0)
  obtain ⟨m7, hstep6, hBoard7, hAgree7⟩ :=
    step_6 e m6 s6 hBoard6 hAgree6 hBaseAlign hWinCode hImgRead0 hs6_pc hs6_code
  obtain ⟨s7, hs7_eq⟩ : ∃ s7 : CPU, s7 = cpuStep s6 inst6 := ⟨_, rfl⟩
  rw [← hs7_eq] at hAgree7
  have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 20 := by
    rw [hs7_eq, cpuStep_i6, cpuPut_pc, cpuAdvance_pc, hs6_pc, hpc_add]
  have hs7_mem : s7.mem = s6.mem := by rw [hs7_eq, cpuStep_i6, cpuPut_mem, cpuAdvance_mem]
  have hs7_reg : ∀ r : Reg, r ≠ 10#5 → s7.reg r = s6.reg r := fun r hr => by
    rw [hs7_eq, cpuStep_i6, cpuPut_reg_ne _ _ _ _ hr, cpuAdvance_reg]
  have hs7_a0 : s7.reg 10#5 = 0#64 := by rw [hs7_eq, cpuStep_i6, cpuPut_reg_eq _ _ _ (by decide)]
  have hs7_code : ∀ i < 22, s7.mem (e.base + BitVec.ofNat 64 i) = linkedByte i := by
    rw [hs7_mem]; exact hs6_code
  have hs7_ra_eq : s7.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs7_reg 1#5 (by decide), hs6_reg 1#5, hs5_reg 1#5 (by decide), hs4_reg 1#5 (by decide),
      hs3_reg 1#5 (by decide), hs2_reg 1#5 (by decide), hs1_reg 1#5 (by decide)]
  have hs7_ra_even : (s7.reg 1#5).toNat % 2 = 0 := by rw [hs7_ra_eq]; exact hadm.raEven
  -- Step 7: inst7 (c.jr ra)
  obtain ⟨m8, hstep7, _hBoard8, hAgree8⟩ :=
    step_7 e m7 s7 hBoard7 hAgree7 hBaseAlign hWinCode hImgRead0 hs7_pc hs7_code hs7_ra_even
  obtain ⟨s8, hs8_eq⟩ : ∃ s8 : CPU, s8 = cpuStep s7 inst7 := ⟨_, rfl⟩
  rw [← hs8_eq] at hAgree8
  have hs8_pc : s8.pc = e.cpu.reg 1#5 := by
    rw [hs8_eq, cpuStep_i7]; dsimp only; rw [hs7_ra_eq]; exact mask1_eq_of_even _ hadm.raEven
  have hs8_mem : s8.mem = writeMem1 e.cpu.mem (addr a.out) expByte := by
    rw [hs8_eq, cpuStep_i7]; dsimp only; rw [hs7_mem, hs6_mem]
  have hs8_reg : ∀ r : Reg, s8.reg r = s7.reg r := fun r => by
    rw [hs8_eq, cpuStep_i7]; rfl
  -- Assemble SailWalk
  let evs : List Event :=
    [⟨e.cpu.pc, e.cpu.reg 2#5, dataAccessesAt e.cpu inst0, none⟩,
     ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 inst1, none⟩,
     ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 inst2, none⟩,
     ⟨s3.pc, s3.reg 2#5, dataAccessesAt s3 inst3, none⟩,
     ⟨s4.pc, s4.reg 2#5, dataAccessesAt s4 inst4, none⟩,
     ⟨s5.pc, s5.reg 2#5, dataAccessesAt s5 inst5, none⟩,
     ⟨s6.pc, s6.reg 2#5, dataAccessesAt s6 inst6, none⟩,
     ⟨s7.pc, s7.reg 2#5, dataAccessesAt s7 inst7, none⟩]
  have hwalk : SailWalk e.canRead e.sail e.cpu m8 s8 evs :=
    .step rfl hstep0 hs1_eq hAgree1
      (.step rfl hstep1 hs2_eq hAgree2
        (.step rfl hstep2 hs3_eq hAgree3
          (.step rfl hstep3 hs4_eq hAgree4
            (.step rfl hstep4 hs5_eq hAgree5
              (.step rfl hstep5 hs6_eq hAgree6
                (.step rfl hstep6 hs7_eq hAgree7
                  (.last rfl hstep7 hs8_eq hAgree8)))))))
  have hstatus : (s8.reg 10#5).toNat = Status.OK := by
    rw [hs8_reg 10#5, hs7_a0]; rfl
  have hres_byte : byteAt s8.mem a.out = expectedFlags m a := by
    apply UInt8.eq_of_toBitVec_eq
    change s8.mem (addr a.out) = (expectedFlags m a).toBitVec
    rw [hs8_mem]
    change (if addr a.out = addr a.out then expByte else e.cpu.mem (addr a.out)) = _
    simp only [↓reduceIte, expectedFlags_eq m a hIdxLt]; rfl
  have hpres : ∀ p, ¬spec.writable m a p → ¬Contract.stack e p → s8.mem p = m p := by
    intro p hnw _
    have hne : p ≠ addr a.out := fun heq => hnw (heq ▸ hOutWr)
    rw [hs8_mem]
    change (if p = addr a.out then expByte else e.cpu.mem p) = m p
    simp only [hne, ↓reduceIte, hadm.memory]
  have hret : Returned e ⟨m8, s8⟩ := by
    refine ⟨?_, ?_⟩
    · exact hs8_pc
    · intro r hr
      simp only [lp64dPreservedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
      have hne10 : BitVec.ofNat 5 r ≠ 10#5 := by
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have hne13 : BitVec.ofNat 5 r ≠ 13#5 := by
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have hne14 : BitVec.ofNat 5 r ≠ 14#5 := by
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have hne15 : BitVec.ofNat 5 r ≠ 15#5 := by
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      change s8.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)
      rw [hs8_reg, hs7_reg _ hne10, hs6_reg, hs5_reg _ hne13, hs4_reg _ hne15,
        hs3_reg _ hne15, hs2_reg _ hne14, hs1_reg _ hne13]
  -- Trace projection
  have hda0 : dataAccessesAt e.cpu inst0 = [⟨false, addr a.flags, 1⟩] := by
    simp [dataAccessesAt, inst0, ha0]
  have hda1 : dataAccessesAt s1 inst1 = [⟨false, addr a.flag_index, 8⟩] := by
    simp [dataAccessesAt, inst1, hs1_reg 11#5 (by decide), ha1]
  have hda2 : dataAccessesAt s2 inst2 = [] := rfl
  have hda3 : dataAccessesAt s3 inst3 = [] := rfl
  have hda4 : dataAccessesAt s4 inst4 = [] := rfl
  have hda5 : dataAccessesAt s5 inst5 = [⟨true, addr a.out, 1⟩] := by
    simp [dataAccessesAt, inst5, hs5_a2]
  have hda6 : dataAccessesAt s6 inst6 = [] := rfl
  have hda7 : dataAccessesAt s7 inst7 = [] := rfl
  have hreads_eq : (project e s8 evs).reads =
      ([addr a.flags] ++ (List.range 8).map fun j => addr a.flag_index + BitVec.ofNat 64 j).filter
        (nonStackImageFilter e) := by
    dsimp only [project, Contract.dataBytes]
    have hfl : evs.flatMap Event.accesses =
        [⟨false, addr a.flags, 1⟩, ⟨false, addr a.flag_index, 8⟩, ⟨true, addr a.out, 1⟩] := by
      simp [evs, hda0, hda1, hda2, hda3, hda4, hda5, hda6, hda7]
    rw [hfl]
    have hflt : ([⟨false, addr a.flags, 1⟩, ⟨false, addr a.flag_index, 8⟩, ⟨true, addr a.out, 1⟩] :
        List DataAccess).filter (fun a => a.write == false) =
        [⟨false, addr a.flags, 1⟩, ⟨false, addr a.flag_index, 8⟩] := rfl
    have hr1 : DataAccess.addresses ⟨false, addr a.flags, 1⟩ = [addr a.flags] := by
      simp [DataAccess.addresses, List.range_succ]
    have hr8 : DataAccess.addresses ⟨false, addr a.flag_index, 8⟩ =
        (List.range 8).map (fun j => addr a.flag_index + BitVec.ofNat 64 j) := rfl
    rw [hflt, List.flatMap_cons, List.flatMap_cons, List.flatMap_nil, List.append_nil, hr1, hr8]
    rfl
  have hout_nsi : nonStackImageFilter e (addr a.out) = true := by
    have hns : ¬Contract.stack e (addr a.out) := fun h => (hadm.stackApart _ h).2.2 hOutWr
    have hni : ¬Contract.image e (addr a.out) := fun h => hadm.dataApart _ hOutWr h
    simp [nonStackImageFilter, hns, hni]
  have hwrites_eq : (project e s8 evs).writes = [addr a.out] := by
    dsimp only [project, Contract.dataBytes]
    have hfl : evs.flatMap Event.accesses =
        [⟨false, addr a.flags, 1⟩, ⟨false, addr a.flag_index, 8⟩, ⟨true, addr a.out, 1⟩] := by
      simp [evs, hda0, hda1, hda2, hda3, hda4, hda5, hda6, hda7]
    rw [hfl]
    have hflt : ([⟨false, addr a.flags, 1⟩, ⟨false, addr a.flag_index, 8⟩, ⟨true, addr a.out, 1⟩] :
        List DataAccess).filter (fun a => a.write == true) = [⟨true, addr a.out, 1⟩] := rfl
    have hw1 : DataAccess.addresses ⟨true, addr a.out, 1⟩ = [addr a.out] := by
      simp [DataAccess.addresses, List.range_succ]
    rw [hflt, List.flatMap_cons, List.flatMap_nil, List.append_nil, hw1]
    change ([addr a.out].filter (nonStackImageFilter e)) = [addr a.out]
    simp [hout_nsi]
  have hcalls_eq : (project e s8 evs).calls = [] := by
    simp [project, Contract.calls, evs]
  have hsp_all : ∀ ev ∈ evs, ev.sp = e.cpu.reg 2#5 := by
    intro ev hev
    have hs1_sp : s1.reg 2#5 = e.cpu.reg 2#5 := hs1_reg 2#5 (by decide)
    have hs2_sp : s2.reg 2#5 = e.cpu.reg 2#5 := (hs2_reg 2#5 (by decide)).trans hs1_sp
    have hs3_sp : s3.reg 2#5 = e.cpu.reg 2#5 := (hs3_reg 2#5 (by decide)).trans hs2_sp
    have hs4_sp : s4.reg 2#5 = e.cpu.reg 2#5 := (hs4_reg 2#5 (by decide)).trans hs3_sp
    have hs5_sp : s5.reg 2#5 = e.cpu.reg 2#5 := (hs5_reg 2#5 (by decide)).trans hs4_sp
    have hs6_sp : s6.reg 2#5 = e.cpu.reg 2#5 := (hs6_reg 2#5).trans hs5_sp
    have hs7_sp : s7.reg 2#5 = e.cpu.reg 2#5 := (hs7_reg 2#5 (by decide)).trans hs6_sp
    simp only [evs, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [hs1_sp, hs2_sp, hs3_sp, hs4_sp, hs5_sp, hs6_sp, hs7_sp]
  have hstk0 : (project e s8 evs).stack = 0 := by
    apply stackUse_eq_zero_of_sp
    exact hsp_all
  have hreads_ok : ∀ p ∈ (project e s8 evs).reads, spec.readable m a p ∨ spec.writable m a p := by
    intro p hp
    rw [hreads_eq, List.mem_filter] at hp
    rcases List.mem_append.mp hp.1 with h1 | h2
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
      subst h1
      exact Or.inl (Or.inl (within_singleton hFlagsFit))
    · rw [List.mem_map] at h2
      rcases h2 with ⟨j, hj, rfl⟩
      exact Or.inl (Or.inr (by
        change Within a.flag_index 8 (addr a.flag_index + BitVec.ofNat 64 j)
        simpa using addr_within_sub hIdxFit (off := 0) (by omega) (List.mem_range.mp hj)))
  have hwrites_ok : ∀ p ∈ (project e s8 evs).writes, spec.writable m a p := by
    intro p hp
    rw [hwrites_eq] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp
    exact hOutWr
  refine ⟨m8, s8, evs, hwalk, ?_, hret, hreads_eq, hwrites_eq, hcalls_eq, rfl, rfl⟩
  exact
    { result := ⟨hstatus, hres_byte⟩
      writes := fun p hp => Or.inl (hwrites_ok p hp)
      reads := fun p hp => (hreads_ok p hp).elim Or.inl (fun hw => Or.inr (Or.inl hw))
      unchanged := fun p hnw _ hns => hpres p hnw hns
      rollback := fun h => absurd hstatus h
      noFailedEffects := fun h => absurd hstatus h
      calls := by rw [hcalls_eq]; simp
      stack := by rw [hstk0]; change 0 ≤ 0; omega
      steps := by simp [project, evs, stepBound]
      effects := rfl }

theorem equal : spec.Equal .riscv64 stepBound machine := by
  intro e m a hent ⟨hfix, hadm⟩
  obtain ⟨fSail, fCpu, evs, hwalk, hguar, hret, _⟩ := eval_fn e m a hent hfix hadm
  refine ⟨⟨⟨fSail, fCpu⟩, project e fCpu evs, evs, ?_, rfl⟩, ?_⟩
  · rw [hfix.2.2.2.2.2.2.2.2]; exact hwalk
  · rintro ⟨fSail', fCpu'⟩ run' ⟨evs', hw', hproj⟩
    rw [hfix.2.2.2.2.2.2.2.2] at hw'
    obtain ⟨rfl, hcpu, rfl⟩ := SailWalk.unique hwalk hw'
    cases hcpu
    rw [hproj]
    exact ⟨hguar, hret⟩

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hent1 hent2 ⟨hfix1, hadm1⟩ ⟨hfix2, hadm2⟩ hpub _ hex1 hex2
  obtain ⟨m1', f1', evs1, hwalk1, _, _, hrd1, hwr1, hcl1, heff1, hst1⟩ :=
    eval_fn e₁ m₁ a hent1 hfix1 hadm1
  obtain ⟨m2', f2', evs2, hwalk2, _, _, hrd2, hwr2, hcl2, heff2, hst2⟩ :=
    eval_fn e₂ m₂ a hent2 hfix2 hadm2
  rcases hex1 with ⟨evs1', hw1', rfl⟩
  rcases hex2 with ⟨evs2', hw2', rfl⟩
  rw [hfix1.2.2.2.2.2.2.2.2] at hw1'
  rw [hfix2.2.2.2.2.2.2.2.2] at hw2'
  obtain ⟨rfl, hcpu1, rfl⟩ := SailWalk.unique hwalk1 hw1'
  obtain ⟨rfl, hcpu2, rfl⟩ := SailWalk.unique hwalk2 hw2'
  have hfilt : nonStackImageFilter e₁ = nonStackImageFilter e₂ := nonStackImageFilter_eq hpub
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← hcpu1, ← hcpu2, hrd1, hrd2, hfilt]
  · rw [← hcpu1, ← hcpu2, hwr1, hwr2]
  · rw [← hcpu1, ← hcpu2]; exact hcl1.trans hcl2.symm
  · exact heff1.trans heff2.symm
  · exact hst1.trans hst2.symm

namespace Witness

private def nvBase : Addr := 0x80001000#64
private def nvArgs : Args := ⟨0x80020000, 0x80020100, 0x80020200⟩
private def nvSp : Addr := 0x80010000#64
private def nvRa : Addr := 0x80004000#64

private def nvMem (p : Addr) : BitVec 8 :=
  if _h : 0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + 22 then
    linkedByte (p.toNat - 0x80001000)
  else if p = addr nvArgs.flags then 0x05#8
  else if p = addr nvArgs.flag_index then 0x03#8
  else 0#8

private def nvRegFn (r : Reg) : Addr :=
  if r = 1#5 then nvRa
  else if r = 2#5 then nvSp
  else if r = 10#5 then addr nvArgs.flags
  else if r = 11#5 then addr nvArgs.flag_index
  else if r = 12#5 then addr nvArgs.out
  else 0#64

private def nvCpu : CPU :=
  { pc := nvBase, regs := nvRegFn, mem := nvMem }

private def nvCanRead (p : Addr) (n : Nat) : Bool :=
  (0x80001000 ≤ p.toNat ∧ p.toNat + n ≤ 0x80001018) ∨
  (0x80020000 ≤ p.toNat ∧ p.toNat + n ≤ 0x80020001) ∨
  (0x80020100 ≤ p.toNat ∧ p.toNat + n ≤ 0x80020108) ∨
  (0x80020200 ≤ p.toNat ∧ p.toNat + n ≤ 0x80020201)

private def nvCanWrite (p : Addr) (n : Nat) : Bool :=
  0x80020200 ≤ p.toNat ∧ p.toNat + n ≤ 0x80020201

private def nvAddrs : List Nat :=
  List.range' 0x80001000 24 ++ List.range' 0x80020000 1 ++
  List.range' 0x80020100 8 ++ List.range' 0x80020200 1

private def nvInitMem : Std.ExtHashMap Nat (BitVec 8) :=
  Std.ExtHashMap.ofList (nvAddrs.map fun p => (p, nvMem (BitVec.ofNat 64 p)))

private def nvSail : SailMachine :=
  scalarStateInit nvCpu.pc nvCpu.reg nvInitMem

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  have hboard : ScalarBoard nvSail := scalarStateInit_board nvCpu.pc nvCpu.reg nvInitMem
  have hregs : RegistersAgree nvSail nvCpu := scalarStateInit_regsAgree nvCpu nvInitMem
  have hram : RAMAgrees nvCanRead nvMem nvSail := by
    intro p hp
    have hmem_eq : nvSail.mem = nvInitMem := rfl
    rw [hmem_eq]
    have hnodup : (nvAddrs.map fun q => (q, nvMem (BitVec.ofNat 64 q))).Pairwise
        (fun a b => (a.1 == b.1) = false) := by decide
    have hmem : p.toNat ∈ nvAddrs := by
      dsimp only [nvCanRead] at hp
      rw [decide_eq_true_eq] at hp
      simp only [nvAddrs, List.mem_append, List.mem_range'_1]
      rcases hp with h | h | h | h
      · exact Or.inl (Or.inl (Or.inl ⟨h.1, by omega⟩))
      · exact Or.inl (Or.inl (Or.inr ⟨h.1, by omega⟩))
      · exact Or.inl (Or.inr ⟨h.1, by omega⟩)
      · exact Or.inr ⟨h.1, by omega⟩
    have hpair : (p.toNat, nvMem (BitVec.ofNat 64 p.toNat)) ∈
        nvAddrs.map fun q => (q, nvMem (BitVec.ofNat 64 q)) :=
      List.mem_map.mpr ⟨p.toNat, hmem, rfl⟩
    have hp_eq : BitVec.ofNat 64 p.toNat = p := by simp
    have hmap : nvInitMem.get? p.toNat =
        (Std.ExtHashMap.ofList (nvAddrs.map fun q => (q, nvMem (BitVec.ofNat 64 q))))[p.toNat]? := rfl
    rw [hmap, Std.ExtHashMap.getElem?_ofList_of_mem (beq_self_eq_true p.toNat) hnodup hpair]
    simp [hp_eq]
  let e : Contract.Env :=
    { sail := nvSail
      cpu := nvCpu
      base := nvBase
      textBytes := 24
      entryOffset := 0
      bound := 0
      calleeName := fun _ => ""
      view := StateAgrees nvCanRead nvSail nvCpu
      board := ScalarBoard nvSail
      placed := Loaded nvBase nvCpu
      imageRead := ∀ p, Within nvBase.toNat 24 p → nvCanRead p 1 = true
      canRead := nvCanRead
      canWrite := nvCanWrite
      execRun := SailWalk nvCanRead }
  have hplaced : Loaded nvBase nvCpu := by
    refine ⟨⟨by decide, by decide⟩, by decide, fun i hi => ?_⟩
    have hi22 : i < 22 := by rw [bytes0_size] at hi; exact hi
    have hnat : (nvBase + BitVec.ofNat 64 i).toNat = 0x80001000 + i := by
      simp [nvBase, BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 0x80001000 + i < 2 ^ 64)]
    have hc : 0x80001000 ≤ 0x80001000 + i ∧ 0x80001000 + i < 0x80001000 + 22 := by omega
    dsimp only [nvCpu, nvMem]; simp [hnat, hc]
  have hent : spec.entry nvMem nvArgs := by
    refine ⟨by unfold Fits nvArgs; decide, by decide, by unfold Fits nvArgs; decide, ?_,
      by unfold Fits nvArgs; decide, by unfold Apart nvArgs; decide, by unfold Apart nvArgs; decide⟩
    have h0 : nvMem (addr nvArgs.flag_index) = 0x03#8 := by
      dsimp only [nvMem, nvArgs]
      have hnc : ¬(0x80001000 ≤ (addr 0x80020100).toNat ∧
          (addr 0x80020100).toNat < 0x80001000 + 22) := by decide
      have hnf : addr 0x80020100 ≠ addr 0x80020000 := by decide
      simp [hnf]
    have hnz : ∀ j, 1 ≤ j → j < 8 → nvMem (addr (nvArgs.flag_index + j)) = 0#8 := by
      intro j hj1 hj8
      rcases (by omega : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      · dsimp only [nvMem, nvArgs]; decide
    have hb0 : (byteAt nvMem nvArgs.flag_index).toNat = 3 := by simp only [byteAt, h0]; rfl
    have hb : ∀ j, 1 ≤ j → j < 8 → (byteAt nvMem (nvArgs.flag_index + j)).toNat = 0 := by
      intro j hj1 hj8; simp only [byteAt, hnz j hj1 hj8]; rfl
    have h3 : u64At nvMem nvArgs.flag_index = 3 := by
      simp only [u64At, readLE, Nat.add_assoc, hb0, hb 1 (by omega) (by omega),
        hb 2 (by omega) (by omega), hb 3 (by omega) (by omega), hb 4 (by omega) (by omega),
        hb 5 (by omega) (by omega), hb 6 (by omega) (by omega), hb 7 (by omega) (by omega)]
    rw [h3]; decide
  have hfix : fixEnv e :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun p hp => by
      dsimp only [e, nvCanRead] at hp
      rw [decide_eq_true_eq] at hp
      rcases hp with h | h | h | h <;> exact ⟨by omega, by omega⟩, rfl⟩
  refine ⟨e, nvMem, nvArgs, hent, ⟨hfix, ?_⟩⟩
  refine
    { board := hboard
      view := ⟨hregs, hram⟩
      placed := hplaced
      imageRead := fun p hp => by
        simp only [Within, nvBase] at hp
        have hbn : (0x80001000#64).toNat = 0x80001000 := by decide
        rw [hbn] at hp
        dsimp only [e, nvCanRead]
        rw [decide_eq_true_eq]
        exact Or.inl ⟨hp.1, by omega⟩
      memory := fun _ => rfl
      pc := rfl
      argCount := by decide
      argRegs := fun i hi => by
        match i with
        | 0 => rfl
        | 1 => rfl
        | 2 => rfl
        | n + 3 => simp [argsList] at hi; omega
      argFit := fun x hx => by simp [argsList, nvArgs] at hx; rcases hx with rfl | rfl | rfl <;> decide
      spAligned := by decide
      stackBound := rfl
      stackRAM := by decide
      raEven := by decide
      stackApart := fun p hp => by
        simp only [Contract.stack, e, nvCpu, CPU.reg, nvRegFn, nvSp] at hp
        omega
      dataApart := fun p hp hc => by
        have hp' : Within nvArgs.out 1 p := hp
        unfold Within at hp'; dsimp only [nvArgs] at hp'
        have hc' : Within nvBase.toNat 24 p := hc
        unfold Within at hc'; dsimp only [nvBase] at hc'
        rw [show (0x80001000#64).toNat = 0x80001000 from rfl] at hc'
        omega
      stackPerm := fun p hp => by
        simp only [Contract.stack, e, nvCpu, CPU.reg, nvRegFn, nvSp] at hp
        omega
      readPerm := fun p hp => by
        rcases hp with h | h
        · have h' : Within nvArgs.flags 1 p := h
          unfold Within at h'; dsimp only [nvArgs] at h'
          dsimp only [e, nvCanRead]
          rw [decide_eq_true_eq]
          exact Or.inr (Or.inl ⟨h'.1, by omega⟩)
        · have h' : Within nvArgs.flag_index 8 p := h
          unfold Within at h'; dsimp only [nvArgs] at h'
          dsimp only [e, nvCanRead]
          rw [decide_eq_true_eq]
          exact Or.inr (Or.inr (Or.inl ⟨h'.1, by omega⟩))
      writePerm := fun p hp => by
        have h' : Within nvArgs.out 1 p := hp
        unfold Within at h'; dsimp only [nvArgs] at h'
        refine ⟨?_, ?_⟩
        · dsimp only [e, nvCanRead]
          rw [decide_eq_true_eq]
          exact Or.inr (Or.inr (Or.inr ⟨h'.1, by omega⟩))
        · dsimp only [e, nvCanWrite]
          rw [decide_eq_true_eq]
          exact ⟨h'.1, by omega⟩ }

end Witness

end Lantern.Proofs.RISCV64.lantern_add_flag

namespace Lantern.RISCV64.lantern_add_flag

abbrev machine : Lantern.Contract.Machine Lantern.Reference.AddFlag.Args :=
  Lantern.Proofs.RISCV64.lantern_add_flag.machine

abbrev stepBound : Lantern.Reference.Memory → Lantern.Reference.AddFlag.Args → Nat :=
  Lantern.Proofs.RISCV64.lantern_add_flag.stepBound

theorem equal : Lantern.Reference.AddFlag.spec.Equal .riscv64 stepBound machine :=
  Lantern.Proofs.RISCV64.lantern_add_flag.equal

theorem publicTrace : Lantern.Reference.AddFlag.spec.PublicTrace machine :=
  Lantern.Proofs.RISCV64.lantern_add_flag.publicTrace

theorem nonVacuity :
    ∃ e m a, Lantern.Reference.AddFlag.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.RISCV64.lantern_add_flag.Witness.nonVacuity

end Lantern.RISCV64.lantern_add_flag
end
