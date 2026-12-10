import LanternReference.ComputeAttestationSubnetPrefixBits
import LanternModels.RISCV64
import LanternModels.RISCV64.lantern_compute_attestation_subnet_prefix_bitsImage
import LanternProofs.RISCV64.Contract
import LanternProofs.RISCV64.Helpers
import LanternProofs.RISCV64.SailDataHelpers

/-!
Formal verification of `lantern_compute_attestation_subnet_prefix_bits` on RISC-V (`RV64GC`, LP64D)
against `Lantern.Reference.ComputeAttestationSubnetPrefixBits.spec` across all 16 `(preset, fork)` variants.
-/
noncomputable section

namespace Lantern.RISCV64.lantern_compute_attestation_subnet_prefix_bits

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models.RISCV64
open Lantern.Models.RISCV64.lantern_compute_attestation_subnet_prefix_bits
open Lantern.Reference
open Lantern.Reference.ComputeAttestationSubnetPrefixBits
open Lantern.Contract
open Lantern.Proofs.RISCV64
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.SailData.Mem

abbrev spec := Lantern.Reference.ComputeAttestationSubnetPrefixBits.spec

def argsList (a : Args) : List Nat :=
  Lantern.Reference.ComputeAttestationSubnetPrefixBits.argsList a

-- Relocation at +0x8: target='.local+0x12', kind='R_RISCV_BRANCH' (delta = +10)
def linkedByte (i : Nat) : BitVec 8 :=
  if relocations0 == [⟨0x8, ".local+0x12", "R_RISCV_BRANCH"⟩] && i == 0x9 then 0xe5#8
  else BitVec.ofNat 8 bytes0[i]!.toNat

private theorem bytes0_size : bytes0.size = 22 := by decide

private def lHalf (off : Nat) : BitVec 16 :=
  (linkedByte (off + 1)).append (linkedByte off)

private def lWord (off : Nat) : BitVec 32 :=
  (((linkedByte (off + 3)).append (linkedByte (off + 2))).append
    (linkedByte (off + 1))).append (linkedByte off)

private theorem lw_00 : lWord 0 = 0x17053603#32 := by decide
private theorem lw_04 : lWord 4 = 0x00660693#32 := by decide
private theorem lw_08 : lWord 8 = 0x00c6e563#32 := by decide
private theorem lh_00 : lHalf 0 = 0x3603#16 := by decide
private theorem lh_04 : lHalf 4 = 0x0693#16 := by decide
private theorem lh_08 : lHalf 8 = 0xe563#16 := by decide
private theorem lh_0c : lHalf 12 = 0xe194#16 := by decide
private theorem lh_0e : lHalf 14 = 0x4501#16 := by decide
private theorem lh_10 : lHalf 16 = 0x8082#16 := by decide
private theorem lh_12 : lHalf 18 = 0x4511#16 := by decide
private theorem lh_14 : lHalf 20 = 0x8082#16 := by decide

private abbrev i0  : instruction := .Make_instruction_L (.LOAD (0x170#12, .Regidx 10#5, .Regidx 12#5, false, 8))
private abbrev i4  : instruction := .Make_instruction_I (.ITYPE (6#12, .Regidx 12#5, .Regidx 13#5, .ADDI))
private abbrev i8  : instruction := .Make_instruction_B (.BTYPE (10#13, .Regidx 12#5, .Regidx 13#5, .BLTU))
private abbrev i12 : instruction := .Make_instruction_C (.C_SD (0#5, .Cregidx 3#3, .Cregidx 5#3))
private abbrev i14 : instruction := .Make_instruction_C (.C_LI (0#6, .Regidx 10#5))
private abbrev i16 : instruction := .Make_instruction_C (.C_JR (.Regidx 1#5))
private abbrev i18 : instruction := .Make_instruction_C (.C_LI (4#6, .Regidx 10#5))

/-! ### Instruction Decodes -/

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_00 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x17053603#32).run m = .ok i0 m := by
  unfold ext_decode encdec_backwards i0
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_04 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00660693#32).run m = .ok i4 m := by
  unfold ext_decode encdec_backwards i4
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_08 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00c6e563#32).run m = .ok i8 m := by
  unfold ext_decode encdec_backwards i8
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_0c (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0xe194#16).run m = .ok i12 m := by
  unfold ext_decode_compressed encdec_compressed_backwards i12
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

private theorem dec_0e (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x4501#16).run m = .ok i14 m := by
  unfold ext_decode_compressed encdec_compressed_backwards i14
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

private theorem dec_10 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x8082#16).run m = .ok i16 m := by
  unfold ext_decode_compressed encdec_compressed_backwards i16
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg, zero_extend,
    Sail.BitVec.zeroExtend, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb,
    run_zca_ok m b.bare]

private theorem dec_12 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x4511#16).run m = .ok i18 m := by
  unfold ext_decode_compressed encdec_compressed_backwards i18
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

/-! ### Sail BLTU & Walk Specification -/

private theorem access0_of_mod2' {a : Addr} (h : a.toNat % 2 = 0) :
    Sail.BitVec.access a 0 = 0#1 := by
  have h0 : a[0] = false := by
    rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]
    simp [h]
  simp [Sail.BitVec.access, h0]

private theorem mod2_add_even' {a b : Addr} (ha : a.toNat % 2 = 0) (hb : b.toNat % 2 = 0) :
    (a + b).toNat % 2 = 0 := by
  rw [BitVec.toNat_add]
  omega

private theorem run_BTYPE_BLTU (m : SailMachine) (s : CPU) (h : RegistersAgree m s) (board : ScalarBoard m)
    (x y : Reg) (imm : BitVec 13) (himm2 : (imm.signExtend 64).toNat % 2 = 0)
    (hpc2 : s.pc.toNat % 2 = 0) :
    (executeSupported (.Make_instruction_B (.BTYPE (imm, .Regidx y, .Regidx x, .BLTU)))).run m =
      .ok (.Retire_Success ())
        (if (s.reg x).toNat < (s.reg y).toNat then setNextPC m (s.pc + imm.signExtend 64) else m) := by
  have hJump := run_jump_to m (s.pc + imm.signExtend 64)
    board.bare (access0_of_mod2' (mod2_add_even' hpc2 himm2))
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

def Board (_base : Addr) (m : SailMachine) : Prop :=
  ScalarBoard m

def Loaded (base : Addr) (s : CPU) : Prop :=
  RAMWindow base (bytes0.size + 2) ∧ base.toNat % 4 = 0 ∧
  ∀ i < bytes0.size, s.mem (base + BitVec.ofNat 64 i) = linkedByte i

def instRet (ins : instruction) : Bool :=
  isRetIns ins

def dataAccessesAt (s : CPU) (ins : instruction) : List DataAccess :=
  match ins with
  | .Make_instruction_L (.LOAD (0x170#12, .Regidx 10#5, .Regidx 12#5, false, 8)) =>
      [⟨false, s.reg 10#5 + 368#64, 8⟩]
  | .Make_instruction_C (.C_SD (0#5, .Cregidx 3#3, .Cregidx 5#3)) =>
      [⟨true, s.reg 11#5, 8⟩]
  | _ => []

def cpuStep (s : CPU) (ins : instruction) : CPU :=
  match ins with
  | .Make_instruction_L (.LOAD (0x170#12, .Regidx 10#5, .Regidx 12#5, false, 8)) =>
      cpuPut (cpuAdvance s 4) 12#5 (read64Mem s.mem (s.reg 10#5 + 368#64))
  | .Make_instruction_I (.ITYPE (6#12, .Regidx 12#5, .Regidx 13#5, .ADDI)) =>
      cpuPut (cpuAdvance s 4) 13#5 (s.reg 12#5 + 6#64)
  | .Make_instruction_B (.BTYPE (10#13, .Regidx 12#5, .Regidx 13#5, .BLTU)) =>
      if (s.reg 13#5).toNat < (s.reg 12#5).toNat then { s with pc := s.pc + 10#64 } else cpuAdvance s 4
  | .Make_instruction_C (.C_SD (0#5, .Cregidx 3#3, .Cregidx 5#3)) =>
      { cpuAdvance s 2 with mem := store64Mem s.mem (s.reg 11#5) (s.reg 13#5) }
  | .Make_instruction_C (.C_LI (0#6, .Regidx 10#5)) =>
      cpuPut (cpuAdvance s 2) 10#5 0#64
  | .Make_instruction_C (.C_LI (4#6, .Regidx 10#5)) =>
      cpuPut (cpuAdvance s 2) 10#5 4#64
  | .Make_instruction_C (.C_JR (.Regidx 1#5)) =>
      { s with pc := s.reg 1#5 }
  | _ => s

private theorem cpuStep_i0 (s : CPU) :
    cpuStep s i0 = cpuPut (cpuAdvance s 4) 12#5 (read64Mem s.mem (s.reg 10#5 + 368#64)) := rfl
private theorem cpuStep_i4 (s : CPU) :
    cpuStep s i4 = cpuPut (cpuAdvance s 4) 13#5 (s.reg 12#5 + 6#64) := rfl
private theorem cpuStep_i8 (s : CPU) :
    cpuStep s i8 = if (s.reg 13#5).toNat < (s.reg 12#5).toNat then { s with pc := s.pc + 10#64 } else cpuAdvance s 4 := rfl
private theorem cpuStep_i12 (s : CPU) :
    cpuStep s i12 = { cpuAdvance s 2 with mem := store64Mem s.mem (s.reg 11#5) (s.reg 13#5) } := rfl
private theorem cpuStep_i14 (s : CPU) :
    cpuStep s i14 = cpuPut (cpuAdvance s 2) 10#5 0#64 := rfl
private theorem cpuStep_i18 (s : CPU) :
    cpuStep s i18 = cpuPut (cpuAdvance s 2) 10#5 4#64 := rfl
private theorem cpuStep_i16 (s : CPU) :
    cpuStep s i16 = { s with pc := s.reg 1#5 } := rfl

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
  (∀ q, e.canRead q 1 = true → RAMWindow q 1) ∧
  e.execRun = SailWalk e.canRead

def machine : Lantern.Contract.Machine Args :=
  Lantern.Proofs.RISCV64.Contract.machine spec argsList fixEnv

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 6

/-! ### Memory & Fetch Helpers -/

private theorem within_of_add {a n j : Nat} (hfit : Fits a n) (hj : j < n) :
    Within a n (addr a + BitVec.ofNat 64 j) := by
  rw [addr_add_nat a j (by unfold Fits at hfit; omega)]
  unfold Within addr
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit; omega)]
  omega

private theorem canReadSpan_of {canRead : Addr → Nat → Bool} {a : Addr} :
    ∀ k, (∀ j < k, canRead (a + BitVec.ofNat 64 j) 1 = true) →
      canReadSpan canRead a k = true
  | 0, _ => rfl
  | k + 1, hb => by
    simp only [canReadSpan, Bool.and_eq_true]
    refine ⟨by simpa using hb 0 (by omega), canReadSpan_of k (fun j hj => ?_)⟩
    rw [BitVec.add_assoc, show (1#64 + BitVec.ofNat 64 j) = BitVec.ofNat 64 (j + 1) by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega]
    exact hb (j + 1) (by omega)

private theorem ramWindow8_of {canRead : Addr → Nat → Bool} {a : Addr}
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

private theorem fetch_map {canRead : Addr → Nat → Bool}
    (base : Addr) (himgRead : ∀ q, Within base.toNat (bytes0.size + 2) q → canRead q 1 = true)
    (hwin : RAMWindow base (bytes0.size + 2)) (off k : Nat) (hk : off + k ≤ bytes0.size + 2) :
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

private theorem pc_mod2 (base : Addr) (hba : base.toNat % 4 = 0)
    (hwin : RAMWindow base (bytes0.size + 2))
    (off : Nat) (hoff : off < bytes0.size + 2) (heven : off % 2 = 0) :
    (base + BitVec.ofNat 64 off).toNat % 2 = 0 := by
  have hno := hwin.noWrap
  rw [BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : base.toNat + off < 2 ^ 64)]
  omega

private theorem img_read2 {s : CPU} {base : Addr}
    (himg : ∀ i < bytes0.size, s.mem (base + BitVec.ofNat 64 i) = linkedByte i)
    (off : Nat) (hoff : off + 2 ≤ bytes0.size) :
    readValue s.mem (base + BitVec.ofNat 64 off) 2 = lHalf off := by
  rw [readValue_code_2 s base bytes0.size linkedByte off (by omega) himg]; rfl

private theorem img_read4 {s : CPU} {base : Addr}
    (himg : ∀ i < bytes0.size, s.mem (base + BitVec.ofNat 64 i) = linkedByte i)
    (off : Nat) (hoff : off + 4 ≤ bytes0.size) :
    readValue s.mem (base + BitVec.ofNat 64 off) 4 = lWord off := by
  rw [readValue_code_4 s base bytes0.size linkedByte off (by omega) himg]; rfl

/-! ### Per-Instruction Step Lemmas -/

private theorem step_00 {canRead : Addr → Nat → Bool}
    (m0 : SailMachine) (s0 : CPU) (base : Addr) (a : Args)
    (hcfg_fit : Fits a.config CONFIG_SIZE) (hcfg_al : a.config % 8 = 0)
    (hagree : StateAgrees canRead m0 s0) (hboard : ScalarBoard m0)
    (hwin : RAMWindow base (bytes0.size + 2)) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < bytes0.size, s0.mem (base + BitVec.ofNat 64 i) = linkedByte i)
    (himgRead : ∀ q, Within base.toNat (bytes0.size + 2) q → canRead q 1 = true)
    (hrw : ∀ q, canRead q 1 = true → RAMWindow q 1)
    (hpc : s0.pc = base + BitVec.ofNat 64 0)
    (ha0 : s0.reg 10#5 = addr a.config)
    (hperm_extra : ∀ j < 8, canRead (addr (a.config + CONFIG_ATTESTATION_SUBNET_EXTRA_BITS) + BitVec.ofNat 64 j) 1 = true) :
    ∃ m1, stepScalar.run m0 = .ok (some i0) m1 ∧
      ScalarBoard m1 ∧ StateAgrees canRead m1 (cpuStep s0 i0) := by
  have hsz := bytes0_size
  have hpc_m2 : s0.pc.toNat % 2 = 0 := by
    rw [hpc]; exact pc_mod2 base hba hwin 0 (by omega) (by decide)
  have hwin4 : RAMWindow s0.pc 4 := by
    rw [hpc]; exact hwin.offset (k := 0) (size := 4) (by omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s0.pc) 4 = true → canReadSpan canRead s0.pc 4 = true := by
    intro _; rw [hpc]; exact fetch_map base himgRead hwin 0 4 (by omega)
  have hmap2a : is_aligned_vaddr (.Virtaddr s0.pc) 4 = false → canReadSpan canRead s0.pc 2 = true := by
    intro _; rw [hpc]; exact fetch_map base himgRead hwin 0 2 (by omega)
  have hmap2b : is_aligned_vaddr (.Virtaddr s0.pc) 4 = false →
      canReadSpan canRead (s0.pc + 2#64) 2 = true := by
    intro _; rw [hpc, BitVec.add_assoc, show BitVec.ofNat 64 0 + 2#64 = BitVec.ofNat 64 2 from rfl]
    exact fetch_map base himgRead hwin 2 2 (by omega)
  have hread4 : readValue s0.mem s0.pc 4 = 0x17053603#32 := by
    rw [hpc, img_read4 himg 0 (by omega), lw_00]
  have hnotrvc : isRVC (readValue s0.mem s0.pc 2) = false := by
    rw [hpc, img_read2 himg 0 (by omega), lh_00]; decide
  have hdec := dec_00 m0 hboard
  have hfit_extra : Fits (a.config + CONFIG_ATTESTATION_SUBNET_EXTRA_BITS) 8 := by
    unfold Fits CONFIG_SIZE CONFIG_ATTESTATION_SUBNET_EXTRA_BITS at *; omega
  have haddr_extra : addr a.config + (0x170#12 : BitVec 12).signExtend 64 =
      addr (a.config + CONFIG_ATTESTATION_SUBNET_EXTRA_BITS) := by
    rw [show (0x170#12 : BitVec 12).signExtend 64 = BitVec.ofNat 64 368 from by decide]
    unfold Fits CONFIG_ATTESTATION_SUBNET_EXTRA_BITS at hfit_extra
    exact addr_add_nat a.config 368 (by omega)
  have hwin_ex : RAMWindow (s0.reg 10#5 + (0x170#12 : BitVec 12).signExtend 64) 8 := by
    rw [ha0, haddr_extra]
    exact ramWindow8_of
      (by unfold Fits at hfit_extra; simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a.config + CONFIG_ATTESTATION_SUBNET_EXTRA_BITS < 2 ^ 64)]; omega)
      hrw hperm_extra
  have hal_ex : (s0.reg 10#5 + (0x170#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
    rw [ha0, haddr_extra]
    unfold Fits at hfit_extra
    simp only [addr, Lantern.Reference.addr, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : a.config + CONFIG_ATTESTATION_SUBNET_EXTRA_BITS < 2 ^ 64)]
    unfold CONFIG_ATTESTATION_SUBNET_EXTRA_BITS
    omega
  have hspan_ex : canReadSpan canRead (s0.reg 10#5 + (0x170#12 : BitVec 12).signExtend 64) 8 = true := by
    rw [ha0, haddr_extra]
    exact canReadSpan_of 8 hperm_extra
  have hret := retire_gpr m0 s0 hagree hboard 4 i0 12#5 (read64Mem s0.mem (s0.reg 10#5 + 368#64)) (by
    have hbd := hboard.of_system (SystemRegistersAgree.setNextPC m0 (cpuAdvance s0 4).pc)
    have hrg := hagree.regs.next (cpuAdvance s0 4).pc
    have hrm := hagree.ram.of_mem_eq (after := setNextPC m0 (cpuAdvance s0 4).pc) rfl
    have hexec := execute_LOAD8_RAM (setNextPC m0 (cpuAdvance s0 4).pc) s0 10#5 12#5 0x170#12
      hbd hrg hrm hwin_ex hal_ex hspan_ex
    simpa [i0, show (0x170#12 : BitVec 12).signExtend 64 = 368#64 from by decide] using hexec)
  obtain ⟨m1, hm1, hb1, hag1⟩ := hret
  refine ⟨m1, stepScalar_base m0 m1 s0 hagree hboard hpc_m2 hwin4 hmap4 hmap2a hmap2b
    0x17053603#32 hread4 hnotrvc i0 hdec hm1, hb1, ?_⟩
  rw [cpuStep_i0]; exact hag1

private theorem step_04 {canRead : Addr → Nat → Bool}
    (m1 : SailMachine) (s1 : CPU) (base : Addr)
    (hagree : StateAgrees canRead m1 s1) (hboard : ScalarBoard m1)
    (hwin : RAMWindow base (bytes0.size + 2)) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < bytes0.size, s1.mem (base + BitVec.ofNat 64 i) = linkedByte i)
    (himgRead : ∀ q, Within base.toNat (bytes0.size + 2) q → canRead q 1 = true)
    (hpc : s1.pc = base + BitVec.ofNat 64 4) :
    ∃ m2, stepScalar.run m1 = .ok (some i4) m2 ∧
      ScalarBoard m2 ∧ StateAgrees canRead m2 (cpuStep s1 i4) := by
  have hsz := bytes0_size
  have hpc_m2 : s1.pc.toNat % 2 = 0 := by
    rw [hpc]; exact pc_mod2 base hba hwin 4 (by omega) (by decide)
  have hwin4 : RAMWindow s1.pc 4 := by
    rw [hpc]; exact hwin.offset (k := 4) (size := 4) (by omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s1.pc) 4 = true → canReadSpan canRead s1.pc 4 = true := by
    intro _; rw [hpc]; exact fetch_map base himgRead hwin 4 4 (by omega)
  have hmap2a : is_aligned_vaddr (.Virtaddr s1.pc) 4 = false → canReadSpan canRead s1.pc 2 = true := by
    intro _; rw [hpc]; exact fetch_map base himgRead hwin 4 2 (by omega)
  have hmap2b : is_aligned_vaddr (.Virtaddr s1.pc) 4 = false →
      canReadSpan canRead (s1.pc + 2#64) 2 = true := by
    intro _; rw [hpc, BitVec.add_assoc, show BitVec.ofNat 64 4 + 2#64 = BitVec.ofNat 64 6 from rfl]
    exact fetch_map base himgRead hwin 6 2 (by omega)
  have hread4 : readValue s1.mem s1.pc 4 = 0x00660693#32 := by
    rw [hpc, img_read4 himg 4 (by omega), lw_04]
  have hnotrvc : isRVC (readValue s1.mem s1.pc 2) = false := by
    rw [hpc, img_read2 himg 4 (by omega), lh_04]; decide
  have hdec := dec_04 m1 hboard
  have hret := retire_gpr m1 s1 hagree hboard 4 i4 13#5 (s1.reg 12#5 + 6#64) (by
    have hrg := hagree.regs.next (cpuAdvance s1 4).pc
    have hexec := exec_ITYPE (setNextPC m1 (cpuAdvance s1 4).pc) s1 hrg 6#12 12#5 13#5 .ADDI
    simpa [i4, show (6#12 : BitVec 12).signExtend 64 = 6#64 from by decide] using hexec)
  obtain ⟨m2, hm2, hb2, hag2⟩ := hret
  refine ⟨m2, stepScalar_base m1 m2 s1 hagree hboard hpc_m2 hwin4 hmap4 hmap2a hmap2b
    0x00660693#32 hread4 hnotrvc i4 hdec hm2, hb2, ?_⟩
  rw [cpuStep_i4]; exact hag2

private theorem step_08 {canRead : Addr → Nat → Bool}
    (m2 : SailMachine) (s2 : CPU) (base : Addr)
    (hagree : StateAgrees canRead m2 s2) (hboard : ScalarBoard m2)
    (hwin : RAMWindow base (bytes0.size + 2)) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < bytes0.size, s2.mem (base + BitVec.ofNat 64 i) = linkedByte i)
    (himgRead : ∀ q, Within base.toNat (bytes0.size + 2) q → canRead q 1 = true)
    (hpc : s2.pc = base + BitVec.ofNat 64 8) :
    ∃ m3, stepScalar.run m2 = .ok (some i8) m3 ∧
      ScalarBoard m3 ∧ StateAgrees canRead m3 (cpuStep s2 i8) := by
  have hsz := bytes0_size
  have hpc_m2 : s2.pc.toNat % 2 = 0 := by
    rw [hpc]; exact pc_mod2 base hba hwin 8 (by omega) (by decide)
  have hwin4 : RAMWindow s2.pc 4 := by
    rw [hpc]; exact hwin.offset (k := 8) (size := 4) (by omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s2.pc) 4 = true → canReadSpan canRead s2.pc 4 = true := by
    intro _; rw [hpc]; exact fetch_map base himgRead hwin 8 4 (by omega)
  have hmap2a : is_aligned_vaddr (.Virtaddr s2.pc) 4 = false → canReadSpan canRead s2.pc 2 = true := by
    intro _; rw [hpc]; exact fetch_map base himgRead hwin 8 2 (by omega)
  have hmap2b : is_aligned_vaddr (.Virtaddr s2.pc) 4 = false →
      canReadSpan canRead (s2.pc + 2#64) 2 = true := by
    intro _; rw [hpc, BitVec.add_assoc, show BitVec.ofNat 64 8 + 2#64 = BitVec.ofNat 64 10 from rfl]
    exact fetch_map base himgRead hwin 10 2 (by omega)
  have hread4 : readValue s2.mem s2.pc 4 = 0x00c6e563#32 := by
    rw [hpc, img_read4 himg 8 (by omega), lw_08]
  have hnotrvc : isRVC (readValue s2.mem s2.pc 2) = false := by
    rw [hpc, img_read2 himg 8 (by omega), lh_08]; decide
  have hdec := dec_08 m2 hboard
  have hret := retire_branch m2 s2 hagree hboard 4 i8
    (decide ((s2.reg 13#5).toNat < (s2.reg 12#5).toNat)) (s2.pc + 10#64) (by
      have hbd := hboard.of_system (SystemRegistersAgree.setNextPC m2 (cpuAdvance s2 4).pc)
      have hrg := hagree.regs.next (cpuAdvance s2 4).pc
      have hexec := run_BTYPE_BLTU (setNextPC m2 (cpuAdvance s2 4).pc) s2 hrg hbd 13#5 12#5 10#13
        (by decide) hpc_m2
      have himm10 : (10#13 : BitVec 13).signExtend 64 = 10#64 := by decide
      rw [himm10] at hexec
      by_cases hlt : (s2.reg 13#5).toNat < (s2.reg 12#5).toNat
      · simp only [hlt, decide_true, ↓reduceIte] at hexec ⊢; exact hexec
      · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte] at hexec ⊢; exact hexec)
  obtain ⟨m3, hm3, hb3, hag3⟩ := hret
  refine ⟨m3, stepScalar_base m2 m3 s2 hagree hboard hpc_m2 hwin4 hmap4 hmap2a hmap2b
    0x00c6e563#32 hread4 hnotrvc i8 hdec hm3, hb3, ?_⟩
  rw [cpuStep_i8]
  by_cases hlt : (s2.reg 13#5).toNat < (s2.reg 12#5).toNat
  · simpa [hlt] using hag3
  · simpa [hlt, cpuAdvance] using hag3

private theorem step_0c {canRead : Addr → Nat → Bool}
    (m3 : SailMachine) (s3 : CPU) (base : Addr) (a : Args)
    (hfit_o : Fits a.out 8) (ho_al : a.out % 8 = 0)
    (hagree : StateAgrees canRead m3 s3) (hboard : ScalarBoard m3)
    (hwin : RAMWindow base (bytes0.size + 2)) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < bytes0.size, s3.mem (base + BitVec.ofNat 64 i) = linkedByte i)
    (himgRead : ∀ q, Within base.toNat (bytes0.size + 2) q → canRead q 1 = true)
    (hrw : ∀ q, canRead q 1 = true → RAMWindow q 1)
    (hpc : s3.pc = base + BitVec.ofNat 64 12)
    (ha1 : s3.reg 11#5 = addr a.out)
    (hperm_o : ∀ j < 8, canRead (addr a.out + BitVec.ofNat 64 j) 1 = true) :
    ∃ m4, stepScalar.run m3 = .ok (some i12) m4 ∧
      ScalarBoard m4 ∧ StateAgrees canRead m4 (cpuStep s3 i12) := by
  have hsz := bytes0_size
  have hpc_m2 : s3.pc.toNat % 2 = 0 := by
    rw [hpc]; exact pc_mod2 base hba hwin 12 (by omega) (by decide)
  have hwin2 : RAMWindow s3.pc 2 := by
    rw [hpc]; exact hwin.offset (k := 12) (size := 2) (by omega)
  have hwin4 : is_aligned_vaddr (.Virtaddr s3.pc) 4 = true → RAMWindow s3.pc 4 := by
    intro _; rw [hpc]; exact hwin.offset (k := 12) (size := 4) (by omega)
  have hmap2 : is_aligned_vaddr (.Virtaddr s3.pc) 4 = false → canReadSpan canRead s3.pc 2 = true := by
    intro _; rw [hpc]; exact fetch_map base himgRead hwin 12 2 (by omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s3.pc) 4 = true → canReadSpan canRead s3.pc 4 = true := by
    intro _; rw [hpc]; exact fetch_map base himgRead hwin 12 4 (by omega)
  have hread2 : readValue s3.mem s3.pc 2 = 0xe194#16 := by
    rw [hpc, img_read2 himg 12 (by omega), lh_0c]
  have hrvc : isRVC 0xe194#16 = true := by decide
  have hdec := dec_0c m3 hboard
  have hwin_o : RAMWindow (s3.reg 11#5 + (0#12 : BitVec 12).signExtend 64) 8 := by
    rw [ha1]; simp only [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]
    exact ramWindow8_of
      (by unfold Fits at hfit_o; simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a.out < 2 ^ 64)]; omega)
      hrw hperm_o
  have hal_o : (s3.reg 11#5 + (0#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
    rw [ha1]; simp only [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]
    simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit_o; omega : a.out < 2 ^ 64), ho_al]
  let pc := (cpuAdvance s3 2).pc
  let next := setNextPC m3 pc
  have boardNext := hboard.of_system (SystemRegistersAgree.setNextPC m3 pc)
  have regsNext := hagree.regs.next pc
  have ramNext := hagree.ram.of_mem_eq (after := next) rfl
  obtain ⟨written, hexec, hregs, hram'⟩ :=
    execute_STORE8_RAM next s3 13#5 11#5 0#12 boardNext regsNext ramNext hwin_o hal_o
  have hexpand : (executeSupported i12).run next =
      .ok (.ExecuteAs (.Make_instruction_S (.STORE (0#12, .Regidx 13#5, .Regidx 11#5, 8)))) next := by
    dsimp only [executeSupported, executeScalar, i12]
    simp [creg2reg_idx, zero_extend, Sail.BitVec.zeroExtend]
  have hret : (retireScalar 2 i12).run m3 = .ok true (setPC written pc) := by
    dsimp only [next, pc] at hexec hexpand
    simp only [retireScalar, run_bind, run_get_arch_pc m3 s3 hagree.regs, run_set_next_pc, ← cpuAdvance_pc]
    simp only [hexpand, run_bind, hexec, run_pure]
    dsimp only [pc]
    rw [run_tick_pc _ (cpuAdvance s3 2).pc (by rw [hregs]; exact lookup_setNextPC m3 _)]
  have hb4 := (boardNext.of_regs_eq hregs).of_system (SystemRegistersAgree.setPC written pc)
  have hag4 : StateAgrees canRead (setPC written pc) (cpuStep s3 i12) := by
    rw [cpuStep_i12]
    simp only [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero] at hram'
    exact ⟨⟨((SailData.RegistersAgree.of_regs_eq regsNext hregs).setPC pc).pc,
      ((SailData.RegistersAgree.of_regs_eq regsNext hregs).setPC pc).gprs⟩, hram'.of_mem_eq rfl⟩
  exact ⟨setPC written pc, stepScalar_rvc m3 (setPC written pc) s3 hagree hboard hpc_m2 hwin2 hwin4
    hmap2 hmap4 0xe194#16 hread2 hrvc i12 hdec hret, hb4, hag4⟩

private theorem step_li {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (off : Nat) (hw : BitVec 16)
    (imm6 : BitVec 6) (i : instruction)
    (hi : i = .Make_instruction_C (.C_LI (imm6, .Regidx 10#5)))
    (hoff : off + 2 ≤ bytes0.size)
    (hlh : lHalf off = hw) (hrvc : isRVC hw = true)
    (hdec : (ext_decode_compressed hw).run m = .ok i m)
    (hse : (imm6.signExtend 12).signExtend 64 = imm6.signExtend 64)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hwin : RAMWindow base (bytes0.size + 2)) (hba : base.toNat % 4 = 0)
    (himg : ∀ k < bytes0.size, s.mem (base + BitVec.ofNat 64 k) = linkedByte k)
    (himgRead : ∀ q, Within base.toNat (bytes0.size + 2) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) (heven : off % 2 = 0) :
    ∃ m', stepScalar.run m = .ok (some i) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuPut (cpuAdvance s 2) 10#5 (imm6.signExtend 64)) := by
  have hpc_m2 : s.pc.toNat % 2 = 0 := by
    rw [hpc]; exact pc_mod2 base hba hwin off (by omega) heven
  have hwin2 : RAMWindow s.pc 2 := by
    rw [hpc]; exact hwin.offset (k := off) (size := 2) (by omega)
  have hwin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := by
    intro _; rw [hpc]; exact hwin.offset (k := off) (size := 4) (by omega)
  have hmap2 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := by
    intro _; rw [hpc]; exact fetch_map base himgRead hwin off 2 (by omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := by
    intro _; rw [hpc]; exact fetch_map base himgRead hwin off 4 (by omega)
  have hread2 : readValue s.mem s.pc 2 = hw := by
    rw [hpc, img_read2 himg off hoff, hlh]
  let exp : instruction := .Make_instruction_I (.ITYPE (imm6.signExtend 12, zreg, .Regidx 10#5, .ADDI))
  have hret := retire_gpr_expanded m s hagree hboard 2 i exp 10#5 (imm6.signExtend 64)
    (by subst hi; simp [executeSupported, executeScalar, exp, sign_extend, Sail.BitVec.signExtend])
    (by
      have hrg := hagree.regs.next (cpuAdvance s 2).pc
      have hexec := exec_ITYPE (setNextPC m (cpuAdvance s 2).pc) s hrg
        (imm6.signExtend 12) 0#5 10#5 .ADDI
      have h0 : s.reg 0#5 = 0#64 := rfl
      have hz : zreg = .Regidx 0#5 := by simp [zreg, zero_extend, Sail.BitVec.zeroExtend]
      dsimp only [exp]
      rw [hz]
      simpa [h0, hse] using hexec)
  obtain ⟨m', hm', hb', hag'⟩ := hret
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hpc_m2 hwin2 hwin4 hmap2 hmap4 hw hread2 hrvc i hdec hm', hb', hag'⟩

private theorem step_ret_at {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (off : Nat)
    (hoff : off + 2 ≤ bytes0.size) (hlh : lHalf off = 0x8082#16)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hwin : RAMWindow base (bytes0.size + 2)) (hba : base.toNat % 4 = 0)
    (himg : ∀ k < bytes0.size, s.mem (base + BitVec.ofNat 64 k) = linkedByte k)
    (himgRead : ∀ q, Within base.toNat (bytes0.size + 2) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) (heven : off % 2 = 0)
    (hra : (s.reg 1#5).toNat % 2 = 0) :
    ∃ m', stepScalar.run m = .ok (some i16) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s i16) := by
  have hpc_m2 : s.pc.toNat % 2 = 0 := by
    rw [hpc]; exact pc_mod2 base hba hwin off (by omega) heven
  have hwin2 : RAMWindow s.pc 2 := by
    rw [hpc]; exact hwin.offset (k := off) (size := 2) (by omega)
  have hwin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := by
    intro _; rw [hpc]; exact hwin.offset (k := off) (size := 4) (by omega)
  have hmap2 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := by
    intro _; rw [hpc]; exact fetch_map base himgRead hwin off 2 (by omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := by
    intro _; rw [hpc]; exact fetch_map base himgRead hwin off 4 (by omega)
  have hread2 : readValue s.mem s.pc 2 = 0x8082#16 := by
    rw [hpc, img_read2 himg off hoff, hlh]
  have hrvc : isRVC 0x8082#16 = true := by decide
  have hdec := dec_10 m hboard
  let exp : instruction := .Make_instruction_J (.JALR (0#12, .Regidx 1#5, .Regidx 0#5))
  have hret := retire_jump_expanded m s hagree hboard 2 i16 exp (s.reg 1#5)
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
    0x8082#16 hread2 hrvc i16 hdec hm', hb', ?_⟩
  rw [cpuStep_i16]; exact hag'

/-! ### Expected Traces & Main Proof -/

private def expectedReads (e : Env) (a : Args) : List Lantern.Reference.Address :=
  (DataAccess.addresses ⟨false, addr (a.config + CONFIG_ATTESTATION_SUBNET_EXTRA_BITS), 8⟩).filter
    fun p => !decide (stack e p) && !decide (image e p)

private def expectedWrites (e : Env) (m : Lantern.Reference.Memory) (a : Args) :
    List Lantern.Reference.Address :=
  if 2 ^ 64 ≤ u64At m (a.config + CONFIG_ATTESTATION_SUBNET_EXTRA_BITS) + CEILLOG2_ATTESTATION_SUBNET_COUNT
  then []
  else (DataAccess.addresses ⟨true, addr a.out, 8⟩).filter
    fun p => !decide (stack e p) && !decide (image e p)

private theorem eval_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hfix : fixEnv e)
    (hadm : Admissible (argsList a) (spec.stackBound .riscv64 m a) (spec.readable m a) (spec.writable m a) e m) :
    ∃ fSail fCpu evs, SailWalk e.canRead e.sail e.cpu fSail fCpu evs ∧
      spec.Guarantees .riscv64 stepBound (stack e) m a (project e fCpu evs) ∧
      Returned e ⟨fSail, fCpu⟩ ∧
      (project e fCpu evs).reads = expectedReads e a ∧
      (project e fCpu evs).writes = expectedWrites e m a ∧
      (project e fCpu evs).calls = [] ∧
      (project e fCpu evs).effects = [] ∧
      (project e fCpu evs).steps =
        (if 2 ^ 64 ≤ u64At m (a.config + CONFIG_ATTESTATION_SUBNET_EXTRA_BITS) + CEILLOG2_ATTESTATION_SUBNET_COUNT
         then 5 else 6) := by
  rcases hent with ⟨hcfg_al, hcfg_fit, hcnt, hout_al, hout_fit, hapart⟩
  rcases hfix with ⟨htb, heoff, hview, hboard0, hplaced, himgRead, hrw, hexec⟩
  have hboard : ScalarBoard e.sail := by change Board e.base e.sail; rw [← hboard0]; exact hadm.board
  have hagree : StateAgrees e.canRead e.sail e.cpu := by rw [← hview]; exact hadm.view
  have hpl := hadm.placed
  rw [hplaced] at hpl
  obtain ⟨hwin, hba, himg0⟩ := hpl
  have himgR : ∀ q, Within e.base.toNat (bytes0.size + 2) q → e.canRead q 1 = true := by
    rw [← himgRead]; exact hadm.imageRead
  have hmem0 : ∀ p, e.cpu.mem p = m p := hadm.memory
  have hmem_eq : e.cpu.mem = m := funext hmem0
  have hpc0 : e.cpu.pc = e.base + BitVec.ofNat 64 0 := by simpa [heoff] using hadm.pc
  have ha0 : e.cpu.reg 10#5 = addr a.config := by
    simpa [argsList, Lantern.Reference.ComputeAttestationSubnetPrefixBits.argsList] using
      hadm.argRegs 0 (by simp [argsList, Lantern.Reference.ComputeAttestationSubnetPrefixBits.argsList])
  have ha1 : e.cpu.reg 11#5 = addr a.out := by
    simpa [argsList, Lantern.Reference.ComputeAttestationSubnetPrefixBits.argsList] using
      hadm.argRegs 1 (by simp [argsList, Lantern.Reference.ComputeAttestationSubnetPrefixBits.argsList])
  have hcfg_extra_fit : Fits (a.config + CONFIG_ATTESTATION_SUBNET_EXTRA_BITS) 8 := by
    unfold Fits CONFIG_SIZE CONFIG_ATTESTATION_SUBNET_EXTRA_BITS at *; omega
  have haddr_extra : addr a.config + 368#64 = addr (a.config + CONFIG_ATTESTATION_SUBNET_EXTRA_BITS) := by
    have h1 : a.config + CONFIG_ATTESTATION_SUBNET_EXTRA_BITS < 2 ^ 64 := by
      unfold Fits at hcfg_extra_fit; omega
    simpa [CONFIG_ATTESTATION_SUBNET_EXTRA_BITS] using
      addr_add_nat a.config CONFIG_ATTESTATION_SUBNET_EXTRA_BITS h1
  have hperm_extra : ∀ j < 8,
      e.canRead (addr (a.config + CONFIG_ATTESTATION_SUBNET_EXTRA_BITS) + BitVec.ofNat 64 j) 1 = true := by
    intro j hj
    apply hadm.readPerm
    exact addr_within_sub hcfg_fit (by unfold CONFIG_SIZE CONFIG_ATTESTATION_SUBNET_EXTRA_BITS; omega) hj
  have hperm_out : ∀ j < 8, e.canRead (addr a.out + BitVec.ofNat 64 j) 1 = true := by
    intro j hj; exact (hadm.writePerm _ (within_of_add hout_fit hj)).1

  -- Step 0: ld a2, 368(a0)
  obtain ⟨m1, hm1, hb1, hag1⟩ := step_00 e.sail e.cpu e.base a hcfg_fit hcfg_al
    hagree hboard hwin hba himg0 himgR hrw hpc0 ha0 hperm_extra
  obtain ⟨s1, hs1_eq⟩ : ∃ s1 : CPU, s1 = cpuStep e.cpu i0 := ⟨_, rfl⟩
  rw [← hs1_eq] at hag1
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 4 := by
    rw [hs1_eq, cpuStep_i0, cpuPut, writeRegCpu]; simp [cpuAdvance, hpc0]
  have hs1_mem : s1.mem = e.cpu.mem := by rw [hs1_eq, cpuStep_i0, cpuPut_mem, cpuAdvance_mem]
  have hs1_a2 : s1.reg 12#5 = BitVec.ofNat 64 (u64At m (a.config + CONFIG_ATTESTATION_SUBNET_EXTRA_BITS)) := by
    rw [hs1_eq, cpuStep_i0, cpuPut_reg]
    simp only [↓reduceIte, ha0, haddr_extra, hmem_eq]
    exact read64Mem_eq_ofNat_u64At m _ hcfg_extra_fit
  have hs1_a1 : s1.reg 11#5 = addr a.out := by rw [hs1_eq, cpuStep_i0, cpuPut_reg]; simp [ha1]
  have hs1_ra : s1.reg 1#5 = e.cpu.reg 1#5 := by rw [hs1_eq, cpuStep_i0, cpuPut_reg]; simp
  have hs1_sp : s1.reg 2#5 = e.cpu.reg 2#5 := by rw [hs1_eq, cpuStep_i0, cpuPut_reg]; simp
  have hs1_pres : ∀ r ∈ lp64dPreservedRegs, s1.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; rw [hs1_eq, cpuStep_i0, cpuPut_reg]
    have hne : BitVec.ofNat 5 r ≠ 12#5 := by
      simp [lp64dPreservedRegs] at hr
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    by_cases h0 : BitVec.ofNat 5 r = 0#5 <;> simp [hne, h0, cpuAdvance, CPU.reg]

  -- Step 1: addi a3, a2, 6
  obtain ⟨m2, hm2, hb2, hag2⟩ := step_04 m1 s1 e.base hag1 hb1 hwin hba (hs1_mem ▸ himg0) himgR hs1_pc
  obtain ⟨s2, hs2_eq⟩ : ∃ s2 : CPU, s2 = cpuStep s1 i4 := ⟨_, rfl⟩
  rw [← hs2_eq] at hag2
  have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 8 := by
    rw [hs2_eq, cpuStep_i4, cpuPut, writeRegCpu]; dsimp only [cpuAdvance]; rw [hs1_pc, BitVec.add_assoc]
    exact congrArg (e.base + ·) (by decide)
  have hs2_mem : s2.mem = e.cpu.mem := by rw [hs2_eq, cpuStep_i4, cpuPut_mem, cpuAdvance_mem]; exact hs1_mem
  have hs2_a2 : s2.reg 12#5 = BitVec.ofNat 64 (u64At m (a.config + CONFIG_ATTESTATION_SUBNET_EXTRA_BITS)) := by
    rw [hs2_eq, cpuStep_i4, cpuPut_reg]; simp [hs1_a2]
  have hs2_a3 : s2.reg 13#5 = BitVec.ofNat 64 (u64At m (a.config + CONFIG_ATTESTATION_SUBNET_EXTRA_BITS) + CEILLOG2_ATTESTATION_SUBNET_COUNT) := by
    rw [hs2_eq, cpuStep_i4, cpuPut_reg]
    change (if (13#5 : Reg) = 0#5 then 0#64 else s1.reg 12#5 + 6#64) = _
    rw [ite_eq_right (by decide), hs1_a2]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Lantern.Reference.ComputeAttestationSubnetPrefixBits.u64At_lt m _),
      Nat.mod_eq_of_lt (by decide : 6 < 2 ^ 64)]
    unfold CEILLOG2_ATTESTATION_SUBNET_COUNT
    rfl
  have hs2_a1 : s2.reg 11#5 = addr a.out := by rw [hs2_eq, cpuStep_i4, cpuPut_reg]; simp [hs1_a1]
  have hs2_ra : s2.reg 1#5 = e.cpu.reg 1#5 := by rw [hs2_eq, cpuStep_i4, cpuPut_reg]; simp [hs1_ra]
  have hs2_sp : s2.reg 2#5 = e.cpu.reg 2#5 := by rw [hs2_eq, cpuStep_i4, cpuPut_reg]; simp [hs1_sp]
  have hs2_pres : ∀ r ∈ lp64dPreservedRegs, s2.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; rw [hs2_eq, cpuStep_i4, cpuPut_reg]
    have hne : BitVec.ofNat 5 r ≠ 13#5 := by
      simp [lp64dPreservedRegs] at hr
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    by_cases h0 : BitVec.ofNat 5 r = 0#5
    · simp [h0, CPU.reg]
    · simp [hne, h0]; exact hs1_pres r hr

  -- Step 2: bltu a3, a2, +10
  obtain ⟨m3, hm3, hb3, hag3⟩ := step_08 m2 s2 e.base hag2 hb2 hwin hba (hs2_mem ▸ himg0) himgR hs2_pc
  obtain ⟨s3, hs3_eq⟩ : ∃ s3 : CPU, s3 = cpuStep s2 i8 := ⟨_, rfl⟩
  rw [← hs3_eq] at hag3

  by_cases hov : 2 ^ 64 ≤ u64At m (a.config + CONFIG_ATTESTATION_SUBNET_EXTRA_BITS) + CEILLOG2_ATTESTATION_SUBNET_COUNT
  · -- Overflow branch: bltu taken -> offset 18 (c.li a0, 4) -> offset 20 (c.jr ra)
    have ha3_lt_a2 : (s2.reg 13#5).toNat < (s2.reg 12#5).toNat := by
      have hex_lt := Lantern.Reference.ComputeAttestationSubnetPrefixBits.u64At_lt m (a.config + CONFIG_ATTESTATION_SUBNET_EXTRA_BITS)
      rw [hs2_a3, hs2_a2, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hex_lt]
      unfold CEILLOG2_ATTESTATION_SUBNET_COUNT at hov ⊢
      have hsub : u64At m (a.config + CONFIG_ATTESTATION_SUBNET_EXTRA_BITS) + 6 - 2 ^ 64 < 6 := by omega
      have hmod : (u64At m (a.config + CONFIG_ATTESTATION_SUBNET_EXTRA_BITS) + 6) % 2 ^ 64 =
          u64At m (a.config + CONFIG_ATTESTATION_SUBNET_EXTRA_BITS) + 6 - 2 ^ 64 := by omega
      rw [hmod]
      omega
    have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 18 := by
      rw [hs3_eq, cpuStep_i8, ite_eq_left ha3_lt_a2, hs2_pc, BitVec.add_assoc]
      exact congrArg (e.base + ·) (by decide)
    have hs3_mem : s3.mem = e.cpu.mem := by rw [hs3_eq, cpuStep_i8, ite_eq_left ha3_lt_a2]; exact hs2_mem
    have hs3_ra : s3.reg 1#5 = e.cpu.reg 1#5 := by rw [hs3_eq, cpuStep_i8, ite_eq_left ha3_lt_a2]; exact hs2_ra
    have hs3_sp : s3.reg 2#5 = e.cpu.reg 2#5 := by rw [hs3_eq, cpuStep_i8, ite_eq_left ha3_lt_a2]; exact hs2_sp
    have hs3_pres : ∀ r ∈ lp64dPreservedRegs, s3.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; rw [hs3_eq, cpuStep_i8, ite_eq_left ha3_lt_a2]; exact hs2_pres r hr

    -- Step 3: c.li a0, 4
    obtain ⟨m4, hm4, hb4, hag4⟩ := step_li m3 s3 e.base 18 0x4511#16 4#6 i18 rfl
      (by rw [bytes0_size]; decide) lh_12 (by decide) (dec_12 m3 hb3) (by decide)
      hag3 hb3 hwin hba (hs3_mem ▸ himg0) himgR hs3_pc (by decide)
    obtain ⟨s4, hs4_eq⟩ : ∃ s4 : CPU, s4 = cpuStep s3 i18 := ⟨_, rfl⟩
    rw [show (4#6 : BitVec 6).signExtend 64 = 4#64 from by decide, ← cpuStep_i18, ← hs4_eq] at hag4
    have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 20 := by
      rw [hs4_eq, cpuStep_i18, cpuPut, writeRegCpu]; dsimp only [cpuAdvance]; rw [hs3_pc, BitVec.add_assoc]
      exact congrArg (e.base + ·) (by decide)
    have hs4_mem : s4.mem = e.cpu.mem := by rw [hs4_eq, cpuStep_i18, cpuPut_mem, cpuAdvance_mem]; exact hs3_mem
    have hs4_a0 : s4.reg 10#5 = 4#64 := by rw [hs4_eq, cpuStep_i18, cpuPut_reg]; simp
    have hs4_ra : s4.reg 1#5 = e.cpu.reg 1#5 := by rw [hs4_eq, cpuStep_i18, cpuPut_reg]; simp [hs3_ra]
    have hs4_sp : s4.reg 2#5 = e.cpu.reg 2#5 := by rw [hs4_eq, cpuStep_i18, cpuPut_reg]; simp [hs3_sp]
    have hs4_pres : ∀ r ∈ lp64dPreservedRegs, s4.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; rw [hs4_eq, cpuStep_i18, cpuPut_reg]
      have hne : BitVec.ofNat 5 r ≠ 10#5 := by
        simp [lp64dPreservedRegs] at hr
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      by_cases h0 : BitVec.ofNat 5 r = 0#5
      · simp [h0, CPU.reg]
      · simp [hne, h0]; exact hs3_pres r hr

    -- Step 4: c.jr ra
    have hra_even : (s4.reg 1#5).toNat % 2 = 0 := by rw [hs4_ra]; exact hadm.raEven
    obtain ⟨m5, hm5, hb5, hag5⟩ := step_ret_at m4 s4 e.base 20
      (by rw [bytes0_size]; decide) lh_14 hag4 hb4 hwin hba (hs4_mem ▸ himg0) himgR hs4_pc (by decide) hra_even
    obtain ⟨s5, hs5_eq⟩ : ∃ s5 : CPU, s5 = cpuStep s4 i16 := ⟨_, rfl⟩
    rw [← hs5_eq] at hag5
    let evs : List Event :=
      [⟨e.cpu.pc, e.cpu.reg 2#5, dataAccessesAt e.cpu i0, none⟩,
       ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 i4, none⟩,
       ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 i8, none⟩,
       ⟨s3.pc, s3.reg 2#5, dataAccessesAt s3 i18, none⟩,
       ⟨s4.pc, s4.reg 2#5, dataAccessesAt s4 i16, none⟩]
    have hwalk : SailWalk e.canRead e.sail e.cpu m5 s5 evs :=
      .step (by simp [instRet, isRetIns]) hm1 hs1_eq hag1
        (.step (by simp [instRet, isRetIns]) hm2 hs2_eq hag2
          (.step (by simp [instRet, isRetIns]) hm3 hs3_eq hag3
            (.step (by simp [instRet, isRetIns]) hm4 hs4_eq hag4
              (.last rfl hm5 hs5_eq hag5))))
    have hreads_eq : (project e s5 evs).reads = expectedReads e a := by
      dsimp only [project, expectedReads, dataBytes]
      simp [evs, dataAccessesAt, ha0, haddr_extra]
    have hwrites_eq : (project e s5 evs).writes = expectedWrites e m a := by
      dsimp only [project, expectedWrites, dataBytes]
      rw [ite_eq_left hov]
      simp [evs, dataAccessesAt]
    have hreads_sub : ∀ p ∈ dataBytes e false evs, spec.readable m a p := by
      intro p hp
      change p ∈ (project e s5 evs).reads at hp
      rw [hreads_eq] at hp
      simp only [expectedReads, DataAccess.addresses, List.mem_filter, List.mem_map,
        List.mem_range, Bool.and_eq_true] at hp
      rcases hp with ⟨⟨j, hj, rfl⟩, _⟩
      exact addr_within_sub hcfg_fit (by unfold CONFIG_SIZE CONFIG_ATTESTATION_SUBNET_EXTRA_BITS; omega) hj
    have hstatus : (s5.reg 10#5).toNat = 4 := by
      rw [hs5_eq, cpuStep_i16]; change (s4.reg 10#5).toNat = 4; rw [hs4_a0]; rfl
    have hcalls0 : calls e evs = [] := by simp [calls, evs]
    have hstk0 : stackUse e evs = 0 := by
      simp [stackUse, evs, hs1_sp, hs2_sp, hs3_sp, hs4_sp]
      have hlt := (e.cpu.reg 2#5).isLt; omega
    have hs5_mem : s5.mem = e.cpu.mem := by rw [hs5_eq, cpuStep_i16]; exact hs4_mem
    refine ⟨m5, s5, evs, hwalk, ?_, ?_, hreads_eq, hwrites_eq, hcalls0, rfl, by
      dsimp only [project, evs]; rw [ite_eq_left hov]; rfl⟩
    · refine
        { result := by
            have hst : (project e s5 evs).status = Status.INVALID_OVERFLOW := by
              dsimp only [project]; exact hstatus
            rw [Lantern.Reference.ComputeAttestationSubnetPrefixBits.spec_result_eq m a _ _,
              result_overflow hcnt hov]
            exact hst
          writes := fun p hp => by
            change p ∈ (project e s5 evs).writes at hp
            rw [hwrites_eq] at hp
            dsimp only [expectedWrites] at hp; rw [ite_eq_left hov] at hp; cases hp
          reads := fun p hp => Or.inl (hreads_sub p hp)
          unchanged := fun p _ _ _ => by dsimp only [project]; rw [hs5_mem, hmem_eq]
          rollback := fun _ p hst => False.elim hst
          noFailedEffects := fun _ => rfl
          calls := fun c hc => by dsimp only [project] at hc; rw [hcalls0] at hc; cases hc
          stack := by dsimp only [project]; rw [hstk0]; exact Nat.zero_le _
          steps := by dsimp only [project, evs]; change 5 ≤ 6; omega
          effects := rfl }
    · refine ⟨?_, ?_⟩
      · rw [hs5_eq, cpuStep_i16]; exact hs4_ra
      · intro r hr; rw [hs5_eq, cpuStep_i16]; exact hs4_pres r hr

  · -- Success branch: bltu not taken -> offset 12 (c.sd) -> offset 14 (c.li a0, 0) -> offset 16 (c.jr ra)
    have hlt : u64At m (a.config + CONFIG_ATTESTATION_SUBNET_EXTRA_BITS) + CEILLOG2_ATTESTATION_SUBNET_COUNT < 2 ^ 64 := by
      omega
    have ha3_nlt : ¬((s2.reg 13#5).toNat < (s2.reg 12#5).toNat) := by
      have hex_lt := Lantern.Reference.ComputeAttestationSubnetPrefixBits.u64At_lt m (a.config + CONFIG_ATTESTATION_SUBNET_EXTRA_BITS)
      rw [hs2_a3, hs2_a2, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hex_lt,
        Nat.mod_eq_of_lt hlt]
      unfold CEILLOG2_ATTESTATION_SUBNET_COUNT; omega
    have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 12 := by
      rw [hs3_eq, cpuStep_i8, ite_eq_right ha3_nlt, cpuAdvance_pc, hs2_pc, BitVec.add_assoc]
      exact congrArg (e.base + ·) (by decide)
    have hs3_mem : s3.mem = e.cpu.mem := by rw [hs3_eq, cpuStep_i8, ite_eq_right ha3_nlt]; exact hs2_mem
    have hs3_a3 : s3.reg 13#5 = BitVec.ofNat 64 (u64At m (a.config + CONFIG_ATTESTATION_SUBNET_EXTRA_BITS) + CEILLOG2_ATTESTATION_SUBNET_COUNT) := by
      rw [hs3_eq, cpuStep_i8, ite_eq_right ha3_nlt]; exact hs2_a3
    have hs3_a1 : s3.reg 11#5 = addr a.out := by rw [hs3_eq, cpuStep_i8, ite_eq_right ha3_nlt]; exact hs2_a1
    have hs3_ra : s3.reg 1#5 = e.cpu.reg 1#5 := by rw [hs3_eq, cpuStep_i8, ite_eq_right ha3_nlt]; exact hs2_ra
    have hs3_sp : s3.reg 2#5 = e.cpu.reg 2#5 := by rw [hs3_eq, cpuStep_i8, ite_eq_right ha3_nlt]; exact hs2_sp
    have hs3_pres : ∀ r ∈ lp64dPreservedRegs, s3.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; rw [hs3_eq, cpuStep_i8, ite_eq_right ha3_nlt]; exact hs2_pres r hr

    -- Step 3: c.sd a3, 0(a1)
    obtain ⟨m4, hm4, hb4, hag4⟩ := step_0c m3 s3 e.base a hout_fit hout_al
      hag3 hb3 hwin hba (hs3_mem ▸ himg0) himgR hrw hs3_pc hs3_a1 hperm_out
    obtain ⟨s4, hs4_eq⟩ : ∃ s4 : CPU, s4 = cpuStep s3 i12 := ⟨_, rfl⟩
    rw [← hs4_eq] at hag4
    have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 14 := by
      rw [hs4_eq, cpuStep_i12]; dsimp only [cpuAdvance]; rw [hs3_pc, BitVec.add_assoc]
      exact congrArg (e.base + ·) (by decide)
    have hs4_mem : s4.mem = store64Mem m (addr a.out) (s3.reg 13#5) := by
      rw [hs4_eq, cpuStep_i12, hs3_a1, hs3_mem, hmem_eq]
    have hs4_ra : s4.reg 1#5 = e.cpu.reg 1#5 := by rw [hs4_eq, cpuStep_i12]; exact hs3_ra
    have hs4_sp : s4.reg 2#5 = e.cpu.reg 2#5 := by rw [hs4_eq, cpuStep_i12]; exact hs3_sp
    have hs4_pres : ∀ r ∈ lp64dPreservedRegs, s4.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; rw [hs4_eq, cpuStep_i12]; exact hs3_pres r hr
    have hs4_img : ∀ i < bytes0.size, s4.mem (e.base + BitVec.ofNat 64 i) = linkedByte i := by
      intro i hi
      have hnw : ¬Within a.out 8 (e.base + BitVec.ofNat 64 i) := by
        intro hw
        exact hadm.dataApart _ hw (by
          unfold image Within
          have hno := hwin.noWrap
          rw [bytes0_size] at hno hi
          have hlt64 : i < 2 ^ 64 := by omega
          rw [htb, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64,
            Nat.mod_eq_of_lt (by omega), bytes0_size]
          omega)
      rw [hs4_mem, store64Mem_outside m a.out _ hout_fit _ hnw, ← hmem_eq]
      exact himg0 i hi

    -- Step 4: c.li a0, 0
    obtain ⟨m5, hm5, hb5, hag5⟩ := step_li m4 s4 e.base 14 0x4501#16 0#6 i14 rfl
      (by rw [bytes0_size]; decide) lh_0e (by decide) (dec_0e m4 hb4) (by decide)
      hag4 hb4 hwin hba hs4_img himgR hs4_pc (by decide)
    obtain ⟨s5, hs5_eq⟩ : ∃ s5 : CPU, s5 = cpuStep s4 i14 := ⟨_, rfl⟩
    rw [show (0#6 : BitVec 6).signExtend 64 = 0#64 from by decide, ← cpuStep_i14, ← hs5_eq] at hag5
    have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 16 := by
      rw [hs5_eq, cpuStep_i14, cpuPut, writeRegCpu]; dsimp only [cpuAdvance]; rw [hs4_pc, BitVec.add_assoc]
      exact congrArg (e.base + ·) (by decide)
    have hs5_mem : s5.mem = s4.mem := by rw [hs5_eq, cpuStep_i14, cpuPut_mem, cpuAdvance_mem]
    have hs5_a0 : s5.reg 10#5 = 0#64 := by rw [hs5_eq, cpuStep_i14, cpuPut_reg]; simp
    have hs5_ra : s5.reg 1#5 = e.cpu.reg 1#5 := by rw [hs5_eq, cpuStep_i14, cpuPut_reg]; simp [hs4_ra]
    have hs5_sp : s5.reg 2#5 = e.cpu.reg 2#5 := by rw [hs5_eq, cpuStep_i14, cpuPut_reg]; simp [hs4_sp]
    have hs5_pres : ∀ r ∈ lp64dPreservedRegs, s5.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; rw [hs5_eq, cpuStep_i14, cpuPut_reg]
      have hne : BitVec.ofNat 5 r ≠ 10#5 := by
        simp [lp64dPreservedRegs] at hr
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      by_cases h0 : BitVec.ofNat 5 r = 0#5
      · simp [h0, CPU.reg]
      · simp [hne, h0]; exact hs4_pres r hr

    -- Step 5: c.jr ra
    have hra_even : (s5.reg 1#5).toNat % 2 = 0 := by rw [hs5_ra]; exact hadm.raEven
    obtain ⟨m6, hm6, hb6, hag6⟩ := step_ret_at m5 s5 e.base 16
      (by rw [bytes0_size]; decide) lh_10 hag5 hb5 hwin hba (hs5_mem ▸ hs4_img) himgR hs5_pc (by decide) hra_even
    obtain ⟨s6, hs6_eq⟩ : ∃ s6 : CPU, s6 = cpuStep s5 i16 := ⟨_, rfl⟩
    rw [← hs6_eq] at hag6
    let evs : List Event :=
      [⟨e.cpu.pc, e.cpu.reg 2#5, dataAccessesAt e.cpu i0, none⟩,
       ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 i4, none⟩,
       ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 i8, none⟩,
       ⟨s3.pc, s3.reg 2#5, dataAccessesAt s3 i12, none⟩,
       ⟨s4.pc, s4.reg 2#5, dataAccessesAt s4 i14, none⟩,
       ⟨s5.pc, s5.reg 2#5, dataAccessesAt s5 i16, none⟩]
    have hwalk : SailWalk e.canRead e.sail e.cpu m6 s6 evs :=
      .step (by simp [instRet, isRetIns]) hm1 hs1_eq hag1
        (.step (by simp [instRet, isRetIns]) hm2 hs2_eq hag2
          (.step (by simp [instRet, isRetIns]) hm3 hs3_eq hag3
            (.step (by simp [instRet, isRetIns]) hm4 hs4_eq hag4
              (.step (by simp [instRet, isRetIns]) hm5 hs5_eq hag5
                (.last rfl hm6 hs6_eq hag6)))))
    have hreads_eq : (project e s6 evs).reads = expectedReads e a := by
      dsimp only [project, expectedReads, dataBytes]
      simp [evs, dataAccessesAt, ha0, haddr_extra]
    have hwrites_eq : (project e s6 evs).writes = expectedWrites e m a := by
      dsimp only [project, expectedWrites, dataBytes]
      rw [ite_eq_right hov]
      simp [evs, dataAccessesAt, hs3_a1]
    have hreads_sub : ∀ p ∈ dataBytes e false evs, spec.readable m a p := by
      intro p hp
      change p ∈ (project e s6 evs).reads at hp
      rw [hreads_eq] at hp
      simp only [expectedReads, DataAccess.addresses, List.mem_filter, List.mem_map,
        List.mem_range, Bool.and_eq_true] at hp
      rcases hp with ⟨⟨j, hj, rfl⟩, _⟩
      exact addr_within_sub hcfg_fit (by unfold CONFIG_SIZE CONFIG_ATTESTATION_SUBNET_EXTRA_BITS; omega) hj
    have hwrites_sub : ∀ p ∈ dataBytes e true evs, spec.writable m a p := by
      intro p hp
      change p ∈ (project e s6 evs).writes at hp
      rw [hwrites_eq] at hp
      dsimp only [expectedWrites] at hp
      simp only [hov, ↓reduceIte, DataAccess.addresses, List.mem_filter, List.mem_map,
        List.mem_range, Bool.and_eq_true] at hp
      rcases hp with ⟨⟨j, hj, rfl⟩, _⟩
      exact addr_within_sub (off := 0) hout_fit (by omega) hj
    have hstatus : (s6.reg 10#5).toNat = 0 := by
      rw [hs6_eq, cpuStep_i16]; change (s5.reg 10#5).toNat = 0; rw [hs5_a0]; rfl
    have hcalls0 : calls e evs = [] := by simp [calls, evs]
    have hstk0 : stackUse e evs = 0 := by
      simp [stackUse, evs, hs1_sp, hs2_sp, hs3_sp, hs4_sp, hs5_sp]
      have hlt := (e.cpu.reg 2#5).isLt; omega
    have hs6_mem : s6.mem = store64Mem m (addr a.out) (s3.reg 13#5) := by
      rw [hs6_eq, cpuStep_i16]; exact hs5_mem.trans hs4_mem
    refine ⟨m6, s6, evs, hwalk, ?_, ?_, hreads_eq, hwrites_eq, hcalls0, rfl, by
      dsimp only [project, evs]; simp only [hov, ↓reduceIte]; rfl⟩
    · refine
        { result := by
            rw [Lantern.Reference.ComputeAttestationSubnetPrefixBits.spec_result_eq m a _ _,
              result_no_overflow hcnt hlt]
            refine ⟨?_, ⟨hlt, ?_⟩⟩
            · dsimp only [project]; exact hstatus
            · dsimp only [project]; rw [hs6_mem]
              rw [u64At_store64Mem m a.out _ hout_fit, hs3_a3, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by unfold CEILLOG2_ATTESTATION_SUBNET_COUNT at hlt; omega)]
          writes := fun p hp => Or.inl (hwrites_sub p hp)
          reads := fun p hp => Or.inl (hreads_sub p hp)
          unchanged := fun p hnw _ _ => by
            dsimp only [project]; rw [hs6_mem]
            exact store64Mem_outside m a.out _ hout_fit p hnw
          rollback := fun hnz p hst => False.elim hst
          noFailedEffects := fun _ => rfl
          calls := fun c hc => by dsimp only [project] at hc; rw [hcalls0] at hc; cases hc
          stack := by dsimp only [project]; rw [hstk0]; exact Nat.zero_le _
          steps := by dsimp only [project, evs]; change 6 ≤ 6; omega
          effects := rfl }
    · refine ⟨?_, ?_⟩
      · rw [hs6_eq, cpuStep_i16]; exact hs5_ra
      · intro r hr; rw [hs6_eq, cpuStep_i16]; exact hs5_pres r hr

theorem equal : spec.Equal .riscv64 stepBound machine := by
  intro (e : Env) m a hent ⟨hfix, hadm⟩
  obtain ⟨fSail, fCpu, evs, hwalk, hguar, hret, _⟩ := eval_fn e m a hent hfix hadm
  refine ⟨⟨⟨fSail, fCpu⟩, project e fCpu evs, evs, ?_, rfl⟩, ?_⟩
  · rw [hfix.2.2.2.2.2.2.2]; exact hwalk
  · intro f' run' ⟨evs', hw', hproj⟩
    rw [hfix.2.2.2.2.2.2.2] at hw'
    obtain ⟨hm_eq, hcpu, rfl⟩ := SailWalk.unique hwalk hw'
    have hf_eq : f' = ⟨fSail, fCpu⟩ := by
      cases f'; dsimp only at hm_eq hcpu; rw [hm_eq, hcpu]
    subst hf_eq
    rw [hproj]
    exact ⟨hguar, hret⟩

private theorem u64At_extra_eq {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    (hnonsec : ∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p)
    (hcfg_fit : Fits a.config CONFIG_SIZE) :
    u64At m₁ (a.config + CONFIG_ATTESTATION_SUBNET_EXTRA_BITS) =
      u64At m₂ (a.config + CONFIG_ATTESTATION_SUBNET_EXTRA_BITS) := by
  have hcongr : ∀ n b, (∀ j < n, m₁ (addr (b + j)) = m₂ (addr (b + j))) →
      readLE m₁ b n = readLE m₂ b n := by
    intro n
    induction n with
    | zero => intro b _; rfl
    | succ n ih =>
      intro b hb
      unfold readLE byteAt
      have h0 : m₁ (addr b) = m₂ (addr b) := by simpa using hb 0 (by omega)
      have hrest : readLE m₁ (b + 1) n = readLE m₂ (b + 1) n := by
        apply ih
        intro j hj
        have h1 := hb (j + 1) (by omega)
        rwa [show b + (j + 1) = (b + 1) + j by omega] at h1
      rw [h0, hrest]
  apply hcongr 8 (a.config + CONFIG_ATTESTATION_SUBNET_EXTRA_BITS)
  intro j hj
  apply hnonsec
  · change Within a.config CONFIG_SIZE _
    have hlt64 : a.config + CONFIG_ATTESTATION_SUBNET_EXTRA_BITS + j < 2 ^ 64 := by
      unfold Fits CONFIG_SIZE at hcfg_fit
      unfold CONFIG_ATTESTATION_SUBNET_EXTRA_BITS
      omega
    rw [← addr_add_nat (a.config + CONFIG_ATTESTATION_SUBNET_EXTRA_BITS) j hlt64]
    exact addr_within_sub (off := CONFIG_ATTESTATION_SUBNET_EXTRA_BITS) hcfg_fit
      (by unfold CONFIG_SIZE CONFIG_ATTESTATION_SUBNET_EXTRA_BITS; omega) hj
  · exact id

theorem publicTrace : spec.PublicTrace machine := by
  intro (e₁ : Env) (e₂ : Env) m₁ m₂ a f₁ f₂ r₁ r₂ hent1 hent2 ⟨hfix1, hadm1⟩ ⟨hfix2, hadm2⟩ hpub hnonsec
    ⟨evs₁, hw₁, hr₁⟩ ⟨evs₂, hw₂, hr₂⟩
  obtain ⟨m1', s1', evs1', hw1', _, _, hr1, hwr1, hc1, heff1, hst1⟩ := eval_fn e₁ m₁ a hent1 hfix1 hadm1
  obtain ⟨m2', s2', evs2', hw2', _, _, hr2, hwr2, hc2, heff2, hst2⟩ := eval_fn e₂ m₂ a hent2 hfix2 hadm2
  rw [hfix1.2.2.2.2.2.2.2] at hw₁
  rw [hfix2.2.2.2.2.2.2.2] at hw₂
  obtain ⟨rfl, hcpu1, rfl⟩ := SailWalk.unique hw₁ hw1'
  obtain ⟨rfl, hcpu2, rfl⟩ := SailWalk.unique hw₂ hw2'
  have hu64_eq := u64At_extra_eq hnonsec hent1.2.1
  rcases hpub with ⟨hbase, hts, _, hsb, _, _, hsp, _⟩
  have hstk_eq : ∀ p, stack e₁ p ↔ stack e₂ p := by
    intro p; unfold stack; rw [hsp, hsb]
  have himg_eq : ∀ p, image e₁ p ↔ image e₂ p := by
    intro p; simp only [image, Within, hbase, hts]
  have hfilt_eq : ∀ p,
      (!decide (stack e₁ p) && !decide (image e₁ p)) =
      (!decide (stack e₂ p) && !decide (image e₂ p)) := by
    intro p
    rw [decide_eq_decide.mpr (hstk_eq p), decide_eq_decide.mpr (himg_eq p)]
  rw [hr₁, hr₂]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hcpu1, hcpu2, hr1, hr2]; exact List.filter_congr fun p _ => hfilt_eq p
  · rw [hcpu1, hcpu2, hwr1, hwr2]; dsimp only [expectedWrites]; rw [hu64_eq]
    split
    · rfl
    · exact List.filter_congr fun p _ => hfilt_eq p
  · rw [hcpu1, hcpu2, hc1, hc2]
  · rw [hcpu1, hcpu2, heff1, heff2]
  · rw [hcpu1, hcpu2, hst1, hst2, hu64_eq]

/-! ### Non-Vacuity Witness -/

private def nvBase : Addr := 0x80001000#64
private def nvRa   : Addr := 0x80002000#64
private def nvSp   : Addr := 0x90000000#64
private def nvArgs : Args := { config := 0x80020000, out := 0x80020800 }

private def nvCanRead (p : Addr) (_ : Nat) : Bool :=
  decide ((0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001018) ∨
          (0x80020000 ≤ p.toNat ∧ p.toNat < 0x80020788) ∨
          (0x80020800 ≤ p.toNat ∧ p.toNat < 0x80020808))

private def nvMem : Lantern.Reference.Memory := fun p =>
  if 0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001016 then linkedByte (p.toNat - 0x80001000)
  else if p.toNat = 0x80020000 + 1128 then 64#8
  else 0#8

private def nvCpu : CPU :=
  { pc := nvBase
    regs := fun r =>
      if r = 1#5 then nvRa
      else if r = 2#5 then nvSp
      else if r = 10#5 then addr nvArgs.config
      else if r = 11#5 then addr nvArgs.out
      else 0#64
    mem := nvMem }

private def nvAddrs : List Nat :=
  (List.range 24).map (0x80001000 + ·) ++
  ((List.range 1928).map (0x80020000 + ·) ++
   (List.range 8).map (0x80020800 + ·))

private def nvMemMap : Std.ExtHashMap Nat (BitVec 8) :=
  Std.ExtHashMap.ofList (nvAddrs.map fun q => (q, nvMem (BitVec.ofNat 64 q)))

private def nvSail : SailMachine :=
  scalarStateInit nvCpu.pc nvCpu.reg nvMemMap

private theorem range'_pairwise (b n : Nat) :
    (List.range' b n).Pairwise (fun x y => (x == y) = false) := by
  induction n generalizing b with
  | zero => simp
  | succ n ih =>
    simp only [List.range', List.pairwise_cons]
    refine ⟨fun y hy => ?_, ih (b + 1)⟩
    rw [List.mem_range'] at hy
    exact beq_false_of_ne (by omega)

private theorem range_map_pairwise (b n : Nat) :
    ((List.range n).map (b + ·)).Pairwise (fun x y => (x == y) = false) := by
  rw [List.range_eq_range']
  have hmap : ∀ k s, (List.range' s k).map (b + ·) = List.range' (b + s) k := by
    intro k
    induction k with
    | zero => intro s; rfl
    | succ k ihk =>
      intro s
      simp [List.range', ihk (s + 1), Nat.add_assoc]
  rw [hmap n 0, Nat.add_zero]
  exact range'_pairwise b n

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  have hboard : ScalarBoard nvSail := scalarStateInit_board nvCpu.pc nvCpu.reg nvMemMap
  have hregs : RegistersAgree nvSail nvCpu := scalarStateInit_regsAgree nvCpu nvMemMap
  have hnodup : nvAddrs.Pairwise (fun x y => (x == y) = false) := by
    unfold nvAddrs
    refine List.pairwise_append.mpr ⟨range_map_pairwise _ _,
      List.pairwise_append.mpr ⟨range_map_pairwise _ _, range_map_pairwise _ _, ?_⟩, ?_⟩
    · intro x hx y hy
      simp only [List.mem_map, List.mem_range] at hx hy
      rcases hx with ⟨i, hi, rfl⟩
      rcases hy with ⟨j, hj, rfl⟩
      exact beq_false_of_ne (by omega)
    · intro x hx y hy
      simp only [List.mem_map, List.mem_range, List.mem_append] at hx hy
      rcases hx with ⟨i, hi, rfl⟩
      rcases hy with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ <;> exact beq_false_of_ne (by omega)
  have hram : RAMAgrees nvCanRead nvCpu.mem nvSail := by
    intro p hp
    have hp' : (0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001018) ∨
        (0x80020000 ≤ p.toNat ∧ p.toNat < 0x80020788) ∨
        (0x80020800 ≤ p.toNat ∧ p.toNat < 0x80020808) := by
      simpa [nvCanRead] using hp
    have hmem_in : p.toNat ∈ nvAddrs := by
      simp only [nvAddrs, List.mem_append, List.mem_map, List.mem_range]
      rcases hp' with h | h | h
      · left; exact ⟨p.toNat - 0x80001000, by omega, by omega⟩
      · right; left; exact ⟨p.toNat - 0x80020000, by omega, by omega⟩
      · right; right; exact ⟨p.toNat - 0x80020800, by omega, by omega⟩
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
      board := ScalarBoard nvSail
      placed := Loaded nvBase nvCpu
      imageRead := ∀ p, Within nvBase.toNat (bytes0.size + 2) p → nvCanRead p 1 = true
      canRead := nvCanRead
      canWrite := nvCanRead
      execRun := SailWalk nvCanRead }
  have hplaced : Loaded nvBase nvCpu := by
    refine ⟨by unfold RAMWindow nvBase; rw [bytes0_size]; decide, by decide, fun i hi => ?_⟩
    have hi22 : i < 22 := by rw [bytes0_size] at hi; exact hi
    have hnat : (nvBase + BitVec.ofNat 64 i).toNat = 0x80001000 + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, show nvBase.toNat = 0x80001000 from rfl,
        Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 0x80001000 + i < 2 ^ 64)]
    have hc : 0x80001000 ≤ 0x80001000 + i ∧ 0x80001000 + i < 0x80001016 := by omega
    simp [nvCpu, nvMem, hnat, hc]
  have hcnt : u64At nvMem (nvArgs.config + CONFIG_ATTESTATION_SUBNET_COUNT) = ATTESTATION_SUBNET_COUNT := by
    have h0 : byteAt nvMem (0x80020000 + 1128) = 64 := by decide
    have h1 : byteAt nvMem (0x80020000 + 1128 + 1) = 0 := by decide
    have h2 : byteAt nvMem (0x80020000 + 1128 + 2) = 0 := by decide
    have h3 : byteAt nvMem (0x80020000 + 1128 + 3) = 0 := by decide
    have h4 : byteAt nvMem (0x80020000 + 1128 + 4) = 0 := by decide
    have h5 : byteAt nvMem (0x80020000 + 1128 + 5) = 0 := by decide
    have h6 : byteAt nvMem (0x80020000 + 1128 + 6) = 0 := by decide
    have h7 : byteAt nvMem (0x80020000 + 1128 + 7) = 0 := by decide
    dsimp only [nvArgs, CONFIG_ATTESTATION_SUBNET_COUNT, ATTESTATION_SUBNET_COUNT, u64At, readLE]
    simp only [Nat.add_assoc] at h0 h1 h2 h3 h4 h5 h6 h7 ⊢
    rw [h0, h1, h2, h3, h4, h5, h6, h7]
    decide
  refine ⟨e, nvMem, nvArgs, ⟨by decide, by unfold Fits CONFIG_SIZE nvArgs; decide, hcnt,
    by decide, by unfold Fits nvArgs; decide, by unfold Apart CONFIG_SIZE nvArgs; decide⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun q hq => by
      have hq' : (0x80001000 ≤ q.toNat ∧ q.toNat < 0x80001018) ∨
          (0x80020000 ≤ q.toNat ∧ q.toNat < 0x80020788) ∨
          (0x80020800 ≤ q.toNat ∧ q.toNat < 0x80020808) := by
        dsimp only [e, nvCanRead] at hq; simpa using hq
      rcases hq' with h | h | h <;> exact ⟨by omega, by omega⟩, rfl⟩,
    ⟨hboard, ⟨hregs, hram⟩, hplaced, fun p hp => by
      simp only [Within, nvBase, bytes0_size] at hp
      have : 0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001018 := by
        rw [show (0x80001000#64).toNat = 0x80001000 from rfl] at hp; omega
      simp [nvCanRead, this],
      fun _ => rfl, rfl, by decide,
      fun i hi => by
        unfold argsList Lantern.Reference.ComputeAttestationSubnetPrefixBits.argsList at hi
        match i with
        | 0 => rfl
        | 1 => rfl
        | n + 2 => simp at hi; omega,
      fun x hx => by
        unfold argsList Lantern.Reference.ComputeAttestationSubnetPrefixBits.argsList nvArgs at hx
        simp at hx; rcases hx with rfl | rfl <;> decide,
      by decide, rfl, by decide, by decide,
      fun p hp => by simp [stack, e, nvCpu] at hp; omega,
      fun p hp hc => by
        change 0x80020800 ≤ p.toNat ∧ p.toNat < 0x80020808 at hp
        change 0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + 22 at hc
        omega,
      fun p hp => by simp [stack, e, nvCpu] at hp; omega,
      fun p hp => by
        change 0x80020000 ≤ p.toNat ∧ p.toNat < 0x80020000 + 1928 at hp
        dsimp only [e, nvCanRead]
        simp [hp.1, hp.2],
      fun p hp => by
        change 0x80020800 ≤ p.toNat ∧ p.toNat < 0x80020808 at hp
        dsimp only [e, nvCanRead]
        simp [hp.1, hp.2]⟩⟩

end Lantern.RISCV64.lantern_compute_attestation_subnet_prefix_bits
