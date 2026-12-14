import LanternModels.RISCV64
import LanternModels.RISCV64.lantern_compute_start_slot_at_epochImage
import LanternProofs.RISCV64.Contract
import LanternProofs.RISCV64.Helpers
import LanternProofs.RISCV64.SailDataHelpers
import LanternReference.ComputeStartSlotAtEpoch

/-!
Formal verification of `lantern_compute_start_slot_at_epoch` on RISC-V
(`RV64GC`, LP64D) across both presets (`mainnet`, `minimal`) and all 8 forks
(`phase0`..`gloas`), executing on the pinned Sail model
(`Lantern.Models.RISCV64.stepScalar`) over the linked code image (resolving
`R_RISCV_RVC_JUMP` at offset `0x6` to `.local+0x10`).
-/
noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_compute_start_slot_at_epoch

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

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 7

def presetBytes : Preset → ByteArray
  | .mainnet => bytes0
  | .minimal => bytes1

def presetRelocs : Preset → List Relocation
  | .mainnet => relocations0
  | .minimal => relocations1

private theorem presetBytes_size (p : Preset) : (presetBytes p).size = 20 := by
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

private abbrev lHalf (p : Preset) (off : Nat) : BitVec 16 := halfAt (linkedByte p) off
private abbrev lWord (p : Preset) (off : Nat) : BitVec 32 := wordAt (linkedByte p) off

private theorem lh_00 (p : Preset) : lHalf p 0 = 0x6110#16 := by cases p <;> decide
private theorem lw_02_0 : lWord .mainnet 2 = 0x03b65693#32 := by decide
private theorem lw_02_1 : lWord .minimal 2 = 0x03d65693#32 := by decide
private theorem lh_06 (p : Preset) : lHalf p 6 = 0xe689#16 := by cases p <;> decide
private theorem lh_08_0 : lHalf .mainnet 8 = 0x0616#16 := by decide
private theorem lh_08_1 : lHalf .minimal 8 = 0x060e#16 := by decide
private theorem lh_0a (p : Preset) : lHalf p 10 = 0xe190#16 := by cases p <;> decide
private theorem lh_0c (p : Preset) : lHalf p 12 = 0x4501#16 := by cases p <;> decide
private theorem lh_0e (p : Preset) : lHalf p 14 = 0x8082#16 := by cases p <;> decide
private theorem lh_10 (p : Preset) : lHalf p 16 = 0x4511#16 := by cases p <;> decide
private theorem lh_12 (p : Preset) : lHalf p 18 = 0x8082#16 := by cases p <;> decide

private abbrev i0  : instruction := .Make_instruction_C (.C_LD (0#5, .Cregidx 2#3, .Cregidx 4#3))
private abbrev i2 (p : Preset) : instruction :=
  .Make_instruction_S (.SHIFTIOP (BitVec.ofNat 6 (shiftLimit p), .Regidx 12#5, .Regidx 13#5, .SRLI))
private abbrev i6  : instruction := .Make_instruction_C (.C_BNEZ (5#8, .Cregidx 5#3))
private abbrev i8 (p : Preset) : instruction :=
  .Make_instruction_C (.C_SLLI (BitVec.ofNat 6 (log2SlotsPerEpoch p), .Regidx 12#5))
private abbrev i10 : instruction := .Make_instruction_C (.C_SD (0#5, .Cregidx 3#3, .Cregidx 4#3))
private abbrev i12 : instruction := .Make_instruction_C (.C_LI (0#6, .Regidx 10#5))
private abbrev i14 : instruction := .Make_instruction_C (.C_JR (.Regidx 1#5))
private abbrev i16 : instruction := .Make_instruction_C (.C_LI (4#6, .Regidx 10#5))

/-! ### Exact Instruction Decodes -/

private theorem dec_00 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x6110#16).run m = .ok i0 m := by
  unfold ext_decode_compressed encdec_compressed_backwards i0
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_02 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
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

private theorem dec_06 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0xe689#16).run m = .ok i6 m := by
  unfold ext_decode_compressed encdec_compressed_backwards i6
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

private theorem dec_08 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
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

private theorem dec_0a (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0xe190#16).run m = .ok i10 m := by
  unfold ext_decode_compressed encdec_compressed_backwards i10
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

private theorem dec_0c (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x4501#16).run m = .ok i12 m := by
  unfold ext_decode_compressed encdec_compressed_backwards i12
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

private theorem dec_0e (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x8082#16).run m = .ok i14 m := by
  unfold ext_decode_compressed encdec_compressed_backwards i14
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg, zero_extend,
    Sail.BitVec.zeroExtend, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb,
    run_zca_ok m b.bare]

private theorem dec_10 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x4511#16).run m = .ok i16 m := by
  unfold ext_decode_compressed encdec_compressed_backwards i16
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

/-! ### Symbolic CPU Step & Contract Relation -/

def dataAccessesAt (s : CPU) (i : instruction) : List DataAccess :=
  match i with
  | .Make_instruction_C (.C_LD (0#5, .Cregidx 2#3, .Cregidx 4#3)) => [⟨false, s.reg 10#5, 8⟩]
  | .Make_instruction_C (.C_SD (0#5, .Cregidx 3#3, .Cregidx 4#3)) => [⟨true, s.reg 11#5, 8⟩]
  | _ => []

def store64Mem (m : Lantern.Reference.Memory) (a : Addr) (v : BitVec 64) :
    Lantern.Reference.Memory := fun p =>
  if p = a + 7#64 then v.extractLsb' 56 8
  else if p = a + 6#64 then v.extractLsb' 48 8
  else if p = a + 5#64 then v.extractLsb' 40 8
  else if p = a + 4#64 then v.extractLsb' 32 8
  else if p = a + 3#64 then v.extractLsb' 24 8
  else if p = a + 2#64 then v.extractLsb' 16 8
  else if p = a + 1#64 then v.extractLsb' 8 8
  else if p = a then v.extractLsb' 0 8
  else m p

def cpuStep (s : CPU) (i : instruction) : CPU :=
  match i with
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
  | .Make_instruction_C (.C_JR (.Regidx 1#5)) =>
      { s with pc := s.reg 1#5 }
  | _ => s

private theorem cpuStep_i0 (s : CPU) :
    cpuStep s i0 = cpuPut (cpuAdvance s 2) 12#5 (read64Mem s.mem (s.reg 10#5)) := rfl
private theorem cpuStep_i2 (p : Preset) (s : CPU) :
    cpuStep s (i2 p) = cpuPut (cpuAdvance s 4) 13#5 (s.reg 12#5 >>> shiftLimit p) := by
  cases p <;> rfl
private theorem cpuStep_i6 (s : CPU) :
    cpuStep s i6 = if s.reg 13#5 ≠ 0#64 then { s with pc := s.pc + 10#64 } else cpuAdvance s 2 := rfl
private theorem cpuStep_i8 (p : Preset) (s : CPU) :
    cpuStep s (i8 p) = cpuPut (cpuAdvance s 2) 12#5 (s.reg 12#5 <<< log2SlotsPerEpoch p) := by
  cases p <;> rfl
private theorem cpuStep_i10 (s : CPU) :
    cpuStep s i10 = { cpuAdvance s 2 with mem := store64Mem s.mem (s.reg 11#5) (s.reg 12#5) } := rfl
private theorem cpuStep_i10_reg (s : CPU) (r : Reg) : (cpuStep s i10).reg r = s.reg r := rfl
private theorem cpuStep_i12 (s : CPU) :
    cpuStep s i12 = cpuPut (cpuAdvance s 2) 10#5 0#64 := rfl
private theorem cpuStep_i16 (s : CPU) :
    cpuStep s i16 = cpuPut (cpuAdvance s 2) 10#5 4#64 := rfl
private theorem cpuStep_i14 (s : CPU) :
    cpuStep s i14 = { s with pc := s.reg 1#5 } := rfl

inductive SailWalk (canRead : Addr → Nat → Bool) :
    SailMachine → CPU → SailMachine → CPU → List Event → Prop
  | last {m m' : SailMachine} {s s' : CPU} {i : instruction} :
      i = i14 →
      stepScalar.run m = .ok (some i) m' →
      s' = cpuStep s i →
      StateAgrees canRead m' s' →
      SailWalk canRead m s m' s' [⟨s.pc, s.reg 2#5, dataAccessesAt s i, none⟩]
  | step {m m1 m' : SailMachine} {s s1 s' : CPU} {i : instruction} {evs : List Event} :
      i ≠ i14 →
      stepScalar.run m = .ok (some i) m1 →
      s1 = cpuStep s i →
      StateAgrees canRead m1 s1 →
      SailWalk canRead m1 s1 m' s' evs →
      SailWalk canRead m s m' s' (⟨s.pc, s.reg 2#5, dataAccessesAt s i, none⟩ :: evs)

private theorem SailWalk.unique {canRead : Addr → Nat → Bool}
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
      subst hCpu₁; subst hCpu₂
      exact ⟨rfl, rfl, rfl⟩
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

def HasImage (e : Env) (v : Variant) : Prop :=
  e.textBytes = (presetBytes v.preset).size ∧
  e.entryOffset = 0 ∧
  e.board = ScalarBoard e.sail ∧
  e.view = StateAgrees e.canRead e.sail e.cpu ∧
  e.placed = (RAMWindow e.base (presetBytes v.preset).size ∧ e.base.toNat % 4 = 0 ∧
    ∀ i < (presetBytes v.preset).size, e.cpu.mem (e.base + BitVec.ofNat 64 i) = linkedByte v.preset i) ∧
  e.imageRead = (∀ q, image e q → e.canRead q 1 = true) ∧
  (∀ q, e.canRead q 1 = true → RAMWindow q 1) ∧
  e.execRun = SailWalk e.canRead

def fixEnv (e : Env) : Prop :=
  ∃ v ∈ variants, HasImage e v

def PresetMatch (e : Env) (p : Preset) : Prop :=
  ∃ v ∈ variants, v.preset = p ∧ HasImage e v

def machine : Lantern.Contract.Machine Args :=
  let base := Lantern.Proofs.RISCV64.Contract.machine spec argList fixEnv
  { base with admissible := fun e m a => base.admissible e m a ∧ PresetMatch e a.preset }

/-! ### Memory & Image Helpers -/

private theorem addr_add_nat (a b : Nat) :
    addr a + BitVec.ofNat 64 b = addr (a + b) := by
  apply BitVec.eq_of_toNat_eq
  simp [addr, BitVec.toNat_add, Nat.mod_add_mod]

private theorem within_of_add {a n j : Nat} (hfit : Fits a n) (hj : j < n) :
    Within a n (addr a + BitVec.ofNat 64 j) := by
  rw [addr_add_nat]
  unfold Within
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

private theorem append8_toNat {k : Nat} (hi : BitVec k) (lo : BitVec 8) :
    (hi.append lo).toNat = lo.toNat + 256 * hi.toNat := by
  have heq : hi.append lo = hi +++ lo := rfl
  rw [heq, BitVec.toNat_append]
  let hi' : BitVec (k + 8) := hi.setWidth (k + 8) <<< 8
  let lo' : BitVec (k + 8) := lo.setWidth (k + 8)
  have hMulLe : hi.toNat * 2 ^ 8 + 2 ^ 8 ≤ 2 ^ (k + 8) := by
    have := Nat.mul_le_mul_right (2 ^ 8) (Nat.succ_le_of_lt hi.isLt)
    rw [Nat.succ_mul, ← Nat.pow_add] at this
    exact this
  have hHiToNat : hi'.toNat = hi.toNat <<< 8 := by
    simp only [hi', BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, Nat.shiftLeft_eq]
    rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hi.isLt (Nat.pow_le_pow_right (by decide) (by omega)))]
    exact Nat.mod_eq_of_lt (by omega)
  have hLoToNat : lo'.toNat = lo.toNat := by
    simp only [lo', BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le lo.isLt (Nat.pow_le_pow_right (by decide) (by omega)))
  have hAnd0 : hi' &&& lo' = 0 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hiLt
    rw [BitVec.getLsbD_and, show (0 : BitVec (k + 8)).getLsbD i = false by simp]
    by_cases h8 : i < 8
    · have : hi'.getLsbD i = false := by simp [hi', BitVec.getLsbD_shiftLeft, h8]
      rw [this, Bool.false_and]
    · have : lo'.getLsbD i = false := by
        have hge := BitVec.getLsbD_of_ge lo i (by omega)
        simp [lo', hiLt, hge]
      rw [this, Bool.and_false]
  have hAdd := BitVec.add_eq_or_of_and_eq_zero hi' lo' hAnd0
  have hOrToNat : (hi' ||| lo').toNat = hi.toNat <<< 8 ||| lo.toNat := by
    rw [BitVec.toNat_or, hHiToNat, hLoToNat]
  have hSumLt : hi.toNat * 2 ^ 8 + lo.toNat < 2 ^ (k + 8) := by
    have h2 := lo.isLt
    have h256 : (2 ^ 8 : Nat) = 256 := by decide
    omega
  rw [← hOrToNat, ← hAdd, BitVec.toNat_add, hHiToNat, hLoToNat, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt hSumLt, show (2 ^ 8 : Nat) = 256 by decide]
  omega

private theorem read64Mem_eq_ofNat (m : Lantern.Reference.Memory) (a : Nat) :
    read64Mem m (addr a) = BitVec.ofNat 64 (u64At m a) := by
  apply BitVec.eq_of_toNat_eq
  have hb (k : Nat) : m (addr a + BitVec.ofNat 64 k) = (byteAt m (a + k)).toBitVec := by
    rw [addr_add_nat]; rfl
  have hb0 : m (addr a) = (byteAt m a).toBitVec := rfl
  simp only [read64Mem, hb 7, hb 6, hb 5, hb 4, hb 3, hb 2, hb 1, hb0, append8_toNat]
  have hu : u64At m a = (byteAt m a).toNat + 256 * ((byteAt m (a + 1)).toNat +
      256 * ((byteAt m (a + 2)).toNat + 256 * ((byteAt m (a + 3)).toNat +
      256 * ((byteAt m (a + 4)).toNat + 256 * ((byteAt m (a + 5)).toNat +
      256 * ((byteAt m (a + 6)).toNat + 256 * (byteAt m (a + 7)).toNat)))))) := by
    simp [u64At, readLE, Nat.add_assoc]
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u64At_lt m a), hu]
  change (byteAt m a).toNat + _ = _
  rfl

private theorem store64Mem_outside (m : Lantern.Reference.Memory) (a : Nat) (v : BitVec 64)
    (p : Addr) (hfit : Fits a 8) (hnw : ¬Within a 8 p) :
    store64Mem m (addr a) v p = m p := by
  have hne : ∀ j < 8, p ≠ addr a + BitVec.ofNat 64 j := by
    intro j hj heq
    apply hnw
    rw [heq]
    exact within_of_add hfit hj
  simp only [store64Mem, hne 7 (by omega), hne 6 (by omega), hne 5 (by omega),
    hne 4 (by omega), hne 3 (by omega), hne 2 (by omega), hne 1 (by omega),
    show p ≠ addr a from by simpa using hne 0 (by omega), ↓reduceIte]

private theorem store64Mem_at (m : Lantern.Reference.Memory) (a : Nat) (v : BitVec 64)
    (hfit : Fits a 8) (j : Nat) (hj : j < 8) :
    store64Mem m (addr a) v (addr (a + j)) = v.extractLsb' (8 * j) 8 := by
  have hlt : ∀ k < 8, a + k < 2 ^ 64 := fun k hk => by unfold Fits at hfit; omega
  have heq_iff : ∀ k < 8, (addr (a + j) = addr a + BitVec.ofNat 64 k) ↔ j = k := by
    intro k hk
    rw [addr_add_nat]
    constructor
    · intro h
      have hn := congrArg BitVec.toNat h
      simp only [addr, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (hlt j hj), Nat.mod_eq_of_lt (hlt k hk)] at hn
      omega
    · intro h; subst h; rfl
  have hne : ∀ k < 8, j ≠ k → addr (a + j) ≠ addr a + BitVec.ofNat 64 k :=
    fun k hk hjk heq => hjk ((heq_iff k hk).mp heq)
  unfold store64Mem
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [ite_eq_right (hne 7 (by omega) (by omega)), ite_eq_right (hne 6 (by omega) (by omega)),
      ite_eq_right (hne 5 (by omega) (by omega)), ite_eq_right (hne 4 (by omega) (by omega)),
      ite_eq_right (hne 3 (by omega) (by omega)), ite_eq_right (hne 2 (by omega) (by omega)),
      ite_eq_right (hne 1 (by omega) (by omega)), ite_eq_left (show addr (a + 0) = addr a by simp)]
  · rw [ite_eq_right (hne 7 (by omega) (by omega)), ite_eq_right (hne 6 (by omega) (by omega)),
      ite_eq_right (hne 5 (by omega) (by omega)), ite_eq_right (hne 4 (by omega) (by omega)),
      ite_eq_right (hne 3 (by omega) (by omega)), ite_eq_right (hne 2 (by omega) (by omega)),
      ite_eq_left ((heq_iff 1 (by omega)).mpr rfl)]
  · rw [ite_eq_right (hne 7 (by omega) (by omega)), ite_eq_right (hne 6 (by omega) (by omega)),
      ite_eq_right (hne 5 (by omega) (by omega)), ite_eq_right (hne 4 (by omega) (by omega)),
      ite_eq_right (hne 3 (by omega) (by omega)), ite_eq_left ((heq_iff 2 (by omega)).mpr rfl)]
  · rw [ite_eq_right (hne 7 (by omega) (by omega)), ite_eq_right (hne 6 (by omega) (by omega)),
      ite_eq_right (hne 5 (by omega) (by omega)), ite_eq_right (hne 4 (by omega) (by omega)),
      ite_eq_left ((heq_iff 3 (by omega)).mpr rfl)]
  · rw [ite_eq_right (hne 7 (by omega) (by omega)), ite_eq_right (hne 6 (by omega) (by omega)),
      ite_eq_right (hne 5 (by omega) (by omega)), ite_eq_left ((heq_iff 4 (by omega)).mpr rfl)]
  · rw [ite_eq_right (hne 7 (by omega) (by omega)), ite_eq_right (hne 6 (by omega) (by omega)),
      ite_eq_left ((heq_iff 5 (by omega)).mpr rfl)]
  · rw [ite_eq_right (hne 7 (by omega) (by omega)), ite_eq_left ((heq_iff 6 (by omega)).mpr rfl)]
  · rw [ite_eq_left ((heq_iff 7 (by omega)).mpr rfl)]

private theorem u64At_store64Mem (m : Lantern.Reference.Memory) (a : Nat) (v : BitVec 64)
    (hfit : Fits a 8) :
    u64At (store64Mem m (addr a) v) a = v.toNat := by
  have hs : read64Mem (store64Mem m (addr a) v) (addr a) = v := by
    simp only [read64Mem, addr_add_nat]
    rw [store64Mem_at m a v hfit 7 (by omega), store64Mem_at m a v hfit 6 (by omega),
      store64Mem_at m a v hfit 5 (by omega), store64Mem_at m a v hfit 4 (by omega),
      store64Mem_at m a v hfit 3 (by omega), store64Mem_at m a v hfit 2 (by omega),
      store64Mem_at m a v hfit 1 (by omega),
      show store64Mem m (addr a) v (addr a) = v.extractLsb' (8 * 0) 8 from store64Mem_at m a v hfit 0 (by omega)]
    have happ : ∀ {n m : Nat} (x : BitVec n) (y : BitVec m), x.append y = x +++ y := fun _ _ => rfl
    simp only [happ]
    apply BitVec.eq_of_getElem_eq
    intro i hi
    simp only [BitVec.getElem_append, BitVec.getElem_extractLsb']
    by_cases h0 : i < 8
    · simp [h0, hi]
    · by_cases h1 : i - 8 < 8
      · simp [h0, h1, show 8 * 1 + (i - 8) = i by omega, hi]
      · by_cases h2 : i - 8 - 8 < 8
        · simp [h0, h1, h2, show 8 * 2 + (i - 8 - 8) = i by omega, hi]
        · by_cases h3 : i - 8 - 8 - 8 < 8
          · simp [h0, h1, h2, h3, show 8 * 3 + (i - 8 - 8 - 8) = i by omega, hi]
          · by_cases h4 : i - 8 - 8 - 8 - 8 < 8
            · simp [h0, h1, h2, h3, h4, show 8 * 4 + (i - 8 - 8 - 8 - 8) = i by omega, hi]
            · by_cases h5 : i - 8 - 8 - 8 - 8 - 8 < 8
              · simp [h0, h1, h2, h3, h4, h5, show 8 * 5 + (i - 8 - 8 - 8 - 8 - 8) = i by omega, hi]
              · by_cases h6 : i - 8 - 8 - 8 - 8 - 8 - 8 < 8
                · simp [h0, h1, h2, h3, h4, h5, h6, show 8 * 6 + (i - 8 - 8 - 8 - 8 - 8 - 8) = i by omega, hi]
                · simp [h0, h1, h2, h3, h4, h5, h6, show 8 * 7 + (i - 8 - 8 - 8 - 8 - 8 - 8 - 8) = i by omega, hi]
  have h1 := congrArg BitVec.toNat hs
  rw [read64Mem_eq_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u64At_lt _ a)] at h1
  exact h1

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

private theorem step_00 {canRead : Addr → Nat → Bool}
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

private theorem step_02 {canRead : Addr → Nat → Bool}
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

private theorem step_06 {canRead : Addr → Nat → Bool}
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

private theorem step_08 {canRead : Addr → Nat → Bool}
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

private theorem step_0a {canRead : Addr → Nat → Bool}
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

private theorem step_ret_at {canRead : Addr → Nat → Bool}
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

private theorem eval_fn (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hadm : machine.admissible e m a) :
    ∃ f evs,
      e.execRun = SailWalk e.canRead ∧
      SailWalk e.canRead e.sail e.cpu f.sail f.cpu evs ∧
      Contract.dataBytes e false evs =
        ((DataAccess.addresses ⟨false, addr a.epoch, 8⟩).filter
          fun p => !decide (Contract.stack e p) && !decide (Contract.image e p)) ∧
      Contract.dataBytes e true evs =
        (if (u64At m a.epoch) >>> shiftLimit a.preset = 0 then
          ((DataAccess.addresses ⟨true, addr a.out, 8⟩).filter
            fun p => !decide (Contract.stack e p) && !decide (Contract.image e p))
        else []) ∧
      Contract.calls e evs = [] ∧
      evs.length = (if (u64At m a.epoch) >>> shiftLimit a.preset = 0 then 7 else 5) ∧
      spec.Guarantees .riscv64 stepBound (Contract.stack e) m a (Contract.project e f.cpu evs) ∧
      Contract.Returned e f := by
  rcases hent with ⟨hep_al, ho_al, hfit_ep, hfit_o, _⟩
  rcases hadm with ⟨⟨⟨v, hv, htb, heoff, hboard0, hview0, hplaced0, himgRead, hrw, hexec0⟩, hadm_base⟩,
    ⟨v', hv', hvp, htb', heoff', hboard0', hview0', hplaced0', himgRead', hrw', hexec0'⟩⟩
  have hboard : ScalarBoard e.sail := by rw [← hboard0']; exact hadm_base.board
  have hagree : StateAgrees e.canRead e.sail e.cpu := by rw [← hview0']; exact hadm_base.view
  have hpl := hadm_base.placed
  rw [hplaced0', hvp] at hpl
  obtain ⟨hwin, hba, himg0⟩ := hpl
  have himgR : ∀ q, Within e.base.toNat (presetBytes a.preset).size q → e.canRead q 1 = true := by
    intro q hq
    have himg' := hadm_base.imageRead
    rw [himgRead'] at himg'
    apply himg' q
    show Within e.base.toNat e.textBytes q
    rw [htb', hvp]; exact hq
  have hrw' : ∀ q, e.canRead q 1 = true → RAMWindow q 1 := hrw'
  have hmem0 : ∀ p, e.cpu.mem p = m p := hadm_base.memory
  have hpc0 : e.cpu.pc = e.base + BitVec.ofNat 64 0 := by simpa [heoff'] using hadm_base.pc
  have ha0 : e.cpu.reg 10#5 = addr a.epoch := hadm_base.argRegs 0 (by simp [argList])
  have ha1 : e.cpu.reg 11#5 = addr a.out := hadm_base.argRegs 1 (by simp [argList])
  have hperm_ep : ∀ j < 8, e.canRead (addr a.epoch + BitVec.ofNat 64 j) 1 = true := by
    intro j hj; apply hadm_base.readPerm; exact within_of_add hfit_ep hj
  have hperm_o : ∀ j < 8, e.canRead (addr a.out + BitVec.ofNat 64 j) 1 = true := by
    intro j hj; exact (hadm_base.writePerm _ (within_of_add hfit_o hj)).1
  have himg_s0 : ∀ i < (presetBytes a.preset).size,
      e.cpu.mem (e.base + BitVec.ofNat 64 i) = linkedByte a.preset i := himg0
  have hmem_eq : e.cpu.mem = m := funext hmem0
  -- Step 0: c.ld a2, 0(a0)
  obtain ⟨m1, hm1, hb1, hag1⟩ := step_00 a.preset e.sail e.cpu e.base a hfit_ep hep_al hagree hboard
    hwin hba himg_s0 himgR hrw' hpc0 ha0 hperm_ep
  obtain ⟨s1, hs1_eq⟩ : ∃ s1 : CPU, s1 = cpuStep e.cpu i0 := ⟨_, rfl⟩
  rw [← hs1_eq] at hag1
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 2 := by
    rw [hs1_eq, cpuStep_i0, cpuPut, writeRegCpu]; simp [cpuAdvance, hpc0]
  have hs1_mem : s1.mem = e.cpu.mem := by rw [hs1_eq, cpuStep_i0, cpuPut_mem, cpuAdvance_mem]
  have hs1_a2 : s1.reg 12#5 = BitVec.ofNat 64 (u64At m a.epoch) := by
    rw [hs1_eq, cpuStep_i0, cpuPut_reg]; simp [ha0, hmem_eq, read64Mem_eq_ofNat]
  have hs1_a1 : s1.reg 11#5 = addr a.out := by
    rw [hs1_eq, cpuStep_i0, cpuPut_reg]; simp [ha1]
  have hs1_ra : s1.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs1_eq, cpuStep_i0, cpuPut_reg]; simp
  have hs1_sp : s1.reg 2#5 = e.cpu.reg 2#5 := by
    rw [hs1_eq, cpuStep_i0, cpuPut_reg]; simp
  have hs1_pres : ∀ r ∈ lp64dPreservedRegs, s1.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; rw [hs1_eq, cpuStep_i0, cpuPut_reg]
    have hne : BitVec.ofNat 5 r ≠ 12#5 := by
      simp [lp64dPreservedRegs] at hr
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    by_cases h0 : BitVec.ofNat 5 r = 0#5 <;> simp [hne, h0, cpuAdvance, CPU.reg]
  -- Step 1: srli a3, a2, (64 - LOG2_SLOTS_PER_EPOCH)
  obtain ⟨m2, hm2, hb2, hag2⟩ := step_02 a.preset m1 s1 e.base hag1 hb1 hwin hba (hs1_mem ▸ himg_s0) himgR hs1_pc
  obtain ⟨s2, hs2_eq⟩ : ∃ s2 : CPU, s2 = cpuStep s1 (i2 a.preset) := ⟨_, rfl⟩
  rw [← hs2_eq] at hag2
  have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 6 := by
    rw [hs2_eq, cpuStep_i2, cpuPut, writeRegCpu]; dsimp only [cpuAdvance]; rw [hs1_pc, BitVec.add_assoc]
    exact congrArg (e.base + ·) (by decide)
  have hs2_mem : s2.mem = e.cpu.mem := by rw [hs2_eq, cpuStep_i2, cpuPut_mem, cpuAdvance_mem]; exact hs1_mem
  have hs2_a3 : s2.reg 13#5 = BitVec.ofNat 64 ((u64At m a.epoch) >>> shiftLimit a.preset) := by
    rw [hs2_eq, cpuStep_i2, cpuPut_reg]
    simp only [↓reduceIte, hs1_a2]
    apply BitVec.eq_of_toNat_eq
    have h64 := u64At_lt m a.epoch
    have hlt_sh : (u64At m a.epoch) >>> shiftLimit a.preset < 2 ^ 64 := by
      rw [Nat.shiftRight_eq_div_pow]; exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) h64
    simp [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt h64, Nat.mod_eq_of_lt hlt_sh]
  have hs2_a2 : s2.reg 12#5 = BitVec.ofNat 64 (u64At m a.epoch) := by
    rw [hs2_eq, cpuStep_i2, cpuPut_reg]; simp [hs1_a2]
  have hs2_a1 : s2.reg 11#5 = addr a.out := by
    rw [hs2_eq, cpuStep_i2, cpuPut_reg]; simp [hs1_a1]
  have hs2_ra : s2.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs2_eq, cpuStep_i2, cpuPut_reg]; simp [hs1_ra]
  have hs2_sp : s2.reg 2#5 = e.cpu.reg 2#5 := by
    rw [hs2_eq, cpuStep_i2, cpuPut_reg]; simp [hs1_sp]
  have hs2_pres : ∀ r ∈ lp64dPreservedRegs, s2.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; rw [hs2_eq, cpuStep_i2, cpuPut_reg]
    have hne : BitVec.ofNat 5 r ≠ 13#5 := by
      simp [lp64dPreservedRegs] at hr
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    by_cases h0 : BitVec.ofNat 5 r = 0#5
    · simp [h0, CPU.reg]
    · simp [hne, h0]; exact hs1_pres r hr
  -- Step 2: c.bnez a3, +10
  obtain ⟨m3, hm3, hb3, hag3⟩ := step_06 a.preset m2 s2 e.base hag2 hb2 hwin hba (hs2_mem ▸ himg_s0) himgR hs2_pc
  obtain ⟨s3, hs3_eq⟩ : ∃ s3 : CPU, s3 = cpuStep s2 i6 := ⟨_, rfl⟩
  rw [← hs3_eq] at hag3
  have href_eq := ref_eq_if a.preset (u64At m a.epoch) (u64At_lt m a.epoch)
  by_cases hzero : (u64At m a.epoch) >>> shiftLimit a.preset = 0
  · -- Non-overflow path
    have ha3_zero : ¬(s2.reg 13#5 ≠ 0#64) := by
      rw [hs2_a3, hzero]; simp
    have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 8 := by
      rw [hs3_eq, cpuStep_i6, ite_eq_right ha3_zero]; dsimp only [cpuAdvance]; rw [hs2_pc, BitVec.add_assoc]
      exact congrArg (e.base + ·) (by decide)
    have hs3_mem : s3.mem = e.cpu.mem := by
      rw [hs3_eq, cpuStep_i6, ite_eq_right ha3_zero]; exact hs2_mem
    have hs3_a2 : s3.reg 12#5 = BitVec.ofNat 64 (u64At m a.epoch) := by
      rw [hs3_eq, cpuStep_i6, ite_eq_right ha3_zero]; exact hs2_a2
    have hs3_a1 : s3.reg 11#5 = addr a.out := by
      rw [hs3_eq, cpuStep_i6, ite_eq_right ha3_zero]; exact hs2_a1
    have hs3_ra : s3.reg 1#5 = e.cpu.reg 1#5 := by
      rw [hs3_eq, cpuStep_i6, ite_eq_right ha3_zero]; exact hs2_ra
    have hs3_sp : s3.reg 2#5 = e.cpu.reg 2#5 := by
      rw [hs3_eq, cpuStep_i6, ite_eq_right ha3_zero]; exact hs2_sp
    have hs3_pres : ∀ r ∈ lp64dPreservedRegs, s3.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; rw [hs3_eq, cpuStep_i6, ite_eq_right ha3_zero]; exact hs2_pres r hr
    -- Step 3: c.slli a2, LOG2_SLOTS_PER_EPOCH
    obtain ⟨m4, hm4, hb4, hag4⟩ := step_08 a.preset m3 s3 e.base hag3 hb3 hwin hba (hs3_mem ▸ himg_s0) himgR hs3_pc
    obtain ⟨s4, hs4_eq⟩ : ∃ s4 : CPU, s4 = cpuStep s3 (i8 a.preset) := ⟨_, rfl⟩
    rw [← hs4_eq] at hag4
    have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 10 := by
      rw [hs4_eq, cpuStep_i8, cpuPut, writeRegCpu]; dsimp only [cpuAdvance]; rw [hs3_pc, BitVec.add_assoc]
      exact congrArg (e.base + ·) (by decide)
    have hs4_mem : s4.mem = e.cpu.mem := by rw [hs4_eq, cpuStep_i8, cpuPut_mem, cpuAdvance_mem]; exact hs3_mem
    have href_some : ref a.preset (u64At m a.epoch) = some ((u64At m a.epoch) <<< log2SlotsPerEpoch a.preset) := by
      rw [href_eq, ite_eq_left hzero]
    have hslot_lt : (u64At m a.epoch) <<< log2SlotsPerEpoch a.preset < 2 ^ 64 :=
      ref_lt (u64At_lt m a.epoch) href_some
    have hs4_a2 : s4.reg 12#5 =
        BitVec.ofNat 64 ((u64At m a.epoch) <<< log2SlotsPerEpoch a.preset) := by
      rw [hs4_eq, cpuStep_i8, cpuPut_reg]
      simp only [↓reduceIte, hs3_a2]
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (u64At_lt m a.epoch), Nat.mod_eq_of_lt hslot_lt]
    have hs4_a1 : s4.reg 11#5 = addr a.out := by
      rw [hs4_eq, cpuStep_i8, cpuPut_reg]; simp [hs3_a1]
    have hs4_ra : s4.reg 1#5 = e.cpu.reg 1#5 := by
      rw [hs4_eq, cpuStep_i8, cpuPut_reg]; simp [hs3_ra]
    have hs4_sp : s4.reg 2#5 = e.cpu.reg 2#5 := by
      rw [hs4_eq, cpuStep_i8, cpuPut_reg]; simp [hs3_sp]
    have hs4_pres : ∀ r ∈ lp64dPreservedRegs, s4.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; rw [hs4_eq, cpuStep_i8, cpuPut_reg]
      have hne : BitVec.ofNat 5 r ≠ 12#5 := by
        simp [lp64dPreservedRegs] at hr
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      by_cases h0 : BitVec.ofNat 5 r = 0#5
      · simp [h0, CPU.reg]
      · simp [hne, h0]; exact hs3_pres r hr
    -- Step 4: c.sd a2, 0(a1)
    obtain ⟨m5, hm5, hb5, hag5⟩ := step_0a a.preset m4 s4 e.base a hfit_o ho_al hag4 hb4 hwin hba
      (hs4_mem ▸ himg_s0) himgR hrw' hs4_pc hs4_a1 hperm_o
    obtain ⟨s5, hs5_eq⟩ : ∃ s5 : CPU, s5 = cpuStep s4 i10 := ⟨_, rfl⟩
    rw [← hs5_eq] at hag5
    have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 12 := by
      rw [hs5_eq, cpuStep_i10]; dsimp only [cpuAdvance]; rw [hs4_pc, BitVec.add_assoc]
      exact congrArg (e.base + ·) (by decide)
    have hs5_mem : s5.mem =
        store64Mem m (addr a.out) (BitVec.ofNat 64 ((u64At m a.epoch) <<< log2SlotsPerEpoch a.preset)) := by
      rw [hs5_eq, cpuStep_i10, hs4_mem, hmem_eq, hs4_a1, hs4_a2]
    have hs5_img : ∀ i < (presetBytes a.preset).size,
        s5.mem (e.base + BitVec.ofNat 64 i) = linkedByte a.preset i := by
      intro i hi
      rw [hs5_mem]
      have hnw : ¬Within a.out 8 (e.base + BitVec.ofNat 64 i) := by
        intro hw
        apply hadm_base.dataApart _ hw
        show Within e.base.toNat e.textBytes (e.base + BitVec.ofNat 64 i)
        rw [htb', hvp]
        unfold Within
        have hno := hwin.noWrap
        have hnat : (e.base + BitVec.ofNat 64 i).toNat = e.base.toNat + i := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : e.base.toNat + i < 2 ^ 64)]
        rw [hnat]; omega
      rw [store64Mem_outside m a.out _ _ hfit_o hnw, ← hmem0]
      exact himg_s0 i hi
    have hs5_ra : s5.reg 1#5 = e.cpu.reg 1#5 := by rw [hs5_eq, cpuStep_i10_reg]; exact hs4_ra
    have hs5_sp : s5.reg 2#5 = e.cpu.reg 2#5 := by rw [hs5_eq, cpuStep_i10_reg]; exact hs4_sp
    have hs5_pres : ∀ r ∈ lp64dPreservedRegs, s5.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) :=
      fun r hr => by rw [hs5_eq, cpuStep_i10_reg]; exact hs4_pres r hr
    -- Step 5: c.li a0, 0
    obtain ⟨m6, hm6, hb6, hag6⟩ := step_li a.preset m5 s5 e.base 12 0x4501#16 0#6 i12 rfl
      (by rw [presetBytes_size]; decide) (lh_0c a.preset) (by decide) (dec_0c m5 hb5) (by decide)
      hag5 hb5 hwin hba hs5_img himgR hs5_pc (by decide)
    obtain ⟨s6, hs6_eq⟩ : ∃ s6 : CPU, s6 = cpuStep s5 i12 := ⟨_, rfl⟩
    rw [show (0#6 : BitVec 6).signExtend 64 = 0#64 from by decide, ← cpuStep_i12, ← hs6_eq] at hag6
    have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 14 := by
      rw [hs6_eq, cpuStep_i12, cpuPut, writeRegCpu]; dsimp only [cpuAdvance]; rw [hs5_pc, BitVec.add_assoc]
      exact congrArg (e.base + ·) (by decide)
    have hs6_mem : s6.mem = s5.mem := by rw [hs6_eq, cpuStep_i12, cpuPut_mem, cpuAdvance_mem]
    have hs6_a0 : s6.reg 10#5 = 0#64 := by rw [hs6_eq, cpuStep_i12, cpuPut_reg]; simp
    have hs6_ra : s6.reg 1#5 = e.cpu.reg 1#5 := by rw [hs6_eq, cpuStep_i12, cpuPut_reg]; simp [hs5_ra]
    have hs6_sp : s6.reg 2#5 = e.cpu.reg 2#5 := by rw [hs6_eq, cpuStep_i12, cpuPut_reg]; simp [hs5_sp]
    have hs6_pres : ∀ r ∈ lp64dPreservedRegs, s6.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; rw [hs6_eq, cpuStep_i12, cpuPut_reg]
      have hne : BitVec.ofNat 5 r ≠ 10#5 := by
        simp [lp64dPreservedRegs] at hr
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      by_cases h0 : BitVec.ofNat 5 r = 0#5
      · simp [h0, CPU.reg]
      · simp [hne, h0]; exact hs5_pres r hr
    -- Step 6: c.jr ra
    have hra_even : (s6.reg 1#5).toNat % 2 = 0 := by rw [hs6_ra]; exact hadm_base.raEven
    obtain ⟨m7, hm7, hb7, hag7⟩ := step_ret_at a.preset m6 s6 e.base 14
      (by rw [presetBytes_size]; decide) (lh_0e a.preset) hag6 hb6 hwin hba (hs6_mem ▸ hs5_img)
      himgR hs6_pc (by decide) hra_even
    obtain ⟨s7, hs7_eq⟩ : ∃ s7 : CPU, s7 = cpuStep s6 i14 := ⟨_, rfl⟩
    rw [← hs7_eq] at hag7
    let evs : List Event :=
      [⟨e.cpu.pc, e.cpu.reg 2#5, dataAccessesAt e.cpu i0, none⟩,
       ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 (i2 a.preset), none⟩,
       ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 i6, none⟩,
       ⟨s3.pc, s3.reg 2#5, dataAccessesAt s3 (i8 a.preset), none⟩,
       ⟨s4.pc, s4.reg 2#5, dataAccessesAt s4 i10, none⟩,
       ⟨s5.pc, s5.reg 2#5, dataAccessesAt s5 i12, none⟩,
       ⟨s6.pc, s6.reg 2#5, dataAccessesAt s6 i14, none⟩]
    have hwalk : SailWalk e.canRead e.sail e.cpu m7 s7 evs :=
      .step (by simp [i0, i14]) hm1 hs1_eq hag1
        (.step (by cases a.preset <;> simp [i2, i14]) hm2 hs2_eq hag2
          (.step (by simp [i6, i14]) hm3 hs3_eq hag3
            (.step (by cases a.preset <;> simp [i8, i14]) hm4 hs4_eq hag4
              (.step (by simp [i10, i14]) hm5 hs5_eq hag5
                (.step (by simp [i12, i14]) hm6 hs6_eq hag6
                  (.last rfl hm7 hs7_eq hag7))))))
    have hreads_eq : Contract.dataBytes e false evs =
        ((DataAccess.addresses ⟨false, addr a.epoch, 8⟩).filter
          fun p => !decide (Contract.stack e p) && !decide (Contract.image e p)) := by
      unfold Contract.dataBytes
      cases a.preset <;> simp [evs, dataAccessesAt, ha0, hs4_a1]
    have hwrites_eq : Contract.dataBytes e true evs =
        ((DataAccess.addresses ⟨true, addr a.out, 8⟩).filter
          fun p => !decide (Contract.stack e p) && !decide (Contract.image e p)) := by
      unfold Contract.dataBytes
      cases a.preset <;> simp [evs, dataAccessesAt, ha0, hs4_a1]
    have hstatus : (s7.reg 10#5).toNat = 0 := by
      rw [hs7_eq, cpuStep_i14]; change (s6.reg 10#5).toNat = 0; rw [hs6_a0]; rfl
    have hcalls : Contract.calls e evs = [] := by simp [Contract.calls, evs]
    have hstk : Contract.stackUse e evs = 0 := by
      simp [Contract.stackUse, evs, hs1_sp, hs2_sp, hs3_sp, hs4_sp, hs5_sp, hs6_sp]
      have hlt := (e.cpu.reg 2#5).isLt; omega
    have hs7_mem : s7.mem = s5.mem := by
      rw [hs7_eq, cpuStep_i14]; exact hs6_mem
    have hguar : spec.Guarantees .riscv64 stepBound (Contract.stack e) m a (Contract.project e s7 evs) := by
      refine
        { result := ?_
          writes := ?_
          reads := ?_
          unchanged := fun p hnw _ _ => by
            dsimp only [Contract.project]
            rw [hs7_mem, hs5_mem, store64Mem_outside m a.out _ p hfit_o hnw]
          rollback := fun hst => by simp [Contract.project, hstatus] at hst
          noFailedEffects := fun _ => rfl
          calls := fun c hc => by simp [Contract.project, hcalls] at hc
          stack := by simp [Contract.project, hstk]
          steps := by simp [Contract.project, evs, stepBound]
          effects := rfl }
      · dsimp only [spec, Contract.project]
        rw [href_some]
        refine ⟨by simp [hstatus, Status.OK], hslot_lt, ?_⟩
        rw [hs7_mem, hs5_mem, u64At_store64Mem m a.out _ hfit_o, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hslot_lt]
      · intro p hp
        dsimp only [Contract.project] at hp
        rw [hwrites_eq, List.mem_filter] at hp
        simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
        rcases hp.1 with ⟨j, hj, rfl⟩
        exact Or.inl (within_of_add hfit_o hj)
      · intro p hp
        dsimp only [Contract.project] at hp
        rw [hreads_eq, List.mem_filter] at hp
        simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
        rcases hp.1 with ⟨j, hj, rfl⟩
        exact Or.inl (within_of_add hfit_ep hj)
    have hret : Contract.Returned e ⟨m7, s7⟩ := by
      refine ⟨?_, ?_⟩
      · rw [hs7_eq, cpuStep_i14]; exact hs6_ra
      · intro r hr; rw [hs7_eq, cpuStep_i14]; exact hs6_pres r hr
    exact ⟨⟨m7, s7⟩, evs, hexec0, hwalk, hreads_eq, by simpa [hzero] using hwrites_eq, hcalls,
      by simp [evs, hzero], hguar, hret⟩
  · -- Overflow path
    have ha3_nz : s2.reg 13#5 ≠ 0#64 := by
      rw [hs2_a3]
      intro heq
      have h64 := u64At_lt m a.epoch
      have hlt_sh : (u64At m a.epoch) >>> shiftLimit a.preset < 2 ^ 64 := by
        rw [Nat.shiftRight_eq_div_pow]; exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) h64
      have hnat := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt_sh] at hnat
      exact hzero hnat
    have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 16 := by
      rw [hs3_eq, cpuStep_i6, ite_eq_left ha3_nz, hs2_pc, BitVec.add_assoc]
      exact congrArg (e.base + ·) (by decide)
    have hs3_mem : s3.mem = e.cpu.mem := by rw [hs3_eq, cpuStep_i6, ite_eq_left ha3_nz]; exact hs2_mem
    have hs3_ra : s3.reg 1#5 = e.cpu.reg 1#5 := by rw [hs3_eq, cpuStep_i6, ite_eq_left ha3_nz]; exact hs2_ra
    have hs3_sp : s3.reg 2#5 = e.cpu.reg 2#5 := by rw [hs3_eq, cpuStep_i6, ite_eq_left ha3_nz]; exact hs2_sp
    have hs3_pres : ∀ r ∈ lp64dPreservedRegs, s3.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; rw [hs3_eq, cpuStep_i6, ite_eq_left ha3_nz]; exact hs2_pres r hr
    -- Step 3: c.li a0, 4
    obtain ⟨m4, hm4, hb4, hag4⟩ := step_li a.preset m3 s3 e.base 16 0x4511#16 4#6 i16 rfl
      (by rw [presetBytes_size]; decide) (lh_10 a.preset) (by decide) (dec_10 m3 hb3) (by decide)
      hag3 hb3 hwin hba (hs3_mem ▸ himg_s0) himgR hs3_pc (by decide)
    obtain ⟨s4, hs4_eq⟩ : ∃ s4 : CPU, s4 = cpuStep s3 i16 := ⟨_, rfl⟩
    rw [show (4#6 : BitVec 6).signExtend 64 = 4#64 from by decide, ← cpuStep_i16, ← hs4_eq] at hag4
    have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 18 := by
      rw [hs4_eq, cpuStep_i16, cpuPut, writeRegCpu]; dsimp only [cpuAdvance]; rw [hs3_pc, BitVec.add_assoc]
      exact congrArg (e.base + ·) (by decide)
    have hs4_mem : s4.mem = e.cpu.mem := by
      rw [hs4_eq, cpuStep_i16, cpuPut_mem, cpuAdvance_mem]; exact hs3_mem
    have hs4_a0 : s4.reg 10#5 = 4#64 := by
      rw [hs4_eq, cpuStep_i16, cpuPut_reg]; simp
    have hs4_ra : s4.reg 1#5 = e.cpu.reg 1#5 := by rw [hs4_eq, cpuStep_i16, cpuPut_reg]; simp [hs3_ra]
    have hs4_sp : s4.reg 2#5 = e.cpu.reg 2#5 := by rw [hs4_eq, cpuStep_i16, cpuPut_reg]; simp [hs3_sp]
    have hs4_pres : ∀ r ∈ lp64dPreservedRegs, s4.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; rw [hs4_eq, cpuStep_i16, cpuPut_reg]
      have hne : BitVec.ofNat 5 r ≠ 10#5 := by
        simp [lp64dPreservedRegs] at hr
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      by_cases h0 : BitVec.ofNat 5 r = 0#5
      · simp [h0, CPU.reg]
      · simp [hne, h0]; exact hs3_pres r hr
    -- Step 4: c.jr ra
    have hra_even : (s4.reg 1#5).toNat % 2 = 0 := by rw [hs4_ra]; exact hadm_base.raEven
    obtain ⟨m5, hm5, hb5, hag5⟩ := step_ret_at a.preset m4 s4 e.base 18
      (by rw [presetBytes_size]; decide) (lh_12 a.preset) hag4 hb4 hwin hba (hs4_mem ▸ himg_s0)
      himgR hs4_pc (by decide) hra_even
    obtain ⟨s5, hs5_eq⟩ : ∃ s5 : CPU, s5 = cpuStep s4 i14 := ⟨_, rfl⟩
    rw [← hs5_eq] at hag5
    let evs : List Event :=
      [⟨e.cpu.pc, e.cpu.reg 2#5, dataAccessesAt e.cpu i0, none⟩,
       ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 (i2 a.preset), none⟩,
       ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 i6, none⟩,
       ⟨s3.pc, s3.reg 2#5, dataAccessesAt s3 i16, none⟩,
       ⟨s4.pc, s4.reg 2#5, dataAccessesAt s4 i14, none⟩]
    have hwalk : SailWalk e.canRead e.sail e.cpu m5 s5 evs :=
      .step (by simp [i0, i14]) hm1 hs1_eq hag1
        (.step (by cases a.preset <;> simp [i2, i14]) hm2 hs2_eq hag2
          (.step (by simp [i6, i14]) hm3 hs3_eq hag3
            (.step (by simp [i16, i14]) hm4 hs4_eq hag4
              (.last rfl hm5 hs5_eq hag5))))
    have hreads_eq : Contract.dataBytes e false evs =
        ((DataAccess.addresses ⟨false, addr a.epoch, 8⟩).filter
          fun p => !decide (Contract.stack e p) && !decide (Contract.image e p)) := by
      unfold Contract.dataBytes
      cases a.preset <;> simp [evs, dataAccessesAt, ha0]
    have hwrites_eq : Contract.dataBytes e true evs = [] := by
      unfold Contract.dataBytes
      cases a.preset <;> simp [evs, dataAccessesAt, ha0]
    have hstatus : (s5.reg 10#5).toNat = 4 := by
      rw [hs5_eq, cpuStep_i14]; change (s4.reg 10#5).toNat = 4; rw [hs4_a0]; rfl
    have hcalls : Contract.calls e evs = [] := by simp [Contract.calls, evs]
    have hstk : Contract.stackUse e evs = 0 := by
      simp [Contract.stackUse, evs, hs1_sp, hs2_sp, hs3_sp, hs4_sp]
      have hlt := (e.cpu.reg 2#5).isLt; omega
    have hs5_mem : s5.mem = e.cpu.mem := by
      rw [hs5_eq, cpuStep_i14]; exact hs4_mem
    have href_none : ref a.preset (u64At m a.epoch) = none := by
      rw [href_eq, ite_eq_right hzero]
    have hguar : spec.Guarantees .riscv64 stepBound (Contract.stack e) m a (Contract.project e s5 evs) := by
      refine
        { result := by dsimp only [spec, Contract.project, Status.INVALID_OVERFLOW]; rw [href_none]; exact hstatus
          writes := fun p hp => by dsimp only [Contract.project] at hp; rw [hwrites_eq] at hp; cases hp
          reads := ?_
          unchanged := fun p _ _ _ => by dsimp only [Contract.project]; rw [hs5_mem, hmem0 p]
          rollback := fun _ p _ => by dsimp only [Contract.project]; rw [hs5_mem, hmem0 p]
          noFailedEffects := fun _ => rfl
          calls := fun c hc => by simp [Contract.project, hcalls] at hc
          stack := by simp [Contract.project, hstk]
          steps := by simp [Contract.project, evs, stepBound]
          effects := rfl }
      · intro p hp
        dsimp only [Contract.project] at hp
        rw [hreads_eq, List.mem_filter] at hp
        simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
        rcases hp.1 with ⟨j, hj, rfl⟩
        exact Or.inl (within_of_add hfit_ep hj)
    have hret : Contract.Returned e ⟨m5, s5⟩ := by
      refine ⟨?_, ?_⟩
      · rw [hs5_eq, cpuStep_i14]; exact hs4_ra
      · intro r hr; rw [hs5_eq, cpuStep_i14]; exact hs4_pres r hr
    exact ⟨⟨m5, s5⟩, evs, hexec0, hwalk, hreads_eq, by simpa [hzero] using hwrites_eq, hcalls,
      by simp [evs, hzero], hguar, hret⟩

theorem equal : spec.Equal .riscv64 stepBound machine := by
  intro (e : Contract.Env) m a hent hadm
  obtain ⟨f, evs, hexec, hwalk, _, _, _, _, hguar, hret⟩ := eval_fn e m a hent hadm
  have hwalk_exec : e.execRun e.sail e.cpu f.sail f.cpu evs := by rw [hexec]; exact hwalk
  refine ⟨⟨f, Contract.project e f.cpu evs, ⟨evs, hwalk_exec, rfl⟩⟩, ?_⟩
  rintro f' run ⟨evs', hwalk', rfl⟩
  have hwalk'' : e.execRun e.sail e.cpu f'.sail f'.cpu evs' := hwalk'
  rw [hexec] at hwalk''
  obtain ⟨hm_eq, hs_eq, rfl⟩ := SailWalk.unique hwalk hwalk''
  have hf_eq : f' = f := by clear hwalk hwalk' hwalk'' hguar hret; cases f'; cases f; dsimp only at hm_eq hs_eq; rw [hm_eq, hs_eq]
  subst hf_eq
  exact ⟨hguar, hret⟩

private theorem u64At_eq_of_readable_eq {m1 m2 : Lantern.Reference.Memory} {a : Args}
    (h : ∀ p, spec.readable m1 a p → ¬spec.secret m1 a p → m1 p = m2 p)
    (hfit : Fits a.epoch 8) :
    u64At m1 a.epoch = u64At m2 a.epoch := by
  have hbyte : ∀ j < 8, byteAt m1 (a.epoch + j) = byteAt m2 (a.epoch + j) := by
    intro j hj
    unfold byteAt
    congr 1
    exact h (addr (a.epoch + j)) (by
      change Within a.epoch 8 (addr (a.epoch + j))
      have hbound : a.epoch + 8 ≤ 2 ^ 64 := hfit
      simp only [Within, addr, Lantern.Reference.addr, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega)]
      omega) (by simp [spec])
  simp only [u64At, readLE, Nat.add_assoc]
  have h0 : byteAt m1 a.epoch = byteAt m2 a.epoch := hbyte 0 (by omega)
  rw [h0, hbyte 1 (by omega), hbyte 2 (by omega), hbyte 3 (by omega),
      hbyte 4 (by omega), hbyte 5 (by omega), hbyte 6 (by omega), hbyte 7 (by omega)]

theorem publicTrace : spec.PublicTrace machine := by
  intro (e₁ : Contract.Env) (e₂ : Contract.Env) m₁ m₂ a f₁ f₂ r₁ r₂ hent1 hent2 hadm1 hadm2 hpub hmem hex1 hex2
  obtain ⟨f1', evs1, hexec1, hwalk1, hr1, hw1, hc1, hs1, _, _⟩ := eval_fn e₁ m₁ a hent1 hadm1
  obtain ⟨f2', evs2, hexec2, hwalk2, hr2, hw2, hc2, hs2, _, _⟩ := eval_fn e₂ m₂ a hent2 hadm2
  rcases hex1 with ⟨evs1', hw1', rfl⟩
  rcases hex2 with ⟨evs2', hw2', rfl⟩
  rw [hexec1] at hw1'
  rw [hexec2] at hw2'
  obtain ⟨hm1, hs1_eq, rfl⟩ := SailWalk.unique hwalk1 hw1'
  obtain ⟨hm2, hs2_eq, rfl⟩ := SailWalk.unique hwalk2 hw2'
  have hf1 : f₁ = f1' := by clear hwalk1 hw1' hwalk2 hw2'; cases f₁; cases f1'; dsimp only at hm1 hs1_eq; rw [hm1, hs1_eq]
  have hf2 : f₂ = f2' := by clear hwalk1 hw1' hwalk2 hw2'; cases f₂; cases f2'; dsimp only at hm2 hs2_eq; rw [hm2, hs2_eq]
  subst hf1; subst hf2
  have hep_eq : u64At m₁ a.epoch = u64At m₂ a.epoch :=
    u64At_eq_of_readable_eq hmem hent1.2.2.1
  rcases hpub with ⟨hbase, htb, _heoff, hbound, _hpc, _hra, hsp, _hregs⟩
  have hfilt : ∀ p, (!decide (Contract.stack e₁ p) && !decide (Contract.image e₁ p)) =
      (!decide (Contract.stack e₂ p) && !decide (Contract.image e₂ p)) := by
    intro p
    have hs : Contract.stack e₁ p ↔ Contract.stack e₂ p := by
      simp only [Contract.stack, hsp, hbound]
    have hi : Contract.image e₁ p ↔ Contract.image e₂ p := by
      simp only [Contract.image, Within, hbase, htb]
    rw [decide_eq_decide.mpr hs, decide_eq_decide.mpr hi]
  dsimp only [Contract.project]
  rw [hr1, hr2, hw1, hw2, hc1, hc2, hs1, hs2, hep_eq]
  simp only [hfilt]; trivial

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  let nvBase : Addr := 0x80001000#64
  let nvSp   : Addr := 0x80010000#64
  let nvRa   : Addr := 0x80002000#64
  let nvArgs : Args := ⟨.mainnet, 0x80020000, 0x80020100⟩
  let nvMem : Lantern.Reference.Memory := fun p =>
    if 0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001014 then linkedByte .mainnet (p.toNat - 0x80001000)
    else 0#8
  let nvCanRead : Addr → Nat → Bool := fun p n =>
    n == 1 &&
      ((0x80001000 ≤ p.toNat && p.toNat < 0x80001014) ||
       (0x80020000 ≤ p.toNat && p.toNat < 0x80020008) ||
       (0x80020100 ≤ p.toNat && p.toNat < 0x80020108))
  let nvRegs : Reg → Addr := fun r =>
    if r == 1#5 then nvRa
    else if r == 2#5 then nvSp
    else if r == 10#5 then addr nvArgs.epoch
    else if r == 11#5 then addr nvArgs.out
    else 0#64
  let nvCpu : CPU := { pc := nvBase, regs := nvRegs, mem := nvMem }
  let nvAddrs : List Nat :=
    List.range' 0x80001000 20 ++ List.range' 0x80020000 8 ++ List.range' 0x80020100 8
  let nvSail : SailMachine :=
    scalarStateInit nvBase nvRegs
      (Std.ExtHashMap.ofList (nvAddrs.map fun q => (q, nvMem (BitVec.ofNat 64 q))))
  have hboard : ScalarBoard nvSail := scalarStateInit_board _ _ _
  have hregs : RegistersAgree nvSail nvCpu := scalarStateInit_regsAgree nvCpu _
  have hnodup : nvAddrs.Pairwise (fun a b => (a == b) = false) := by decide
  have hram : RAMAgrees nvCanRead nvMem nvSail := by
    intro p hp
    have hp_nat : ((0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001014) ∨
        (0x80020000 ≤ p.toNat ∧ p.toNat < 0x80020008)) ∨
        (0x80020100 ≤ p.toNat ∧ p.toNat < 0x80020108) := by
      dsimp only [nvCanRead] at hp; simpa using hp
    have hmem_in : p.toNat ∈ nvAddrs := by
      rcases hp_nat with (h | h) | h
      · exact List.mem_append_left _ (List.mem_append_left _
          (List.mem_range'.mpr ⟨p.toNat - 0x80001000, by omega, by omega⟩))
      · exact List.mem_append_left _ (List.mem_append_right _
          (List.mem_range'.mpr ⟨p.toNat - 0x80020000, by omega, by omega⟩))
      · exact List.mem_append_right _
          (List.mem_range'.mpr ⟨p.toNat - 0x80020100, by omega, by omega⟩)
    have hkv : (p.toNat, nvMem p) ∈ nvAddrs.map fun q => (q, nvMem (BitVec.ofNat 64 q)) :=
      List.mem_map.mpr ⟨p.toNat, hmem_in, by simp⟩
    have hpair : (nvAddrs.map fun q => (q, nvMem (BitVec.ofNat 64 q))).Pairwise
        (fun x y => (x.1 == y.1) = false) := by
      rw [List.pairwise_map]; exact hnodup
    have hmap : nvSail.mem.get? p.toNat =
        (Std.ExtHashMap.ofList (nvAddrs.map fun q => (q, nvMem (BitVec.ofNat 64 q))))[p.toNat]? := rfl
    rw [hmap]
    exact Std.ExtHashMap.getElem?_ofList_of_mem (beq_self_eq_true p.toNat) hpair hkv
  let e : Contract.Env :=
    { sail := nvSail
      cpu := nvCpu
      base := nvBase
      textBytes := bytes0.size
      entryOffset := 0
      bound := 0
      calleeName := fun _ => ""
      view := StateAgrees nvCanRead nvSail nvCpu
      board := ScalarBoard nvSail
      placed := RAMWindow nvBase bytes0.size ∧ nvBase.toNat % 4 = 0 ∧
        ∀ i < bytes0.size, nvCpu.mem (nvBase + BitVec.ofNat 64 i) = linkedByte .mainnet i
      imageRead := ∀ p, Within nvBase.toNat bytes0.size p → nvCanRead p 1 = true
      canRead := nvCanRead
      canWrite := nvCanRead
      execRun := SailWalk nvCanRead }
  have hplaced : RAMWindow nvBase bytes0.size ∧ nvBase.toNat % 4 = 0 ∧
      ∀ i < bytes0.size, nvCpu.mem (nvBase + BitVec.ofNat 64 i) = linkedByte .mainnet i := by
    refine ⟨by decide, by decide, fun i hi => ?_⟩
    have hi20 : i < 20 := by rw [show bytes0.size = 20 from rfl] at hi; exact hi
    have hnat : (nvBase + BitVec.ofNat 64 i).toNat = 0x80001000 + i := by
      dsimp only [nvBase]
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      simp [Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 0x80001000 + i < 2 ^ 64)]
    have hc : 0x80001000 ≤ 0x80001000 + i ∧ 0x80001000 + i < 0x80001014 := by omega
    simp [nvCpu, nvMem, hnat, hc]
  have hv0 : ⟨none, .mainnet, some .phase0, 0⟩ ∈ variants := by decide
  have himg0 : HasImage e ⟨none, .mainnet, some .phase0, 0⟩ :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun q hq => by
      have hq' : ((0x80001000 ≤ q.toNat ∧ q.toNat < 0x80001014) ∨
          (0x80020000 ≤ q.toNat ∧ q.toNat < 0x80020008)) ∨
          (0x80020100 ≤ q.toNat ∧ q.toNat < 0x80020108) := by
        dsimp only [e, nvCanRead] at hq; simpa using hq
      rcases hq' with (h | h) | h <;> exact ⟨by omega, by omega⟩, rfl⟩
  refine ⟨e, nvMem, nvArgs, ⟨by decide, by decide, by unfold Fits nvArgs; decide,
    by unfold Fits nvArgs; decide, by unfold Apart nvArgs; decide⟩,
    ⟨⟨_, hv0, himg0⟩, ?_⟩, ⟨_, hv0, rfl, himg0⟩⟩
  refine
    { board := hboard
      view := ⟨hregs, hram⟩
      placed := hplaced
      imageRead := fun p hp => by
        simp only [Within, nvBase, show bytes0.size = 20 from rfl] at hp
        have : 0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001014 := by
          rw [show (0x80001000#64).toNat = 0x80001000 from rfl] at hp; omega
        simp [nvCanRead, this]
      memory := fun _ => rfl
      pc := rfl
      argCount := by decide
      argRegs := fun i hi => by
        match i with
        | 0 => rfl
        | 1 => rfl
        | n + 2 => simp [argList] at hi; omega
      argFit := fun x hx => by simp [argList, nvArgs] at hx; rcases hx with rfl | rfl <;> decide
      spAligned := by decide
      stackBound := rfl
      stackRAM := by decide
      raEven := by decide
      stackApart := fun p hp => by simp [Contract.stack, e, nvCpu] at hp; omega
      dataApart := fun p hp hc => by
        change 0x80020100 ≤ p.toNat ∧ p.toNat < 0x80020108 at hp
        change 0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + 20 at hc
        omega
      stackPerm := fun p hp => by simp [Contract.stack, e, nvCpu] at hp; omega
      readPerm := fun p hp => by
        change 0x80020000 ≤ p.toNat ∧ p.toNat < 0x80020008 at hp
        dsimp only [e, nvCanRead]
        simp [hp.1, hp.2]
      writePerm := fun p hp => by
        change 0x80020100 ≤ p.toNat ∧ p.toNat < 0x80020108 at hp
        dsimp only [e, nvCanRead]
        simp [hp.1, hp.2] }

end Lantern.Proofs.RISCV64.lantern_compute_start_slot_at_epoch

namespace Lantern.RISCV64.lantern_compute_start_slot_at_epoch

abbrev machine : Lantern.Contract.Machine Lantern.Reference.ComputeStartSlotAtEpoch.Args :=
  Lantern.Proofs.RISCV64.lantern_compute_start_slot_at_epoch.machine

abbrev stepBound : Lantern.Reference.Memory → Lantern.Reference.ComputeStartSlotAtEpoch.Args → Nat :=
  Lantern.Proofs.RISCV64.lantern_compute_start_slot_at_epoch.stepBound

theorem equal : Lantern.Reference.ComputeStartSlotAtEpoch.spec.Equal .riscv64 stepBound machine :=
  Lantern.Proofs.RISCV64.lantern_compute_start_slot_at_epoch.equal

theorem publicTrace : Lantern.Reference.ComputeStartSlotAtEpoch.spec.PublicTrace machine :=
  Lantern.Proofs.RISCV64.lantern_compute_start_slot_at_epoch.publicTrace

theorem nonVacuity :
    ∃ e m a, Lantern.Reference.ComputeStartSlotAtEpoch.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.RISCV64.lantern_compute_start_slot_at_epoch.nonVacuity

end Lantern.RISCV64.lantern_compute_start_slot_at_epoch
end
