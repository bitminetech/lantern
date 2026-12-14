import LanternReference.GetCurrentStoreEpoch
import LanternModels.RISCV64
import LanternModels.RISCV64.lantern_get_current_store_epochImage
import LanternProofs.RISCV64.Contract
import LanternProofs.RISCV64.Helpers
import LanternProofs.RISCV64.SailDataHelpers

/-!
Formal verification of `lantern_get_current_store_epoch` on RISC-V (`RV64GC`, LP64D)
against `Lantern.Reference.GetCurrentStoreEpoch.spec` across `mainnet` (`bytes0`) and
`minimal` (`bytes1`) presets and all 8 forks (`phase0`..`gloas`), patching the
`R_RISCV_BRANCH` relocation at `+0x6 → .local+0x1e`.
-/
noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_get_current_store_epoch

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models.RISCV64
open Lantern.Models.RISCV64.lantern_get_current_store_epoch
open Lantern.Reference
open Lantern.Reference.GetCurrentStoreEpoch
open Lantern.Contract
open Lantern.Proofs.RISCV64
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.SailData.Mem

abbrev spec := Lantern.Reference.GetCurrentStoreEpoch.spec
abbrev argsList := Lantern.Reference.GetCurrentStoreEpoch.argsList

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 10

/-! ### Linked Code Images (`R_RISCV_BRANCH` at `+0x6 → .local+0x1e`) -/

/-- Linked byte at offset `i` for `mainnet` (`isMinimal = false`, `bytes0`) and
    `minimal` (`isMinimal = true`, `bytes1`), applying `⟨0x6, ".local+0x1e", "R_RISCV_BRANCH"⟩`:
    patches `0x01066063` (`bltu a2, a6, +0`) at `+0x6` to `0x01066c63` (`bltu a2, a6, +24`). -/
def linkedByte (isMinimal : Bool) (i : Nat) : BitVec 8 :=
  let raw : UInt8 :=
    if isMinimal then
      if h : i < bytes1.size then bytes1[i] else 0
    else
      if h : i < bytes0.size then bytes0[i] else 0
  let relocs := if isMinimal then relocations1 else relocations0
  let patched : UInt8 :=
    if relocs = [⟨0x6, ".local+0x1e", "R_RISCV_BRANCH"⟩] ∧ i = 0x7 then 0x6c else raw
  BitVec.ofNat 8 patched.toNat

private def halfAt (isMinimal : Bool) (off : Nat) : BitVec 16 :=
  (linkedByte isMinimal (off + 1)).append (linkedByte isMinimal off)

private def wordAt (isMinimal : Bool) (off : Nat) : BitVec 32 :=
  (((linkedByte isMinimal (off + 3)).append (linkedByte isMinimal (off + 2))).append
    (linkedByte isMinimal (off + 1))).append (linkedByte isMinimal off)

private theorem lh_00 (b : Bool) : halfAt b 0x00 = 0x6510#16 := by cases b <;> decide
private theorem lw_02 (b : Bool) : wordAt b 0x02 = 0x01053803#32 := by cases b <;> decide
private theorem lw_06 (b : Bool) : wordAt b 0x06 = 0x01066c63#32 := by cases b <;> decide
private theorem lw_0a (b : Bool) : wordAt b 0x0a = 0x41060633#32 := by cases b <;> decide
private theorem lw_0e (b : Bool) : wordAt b 0x0e = 0x1a053803#32 := by cases b <;> decide
private theorem lw_12 (b : Bool) : wordAt b 0x12 = 0x03065633#32 := by cases b <;> decide
private theorem lh_16_false : halfAt false 0x16 = 0x8215#16 := by decide
private theorem lh_16_true  : halfAt true  0x16 = 0x820d#16 := by decide
private theorem lh_18 (b : Bool) : halfAt b 0x18 = 0xe190#16 := by cases b <;> decide
private theorem lh_1a (b : Bool) : halfAt b 0x1a = 0x4501#16 := by cases b <;> decide
private theorem lh_1c (b : Bool) : halfAt b 0x1c = 0x8082#16 := by cases b <;> decide
private theorem lh_1e (b : Bool) : halfAt b 0x1e = 0x4511#16 := by cases b <;> decide
private theorem lh_20 (b : Bool) : halfAt b 0x20 = 0x8082#16 := by cases b <;> decide

private theorem nrvc_02 (b : Bool) : isRVC (halfAt b 0x02) = false := by cases b <;> decide
private theorem nrvc_06 (b : Bool) : isRVC (halfAt b 0x06) = false := by cases b <;> decide
private theorem nrvc_0a (b : Bool) : isRVC (halfAt b 0x0a) = false := by cases b <;> decide
private theorem nrvc_0e (b : Bool) : isRVC (halfAt b 0x0e) = false := by cases b <;> decide
private theorem nrvc_12 (b : Bool) : isRVC (halfAt b 0x12) = false := by cases b <;> decide

/-! ### Decoded Instructions -/

private abbrev i00 : instruction := .Make_instruction_C (.C_LD (1#5, .Cregidx 2#3, .Cregidx 4#3))
private abbrev i02 : instruction := .Make_instruction_L (.LOAD (16#12, .Regidx 10#5, .Regidx 16#5, false, 8))
private abbrev i06 : instruction := .Make_instruction_B (.BTYPE (24#13, .Regidx 16#5, .Regidx 12#5, .BLTU))
private abbrev i0a : instruction := .Make_instruction_R (.RTYPE (.Regidx 16#5, .Regidx 12#5, .Regidx 12#5, .SUB))
private abbrev i0e : instruction := .Make_instruction_L (.LOAD (416#12, .Regidx 10#5, .Regidx 16#5, false, 8))
private abbrev i12 : instruction := .Make_instruction_D (.DIV (.Regidx 16#5, .Regidx 12#5, .Regidx 12#5, true))
private abbrev i16 (isMinimal : Bool) : instruction :=
  .Make_instruction_C (.C_SRLI (if isMinimal then 3#6 else 5#6, .Cregidx 4#3))
private abbrev i18 : instruction := .Make_instruction_C (.C_SD (0#5, .Cregidx 3#3, .Cregidx 4#3))
private abbrev i1a : instruction := .Make_instruction_C (.C_LI (0#6, .Regidx 10#5))
private abbrev i1c : instruction := .Make_instruction_C (.C_JR (.Regidx 1#5))
private abbrev i1e : instruction := .Make_instruction_C (.C_LI (4#6, .Regidx 10#5))

private theorem run_ext_m_ok (m : SailMachine) (b : ScalarBoard m) :
    (currentlyEnabled .Ext_M).run m = .ok true m := by
  have hm := b.misa
  rw [currentlyEnabled.eq_def]
  simp [hartSupports, run_andM, run_map, run_readRegister m hm]
  rfl

private theorem dec_00 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x6510#16).run m = .ok i00 m := by
  unfold ext_decode_compressed encdec_compressed_backwards i00
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_02 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x01053803#32).run m = .ok i02 m := by
  unfold ext_decode encdec_backwards i02
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_06 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x01066c63#32).run m = .ok i06 m := by
  unfold ext_decode encdec_backwards i06
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_0a (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x41060633#32).run m = .ok i0a m := by
  unfold ext_decode encdec_backwards i0a
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_0e (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x1a053803#32).run m = .ok i0e m := by
  unfold ext_decode encdec_backwards i0e
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_12 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x03065633#32).run m = .ok i12 m := by
  unfold ext_decode encdec_backwards i12
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, run_ext_m_ok m b, Sail.BitVec.extractLsb, BitVec.extractLsb,
    ite_false, ite_true]
  rfl

private theorem dec_16_false (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x8215#16).run m = .ok (i16 false) m := by
  unfold ext_decode_compressed encdec_compressed_backwards i16
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

private theorem dec_16_true (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x820d#16).run m = .ok (i16 true) m := by
  unfold ext_decode_compressed encdec_compressed_backwards i16
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

private theorem dec_18 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0xe190#16).run m = .ok i18 m := by
  unfold ext_decode_compressed encdec_compressed_backwards i18
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

private theorem dec_1a (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x4501#16).run m = .ok i1a m := by
  unfold ext_decode_compressed encdec_compressed_backwards i1a
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

private theorem dec_1c (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x8082#16).run m = .ok i1c m := by
  unfold ext_decode_compressed encdec_compressed_backwards i1c
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg, zero_extend,
    Sail.BitVec.zeroExtend, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb,
    run_zca_ok m b.bare]

private theorem dec_1e (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x4511#16).run m = .ok i1e m := by
  unfold ext_decode_compressed encdec_compressed_backwards i1e
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

/-! ### Contract Machine Setup -/

def Board (_base : Addr) (m : SailMachine) : Prop :=
  ScalarBoard m

def Placed (isMinimal : Bool) (base : Addr) (s : CPU) : Prop :=
  RAMWindow base 36 ∧ base.toNat % 4 = 0 ∧
  ∀ i < 34, s.mem (base + BitVec.ofNat 64 i) = linkedByte isMinimal i

def instRet : instruction → Bool
  | .Make_instruction_C (.C_JR (.Regidx 1#5)) => true
  | _ => false

def dataAccessesAt (s : CPU) : instruction → List DataAccess
  | .Make_instruction_C (.C_LD (1#5, .Cregidx 2#3, _)) =>
      [{ write := false, address := s.reg 10#5 + 8#64, bytes := 8 }]
  | .Make_instruction_L (.LOAD (imm, .Regidx base, _, false, 8)) =>
      [{ write := false, address := s.reg base + imm.signExtend 64, bytes := 8 }]
  | .Make_instruction_C (.C_SD (0#5, .Cregidx 3#3, _)) =>
      [{ write := true, address := s.reg 11#5, bytes := 8 }]
  | _ => []

def cpuStep (s : CPU) : instruction → CPU
  | .Make_instruction_C (.C_LD (1#5, .Cregidx 2#3, .Cregidx 4#3)) =>
      cpuPut (cpuAdvance s 2) 12#5 (read64Mem s.mem (s.reg 10#5 + 8#64))
  | .Make_instruction_L (.LOAD (16#12, .Regidx 10#5, .Regidx 16#5, false, 8)) =>
      cpuPut (cpuAdvance s 4) 16#5 (read64Mem s.mem (s.reg 10#5 + 16#64))
  | .Make_instruction_B (.BTYPE (24#13, .Regidx 16#5, .Regidx 12#5, .BLTU)) =>
      { s with pc := if (s.reg 12#5).toNat < (s.reg 16#5).toNat then s.pc + 24#64 else (cpuAdvance s 4).pc }
  | .Make_instruction_R (.RTYPE (.Regidx 16#5, .Regidx 12#5, .Regidx 12#5, .SUB)) =>
      cpuPut (cpuAdvance s 4) 12#5 (s.reg 12#5 - s.reg 16#5)
  | .Make_instruction_L (.LOAD (416#12, .Regidx 10#5, .Regidx 16#5, false, 8)) =>
      cpuPut (cpuAdvance s 4) 16#5 (read64Mem s.mem (s.reg 10#5 + 416#64))
  | .Make_instruction_D (.DIV (.Regidx 16#5, .Regidx 12#5, .Regidx 12#5, true)) =>
      let q := if s.reg 16#5 = 0#64 then 0xffffffffffffffff#64
        else BitVec.ofNat 64 ((s.reg 12#5).toNat / (s.reg 16#5).toNat)
      cpuPut (cpuAdvance s 4) 12#5 q
  | .Make_instruction_C (.C_SRLI (sh, .Cregidx 4#3)) =>
      cpuPut (cpuAdvance s 2) 12#5 (s.reg 12#5 >>> sh.toNat)
  | .Make_instruction_C (.C_SD (0#5, .Cregidx 3#3, .Cregidx 4#3)) =>
      { cpuAdvance s 2 with mem := store64Mem s.mem (s.reg 11#5) (s.reg 12#5) }
  | .Make_instruction_C (.C_LI (0#6, .Regidx 10#5)) =>
      cpuPut (cpuAdvance s 2) 10#5 0#64
  | .Make_instruction_C (.C_LI (4#6, .Regidx 10#5)) =>
      cpuPut (cpuAdvance s 2) 10#5 4#64
  | .Make_instruction_C (.C_JR (.Regidx 1#5)) =>
      { s with pc := s.reg 1#5 }
  | _ => s

abbrev SailWalk := GenericSailWalk instRet dataAccessesAt cpuStep

private theorem SailWalk.unique {canRead : Addr → Nat → Bool}
    {m m₁' m₂' : SailMachine} {s s₁' s₂' : CPU} {evs₁ evs₂ : List Event}
    (w₁ : SailWalk canRead m s m₁' s₁' evs₁)
    (w₂ : SailWalk canRead m s m₂' s₂' evs₂) :
    m₁' = m₂' ∧ s₁' = s₂' ∧ evs₁ = evs₂ :=
  GenericSailWalk.unique w₁ w₂

def HasImage (e : Env) (v : Variant) : Prop :=
  let isMin := decide (v.imageIdx ≠ 0)
  e.textBytes = 34 ∧
  e.entryOffset = 0 ∧
  e.view = StateAgrees e.canRead e.sail e.cpu ∧
  e.board = Board e.base e.sail ∧
  e.placed = (Placed isMin e.base e.cpu ∧
    e.canRead (e.base + 34#64) 1 = true ∧ e.canRead (e.base + 35#64) 1 = true) ∧
  e.imageRead = (∀ p, Within e.base.toNat 34 p → e.canRead p 1 = true) ∧
  (∀ a, e.canRead a 1 = true → RAMWindow a 1) ∧
  e.execRun = SailWalk e.canRead

def fixEnv (e : Env) : Prop :=
  ∃ v ∈ variants, HasImage e v

def PresetMatch (e : Env) (p : Lantern.Models.Preset) : Prop :=
  ∃ v ∈ variants, v.preset = p ∧ HasImage e v

def machine : Lantern.Contract.Machine Args :=
  let base := Lantern.Proofs.RISCV64.Contract.machine spec argsList fixEnv
  { base with admissible := fun e m a => base.admissible e m a ∧ PresetMatch e a.preset }

private theorem variant_imageIdx_eq {v : Variant} (hv : v ∈ variants) {p : Lantern.Models.Preset}
    (hp : v.preset = p) : decide (v.imageIdx ≠ 0) = decide (p = .minimal) := by
  simp only [variants, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases hp <;> rfl

/-! ### Generic Execution & Memory Helpers -/

private theorem canReadSpan_of {canRead : Addr → Nat → Bool} {a : Addr} :
    ∀ n : Nat, (∀ j < n, canRead (a + BitVec.ofNat 64 j) 1 = true) →
      canReadSpan canRead a n = true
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

private theorem codeSpan_ok {canRead : Addr → Nat → Bool} {base : Addr}
    (hWin : RAMWindow base 36)
    (hImgRead : ∀ p, Within base.toNat 34 p → canRead p 1 = true)
    (hPad34 : canRead (base + 34#64) 1 = true)
    (hPad35 : canRead (base + 35#64) 1 = true)
    (off k : Nat) (hk : off + k ≤ 36) :
    canReadSpan canRead (base + BitVec.ofNat 64 off) k = true := by
  apply canReadSpan_of
  intro j hj
  have hAdd : base + BitVec.ofNat 64 off + BitVec.ofNat 64 j =
      base + BitVec.ofNat 64 (off + j) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [hAdd]
  by_cases hlt34 : off + j < 34
  · apply hImgRead
    unfold Within
    have hNoWrap := hWin.noWrap
    have h1 : off + j < 2 ^ 64 := by omega
    have h2 : base.toNat + (off + j) < 2 ^ 64 := by omega
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]
    omega
  · rcases (by omega : off + j = 34 ∨ off + j = 35) with heq | heq <;>
    · rw [heq]; first | exact hPad34 | exact hPad35

private theorem pc_align4_iff (base : Addr) (hBase4 : base.toNat % 4 = 0)
    (hWin : RAMWindow base 36) (off : Nat) (hoff : off < 36) :
    is_aligned_vaddr (.Virtaddr (base + BitVec.ofNat 64 off)) 4 = decide (off % 4 = 0) := by
  have hNoWrap := hWin.noWrap
  have hPcNat : (base + BitVec.ofNat 64 off).toNat = base.toNat + off := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  simp only [is_aligned_vaddr, Sail.BitVec.toNatInt, hPcNat]
  have ht : (Int.ofNat (base.toNat + off)).tmod (↑(4 : Nat) : Int) = Int.ofNat ((base.toNat + off) % 4) := rfl
  rw [ht]
  have hpc_mod : (base.toNat + off) % 4 = off % 4 := by omega
  rw [hpc_mod]
  by_cases h : off % 4 = 0
  · simp [h]
  · simp [h]; omega

private theorem pc_mod2_at (base : Addr) (hBase4 : base.toNat % 4 = 0)
    (hWin : RAMWindow base 36) (off : Nat) (hoff : off < 36) (heven : off % 2 = 0) :
    (base + BitVec.ofNat 64 off).toNat % 2 = 0 := by
  have hNoWrap := hWin.noWrap
  have h1 : off < 2 ^ 64 := by omega
  have h2 : base.toNat + off < 2 ^ 64 := by omega
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]
  omega

private theorem exec_DIVU (m : SailMachine) (s : CPU) (hagree : RegistersAgree m s)
    (rs2 rs1 rd : Reg) (hnz : s.reg rs2 ≠ 0#64) :
    let v : Addr := BitVec.ofNat 64 ((s.reg rs1).toNat / (s.reg rs2).toNat)
    (executeSupported (.Make_instruction_D (.DIV (.Regidx rs2, .Regidx rs1, .Regidx rd, true)))).run m =
      .ok (.Retire_Success ()) (writeGpr m rd v) := by
  have hnz_int : Sail.BitVec.toNatInt (s.reg rs2) ≠ (0 : Int) := by
    intro h0
    apply hnz
    apply BitVec.eq_of_toNat_eq
    exact Int.ofNat.inj h0
  have hdiv_lt : (s.reg rs1).toNat / (s.reg rs2).toNat < 2 ^ 64 := by
    exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (s.reg rs1).isLt
  have htrunc : to_bits_truncate (l := 64)
      (Int.tdiv (Sail.BitVec.toNatInt (s.reg rs1)) (Sail.BitVec.toNatInt (s.reg rs2))) =
      BitVec.ofNat 64 ((s.reg rs1).toNat / (s.reg rs2).toNat) := by
    apply BitVec.eq_of_toNat_eq
    have htdiv : Int.tdiv (Sail.BitVec.toNatInt (s.reg rs1)) (Sail.BitVec.toNatInt (s.reg rs2)) =
        (((s.reg rs1).toNat / (s.reg rs2).toNat : Nat) : Int) := by
      change Int.tdiv (Int.ofNat (s.reg rs1).toNat) (Int.ofNat (s.reg rs2).toNat) = _
      rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast, ← Int.ofNat_tdiv]
    rw [htdiv]
    simp only [to_bits_truncate, Sail.get_slice_int, BitVec.extractLsb', BitVec.toNat_ofNat,
      Nat.shiftRight_zero, BitVec.toNat_ofInt]
    have hdiv_int : (((s.reg rs1).toNat / (s.reg rs2).toNat : Nat) : Int) <
        ((2 ^ (0 + 64 + 1) : Nat) : Int) := by
      exact_mod_cast Nat.lt_trans hdiv_lt (by decide)
    rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) hdiv_int, Int.toNat_natCast, Nat.mod_eq_of_lt hdiv_lt]
  simp [executeSupported, executeScalar, execute_DIV, run_map, run_readGpr m s hagree,
    run_writeGpr, hnz_int, Functions.not, htrunc, RETIRE_SUCCESS]

private theorem retire_store_8_expanded {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (agree : StateAgrees canRead m s) (board : ScalarBoard m)
    (bytes : Nat) (i : instruction) (src base : Reg) (imm : BitVec 12)
    (hexpand : (executeSupported i).run (setNextPC m (cpuAdvance s bytes).pc) =
      .ok (.ExecuteAs (.Make_instruction_S (.STORE (imm, .Regidx src, .Regidx base, 8))))
        (setNextPC m (cpuAdvance s bytes).pc))
    (win : RAMWindow (s.reg base + imm.signExtend 64) 8)
    (aligned : (s.reg base + imm.signExtend 64).toNat % 8 = 0) :
    let a := s.reg base + imm.signExtend 64
    let v := s.reg src
    ∃ m', (retireScalar bytes i).run m = .ok true m' ∧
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
  · dsimp only [next, pc] at hexec
    simp only [retireScalar, run_bind, run_get_arch_pc m s agree.regs, run_set_next_pc, ← cpuAdvance_pc]
    simp only [hexpand, run_bind, hexec, run_pure]
    dsimp only [pc]
    rw [run_tick_pc _ (cpuAdvance s bytes).pc (by rw [hregs]; exact lookup_setNextPC m _)]
  · exact (boardNext.of_regs_eq hregs).of_system (SystemRegistersAgree.setPC written pc)
  · exact ⟨((SailData.RegistersAgree.of_regs_eq regsNext hregs).setPC pc).pc,
      ((SailData.RegistersAgree.of_regs_eq regsNext hregs).setPC pc).gprs⟩
  · exact hram'.of_mem_eq rfl

private theorem cpuStep_i00 (s : CPU) :
    cpuStep s i00 = cpuPut (cpuAdvance s 2) 12#5 (read64Mem s.mem (s.reg 10#5 + 8#64)) := rfl
private theorem cpuStep_i02 (s : CPU) :
    cpuStep s i02 = cpuPut (cpuAdvance s 4) 16#5 (read64Mem s.mem (s.reg 10#5 + 16#64)) := rfl
private theorem cpuStep_i06 (s : CPU) :
    cpuStep s i06 =
      { s with pc := if (s.reg 12#5).toNat < (s.reg 16#5).toNat then s.pc + 24#64 else (cpuAdvance s 4).pc } := rfl
private theorem cpuStep_i0a (s : CPU) :
    cpuStep s i0a = cpuPut (cpuAdvance s 4) 12#5 (s.reg 12#5 - s.reg 16#5) := rfl
private theorem cpuStep_i0e (s : CPU) :
    cpuStep s i0e = cpuPut (cpuAdvance s 4) 16#5 (read64Mem s.mem (s.reg 10#5 + 416#64)) := rfl
private theorem cpuStep_i12 (s : CPU) :
    cpuStep s i12 =
      cpuPut (cpuAdvance s 4) 12#5
        (if s.reg 16#5 = 0#64 then 0xffffffffffffffff#64
         else BitVec.ofNat 64 ((s.reg 12#5).toNat / (s.reg 16#5).toNat)) := rfl
private theorem cpuStep_i16 (isMinimal : Bool) (s : CPU) :
    cpuStep s (i16 isMinimal) =
      cpuPut (cpuAdvance s 2) 12#5 (s.reg 12#5 >>> (if isMinimal then 3 else 5)) := by
  cases isMinimal <;> rfl
private theorem cpuStep_i18 (s : CPU) :
    cpuStep s i18 = { cpuAdvance s 2 with mem := store64Mem s.mem (s.reg 11#5) (s.reg 12#5) } := rfl
private theorem cpuStep_i1a (s : CPU) :
    cpuStep s i1a = cpuPut (cpuAdvance s 2) 10#5 0#64 := rfl
private theorem cpuStep_i1c (s : CPU) :
    cpuStep s i1c = { s with pc := s.reg 1#5 } := rfl
private theorem cpuStep_i1e (s : CPU) :
    cpuStep s i1e = cpuPut (cpuAdvance s 2) 10#5 4#64 := rfl

/-! ### Per-Instruction Step Theorems -/

private theorem step_00 (canRead : Addr → Nat → Bool) (isMinimal : Bool)
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hplaced : Placed isMinimal base s)
    (hImgRead : ∀ p, Within base.toNat 34 p → canRead p 1 = true)
    (hPad34 : canRead (base + 34#64) 1 = true) (hPad35 : canRead (base + 35#64) 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 0)
    (hwinT : RAMWindow (s.reg 10#5 + 8#64) 8)
    (halT : (s.reg 10#5 + 8#64).toNat % 8 = 0)
    (hmapT : canReadSpan canRead (s.reg 10#5 + 8#64) 8 = true) :
    let s1 := cpuStep s i00
    ∃ m1, stepScalar.run m = .ok (some i00) m1 ∧
      ScalarBoard m1 ∧ StateAgrees canRead m1 s1 := by
  have hWin := hplaced.1
  have hBase4 := hplaced.2.1
  have hMem := hplaced.2.2
  have hpc2 : s.pc.toNat % 2 = 0 := by
    rw [hpc]; exact pc_mod2_at base hBase4 hWin 0 (by decide) (by decide)
  have hread2 : readValue s.mem s.pc 2 = 0x6510#16 := by
    rw [hpc, readValue_code_2 s base 34 (linkedByte isMinimal) 0 (by decide) hMem]
    exact lh_00 isMinimal
  let exp : instruction := .Make_instruction_L (.LOAD (8#12, .Regidx 10#5, .Regidx 12#5, false, 8))
  let next := setNextPC m (cpuAdvance s 2).pc
  have hexpand : (executeSupported i00).run next = .ok (.ExecuteAs exp) next := by
    simp [executeSupported, executeScalar, exp, creg2reg_idx, zero_extend, Sail.BitVec.zeroExtend]
  have h8 : (8#12 : BitVec 12).signExtend 64 = 8#64 := rfl
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ()) (writeGpr next 12#5 (read64Mem s.mem (s.reg 10#5 + 8#64))) := by
    have hb1 := hboard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 2).pc)
    have hr1 := hagree.regs.next (cpuAdvance s 2).pc
    have hram1 := hagree.ram.of_mem_eq (after := next) rfl
    simpa [exp, h8] using execute_LOAD8_RAM next s 10#5 12#5 8#12 hb1 hr1 hram1
      (by simpa [h8] using hwinT) (by simpa [h8] using halT) (by simpa [h8] using hmapT)
  obtain ⟨m1, hret, hboard1, hagree1⟩ :=
    retire_gpr_expanded m s hagree hboard 2 i00 exp 12#5 (read64Mem s.mem (s.reg 10#5 + 8#64)) hexpand hexec
  have hstep := stepScalar_rvc m m1 s hagree hboard hpc2
    (by rw [hpc]; exact hWin.offset (k := 0) (size := 2) (by decide))
    (fun _ => by rw [hpc]; exact hWin.offset (k := 0) (size := 4) (by decide))
    (fun _ => by rw [hpc]; exact codeSpan_ok hWin hImgRead hPad34 hPad35 0 2 (by decide))
    (fun _ => by rw [hpc]; exact codeSpan_ok hWin hImgRead hPad34 hPad35 0 4 (by decide))
    0x6510#16 hread2 (by decide) i00 (dec_00 m hboard) hret
  rw [← cpuStep_i00 s] at hagree1
  exact ⟨m1, hstep, hboard1, hagree1⟩

private theorem step_02 (canRead : Addr → Nat → Bool) (isMinimal : Bool)
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hplaced : Placed isMinimal base s)
    (hImgRead : ∀ p, Within base.toNat 34 p → canRead p 1 = true)
    (hPad34 : canRead (base + 34#64) 1 = true) (hPad35 : canRead (base + 35#64) 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 2)
    (hwinG : RAMWindow (s.reg 10#5 + 16#64) 8)
    (halG : (s.reg 10#5 + 16#64).toNat % 8 = 0)
    (hmapG : canReadSpan canRead (s.reg 10#5 + 16#64) 8 = true) :
    let s1 := cpuStep s i02
    ∃ m1, stepScalar.run m = .ok (some i02) m1 ∧
      ScalarBoard m1 ∧ StateAgrees canRead m1 s1 := by
  have hWin := hplaced.1
  have hBase4 := hplaced.2.1
  have hMem := hplaced.2.2
  have hpc2 : s.pc.toNat % 2 = 0 := by
    rw [hpc]; exact pc_mod2_at base hBase4 hWin 2 (by decide) (by decide)
  have hread4 : readValue s.mem s.pc 4 = 0x01053803#32 := by
    rw [hpc, readValue_code_4 s base 34 (linkedByte isMinimal) 2 (by decide) hMem]
    exact lw_02 isMinimal
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, readValue_code_2 s base 34 (linkedByte isMinimal) 2 (by decide) hMem]
    exact nrvc_02 isMinimal
  have h16 : (16#12 : BitVec 12).signExtend 64 = 16#64 := rfl
  have hexec : (executeSupported i02).run (setNextPC m (cpuAdvance s 4).pc) =
      .ok (.Retire_Success ())
        (writeGpr (setNextPC m (cpuAdvance s 4).pc) 16#5 (read64Mem s.mem (s.reg 10#5 + 16#64))) := by
    have hb1 := hboard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 4).pc)
    have hr1 := hagree.regs.next (cpuAdvance s 4).pc
    have hram1 := hagree.ram.of_mem_eq (after := setNextPC m (cpuAdvance s 4).pc) rfl
    simpa [i02, h16] using execute_LOAD8_RAM _ s 10#5 16#5 16#12 hb1 hr1 hram1
      (by simpa [h16] using hwinG) (by simpa [h16] using halG) (by simpa [h16] using hmapG)
  obtain ⟨m1, hret, hboard1, hagree1⟩ :=
    retire_gpr m s hagree hboard 4 i02 16#5 (read64Mem s.mem (s.reg 10#5 + 16#64)) hexec
  have hstep := stepScalar_base m m1 s hagree hboard hpc2
    (by rw [hpc]; exact hWin.offset (k := 2) (size := 4) (by decide))
    (fun h => by rw [hpc, pc_align4_iff base hBase4 hWin 2 (by decide)] at h; contradiction)
    (fun _ => by rw [hpc]; exact codeSpan_ok hWin hImgRead hPad34 hPad35 2 2 (by decide))
    (fun _ => by
      rw [hpc, BitVec.add_assoc, show BitVec.ofNat 64 2 + 2#64 = BitVec.ofNat 64 4 from rfl]
      exact codeSpan_ok hWin hImgRead hPad34 hPad35 4 2 (by decide))
    0x01053803#32 hread4 hnrvc i02 (dec_02 m hboard) hret
  rw [← cpuStep_i02 s] at hagree1
  exact ⟨m1, hstep, hboard1, hagree1⟩

private theorem step_06 (canRead : Addr → Nat → Bool) (isMinimal : Bool)
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hplaced : Placed isMinimal base s)
    (hImgRead : ∀ p, Within base.toNat 34 p → canRead p 1 = true)
    (hPad34 : canRead (base + 34#64) 1 = true) (hPad35 : canRead (base + 35#64) 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 6) :
    let s1 := cpuStep s i06
    ∃ m1, stepScalar.run m = .ok (some i06) m1 ∧
      ScalarBoard m1 ∧ StateAgrees canRead m1 s1 := by
  have hWin := hplaced.1
  have hBase4 := hplaced.2.1
  have hMem := hplaced.2.2
  have hpc2 : s.pc.toNat % 2 = 0 := by
    rw [hpc]; exact pc_mod2_at base hBase4 hWin 6 (by decide) (by decide)
  have hread4 : readValue s.mem s.pc 4 = 0x01066c63#32 := by
    rw [hpc, readValue_code_4 s base 34 (linkedByte isMinimal) 6 (by decide) hMem]
    exact lw_06 isMinimal
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, readValue_code_2 s base 34 (linkedByte isMinimal) 6 (by decide) hMem]
    exact nrvc_06 isMinimal
  have hse24 : (24#13 : BitVec 13).signExtend 64 = 24#64 := rfl
  have htgt : s.pc + (24#13 : BitVec 13).signExtend 64 = base + BitVec.ofNat 64 30 := by
    rw [hpc, hse24, BitVec.add_assoc]; rfl
  have hal_tgt : Sail.BitVec.access (s.pc + (24#13 : BitVec 13).signExtend 64) 0 = 0#1 := by
    rw [htgt]
    have htgt2 : (base + BitVec.ofNat 64 30).toNat % 2 = 0 :=
      pc_mod2_at base hBase4 hWin 30 (by decide) (by decide)
    have hb : (base + BitVec.ofNat 64 30)[0] = false := by
      rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero, htgt2]; rfl
    exact congrArg BitVec.ofBool hb
  let next := setNextPC m (cpuAdvance s 4).pc
  have hexec : (executeSupported i06).run next =
      .ok (.Retire_Success ())
        (if decide ((s.reg 12#5).toNat < (s.reg 16#5).toNat) then setNextPC next (s.pc + 24#64)
         else next) := by
    have hb1 := (hboard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 4).pc)).bare
    have hr1 := hagree.regs.next (cpuAdvance s 4).pc
    have he := exec_BLTU next s hr1 hb1 24#13 16#5 12#5 hal_tgt
    rw [hse24] at he
    by_cases hlt : (s.reg 12#5).toNat < (s.reg 16#5).toNat <;> simp [hlt] at he ⊢ <;> exact he
  obtain ⟨m1, hret, hboard1, hagree1⟩ :=
    retire_branch m s hagree hboard 4 i06 (decide ((s.reg 12#5).toNat < (s.reg 16#5).toNat))
      (s.pc + 24#64) hexec
  have hstep := stepScalar_base m m1 s hagree hboard hpc2
    (by rw [hpc]; exact hWin.offset (k := 6) (size := 4) (by decide))
    (fun h => by rw [hpc, pc_align4_iff base hBase4 hWin 6 (by decide)] at h; contradiction)
    (fun _ => by rw [hpc]; exact codeSpan_ok hWin hImgRead hPad34 hPad35 6 2 (by decide))
    (fun _ => by
      rw [hpc, BitVec.add_assoc, show BitVec.ofNat 64 6 + 2#64 = BitVec.ofNat 64 8 from rfl]
      exact codeSpan_ok hWin hImgRead hPad34 hPad35 8 2 (by decide))
    0x01066c63#32 hread4 hnrvc i06 (dec_06 m hboard) hret
  have hcpu_eq : { s with
      pc := if decide ((s.reg 12#5).toNat < (s.reg 16#5).toNat) = true then s.pc + 24#64
            else (cpuAdvance s 4).pc } = cpuStep s i06 := by
    by_cases hlt : (s.reg 12#5).toNat < (s.reg 16#5).toNat <;> simp [cpuStep_i06, hlt]
  rw [hcpu_eq] at hagree1
  exact ⟨m1, hstep, hboard1, hagree1⟩

private theorem step_0a (canRead : Addr → Nat → Bool) (isMinimal : Bool)
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hplaced : Placed isMinimal base s)
    (hImgRead : ∀ p, Within base.toNat 34 p → canRead p 1 = true)
    (hPad34 : canRead (base + 34#64) 1 = true) (hPad35 : canRead (base + 35#64) 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 10) :
    let s1 := cpuStep s i0a
    ∃ m1, stepScalar.run m = .ok (some i0a) m1 ∧
      ScalarBoard m1 ∧ StateAgrees canRead m1 s1 := by
  have hWin := hplaced.1
  have hBase4 := hplaced.2.1
  have hMem := hplaced.2.2
  have hpc2 : s.pc.toNat % 2 = 0 := by
    rw [hpc]; exact pc_mod2_at base hBase4 hWin 10 (by decide) (by decide)
  have hread4 : readValue s.mem s.pc 4 = 0x41060633#32 := by
    rw [hpc, readValue_code_4 s base 34 (linkedByte isMinimal) 10 (by decide) hMem]
    exact lw_0a isMinimal
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, readValue_code_2 s base 34 (linkedByte isMinimal) 10 (by decide) hMem]
    exact nrvc_0a isMinimal
  have hexec : (executeSupported i0a).run (setNextPC m (cpuAdvance s 4).pc) =
      .ok (.Retire_Success ())
        (writeGpr (setNextPC m (cpuAdvance s 4).pc) 12#5 (s.reg 12#5 - s.reg 16#5)) :=
    exec_RTYPE _ s (hagree.regs.next _) 16#5 12#5 12#5 .SUB
  obtain ⟨m1, hret, hboard1, hagree1⟩ :=
    retire_gpr m s hagree hboard 4 i0a 12#5 (s.reg 12#5 - s.reg 16#5) hexec
  have hstep := stepScalar_base m m1 s hagree hboard hpc2
    (by rw [hpc]; exact hWin.offset (k := 10) (size := 4) (by decide))
    (fun h => by rw [hpc, pc_align4_iff base hBase4 hWin 10 (by decide)] at h; contradiction)
    (fun _ => by rw [hpc]; exact codeSpan_ok hWin hImgRead hPad34 hPad35 10 2 (by decide))
    (fun _ => by
      rw [hpc, BitVec.add_assoc, show BitVec.ofNat 64 10 + 2#64 = BitVec.ofNat 64 12 from rfl]
      exact codeSpan_ok hWin hImgRead hPad34 hPad35 12 2 (by decide))
    0x41060633#32 hread4 hnrvc i0a (dec_0a m hboard) hret
  rw [← cpuStep_i0a s] at hagree1
  exact ⟨m1, hstep, hboard1, hagree1⟩

private theorem step_0e (canRead : Addr → Nat → Bool) (isMinimal : Bool)
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hplaced : Placed isMinimal base s)
    (hImgRead : ∀ p, Within base.toNat 34 p → canRead p 1 = true)
    (hPad34 : canRead (base + 34#64) 1 = true) (hPad35 : canRead (base + 35#64) 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 14)
    (hwinSD : RAMWindow (s.reg 10#5 + 416#64) 8)
    (halSD : (s.reg 10#5 + 416#64).toNat % 8 = 0)
    (hmapSD : canReadSpan canRead (s.reg 10#5 + 416#64) 8 = true) :
    let s1 := cpuStep s i0e
    ∃ m1, stepScalar.run m = .ok (some i0e) m1 ∧
      ScalarBoard m1 ∧ StateAgrees canRead m1 s1 := by
  have hWin := hplaced.1
  have hBase4 := hplaced.2.1
  have hMem := hplaced.2.2
  have hpc2 : s.pc.toNat % 2 = 0 := by
    rw [hpc]; exact pc_mod2_at base hBase4 hWin 14 (by decide) (by decide)
  have hread4 : readValue s.mem s.pc 4 = 0x1a053803#32 := by
    rw [hpc, readValue_code_4 s base 34 (linkedByte isMinimal) 14 (by decide) hMem]
    exact lw_0e isMinimal
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, readValue_code_2 s base 34 (linkedByte isMinimal) 14 (by decide) hMem]
    exact nrvc_0e isMinimal
  have h416 : (416#12 : BitVec 12).signExtend 64 = 416#64 := rfl
  have hexec : (executeSupported i0e).run (setNextPC m (cpuAdvance s 4).pc) =
      .ok (.Retire_Success ())
        (writeGpr (setNextPC m (cpuAdvance s 4).pc) 16#5 (read64Mem s.mem (s.reg 10#5 + 416#64))) := by
    have hb1 := hboard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 4).pc)
    have hr1 := hagree.regs.next (cpuAdvance s 4).pc
    have hram1 := hagree.ram.of_mem_eq (after := setNextPC m (cpuAdvance s 4).pc) rfl
    simpa [i0e, h416] using execute_LOAD8_RAM _ s 10#5 16#5 416#12 hb1 hr1 hram1
      (by simpa [h416] using hwinSD) (by simpa [h416] using halSD) (by simpa [h416] using hmapSD)
  obtain ⟨m1, hret, hboard1, hagree1⟩ :=
    retire_gpr m s hagree hboard 4 i0e 16#5 (read64Mem s.mem (s.reg 10#5 + 416#64)) hexec
  have hstep := stepScalar_base m m1 s hagree hboard hpc2
    (by rw [hpc]; exact hWin.offset (k := 14) (size := 4) (by decide))
    (fun h => by rw [hpc, pc_align4_iff base hBase4 hWin 14 (by decide)] at h; contradiction)
    (fun _ => by rw [hpc]; exact codeSpan_ok hWin hImgRead hPad34 hPad35 14 2 (by decide))
    (fun _ => by
      rw [hpc, BitVec.add_assoc, show BitVec.ofNat 64 14 + 2#64 = BitVec.ofNat 64 16 from rfl]
      exact codeSpan_ok hWin hImgRead hPad34 hPad35 16 2 (by decide))
    0x1a053803#32 hread4 hnrvc i0e (dec_0e m hboard) hret
  rw [← cpuStep_i0e s] at hagree1
  exact ⟨m1, hstep, hboard1, hagree1⟩

private theorem step_12 (canRead : Addr → Nat → Bool) (isMinimal : Bool)
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hplaced : Placed isMinimal base s)
    (hImgRead : ∀ p, Within base.toNat 34 p → canRead p 1 = true)
    (hPad34 : canRead (base + 34#64) 1 = true) (hPad35 : canRead (base + 35#64) 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 18)
    (hnz : s.reg 16#5 ≠ 0#64) :
    let s1 := cpuStep s i12
    ∃ m1, stepScalar.run m = .ok (some i12) m1 ∧
      ScalarBoard m1 ∧ StateAgrees canRead m1 s1 := by
  have hWin := hplaced.1
  have hBase4 := hplaced.2.1
  have hMem := hplaced.2.2
  have hpc2 : s.pc.toNat % 2 = 0 := by
    rw [hpc]; exact pc_mod2_at base hBase4 hWin 18 (by decide) (by decide)
  have hread4 : readValue s.mem s.pc 4 = 0x03065633#32 := by
    rw [hpc, readValue_code_4 s base 34 (linkedByte isMinimal) 18 (by decide) hMem]
    exact lw_12 isMinimal
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, readValue_code_2 s base 34 (linkedByte isMinimal) 18 (by decide) hMem]
    exact nrvc_12 isMinimal
  have hexec : (executeSupported i12).run (setNextPC m (cpuAdvance s 4).pc) =
      .ok (.Retire_Success ())
        (writeGpr (setNextPC m (cpuAdvance s 4).pc) 12#5
          (BitVec.ofNat 64 ((s.reg 12#5).toNat / (s.reg 16#5).toNat))) :=
    exec_DIVU _ s (hagree.regs.next _) 16#5 12#5 12#5 hnz
  obtain ⟨m1, hret, hboard1, hagree1⟩ :=
    retire_gpr m s hagree hboard 4 i12 12#5
      (BitVec.ofNat 64 ((s.reg 12#5).toNat / (s.reg 16#5).toNat)) hexec
  have hstep := stepScalar_base m m1 s hagree hboard hpc2
    (by rw [hpc]; exact hWin.offset (k := 18) (size := 4) (by decide))
    (fun h => by rw [hpc, pc_align4_iff base hBase4 hWin 18 (by decide)] at h; contradiction)
    (fun _ => by rw [hpc]; exact codeSpan_ok hWin hImgRead hPad34 hPad35 18 2 (by decide))
    (fun _ => by
      rw [hpc, BitVec.add_assoc, show BitVec.ofNat 64 18 + 2#64 = BitVec.ofNat 64 20 from rfl]
      exact codeSpan_ok hWin hImgRead hPad34 hPad35 20 2 (by decide))
    0x03065633#32 hread4 hnrvc i12 (dec_12 m hboard) hret
  have hcpu_eq : cpuPut (cpuAdvance s 4) 12#5
      (BitVec.ofNat 64 ((s.reg 12#5).toNat / (s.reg 16#5).toNat)) = cpuStep s i12 := by
    simp [cpuStep_i12, hnz]
  rw [hcpu_eq] at hagree1
  exact ⟨m1, hstep, hboard1, hagree1⟩

private theorem step_16 (canRead : Addr → Nat → Bool) (isMinimal : Bool)
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hplaced : Placed isMinimal base s)
    (hImgRead : ∀ p, Within base.toNat 34 p → canRead p 1 = true)
    (hPad34 : canRead (base + 34#64) 1 = true) (hPad35 : canRead (base + 35#64) 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 22) :
    let s1 := cpuStep s (i16 isMinimal)
    ∃ m1, stepScalar.run m = .ok (some (i16 isMinimal)) m1 ∧
      ScalarBoard m1 ∧ StateAgrees canRead m1 s1 := by
  have hWin := hplaced.1
  have hBase4 := hplaced.2.1
  have hMem := hplaced.2.2
  let sh : BitVec 6 := if isMinimal then 3#6 else 5#6
  let hw16 : BitVec 16 := if isMinimal then 0x820d#16 else 0x8215#16
  let exp : instruction := .Make_instruction_S (.SHIFTIOP (sh, .Regidx 12#5, .Regidx 12#5, .SRLI))
  have hpc2 : s.pc.toNat % 2 = 0 := by
    rw [hpc]; exact pc_mod2_at base hBase4 hWin 22 (by decide) (by decide)
  have hread2 : readValue s.mem s.pc 2 = hw16 := by
    rw [hpc, readValue_code_2 s base 34 (linkedByte isMinimal) 22 (by decide) hMem]
    cases isMinimal
    · exact lh_16_false
    · exact lh_16_true
  have hrvc : isRVC hw16 = true := by cases isMinimal <;> decide
  have hdec : (ext_decode_compressed hw16).run m = .ok (i16 isMinimal) m := by
    cases isMinimal
    · exact dec_16_false m hboard
    · exact dec_16_true m hboard
  let next := setNextPC m (cpuAdvance s 2).pc
  have hexpand : (executeSupported (i16 isMinimal)).run next = .ok (.ExecuteAs exp) next := by
    cases isMinimal <;>
      simp [exp, sh, executeSupported, executeScalar, creg2reg_idx, zero_extend,
        Sail.BitVec.zeroExtend]
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ()) (writeGpr next 12#5 (s.reg 12#5 >>> sh.toNat)) :=
    exec_SHIFTIOP next s (hagree.regs.next (cpuAdvance s 2).pc) sh 12#5 12#5 .SRLI
  obtain ⟨m1, hret, hboard1, hagree1⟩ :=
    retire_gpr_expanded m s hagree hboard 2 (i16 isMinimal) exp 12#5 (s.reg 12#5 >>> sh.toNat)
      hexpand hexec
  have hstep := stepScalar_rvc m m1 s hagree hboard hpc2
    (by rw [hpc]; exact hWin.offset (k := 22) (size := 2) (by decide))
    (fun _ => by rw [hpc]; exact hWin.offset (k := 22) (size := 4) (by decide))
    (fun _ => by rw [hpc]; exact codeSpan_ok hWin hImgRead hPad34 hPad35 22 2 (by decide))
    (fun _ => by rw [hpc]; exact codeSpan_ok hWin hImgRead hPad34 hPad35 22 4 (by decide))
    hw16 hread2 hrvc (i16 isMinimal) hdec hret
  have hcpu_eq : cpuPut (cpuAdvance s 2) 12#5 (s.reg 12#5 >>> sh.toNat) = cpuStep s (i16 isMinimal) := by
    cases isMinimal <;> simp [sh, cpuStep_i16] <;> rfl
  rw [hcpu_eq] at hagree1
  exact ⟨m1, hstep, hboard1, hagree1⟩

private theorem step_18 (canRead : Addr → Nat → Bool) (isMinimal : Bool)
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hplaced : Placed isMinimal base s)
    (hImgRead : ∀ p, Within base.toNat 34 p → canRead p 1 = true)
    (hPad34 : canRead (base + 34#64) 1 = true) (hPad35 : canRead (base + 35#64) 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 24)
    (hwinO : RAMWindow (s.reg 11#5) 8) (halO : (s.reg 11#5).toNat % 8 = 0) :
    let s1 := cpuStep s i18
    ∃ m1, stepScalar.run m = .ok (some i18) m1 ∧
      ScalarBoard m1 ∧ StateAgrees canRead m1 s1 := by
  have hWin := hplaced.1
  have hMem := hplaced.2.2
  let exp : instruction := .Make_instruction_S (.STORE (0#12, .Regidx 12#5, .Regidx 11#5, 8))
  have hpc2 : s.pc.toNat % 2 = 0 := by
    rw [hpc]; exact pc_mod2_at base hplaced.2.1 hWin 24 (by decide) (by decide)
  have hread2 : readValue s.mem s.pc 2 = 0xe190#16 := by
    rw [hpc, readValue_code_2 s base 34 (linkedByte isMinimal) 24 (by decide) hMem]
    exact lh_18 isMinimal
  let next := setNextPC m (cpuAdvance s 2).pc
  have hexpand : (executeSupported i18).run next = .ok (.ExecuteAs exp) next := by
    simp [executeSupported, executeScalar, exp, creg2reg_idx, zero_extend, Sail.BitVec.zeroExtend]
  have h0 : (0#12 : BitVec 12).signExtend 64 = 0#64 := rfl
  obtain ⟨m1, hret, hboard1, hagree1⟩ :=
    retire_store_8_expanded m s hagree hboard 2 i18 12#5 11#5 0#12 hexpand
      (by simpa [h0, BitVec.add_zero] using hwinO)
      (by simpa [h0, BitVec.add_zero] using halO)
  have hstep := stepScalar_rvc m m1 s hagree hboard hpc2
    (by rw [hpc]; exact hWin.offset (k := 24) (size := 2) (by decide))
    (fun _ => by rw [hpc]; exact hWin.offset (k := 24) (size := 4) (by decide))
    (fun _ => by rw [hpc]; exact codeSpan_ok hWin hImgRead hPad34 hPad35 24 2 (by decide))
    (fun _ => by rw [hpc]; exact codeSpan_ok hWin hImgRead hPad34 hPad35 24 4 (by decide))
    0xe190#16 hread2 (by decide) i18 (dec_18 m hboard) hret
  have hcpu_eq : { s with
      pc := (cpuAdvance s 2).pc
      mem := fun p =>
        if p = s.reg 11#5 + (0#12 : BitVec 12).signExtend 64 + 7#64 then (s.reg 12#5).extractLsb' 56 8
        else if p = s.reg 11#5 + (0#12 : BitVec 12).signExtend 64 + 6#64 then (s.reg 12#5).extractLsb' 48 8
        else if p = s.reg 11#5 + (0#12 : BitVec 12).signExtend 64 + 5#64 then (s.reg 12#5).extractLsb' 40 8
        else if p = s.reg 11#5 + (0#12 : BitVec 12).signExtend 64 + 4#64 then (s.reg 12#5).extractLsb' 32 8
        else if p = s.reg 11#5 + (0#12 : BitVec 12).signExtend 64 + 3#64 then (s.reg 12#5).extractLsb' 24 8
        else if p = s.reg 11#5 + (0#12 : BitVec 12).signExtend 64 + 2#64 then (s.reg 12#5).extractLsb' 16 8
        else if p = s.reg 11#5 + (0#12 : BitVec 12).signExtend 64 + 1#64 then (s.reg 12#5).extractLsb' 8 8
        else if p = s.reg 11#5 + (0#12 : BitVec 12).signExtend 64 then (s.reg 12#5).extractLsb' 0 8
        else s.mem p } = cpuStep s i18 := by
    simp only [h0, BitVec.add_zero]
    rfl
  rw [hcpu_eq] at hagree1
  exact ⟨m1, hstep, hboard1, hagree1⟩

private theorem step_1a (canRead : Addr → Nat → Bool) (isMinimal : Bool)
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hplaced : Placed isMinimal base s)
    (hImgRead : ∀ p, Within base.toNat 34 p → canRead p 1 = true)
    (hPad34 : canRead (base + 34#64) 1 = true) (hPad35 : canRead (base + 35#64) 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 26) :
    let s1 := cpuStep s i1a
    ∃ m1, stepScalar.run m = .ok (some i1a) m1 ∧
      ScalarBoard m1 ∧ StateAgrees canRead m1 s1 := by
  have hWin := hplaced.1
  have hMem := hplaced.2.2
  let exp : instruction := .Make_instruction_I (.ITYPE (0#12, zreg, .Regidx 10#5, .ADDI))
  have hpc2 : s.pc.toNat % 2 = 0 := by
    rw [hpc]; exact pc_mod2_at base hplaced.2.1 hWin 26 (by decide) (by decide)
  have hread2 : readValue s.mem s.pc 2 = 0x4501#16 := by
    rw [hpc, readValue_code_2 s base 34 (linkedByte isMinimal) 26 (by decide) hMem]
    exact lh_1a isMinimal
  let next := setNextPC m (cpuAdvance s 2).pc
  have hexpand : (executeSupported i1a).run next = .ok (.ExecuteAs exp) next := by
    simp [executeSupported, executeScalar, exp, sign_extend, Sail.BitVec.signExtend]
  have hexec : (executeSupported exp).run next = .ok (.Retire_Success ()) (writeGpr next 10#5 0#64) := by
    have hr1 := hagree.regs.next (cpuAdvance s 2).pc
    have hz : zreg = .Regidx 0#5 := rfl
    have h0 : s.reg 0#5 = 0#64 := by simp [CPU.reg]
    have he := exec_ITYPE next s hr1 0#12 0#5 10#5 .ADDI
    simp only [exp, hz]
    simpa [h0] using he
  obtain ⟨m1, hret, hboard1, hagree1⟩ :=
    retire_gpr_expanded m s hagree hboard 2 i1a exp 10#5 0#64 hexpand hexec
  have hstep := stepScalar_rvc m m1 s hagree hboard hpc2
    (by rw [hpc]; exact hWin.offset (k := 26) (size := 2) (by decide))
    (fun _ => by rw [hpc]; exact hWin.offset (k := 26) (size := 4) (by decide))
    (fun _ => by rw [hpc]; exact codeSpan_ok hWin hImgRead hPad34 hPad35 26 2 (by decide))
    (fun _ => by rw [hpc]; exact codeSpan_ok hWin hImgRead hPad34 hPad35 26 4 (by decide))
    0x4501#16 hread2 (by decide) i1a (dec_1a m hboard) hret
  rw [← cpuStep_i1a s] at hagree1
  exact ⟨m1, hstep, hboard1, hagree1⟩

private theorem step_1e (canRead : Addr → Nat → Bool) (isMinimal : Bool)
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hplaced : Placed isMinimal base s)
    (hImgRead : ∀ p, Within base.toNat 34 p → canRead p 1 = true)
    (hPad34 : canRead (base + 34#64) 1 = true) (hPad35 : canRead (base + 35#64) 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 30) :
    let s1 := cpuStep s i1e
    ∃ m1, stepScalar.run m = .ok (some i1e) m1 ∧
      ScalarBoard m1 ∧ StateAgrees canRead m1 s1 := by
  have hWin := hplaced.1
  have hMem := hplaced.2.2
  let exp : instruction := .Make_instruction_I (.ITYPE (4#12, zreg, .Regidx 10#5, .ADDI))
  have hpc2 : s.pc.toNat % 2 = 0 := by
    rw [hpc]; exact pc_mod2_at base hplaced.2.1 hWin 30 (by decide) (by decide)
  have hread2 : readValue s.mem s.pc 2 = 0x4511#16 := by
    rw [hpc, readValue_code_2 s base 34 (linkedByte isMinimal) 30 (by decide) hMem]
    exact lh_1e isMinimal
  let next := setNextPC m (cpuAdvance s 2).pc
  have hexpand : (executeSupported i1e).run next = .ok (.ExecuteAs exp) next := by
    simp [executeSupported, executeScalar, exp, sign_extend, Sail.BitVec.signExtend]
  have hexec : (executeSupported exp).run next = .ok (.Retire_Success ()) (writeGpr next 10#5 4#64) := by
    have hr1 := hagree.regs.next (cpuAdvance s 2).pc
    have hz : zreg = .Regidx 0#5 := rfl
    have h0 : s.reg 0#5 = 0#64 := by simp [CPU.reg]
    have he := exec_ITYPE next s hr1 4#12 0#5 10#5 .ADDI
    simp only [exp, hz]
    simpa [h0] using he
  obtain ⟨m1, hret, hboard1, hagree1⟩ :=
    retire_gpr_expanded m s hagree hboard 2 i1e exp 10#5 4#64 hexpand hexec
  have hstep := stepScalar_rvc m m1 s hagree hboard hpc2
    (by rw [hpc]; exact hWin.offset (k := 30) (size := 2) (by decide))
    (fun _ => by rw [hpc]; exact hWin.offset (k := 30) (size := 4) (by decide))
    (fun _ => by rw [hpc]; exact codeSpan_ok hWin hImgRead hPad34 hPad35 30 2 (by decide))
    (fun _ => by rw [hpc]; exact codeSpan_ok hWin hImgRead hPad34 hPad35 30 4 (by decide))
    0x4511#16 hread2 (by decide) i1e (dec_1e m hboard) hret
  rw [← cpuStep_i1e s] at hagree1
  exact ⟨m1, hstep, hboard1, hagree1⟩

private theorem step_ret (canRead : Addr → Nat → Bool) (isMinimal : Bool)
    (m : SailMachine) (s : CPU) (base : Addr) (off : Nat) (hoff : off = 28 ∨ off = 32)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hplaced : Placed isMinimal base s)
    (hImgRead : ∀ p, Within base.toNat 34 p → canRead p 1 = true)
    (hPad34 : canRead (base + 34#64) 1 = true) (hPad35 : canRead (base + 35#64) 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off)
    (hra : (s.reg 1#5).toNat % 2 = 0) :
    let s1 := cpuStep s i1c
    ∃ m1, stepScalar.run m = .ok (some i1c) m1 ∧
      ScalarBoard m1 ∧ StateAgrees canRead m1 s1 := by
  have hWin := hplaced.1
  have hMem := hplaced.2.2
  let exp : instruction := .Make_instruction_J (.JALR (0#12, .Regidx 1#5, zreg))
  have hoff_lt : off < 36 := by rcases hoff with rfl | rfl <;> decide
  have hoff_even : off % 2 = 0 := by rcases hoff with rfl | rfl <;> decide
  have hpc2 : s.pc.toNat % 2 = 0 := by
    rw [hpc]; exact pc_mod2_at base hplaced.2.1 hWin off hoff_lt hoff_even
  have hread2 : readValue s.mem s.pc 2 = 0x8082#16 := by
    rcases hoff with rfl | rfl
    · rw [hpc, readValue_code_2 s base 34 (linkedByte isMinimal) 28 (by decide) hMem]
      exact lh_1c isMinimal
    · rw [hpc, readValue_code_2 s base 34 (linkedByte isMinimal) 32 (by decide) hMem]
      exact lh_20 isMinimal
  let next := setNextPC m (cpuAdvance s 2).pc
  have hexpand : (executeSupported i1c).run next = .ok (.ExecuteAs exp) next := by
    simp [executeSupported, executeScalar, exp, zeros]
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ()) (writeGpr (setNextPC next (s.reg 1#5)) 0#5 (cpuAdvance s 2).pc) := by
    have hr1 := hagree.regs.next (cpuAdvance s 2).pc
    have hb1 := hboard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 2).pc)
    have hlink : next.regs.get? .nextPC = some (cpuAdvance s 2).pc := lookup_setNextPC m _
    have hz : zreg = .Regidx 0#5 := rfl
    rw [show exp = .Make_instruction_J (.JALR (0#12, .Regidx 1#5, .Regidx 0#5)) by simp [exp, hz]]
    exact run_JALR_zero next s hr1 hb1 1#5 0#5 (cpuAdvance s 2).pc hlink hra
  obtain ⟨m1, hret, hboard1, hagree1⟩ :=
    retire_jump_expanded m s hagree hboard 2 i1c exp (s.reg 1#5) hexpand hexec
  have hstep := stepScalar_rvc m m1 s hagree hboard hpc2
    (by rw [hpc]; rcases hoff with rfl | rfl <;> exact hWin.offset (size := 2) (by decide))
    (fun _ => by rw [hpc]; rcases hoff with rfl | rfl <;> exact hWin.offset (size := 4) (by decide))
    (fun _ => by rw [hpc]; rcases hoff with rfl | rfl <;> exact codeSpan_ok hWin hImgRead hPad34 hPad35 _ 2 (by decide))
    (fun _ => by rw [hpc]; rcases hoff with rfl | rfl <;> exact codeSpan_ok hWin hImgRead hPad34 hPad35 _ 4 (by decide))
    0x8082#16 hread2 (by decide) i1c (dec_1c m hboard) hret
  rw [← cpuStep_i1c s] at hagree1
  exact ⟨m1, hstep, hboard1, hagree1⟩

/-! ### Main Evaluation & Contract Proofs -/

private theorem mem_dataBytes_iff (e : Env) (w : Bool) (evs : List Contract.Event) (p : Lantern.Reference.Address)
    (hp : p ∈ Contract.dataBytes e w evs) :
    ∃ acc ∈ evs.flatMap Contract.Event.accesses, acc.write = w ∧ p ∈ acc.addresses := by
  rcases List.mem_filter.mp hp with ⟨hp', _⟩
  rcases List.mem_flatMap.mp hp' with ⟨acc, hmem, hp_acc⟩
  rcases List.mem_filter.mp hmem with ⟨hmem', hwr⟩
  exact ⟨acc, hmem', beq_iff_eq.mp hwr, hp_acc⟩

private theorem cpuPut_reg_ne (s : CPU) (d r : Reg) (v : Addr) (hne : r ≠ d) :
    (cpuPut s d v).reg r = s.reg r := by
  rw [cpuPut_reg]
  by_cases hr0 : r = 0#5
  · subst hr0; simp [CPU.reg]
  · simp [hr0, hne]

private theorem eval_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args) (noUnderflow : Bool)
    (hbranch : if noUnderflow = true then genesisTimeMs m a ≤ timeMs m a else timeMs m a < genesisTimeMs m a)
    (hent : spec.entry m a) (hpm : PresetMatch e a.preset)
    (hadm : Admissible (argsList a) (spec.stackBound .riscv64 m a) (spec.readable m a) (spec.writable m a) e m) :
    let ep := ((timeMs m a - genesisTimeMs m a) / slotDurationMs m a) >>> log2SlotsPerEpoch a.preset
    ∃ fSail fCpu evs, SailWalk e.canRead e.sail e.cpu fSail fCpu evs ∧
      evs.flatMap Contract.Event.accesses =
        (if noUnderflow = true then
          [{ write := false, address := addr (a.store + STORE_TIME_MS_OFFSET), bytes := 8 },
           { write := false, address := addr (a.store + STORE_GENESIS_TIME_MS_OFFSET), bytes := 8 },
           { write := false, address := addr (a.store + STORE_SLOT_DURATION_MS_OFFSET), bytes := 8 },
           { write := true, address := addr a.out, bytes := 8 }]
        else
          [{ write := false, address := addr (a.store + STORE_TIME_MS_OFFSET), bytes := 8 },
           { write := false, address := addr (a.store + STORE_GENESIS_TIME_MS_OFFSET), bytes := 8 }]) ∧
      (project e fCpu evs).status = (if noUnderflow = true then Status.OK else Status.INVALID_OVERFLOW) ∧
      (project e fCpu evs).calls = [] ∧
      (project e fCpu evs).stack = 0 ∧
      (if noUnderflow = true then evs.length = 10 else evs.length = 5) ∧
      (noUnderflow = true →
        HoldsU64 fCpu.mem a.out ep ∧
        (∀ p, ¬Within a.out 8 p → fCpu.mem p = m p)) ∧
      (noUnderflow = false → ∀ p, fCpu.mem p = m p) ∧
      (∀ p ∈ (project e fCpu evs).reads, spec.readable m a p) ∧
      (∀ p ∈ (project e fCpu evs).writes, spec.writable m a p) ∧
      Contract.Returned e ⟨fSail, fCpu⟩ := by
  rcases hent with ⟨ha_s, hfit_s, ha_o, hfit_o, _hap, hdur_nz⟩
  obtain ⟨v, hv, hp_v, him⟩ := hpm
  have hMin_eq := variant_imageIdx_eq hv hp_v
  let isMin := decide (a.preset = .minimal)
  rcases him with ⟨htb, heoff, hview_eq, hboard_eq, hplaced_eq, himg_eq, hCanRW, _⟩
  have hboard : ScalarBoard e.sail := by
    have hb := hadm.board; rw [hboard_eq] at hb; exact hb
  have hagree : StateAgrees e.canRead e.sail e.cpu := by
    have hv' := hadm.view; rw [hview_eq] at hv'; exact hv'
  have hpl_all : Placed isMin e.base e.cpu ∧
      e.canRead (e.base + 34#64) 1 = true ∧ e.canRead (e.base + 35#64) 1 = true := by
    have hpl := hadm.placed; rw [hplaced_eq, hMin_eq] at hpl; exact hpl
  obtain ⟨hplaced, hPad34, hPad35⟩ := hpl_all
  have hImgRead : ∀ p, Within e.base.toNat 34 p → e.canRead p 1 = true := by
    have hi := hadm.imageRead; rw [himg_eq] at hi; exact hi

  let s0 := e.cpu
  have hpc0 : s0.pc = e.base + BitVec.ofNat 64 0 := by simpa [heoff] using hadm.pc
  have ha0 : s0.reg 10#5 = addr a.store :=
    hadm.argRegs 0 (by simp [argsList, GetCurrentStoreEpoch.argsList])
  have ha1 : s0.reg 11#5 = addr a.out :=
    hadm.argRegs 1 (by simp [argsList, GetCurrentStoreEpoch.argsList])
  have hra : (s0.reg 1#5).toNat % 2 = 0 := hadm.raEven

  have hsf : STORE_FIXED = 2224 := rfl
  have htime_off : STORE_TIME_MS_OFFSET = 8 := rfl
  have hgen_off : STORE_GENESIS_TIME_MS_OFFSET = 16 := rfl
  have hdur_off : STORE_SLOT_DURATION_MS_OFFSET = 416 := rfl
  have hfit_store_nat : a.store + STORE_FIXED ≤ 2 ^ 64 := by
    unfold Fits at hfit_s; exact hfit_s
  have hfit_out_nat : a.out + 8 ≤ 2 ^ 64 := by
    unfold Fits at hfit_o; exact hfit_o
  have hfit_time : Fits (a.store + STORE_TIME_MS_OFFSET) 8 := by unfold Fits; omega
  have hfit_gen : Fits (a.store + STORE_GENESIS_TIME_MS_OFFSET) 8 := by unfold Fits; omega
  have hfit_dur : Fits (a.store + STORE_SLOT_DURATION_MS_OFFSET) 8 := by unfold Fits; omega

  have haddr_time : s0.reg 10#5 + 8#64 = addr (a.store + STORE_TIME_MS_OFFSET) := by
    rw [ha0, htime_off]; exact addr_add_nat a.store 8 (by omega)
  have haddr_gen : s0.reg 10#5 + 16#64 = addr (a.store + STORE_GENESIS_TIME_MS_OFFSET) := by
    rw [ha0, hgen_off]; exact addr_add_nat a.store 16 (by omega)
  have haddr_dur : s0.reg 10#5 + 416#64 = addr (a.store + STORE_SLOT_DURATION_MS_OFFSET) := by
    rw [ha0, hdur_off]; exact addr_add_nat a.store 416 (by omega)

  have hcan_time : ∀ j < 8, e.canRead (addr (a.store + STORE_TIME_MS_OFFSET) + BitVec.ofNat 64 j) 1 = true := by
    intro j hj
    apply hadm.readPerm
    rw [addr_add_nat _ j (by omega)]
    dsimp only [spec, GetCurrentStoreEpoch.spec, readable, Within, addr, Lantern.Reference.addr]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  have hcan_gen : ∀ j < 8, e.canRead (addr (a.store + STORE_GENESIS_TIME_MS_OFFSET) + BitVec.ofNat 64 j) 1 = true := by
    intro j hj
    apply hadm.readPerm
    rw [addr_add_nat _ j (by omega)]
    dsimp only [spec, GetCurrentStoreEpoch.spec, readable, Within, addr, Lantern.Reference.addr]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  have hcan_dur : ∀ j < 8, e.canRead (addr (a.store + STORE_SLOT_DURATION_MS_OFFSET) + BitVec.ofNat 64 j) 1 = true := by
    intro j hj
    apply hadm.readPerm
    rw [addr_add_nat _ j (by omega)]
    dsimp only [spec, GetCurrentStoreEpoch.spec, readable, Within, addr, Lantern.Reference.addr]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  have hcan_out : ∀ j < 8, e.canRead (addr a.out + BitVec.ofNat 64 j) 1 = true := by
    intro j hj
    have hw : spec.writable m a (addr a.out + BitVec.ofNat 64 j) := by
      dsimp only [spec, GetCurrentStoreEpoch.spec, writable]
      simpa using addr_within_sub hfit_out_nat (by omega : 0 + 8 ≤ 8) hj
    exact (hadm.writePerm _ hw).1

  have hwinT : RAMWindow (s0.reg 10#5 + 8#64) 8 := by
    rw [haddr_time]
    exact ramWindow8_of (by dsimp only [addr, Lantern.Reference.addr]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show a.store + STORE_TIME_MS_OFFSET < 2 ^ 64 by omega)]; omega)
      hCanRW hcan_time
  have halT : (s0.reg 10#5 + 8#64).toNat % 8 = 0 := by
    rw [haddr_time]
    dsimp only [addr, Lantern.Reference.addr]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show a.store + STORE_TIME_MS_OFFSET < 2 ^ 64 by omega)]
    omega
  have hmapT : canReadSpan e.canRead (s0.reg 10#5 + 8#64) 8 = true := by
    rw [haddr_time]; exact canReadSpan_of 8 hcan_time

  have hwinG : RAMWindow (s0.reg 10#5 + 16#64) 8 := by
    rw [haddr_gen]
    exact ramWindow8_of (by dsimp only [addr, Lantern.Reference.addr]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show a.store + STORE_GENESIS_TIME_MS_OFFSET < 2 ^ 64 by omega)]; omega)
      hCanRW hcan_gen
  have halG : (s0.reg 10#5 + 16#64).toNat % 8 = 0 := by
    rw [haddr_gen]
    dsimp only [addr, Lantern.Reference.addr]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show a.store + STORE_GENESIS_TIME_MS_OFFSET < 2 ^ 64 by omega)]
    omega
  have hmapG : canReadSpan e.canRead (s0.reg 10#5 + 16#64) 8 = true := by
    rw [haddr_gen]; exact canReadSpan_of 8 hcan_gen

  have hwinSD : RAMWindow (s0.reg 10#5 + 416#64) 8 := by
    rw [haddr_dur]
    exact ramWindow8_of (by dsimp only [addr, Lantern.Reference.addr]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show a.store + STORE_SLOT_DURATION_MS_OFFSET < 2 ^ 64 by omega)]; omega)
      hCanRW hcan_dur
  have halSD : (s0.reg 10#5 + 416#64).toNat % 8 = 0 := by
    rw [haddr_dur]
    dsimp only [addr, Lantern.Reference.addr]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show a.store + STORE_SLOT_DURATION_MS_OFFSET < 2 ^ 64 by omega)]
    omega
  have hmapSD : canReadSpan e.canRead (s0.reg 10#5 + 416#64) 8 = true := by
    rw [haddr_dur]; exact canReadSpan_of 8 hcan_dur

  have hwinO : RAMWindow (addr a.out) 8 :=
    ramWindow8_of (by dsimp only [addr, Lantern.Reference.addr]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show a.out < 2 ^ 64 by omega)]; omega)
      hCanRW hcan_out
  have halO : (addr a.out).toNat % 8 = 0 := by
    dsimp only [addr, Lantern.Reference.addr]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show a.out < 2 ^ 64 by omega)]; exact ha_o

  -- Step 0 (off 0): c.ld a2, 8(a0)
  obtain ⟨m1, hstep0, hboard1, hagree1_0⟩ :=
    step_00 e.canRead isMin e.sail s0 e.base hagree hboard hplaced hImgRead hPad34 hPad35 hpc0
      hwinT halT hmapT
  obtain ⟨s1, hs1_eq⟩ : ∃ s1 : CPU, s1 = cpuStep s0 i00 := ⟨_, rfl⟩
  have hagree1 : StateAgrees e.canRead m1 s1 := hs1_eq ▸ hagree1_0
  have hs1_def : s1 = cpuPut (cpuAdvance s0 2) 12#5 (read64Mem s0.mem (s0.reg 10#5 + 8#64)) := by
    rw [hs1_eq, cpuStep_i00]
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 2 := by
    rw [hs1_def, cpuPut_pc]; simp [cpuAdvance, hpc0]
  have hs1_mem : s1.mem = s0.mem := by rw [hs1_def, cpuPut_mem, cpuAdvance_mem]
  have hs1_placed : Placed isMin e.base s1 :=
    ⟨hplaced.1, hplaced.2.1, fun i hi => by rw [hs1_mem]; exact hplaced.2.2 i hi⟩
  have hs1_a0 : s1.reg 10#5 = addr a.store := by
    rw [hs1_def, cpuPut_reg]; simp [ha0]
  have hs1_a1 : s1.reg 11#5 = addr a.out := by
    rw [hs1_def, cpuPut_reg]; simp [ha1]
  have hs1_a2 : s1.reg 12#5 = BitVec.ofNat 64 (timeMs m a) := by
    rw [hs1_def, cpuPut_reg]
    simp only [show ¬((12#5 : Reg) = 0) by decide, ↓reduceIte, haddr_time]
    rw [show s0.mem = m from funext hadm.memory, read64Mem_eq_ofNat_u64At m (a.store + STORE_TIME_MS_OFFSET) hfit_time]
    rfl
  have hs1_reg_ne : ∀ r : Reg, r ≠ 12#5 → s1.reg r = s0.reg r := by
    intro r hr; rw [hs1_def, cpuPut_reg_ne _ _ _ _ hr]; rfl

  -- Step 1 (off 2): ld a6, 16(a0)
  obtain ⟨m2, hstep1, hboard2, hagree2_0⟩ :=
    step_02 e.canRead isMin m1 s1 e.base hagree1 hboard1 hs1_placed hImgRead hPad34 hPad35 hs1_pc
      (by rw [hs1_a0, ← ha0]; exact hwinG) (by rw [hs1_a0, ← ha0]; exact halG)
      (by rw [hs1_a0, ← ha0]; exact hmapG)
  obtain ⟨s2, hs2_eq⟩ : ∃ s2 : CPU, s2 = cpuStep s1 i02 := ⟨_, rfl⟩
  have hagree2 : StateAgrees e.canRead m2 s2 := hs2_eq ▸ hagree2_0
  have hs2_def : s2 = cpuPut (cpuAdvance s1 4) 16#5 (read64Mem s1.mem (s1.reg 10#5 + 16#64)) := by
    rw [hs2_eq, cpuStep_i02]
  have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 6 := by
    rw [hs2_def, cpuPut_pc]; simp [cpuAdvance, hs1_pc, BitVec.add_assoc]
  have hs2_mem : s2.mem = s0.mem := by rw [hs2_def, cpuPut_mem, cpuAdvance_mem, hs1_mem]
  have hs2_placed : Placed isMin e.base s2 :=
    ⟨hplaced.1, hplaced.2.1, fun i hi => by rw [hs2_mem]; exact hplaced.2.2 i hi⟩
  have hs2_a0 : s2.reg 10#5 = addr a.store := by
    rw [hs2_def, cpuPut_reg]; simp [hs1_a0]
  have hs2_a1 : s2.reg 11#5 = addr a.out := by
    rw [hs2_def, cpuPut_reg]; simp [hs1_a1]
  have hs2_a2 : s2.reg 12#5 = BitVec.ofNat 64 (timeMs m a) := by
    rw [hs2_def, cpuPut_reg]; simp [hs1_a2]
  have hs2_a6 : s2.reg 16#5 = BitVec.ofNat 64 (genesisTimeMs m a) := by
    rw [hs2_def, cpuPut_reg]
    simp only [show ¬((16#5 : Reg) = 0) by decide, ↓reduceIte, hs1_mem, hs1_a0, ← ha0, haddr_gen]
    rw [show s0.mem = m from funext hadm.memory, read64Mem_eq_ofNat_u64At m (a.store + STORE_GENESIS_TIME_MS_OFFSET) hfit_gen]
    rfl
  have hs2_reg_ne : ∀ r : Reg, r ≠ 16#5 → s2.reg r = s1.reg r := by
    intro r hr; rw [hs2_def, cpuPut_reg_ne _ _ _ _ hr]; rfl

  -- Step 2 (off 6): bltu a2, a6, +24
  obtain ⟨m3, hstep2, hboard3, hagree3_0⟩ :=
    step_06 e.canRead isMin m2 s2 e.base hagree2 hboard2 hs2_placed hImgRead hPad34 hPad35 hs2_pc
  obtain ⟨s3, hs3_eq⟩ : ∃ s3 : CPU, s3 = cpuStep s2 i06 := ⟨_, rfl⟩
  have hagree3 : StateAgrees e.canRead m3 s3 := hs3_eq ▸ hagree3_0
  have hs3_def : s3 =
      { s2 with pc := if (s2.reg 12#5).toNat < (s2.reg 16#5).toNat then s2.pc + 24#64 else (cpuAdvance s2 4).pc } := by
    rw [hs3_eq, cpuStep_i06]
  have hs3_mem : s3.mem = s0.mem := by rw [hs3_def]; exact hs2_mem
  have hs3_placed : Placed isMin e.base s3 :=
    ⟨hplaced.1, hplaced.2.1, fun i hi => by rw [hs3_mem]; exact hplaced.2.2 i hi⟩
  have hs3_reg : ∀ r, s3.reg r = s2.reg r := fun r => by rw [hs3_def]; rfl
  have hs3_a0 : s3.reg 10#5 = addr a.store := by rw [hs3_reg, hs2_a0]
  have hs3_a1 : s3.reg 11#5 = addr a.out := by rw [hs3_reg, hs2_a1]
  have hs3_a2 : s3.reg 12#5 = BitVec.ofNat 64 (timeMs m a) := by rw [hs3_reg, hs2_a2]
  have hs3_a6 : s3.reg 16#5 = BitVec.ofNat 64 (genesisTimeMs m a) := by rw [hs3_reg, hs2_a6]
  have hcond_eq : (s2.reg 12#5).toNat < (s2.reg 16#5).toNat ↔ timeMs m a < genesisTimeMs m a := by
    rw [hs2_a2, hs2_a6, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (timeMs_lt m a), Nat.mod_eq_of_lt (genesisTimeMs_lt m a)]

  have hacc0 : dataAccessesAt s0 i00 = [⟨false, addr (a.store + STORE_TIME_MS_OFFSET), 8⟩] := by
    simp [dataAccessesAt, haddr_time]
  have hacc1 : dataAccessesAt s1 i02 = [⟨false, addr (a.store + STORE_GENESIS_TIME_MS_OFFSET), 8⟩] := by
    simp [dataAccessesAt, hs1_a0, ← ha0, haddr_gen]
  have hacc2 : dataAccessesAt s2 i06 = [] := rfl

  have hread_time_mem : ∀ p ∈ ({ write := false, address := addr (a.store + STORE_TIME_MS_OFFSET), bytes := 8 } : DataAccess).addresses,
      spec.readable m a p := by
    intro p hp
    simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
    obtain ⟨j, hj, rfl⟩ := hp
    rw [addr_add_nat _ j (by omega)]
    dsimp only [spec, GetCurrentStoreEpoch.spec, readable, Within, addr, Lantern.Reference.addr]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  have hread_gen_mem : ∀ p ∈ ({ write := false, address := addr (a.store + STORE_GENESIS_TIME_MS_OFFSET), bytes := 8 } : DataAccess).addresses,
      spec.readable m a p := by
    intro p hp
    simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
    obtain ⟨j, hj, rfl⟩ := hp
    rw [addr_add_nat _ j (by omega)]
    dsimp only [spec, GetCurrentStoreEpoch.spec, readable, Within, addr, Lantern.Reference.addr]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  have hread_dur_mem : ∀ p ∈ ({ write := false, address := addr (a.store + STORE_SLOT_DURATION_MS_OFFSET), bytes := 8 } : DataAccess).addresses,
      spec.readable m a p := by
    intro p hp
    simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
    obtain ⟨j, hj, rfl⟩ := hp
    rw [addr_add_nat _ j (by omega)]
    dsimp only [spec, GetCurrentStoreEpoch.spec, readable, Within, addr, Lantern.Reference.addr]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega

  cases noUnderflow
  · -- Underflow path (`timeMs < genesisTimeMs`, branch taken -> +0x1e, 5 steps)
    have hlt : timeMs m a < genesisTimeMs m a := by simpa using hbranch
    have hlt_s2 : (s2.reg 12#5).toNat < (s2.reg 16#5).toNat := hcond_eq.mpr hlt
    have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 30 := by
      rw [hs3_def]; simp only [hlt_s2, ↓reduceIte, hs2_pc, BitVec.add_assoc]
      exact congrArg (e.base + ·) (by decide)

    -- Step 3 (off 30): c.li a0, 4
    obtain ⟨m4, hstep3, hboard4, hagree4_0⟩ :=
      step_1e e.canRead isMin m3 s3 e.base hagree3 hboard3 hs3_placed hImgRead hPad34 hPad35 hs3_pc
    obtain ⟨s4, hs4_eq⟩ : ∃ s4 : CPU, s4 = cpuStep s3 i1e := ⟨_, rfl⟩
    have hagree4 : StateAgrees e.canRead m4 s4 := hs4_eq ▸ hagree4_0
    have hs4_def : s4 = cpuPut (cpuAdvance s3 2) 10#5 4#64 := by rw [hs4_eq, cpuStep_i1e]
    have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 32 := by
      rw [hs4_def, cpuPut_pc]; simp [cpuAdvance, hs3_pc, BitVec.add_assoc]
    have hs4_mem : s4.mem = s0.mem := by rw [hs4_def, cpuPut_mem, cpuAdvance_mem, hs3_mem]
    have hs4_placed : Placed isMin e.base s4 :=
      ⟨hplaced.1, hplaced.2.1, fun i hi => by rw [hs4_mem]; exact hplaced.2.2 i hi⟩
    have hs4_a0 : s4.reg 10#5 = 4#64 := by
      rw [hs4_def, cpuPut_reg]
      simp only [show ¬((10#5 : Reg) = 0) by decide, ↓reduceIte]
    have hs4_reg_ne : ∀ r : Reg, r ≠ 10#5 → s4.reg r = s3.reg r := by
      intro r hr; rw [hs4_def, cpuPut_reg_ne _ _ _ _ hr]; rfl

    have hreg_kept : ∀ r : Nat, r ∈ lp64dPreservedRegs →
        s4.reg (BitVec.ofNat 5 r) = s0.reg (BitVec.ofNat 5 r) := by
      intro r hr
      have hne10 : BitVec.ofNat 5 r ≠ 10#5 := by
        simp [lp64dPreservedRegs] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have hne12 : BitVec.ofNat 5 r ≠ 12#5 := by
        simp [lp64dPreservedRegs] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have hne16 : BitVec.ofNat 5 r ≠ 16#5 := by
        simp [lp64dPreservedRegs] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [hs4_reg_ne _ hne10, hs3_reg, hs2_reg_ne _ hne16, hs1_reg_ne _ hne12]
    have hs4_ra_eq : s4.reg 1#5 = s0.reg 1#5 := by
      rw [hs4_reg_ne 1#5 (by decide), hs3_reg, hs2_reg_ne 1#5 (by decide), hs1_reg_ne 1#5 (by decide)]
    have hs4_ra : (s4.reg 1#5).toNat % 2 = 0 := by rw [hs4_ra_eq]; exact hra

    -- Step 4 (off 32): c.jr ra
    obtain ⟨m5, hstep4, _hboard5, hagree5_0⟩ :=
      step_ret e.canRead isMin m4 s4 e.base 32 (Or.inr rfl) hagree4 hboard4 hs4_placed hImgRead hPad34 hPad35
        hs4_pc hs4_ra
    obtain ⟨fCpu, hfCpu_eq⟩ : ∃ fCpu : CPU, fCpu = cpuStep s4 i1c := ⟨_, rfl⟩
    have hagree5 : StateAgrees e.canRead m5 fCpu := hfCpu_eq ▸ hagree5_0
    have hfCpu_def : fCpu = { s4 with pc := s4.reg 1#5 } := by rw [hfCpu_eq, cpuStep_i1c]
    let evs : List Contract.Event :=
      [⟨s0.pc, s0.reg 2#5, dataAccessesAt s0 i00, none⟩,
       ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 i02, none⟩,
       ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 i06, none⟩,
       ⟨s3.pc, s3.reg 2#5, dataAccessesAt s3 i1e, none⟩,
       ⟨s4.pc, s4.reg 2#5, dataAccessesAt s4 i1c, none⟩]
    have hwalk : SailWalk e.canRead e.sail e.cpu m5 fCpu evs :=
      .step rfl hstep0 hs1_eq hagree1
        (.step rfl hstep1 hs2_eq hagree2
          (.step rfl hstep2 hs3_eq hagree3
            (.step rfl hstep3 hs4_eq hagree4
              (.last rfl hstep4 hfCpu_eq hagree5))))
    have hacc : evs.flatMap Contract.Event.accesses =
        [⟨false, addr (a.store + STORE_TIME_MS_OFFSET), 8⟩,
         ⟨false, addr (a.store + STORE_GENESIS_TIME_MS_OFFSET), 8⟩] := by
      dsimp only [evs]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [hacc0, hacc1, hacc2]
      simp [dataAccessesAt]
    have hcalls : Contract.calls e evs = [] := rfl
    have hstk : Contract.stackUse e evs = 0 := by
      have hsp1 : s1.reg 2#5 = s0.reg 2#5 := hs1_reg_ne 2#5 (by decide)
      have hsp2 : s2.reg 2#5 = s0.reg 2#5 := by rw [hs2_reg_ne 2#5 (by decide), hsp1]
      have hsp3 : s3.reg 2#5 = s0.reg 2#5 := by rw [hs3_reg, hsp2]
      have hsp4 : s4.reg 2#5 = s0.reg 2#5 := by rw [hs4_reg_ne 2#5 (by decide), hsp3]
      have hsub : e.cpu.reg 2 - e.cpu.reg 2#5 = 0#64 := BitVec.sub_self _
      simp only [Contract.stackUse, evs, hsp1, hsp2, hsp3, hsp4, s0, List.map_cons, List.map_nil,
        hsub, BitVec.toNat_ofNat, List.foldl_cons, List.foldl_nil]; rfl
    have hstatus : (fCpu.reg 10).toNat = Status.INVALID_OVERFLOW := by
      rw [hfCpu_def]; change (s4.reg 10#5).toNat = 4; rw [hs4_a0]; rfl
    have hmem_f : ∀ p, fCpu.mem p = m p := fun p => by
      rw [hfCpu_def]; dsimp only; rw [hs4_mem]; exact hadm.memory p
    refine ⟨m5, fCpu, evs, hwalk, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact hacc
    · simp only [Bool.false_eq_true, ↓reduceIte, Contract.project, hstatus]
    · simp only [Contract.project, hcalls]
    · simp only [Contract.project, hstk]
    · simp only [Bool.false_eq_true, ↓reduceIte, evs]; rfl
    · intro habs; cases habs
    · intro _; exact hmem_f
    · intro p hp
      obtain ⟨acc, hmem, _, hp_acc⟩ := mem_dataBytes_iff e false evs p hp
      rw [hacc] at hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · exact hread_time_mem p hp_acc
      · exact hread_gen_mem p hp_acc
    · intro p hp
      obtain ⟨acc, hmem, hwr, _⟩ := mem_dataBytes_iff e true evs p hp
      rw [hacc] at hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl <;> cases hwr
    · refine ⟨?_, fun r hr => ?_⟩
      · rw [hfCpu_def]; exact hs4_ra_eq
      · rw [hfCpu_def]; exact hreg_kept r hr

  · -- Success path (`genesisTimeMs ≤ timeMs`, branch not taken, 10 steps)
    have hle : genesisTimeMs m a ≤ timeMs m a := by simpa using hbranch
    have hnot_lt : ¬((s2.reg 12#5).toNat < (s2.reg 16#5).toNat) := by
      rw [hcond_eq]; omega
    have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 10 := by
      rw [hs3_def]; simp only [hnot_lt, ↓reduceIte, cpuAdvance, hs2_pc, BitVec.add_assoc]
      exact congrArg (e.base + ·) (by decide)

    -- Step 3 (off 10): sub a2, a2, a6
    obtain ⟨m4, hstep3, hboard4, hagree4_0⟩ :=
      step_0a e.canRead isMin m3 s3 e.base hagree3 hboard3 hs3_placed hImgRead hPad34 hPad35 hs3_pc
    obtain ⟨s4, hs4_eq⟩ : ∃ s4 : CPU, s4 = cpuStep s3 i0a := ⟨_, rfl⟩
    have hagree4 : StateAgrees e.canRead m4 s4 := hs4_eq ▸ hagree4_0
    have hs4_def : s4 = cpuPut (cpuAdvance s3 4) 12#5 (s3.reg 12#5 - s3.reg 16#5) := by
      rw [hs4_eq, cpuStep_i0a]
    have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 14 := by
      rw [hs4_def, cpuPut_pc]; simp [cpuAdvance, hs3_pc, BitVec.add_assoc]
    have hs4_mem : s4.mem = s0.mem := by rw [hs4_def, cpuPut_mem, cpuAdvance_mem, hs3_mem]
    have hs4_placed : Placed isMin e.base s4 :=
      ⟨hplaced.1, hplaced.2.1, fun i hi => by rw [hs4_mem]; exact hplaced.2.2 i hi⟩
    have hs4_a0 : s4.reg 10#5 = addr a.store := by rw [hs4_def, cpuPut_reg]; simp [hs3_a0]
    have hs4_a1 : s4.reg 11#5 = addr a.out := by rw [hs4_def, cpuPut_reg]; simp [hs3_a1]
    have hs4_a2 : s4.reg 12#5 = BitVec.ofNat 64 (timeMs m a) - BitVec.ofNat 64 (genesisTimeMs m a) := by
      rw [hs4_def, cpuPut_reg]
      simp only [show ¬((12#5 : Reg) = 0) by decide, ↓reduceIte, hs3_a2, hs3_a6]
    have hs4_a2_toNat : (s4.reg 12#5).toNat = timeMs m a - genesisTimeMs m a := by
      rw [hs4_a2, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (timeMs_lt m a), Nat.mod_eq_of_lt (genesisTimeMs_lt m a)]
      have ht := timeMs_lt m a
      rw [show 2 ^ 64 - genesisTimeMs m a + timeMs m a = (timeMs m a - genesisTimeMs m a) + 2 ^ 64 by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hs4_reg_ne : ∀ r : Reg, r ≠ 12#5 → s4.reg r = s3.reg r := by
      intro r hr; rw [hs4_def, cpuPut_reg_ne _ _ _ _ hr]; rfl

    -- Step 4 (off 14): ld a6, 416(a0)
    obtain ⟨m5, hstep4, hboard5, hagree5_0⟩ :=
      step_0e e.canRead isMin m4 s4 e.base hagree4 hboard4 hs4_placed hImgRead hPad34 hPad35 hs4_pc
        (by rw [hs4_a0, ← ha0]; exact hwinSD) (by rw [hs4_a0, ← ha0]; exact halSD)
        (by rw [hs4_a0, ← ha0]; exact hmapSD)
    obtain ⟨s5, hs5_eq⟩ : ∃ s5 : CPU, s5 = cpuStep s4 i0e := ⟨_, rfl⟩
    have hagree5 : StateAgrees e.canRead m5 s5 := hs5_eq ▸ hagree5_0
    have hs5_def : s5 = cpuPut (cpuAdvance s4 4) 16#5 (read64Mem s4.mem (s4.reg 10#5 + 416#64)) := by
      rw [hs5_eq, cpuStep_i0e]
    have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 18 := by
      rw [hs5_def, cpuPut_pc]; simp [cpuAdvance, hs4_pc, BitVec.add_assoc]
    have hs5_mem : s5.mem = s0.mem := by rw [hs5_def, cpuPut_mem, cpuAdvance_mem, hs4_mem]
    have hs5_placed : Placed isMin e.base s5 :=
      ⟨hplaced.1, hplaced.2.1, fun i hi => by rw [hs5_mem]; exact hplaced.2.2 i hi⟩
    have hs5_a1 : s5.reg 11#5 = addr a.out := by rw [hs5_def, cpuPut_reg]; simp [hs4_a1]
    have hs5_a2 : s5.reg 12#5 = BitVec.ofNat 64 (timeMs m a) - BitVec.ofNat 64 (genesisTimeMs m a) := by
      rw [hs5_def, cpuPut_reg]; simp [hs4_a2]
    have hs5_a2_toNat : (s5.reg 12#5).toNat = timeMs m a - genesisTimeMs m a := by
      rw [hs5_a2, ← hs4_a2, hs4_a2_toNat]
    have hs5_a6 : s5.reg 16#5 = BitVec.ofNat 64 (slotDurationMs m a) := by
      rw [hs5_def, cpuPut_reg]
      simp only [show ¬((16#5 : Reg) = 0) by decide, ↓reduceIte, hs4_mem, hs4_a0, ← ha0, haddr_dur]
      rw [show s0.mem = m from funext hadm.memory, read64Mem_eq_ofNat_u64At m (a.store + STORE_SLOT_DURATION_MS_OFFSET) hfit_dur]
      rfl
    have hs5_a6_nz : s5.reg 16#5 ≠ 0#64 := by
      rw [hs5_a6]
      intro h0
      have htn := congrArg BitVec.toNat h0
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (slotDurationMs_lt m a)] at htn
      exact absurd htn (Nat.ne_of_gt hdur_nz)
    have hs5_reg_ne : ∀ r : Reg, r ≠ 16#5 → s5.reg r = s4.reg r := by
      intro r hr; rw [hs5_def, cpuPut_reg_ne _ _ _ _ hr]; rfl

    -- Step 5 (off 18): divu a2, a2, a6
    obtain ⟨m6, hstep5, hboard6, hagree6_0⟩ :=
      step_12 e.canRead isMin m5 s5 e.base hagree5 hboard5 hs5_placed hImgRead hPad34 hPad35 hs5_pc hs5_a6_nz
    obtain ⟨s6, hs6_eq⟩ : ∃ s6 : CPU, s6 = cpuStep s5 i12 := ⟨_, rfl⟩
    have hagree6 : StateAgrees e.canRead m6 s6 := hs6_eq ▸ hagree6_0
    have hs6_def : s6 = cpuPut (cpuAdvance s5 4) 12#5
        (BitVec.ofNat 64 ((s5.reg 12#5).toNat / (s5.reg 16#5).toNat)) := by
      rw [hs6_eq, cpuStep_i12]; simp [hs5_a6_nz]
    have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 22 := by
      rw [hs6_def, cpuPut_pc]; simp [cpuAdvance, hs5_pc, BitVec.add_assoc]
    have hs6_mem : s6.mem = s0.mem := by rw [hs6_def, cpuPut_mem, cpuAdvance_mem, hs5_mem]
    have hs6_placed : Placed isMin e.base s6 :=
      ⟨hplaced.1, hplaced.2.1, fun i hi => by rw [hs6_mem]; exact hplaced.2.2 i hi⟩
    have hs6_a1 : s6.reg 11#5 = addr a.out := by rw [hs6_def, cpuPut_reg]; simp [hs5_a1]
    have hs6_a2 : s6.reg 12#5 = BitVec.ofNat 64 ((timeMs m a - genesisTimeMs m a) / slotDurationMs m a) := by
      rw [hs6_def, cpuPut_reg]
      simp only [show ¬((12#5 : Reg) = 0) by decide, ↓reduceIte, hs5_a2_toNat, hs5_a6,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (slotDurationMs_lt m a)]
    have hs6_reg_ne : ∀ r : Reg, r ≠ 12#5 → s6.reg r = s5.reg r := by
      intro r hr; rw [hs6_def, cpuPut_reg_ne _ _ _ _ hr]; rfl

    -- Step 6 (off 22): c.srli a2, log2SlotsPerEpoch a.preset
    obtain ⟨m7, hstep6, hboard7, hagree7_0⟩ :=
      step_16 e.canRead isMin m6 s6 e.base hagree6 hboard6 hs6_placed hImgRead hPad34 hPad35 hs6_pc
    obtain ⟨s7, hs7_eq⟩ : ∃ s7 : CPU, s7 = cpuStep s6 (i16 isMin) := ⟨_, rfl⟩
    have hagree7 : StateAgrees e.canRead m7 s7 := hs7_eq ▸ hagree7_0
    have hsh_eq : (if isMin = true then 3 else 5) = log2SlotsPerEpoch a.preset := by
      cases hp : a.preset <;> simp [isMin, hp, log2SlotsPerEpoch]
    have hs7_def : s7 = cpuPut (cpuAdvance s6 2) 12#5 (s6.reg 12#5 >>> log2SlotsPerEpoch a.preset) := by
      rw [hs7_eq, cpuStep_i16, hsh_eq]
    have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 24 := by
      rw [hs7_def, cpuPut_pc]; simp [cpuAdvance, hs6_pc, BitVec.add_assoc]
    have hs7_mem : s7.mem = s0.mem := by rw [hs7_def, cpuPut_mem, cpuAdvance_mem, hs6_mem]
    have hs7_placed : Placed isMin e.base s7 :=
      ⟨hplaced.1, hplaced.2.1, fun i hi => by rw [hs7_mem]; exact hplaced.2.2 i hi⟩
    have hs7_a1 : s7.reg 11#5 = addr a.out := by rw [hs7_def, cpuPut_reg]; simp [hs6_a1]
    have hs7_a2 : s7.reg 12#5 = BitVec.ofNat 64 (((timeMs m a - genesisTimeMs m a) / slotDurationMs m a) >>> log2SlotsPerEpoch a.preset) := by
      rw [hs7_def, cpuPut_reg]
      simp only [show ¬((12#5 : Reg) = 0) by decide, ↓reduceIte, hs6_a2]
      apply BitVec.eq_of_toNat_eq
      have hdiv_lt : (timeMs m a - genesisTimeMs m a) / slotDurationMs m a < 2 ^ 64 :=
        Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by have := timeMs_lt m a; omega)
      rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hdiv_lt, Nat.mod_eq_of_lt (epochVal_lt m a)]
    have hs7_reg_ne : ∀ r : Reg, r ≠ 12#5 → s7.reg r = s6.reg r := by
      intro r hr; rw [hs7_def, cpuPut_reg_ne _ _ _ _ hr]; rfl

    -- Step 7 (off 24): c.sd a2, 0(a1)
    obtain ⟨m8, hstep7, hboard8, hagree8_0⟩ :=
      step_18 e.canRead isMin m7 s7 e.base hagree7 hboard7 hs7_placed hImgRead hPad34 hPad35 hs7_pc
        (by rw [hs7_a1]; exact hwinO) (by rw [hs7_a1]; exact halO)
    obtain ⟨s8, hs8_eq⟩ : ∃ s8 : CPU, s8 = cpuStep s7 i18 := ⟨_, rfl⟩
    have hagree8 : StateAgrees e.canRead m8 s8 := hs8_eq ▸ hagree8_0
    have hs8_def : s8 = { cpuAdvance s7 2 with mem := store64Mem s7.mem (s7.reg 11#5) (s7.reg 12#5) } := by
      rw [hs8_eq, cpuStep_i18]
    have hs8_pc : s8.pc = e.base + BitVec.ofNat 64 26 := by
      rw [hs8_def]; simp [cpuAdvance, hs7_pc, BitVec.add_assoc]
    have hs8_mem : s8.mem = store64Mem s0.mem (addr a.out) (BitVec.ofNat 64 (((timeMs m a - genesisTimeMs m a) / slotDurationMs m a) >>> log2SlotsPerEpoch a.preset)) := by
      rw [hs8_def]; dsimp only; rw [hs7_mem, hs7_a1, hs7_a2]
    have hs8_placed : Placed isMin e.base s8 := by
      refine ⟨hplaced.1, hplaced.2.1, fun i hi => ?_⟩
      rw [hs8_mem]
      have hnw : ¬Within a.out 8 (e.base + BitVec.ofNat 64 i) := by
        intro hw
        apply hadm.dataApart _ hw
        dsimp only [image, Within]
        rw [htb]
        have hnw_b := hplaced.1.noWrap
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)]
        omega
      rw [store64Mem_outside s0.mem a.out _ hfit_o _ hnw]
      exact hplaced.2.2 i hi
    have hs8_reg : ∀ r, s8.reg r = s7.reg r := fun r => by rw [hs8_def]; rfl

    -- Step 8 (off 26): c.li a0, 0
    obtain ⟨m9, hstep8, hboard9, hagree9_0⟩ :=
      step_1a e.canRead isMin m8 s8 e.base hagree8 hboard8 hs8_placed hImgRead hPad34 hPad35 hs8_pc
    obtain ⟨s9, hs9_eq⟩ : ∃ s9 : CPU, s9 = cpuStep s8 i1a := ⟨_, rfl⟩
    have hagree9 : StateAgrees e.canRead m9 s9 := hs9_eq ▸ hagree9_0
    have hs9_def : s9 = cpuPut (cpuAdvance s8 2) 10#5 0#64 := by rw [hs9_eq, cpuStep_i1a]
    have hs9_pc : s9.pc = e.base + BitVec.ofNat 64 28 := by
      rw [hs9_def, cpuPut_pc]; simp [cpuAdvance, hs8_pc, BitVec.add_assoc]
    have hs9_mem : s9.mem = s8.mem := by rw [hs9_def, cpuPut_mem, cpuAdvance_mem]
    have hs9_placed : Placed isMin e.base s9 :=
      ⟨hplaced.1, hplaced.2.1, fun i hi => by rw [hs9_mem]; exact hs8_placed.2.2 i hi⟩
    have hs9_a0 : s9.reg 10#5 = 0#64 := by
      rw [hs9_def, cpuPut_reg]
      simp only [show ¬((10#5 : Reg) = 0) by decide, ↓reduceIte]
    have hs9_reg_ne : ∀ r : Reg, r ≠ 10#5 → s9.reg r = s8.reg r := by
      intro r hr; rw [hs9_def, cpuPut_reg_ne _ _ _ _ hr]; rfl

    have hreg_kept : ∀ r : Nat, r ∈ lp64dPreservedRegs →
        s9.reg (BitVec.ofNat 5 r) = s0.reg (BitVec.ofNat 5 r) := by
      intro r hr
      have hne10 : BitVec.ofNat 5 r ≠ 10#5 := by
        simp [lp64dPreservedRegs] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have hne12 : BitVec.ofNat 5 r ≠ 12#5 := by
        simp [lp64dPreservedRegs] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have hne16 : BitVec.ofNat 5 r ≠ 16#5 := by
        simp [lp64dPreservedRegs] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [hs9_reg_ne _ hne10, hs8_reg, hs7_reg_ne _ hne12, hs6_reg_ne _ hne12,
        hs5_reg_ne _ hne16, hs4_reg_ne _ hne12, hs3_reg, hs2_reg_ne _ hne16, hs1_reg_ne _ hne12]
    have hs9_ra_eq : s9.reg 1#5 = s0.reg 1#5 := by
      rw [hs9_reg_ne 1#5 (by decide), hs8_reg, hs7_reg_ne 1#5 (by decide), hs6_reg_ne 1#5 (by decide),
        hs5_reg_ne 1#5 (by decide), hs4_reg_ne 1#5 (by decide), hs3_reg, hs2_reg_ne 1#5 (by decide), hs1_reg_ne 1#5 (by decide)]
    have hs9_ra : (s9.reg 1#5).toNat % 2 = 0 := by rw [hs9_ra_eq]; exact hra

    -- Step 9 (off 28): c.jr ra
    obtain ⟨m10, hstep9, _hboard10, hagree10_0⟩ :=
      step_ret e.canRead isMin m9 s9 e.base 28 (Or.inl rfl) hagree9 hboard9 hs9_placed hImgRead hPad34 hPad35
        hs9_pc hs9_ra
    obtain ⟨fCpu, hfCpu_eq⟩ : ∃ fCpu : CPU, fCpu = cpuStep s9 i1c := ⟨_, rfl⟩
    have hagree10 : StateAgrees e.canRead m10 fCpu := hfCpu_eq ▸ hagree10_0
    have hfCpu_def : fCpu = { s9 with pc := s9.reg 1#5 } := by rw [hfCpu_eq, cpuStep_i1c]
    let evs : List Contract.Event :=
      [⟨s0.pc, s0.reg 2#5, dataAccessesAt s0 i00, none⟩,
       ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 i02, none⟩,
       ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 i06, none⟩,
       ⟨s3.pc, s3.reg 2#5, dataAccessesAt s3 i0a, none⟩,
       ⟨s4.pc, s4.reg 2#5, dataAccessesAt s4 i0e, none⟩,
       ⟨s5.pc, s5.reg 2#5, dataAccessesAt s5 i12, none⟩,
       ⟨s6.pc, s6.reg 2#5, dataAccessesAt s6 (i16 isMin), none⟩,
       ⟨s7.pc, s7.reg 2#5, dataAccessesAt s7 i18, none⟩,
       ⟨s8.pc, s8.reg 2#5, dataAccessesAt s8 i1a, none⟩,
       ⟨s9.pc, s9.reg 2#5, dataAccessesAt s9 i1c, none⟩]
    have hwalk : SailWalk e.canRead e.sail e.cpu m10 fCpu evs :=
      .step rfl hstep0 hs1_eq hagree1
        (.step rfl hstep1 hs2_eq hagree2
          (.step rfl hstep2 hs3_eq hagree3
            (.step rfl hstep3 hs4_eq hagree4
              (.step rfl hstep4 hs5_eq hagree5
                (.step rfl hstep5 hs6_eq hagree6
                  (.step (by cases isMin <;> simp [instRet]) hstep6 hs7_eq hagree7
                    (.step rfl hstep7 hs8_eq hagree8
                      (.step rfl hstep8 hs9_eq hagree9
                        (.last rfl hstep9 hfCpu_eq hagree10)))))))))
    have hacc : evs.flatMap Contract.Event.accesses =
        [⟨false, addr (a.store + STORE_TIME_MS_OFFSET), 8⟩,
         ⟨false, addr (a.store + STORE_GENESIS_TIME_MS_OFFSET), 8⟩,
         ⟨false, addr (a.store + STORE_SLOT_DURATION_MS_OFFSET), 8⟩,
         ⟨true, addr a.out, 8⟩] := by
      have hacc4 : dataAccessesAt s4 i0e = [⟨false, addr (a.store + STORE_SLOT_DURATION_MS_OFFSET), 8⟩] := by
        simp [dataAccessesAt, hs4_a0, ← ha0, haddr_dur]
      have hacc7 : dataAccessesAt s7 i18 = [⟨true, addr a.out, 8⟩] := by
        simp [dataAccessesAt, hs7_a1]
      dsimp only [evs]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [hacc0, hacc1, hacc2, hacc4, hacc7]
      cases isMin <;> simp [dataAccessesAt]
    have hcalls : Contract.calls e evs = [] := rfl
    have hstk : Contract.stackUse e evs = 0 := by
      have hsp1 : s1.reg 2#5 = s0.reg 2#5 := hs1_reg_ne 2#5 (by decide)
      have hsp2 : s2.reg 2#5 = s0.reg 2#5 := by rw [hs2_reg_ne 2#5 (by decide), hsp1]
      have hsp3 : s3.reg 2#5 = s0.reg 2#5 := by rw [hs3_reg, hsp2]
      have hsp4 : s4.reg 2#5 = s0.reg 2#5 := by rw [hs4_reg_ne 2#5 (by decide), hsp3]
      have hsp5 : s5.reg 2#5 = s0.reg 2#5 := by rw [hs5_reg_ne 2#5 (by decide), hsp4]
      have hsp6 : s6.reg 2#5 = s0.reg 2#5 := by rw [hs6_reg_ne 2#5 (by decide), hsp5]
      have hsp7 : s7.reg 2#5 = s0.reg 2#5 := by rw [hs7_reg_ne 2#5 (by decide), hsp6]
      have hsp8 : s8.reg 2#5 = s0.reg 2#5 := by rw [hs8_reg, hsp7]
      have hsp9 : s9.reg 2#5 = s0.reg 2#5 := by rw [hs9_reg_ne 2#5 (by decide), hsp8]
      have hsub : e.cpu.reg 2 - e.cpu.reg 2#5 = 0#64 := BitVec.sub_self _
      simp only [Contract.stackUse, evs, hsp1, hsp2, hsp3, hsp4, hsp5, hsp6, hsp7, hsp8, hsp9,
        s0, List.map_cons, List.map_nil, hsub, BitVec.toNat_ofNat, List.foldl_cons, List.foldl_nil]; rfl
    have hstatus : (fCpu.reg 10).toNat = Status.OK := by
      rw [hfCpu_def]; change (s9.reg 10#5).toNat = 0; rw [hs9_a0]; rfl
    have hmem_f : fCpu.mem = store64Mem s0.mem (addr a.out)
        (BitVec.ofNat 64 (((timeMs m a - genesisTimeMs m a) / slotDurationMs m a) >>> log2SlotsPerEpoch a.preset)) := by
      rw [hfCpu_def]; dsimp only; rw [hs9_mem, hs8_mem]
    refine ⟨m10, fCpu, evs, hwalk, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [↓reduceIte]; exact hacc
    · simp only [↓reduceIte, Contract.project, hstatus]
    · simp only [Contract.project, hcalls]
    · simp only [Contract.project, hstk]
    · simp only [↓reduceIte, evs]; rfl
    · intro _
      refine ⟨⟨epochVal_lt m a, ?_⟩, ?_⟩
      · change u64At fCpu.mem a.out = _
        rw [hmem_f, u64At_store64Mem s0.mem a.out _ hfit_o, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (epochVal_lt m a)]
      · intro p hnw
        rw [hmem_f, store64Mem_outside s0.mem a.out _ hfit_o p hnw]
        exact hadm.memory p
    · intro habs; cases habs
    · intro p hp
      obtain ⟨acc, hmem, hwr, hp_acc⟩ := mem_dataBytes_iff e false evs p hp
      rw [hacc] at hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl
      · exact hread_time_mem p hp_acc
      · exact hread_gen_mem p hp_acc
      · exact hread_dur_mem p hp_acc
      · cases hwr
    · intro p hp
      obtain ⟨acc, hmem, hwr, hp_acc⟩ := mem_dataBytes_iff e true evs p hp
      rw [hacc] at hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl
      · cases hwr
      · cases hwr
      · cases hwr
      · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
        obtain ⟨j, hj, rfl⟩ := hp_acc
        rw [addr_add_nat a.out j (by unfold Fits at hfit_o; omega)]
        dsimp only [spec, GetCurrentStoreEpoch.spec, writable, Within, addr, Lantern.Reference.addr]
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit_o; omega)]
        omega
    · refine ⟨?_, fun r hr => ?_⟩
      · rw [hfCpu_def]; exact hs9_ra_eq
      · rw [hfCpu_def]; exact hreg_kept r hr

theorem equal : spec.Equal .riscv64 stepBound machine := by
  intro e m a hent ⟨⟨hfix, hadm⟩, hpm⟩
  have hdur_nz := hent.2.2.2.2.2
  have hExecEq : e.execRun = SailWalk e.canRead := by
    obtain ⟨_, _, him⟩ := hfix
    exact him.2.2.2.2.2.2.2
  by_cases hle : genesisTimeMs m a ≤ timeMs m a
  · obtain ⟨fSail, fCpu, evs, hwalk, _, hstatus, hcalls, hstk, hlen, hok, _, hreads, hwrites, hret⟩ :=
      eval_fn e m a true hle hent hpm hadm
    obtain ⟨hholds, hunch⟩ := hok rfl
    have hguar : spec.Guarantees .riscv64 stepBound (machine.stack e) m a (project e fCpu evs) :=
      { result := by
          dsimp only [spec, GetCurrentStoreEpoch.spec]
          rw [hstatus, result_ok hle hdur_nz]
          exact ⟨rfl, hholds⟩
        writes := fun p hp => Or.inl (hwrites p hp)
        reads := fun p hp => Or.inl (hreads p hp)
        unchanged := fun p hnw _ _ => hunch p (by dsimp only [spec, GetCurrentStoreEpoch.spec, writable] at hnw; exact hnw)
        rollback := fun _ p hs => False.elim hs
        noFailedEffects := fun _ => rfl
        calls := fun c hc => by rw [hcalls] at hc; cases hc
        stack := by rw [hstk]; simp only [spec, GetCurrentStoreEpoch.spec]; decide
        steps := by change evs.length ≤ stepBound m a; rw [hlen]; dsimp only [stepBound]; decide
        effects := rfl }
    refine ⟨⟨⟨fSail, fCpu⟩, project e fCpu evs, evs, ?_, rfl⟩, ?_⟩
    · rw [hExecEq]; exact hwalk
    · intro f' run' ⟨evs', hw', hproj⟩
      rw [hExecEq] at hw'
      rcases f' with ⟨fSail', fCpu'⟩
      obtain ⟨rfl, hcpu, rfl⟩ := SailWalk.unique hwalk hw'
      dsimp only at hcpu
      rw [hproj]
      exact ⟨by simpa [hcpu] using hguar, by simpa [machine, Contract.machine, hcpu] using hret⟩
  · have hlt : timeMs m a < genesisTimeMs m a := by omega
    obtain ⟨fSail, fCpu, evs, hwalk, _, hstatus, hcalls, hstk, hlen, _, hfail, hreads, hwrites, hret⟩ :=
      eval_fn e m a false hlt hent hpm hadm
    have hunch := hfail rfl
    have hguar : spec.Guarantees .riscv64 stepBound (machine.stack e) m a (project e fCpu evs) :=
      { result := by
          dsimp only [spec, GetCurrentStoreEpoch.spec]
          rw [hstatus, result_underflow hlt]
          rfl
        writes := fun p hp => Or.inl (hwrites p hp)
        reads := fun p hp => Or.inl (hreads p hp)
        unchanged := fun p _ _ _ => hunch p
        rollback := fun _ p hs => False.elim hs
        noFailedEffects := fun _ => rfl
        calls := fun c hc => by rw [hcalls] at hc; cases hc
        stack := by rw [hstk]; simp only [spec, GetCurrentStoreEpoch.spec]; decide
        steps := by change evs.length ≤ stepBound m a; rw [hlen]; dsimp only [stepBound]; decide
        effects := rfl }
    refine ⟨⟨⟨fSail, fCpu⟩, project e fCpu evs, evs, ?_, rfl⟩, ?_⟩
    · rw [hExecEq]; exact hwalk
    · intro f' run' ⟨evs', hw', hproj⟩
      rw [hExecEq] at hw'
      rcases f' with ⟨fSail', fCpu'⟩
      obtain ⟨rfl, hcpu, rfl⟩ := SailWalk.unique hwalk hw'
      dsimp only at hcpu
      rw [hproj]
      exact ⟨by simpa [hcpu] using hguar, by simpa [machine, Contract.machine, hcpu] using hret⟩

private theorem dataBytes_eq_of_accesses (e₁ e₂ : Env) (b : Bool) (evs₁ evs₂ : List Contract.Event)
    (hacc : evs₁.flatMap Contract.Event.accesses = evs₂.flatMap Contract.Event.accesses)
    (hbase : e₁.base = e₂.base) (htb : e₁.textBytes = e₂.textBytes)
    (hsb : e₁.bound = e₂.bound) (hsp : e₁.cpu.reg 2 = e₂.cpu.reg 2) :
    Contract.dataBytes e₁ b evs₁ = Contract.dataBytes e₂ b evs₂ := by
  have hstk : ∀ p, stack e₁ p ↔ stack e₂ p := fun p => by
    simp only [stack, hsb, hsp]
  have himg : ∀ p, image e₁ p ↔ image e₂ p := fun p => by
    simp only [image, hbase, htb]
  unfold Contract.dataBytes
  rw [hacc]
  refine congrArg (List.filter · _) (funext fun p => ?_)
  have hs : decide (stack e₁ p) = decide (stack e₂ p) := decide_eq_decide.mpr (hstk p)
  have hi : decide (image e₁ p) = decide (image e₂ p) := decide_eq_decide.mpr (himg p)
  rw [hs, hi]

private theorem readLE_agree (m₁ m₂ : Lantern.Reference.Memory) (p : Nat) :
    ∀ w, (∀ i, i < w → byteAt m₁ (p + i) = byteAt m₂ (p + i)) →
      readLE m₁ p w = readLE m₂ p w
  | 0, _ => rfl
  | w + 1, h => by
    unfold readLE
    have h0 : byteAt m₁ p = byteAt m₂ p := by simpa using h 0 (by omega)
    have htail : readLE m₁ (p + 1) w = readLE m₂ (p + 1) w :=
      readLE_agree m₁ m₂ (p + 1) w fun i hi => by
        have := h (i + 1) (by omega)
        rwa [show p + (i + 1) = p + 1 + i by omega] at this
    rw [h0, htail]

private theorem u64At_store_eq {m₁ m₂ : Lantern.Reference.Memory} {a : Args} (off : Nat)
    (hoff : off + 8 ≤ STORE_FIXED) (hfit : Fits a.store STORE_FIXED)
    (hnonsec : ∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) :
    u64At m₁ (a.store + off) = u64At m₂ (a.store + off) := by
  have hfit_off : a.store + off + 8 ≤ 2 ^ 64 := by unfold Fits at hfit; omega
  have hbyteAt : ∀ i, i < 8 → byteAt m₁ (a.store + off + i) = byteAt m₂ (a.store + off + i) := by
    intro i hi
    unfold byteAt
    congr 1
    apply hnonsec
    · change Within a.store STORE_FIXED (addr (a.store + off + i))
      dsimp only [Within, addr, Lantern.Reference.addr]
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega
    · dsimp only [spec, Spec.secret]; intro h; exact False.elim h
  exact readLE_agree m₁ m₂ (a.store + off) 8 hbyteAt

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hent1 hent2 ⟨⟨hfix1, hadm1⟩, hpm1⟩ ⟨⟨hfix2, hadm2⟩, hpm2⟩
    hpub hnonsec hex1 hex2
  have hExec1 : e₁.execRun = SailWalk e₁.canRead := by
    obtain ⟨_, _, him⟩ := hfix1; exact him.2.2.2.2.2.2.2
  have hExec2 : e₂.execRun = SailWalk e₂.canRead := by
    obtain ⟨_, _, him⟩ := hfix2; exact him.2.2.2.2.2.2.2
  rcases hex1 with ⟨evs1', hw1', rfl⟩
  rcases hex2 with ⟨evs2', hw2', rfl⟩
  rw [hExec1] at hw1'
  rw [hExec2] at hw2'
  obtain ⟨hbase, htb, _heoff, hsb, _hpc, _hra, hsp, _hreg⟩ := hpub
  have htime_eq : timeMs m₁ a = timeMs m₂ a :=
    u64At_store_eq STORE_TIME_MS_OFFSET (by unfold STORE_TIME_MS_OFFSET STORE_FIXED STORE_CONFIG_OFFSET CONFIG_SIZE; decide) hent1.2.1 hnonsec
  have hgen_eq : genesisTimeMs m₁ a = genesisTimeMs m₂ a :=
    u64At_store_eq STORE_GENESIS_TIME_MS_OFFSET (by unfold STORE_GENESIS_TIME_MS_OFFSET STORE_FIXED STORE_CONFIG_OFFSET CONFIG_SIZE; decide) hent1.2.1 hnonsec
  by_cases hle1 : genesisTimeMs m₁ a ≤ timeMs m₁ a
  · have hle2 : genesisTimeMs m₂ a ≤ timeMs m₂ a := by rw [← htime_eq, ← hgen_eq]; exact hle1
    obtain ⟨_f1S, _f1C, evs1, hwalk1, hev1, _hst1, hc1, _, hlen1, _⟩ :=
      eval_fn e₁ m₁ a true hle1 hent1 hpm1 hadm1
    obtain ⟨_f2S, _f2C, evs2, hwalk2, hev2, _hst2, hc2, _, hlen2, _⟩ :=
      eval_fn e₂ m₂ a true hle2 hent2 hpm2 hadm2
    obtain ⟨rfl, rfl, rfl⟩ := SailWalk.unique hwalk1 hw1'
    obtain ⟨rfl, rfl, rfl⟩ := SailWalk.unique hwalk2 hw2'
    have hdb : ∀ b, Contract.dataBytes e₁ b evs1 = Contract.dataBytes e₂ b evs2 := fun b =>
      dataBytes_eq_of_accesses e₁ e₂ b evs1 evs2 (hev1.trans hev2.symm) hbase htb hsb hsp
    simp only [↓reduceIte] at hlen1 hlen2
    refine ⟨hdb false, hdb true, hc1.trans hc2.symm, rfl, ?_⟩
    simp only [Contract.project, hlen1, hlen2]
  · have hlt1 : timeMs m₁ a < genesisTimeMs m₁ a := by omega
    have hlt2 : timeMs m₂ a < genesisTimeMs m₂ a := by rw [← htime_eq, ← hgen_eq]; exact hlt1
    obtain ⟨_f1S, _f1C, evs1, hwalk1, hev1, _hst1, hc1, _, hlen1, _⟩ :=
      eval_fn e₁ m₁ a false hlt1 hent1 hpm1 hadm1
    obtain ⟨_f2S, _f2C, evs2, hwalk2, hev2, _hst2, hc2, _, hlen2, _⟩ :=
      eval_fn e₂ m₂ a false hlt2 hent2 hpm2 hadm2
    obtain ⟨rfl, rfl, rfl⟩ := SailWalk.unique hwalk1 hw1'
    obtain ⟨rfl, rfl, rfl⟩ := SailWalk.unique hwalk2 hw2'
    have hdb : ∀ b, Contract.dataBytes e₁ b evs1 = Contract.dataBytes e₂ b evs2 := fun b =>
      dataBytes_eq_of_accesses e₁ e₂ b evs1 evs2 (hev1.trans hev2.symm) hbase htb hsb hsp
    simp only [Bool.false_eq_true, ↓reduceIte] at hlen1 hlen2
    refine ⟨hdb false, hdb true, hc1.trans hc2.symm, rfl, ?_⟩
    simp only [Contract.project, hlen1, hlen2]

section Witness

private def wBase : Addr := 0x80001000#64
private def wArgs : Args := ⟨.mainnet, 0x80020000, 0x80030000⟩

private def wRefMem : Lantern.Reference.Memory := fun p =>
  if 0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + 34 then
    linkedByte false (p.toNat - 0x80001000)
  else if p.toNat = 0x80020000 + STORE_SLOT_DURATION_MS_OFFSET then 1#8
  else 0#8

private def wSp : Addr := 0x80050000#64
private def wRa : Addr := 0x80002000#64

private def wRegFn : Reg → Addr
  | 1#5 => wRa
  | 2#5 => wSp
  | 10#5 => addr wArgs.store
  | 11#5 => addr wArgs.out
  | _ => 0#64

private def wCPU : CPU := { pc := wBase, regs := wRegFn, mem := wRefMem }

private def wCanRead (p : Addr) (n : Nat) : Bool :=
  (n == 1) &&
  ((0x80001000 ≤ p.toNat && p.toNat < 0x80001000 + 36) ||
   (0x80020000 ≤ p.toNat && p.toNat < 0x80020000 + STORE_FIXED) ||
   (0x80030000 ≤ p.toNat && p.toNat < 0x80030000 + 8))

private def wCanWrite (p : Addr) (n : Nat) : Bool :=
  (n == 1) && (0x80030000 ≤ p.toNat && p.toNat < 0x80030000 + 8)

private def insertCode (m : Std.ExtHashMap Nat (BitVec 8)) (base : Nat) :
    Nat → Std.ExtHashMap Nat (BitVec 8)
  | 0 => m
  | n + 1 => (insertCode m base n).insert (base + n) (linkedByte false n)

private theorem insertCode_get (m : Std.ExtHashMap Nat (BitVec 8)) (base : Nat) :
    ∀ n k, (insertCode m base n).get? k =
      if base ≤ k ∧ k < base + n then some (linkedByte false (k - base)) else m.get? k
  | 0, k => by
    simp only [insertCode]
    split
    · omega
    · rfl
  | n + 1, k => by
    simp only [insertCode]
    change ((insertCode m base n).insert (base + n) (linkedByte false n))[k]? = _
    rw [Std.ExtHashMap.getElem?_insert]
    change (if base + n == k then some (linkedByte false n) else (insertCode m base n).get? k) = _
    rw [insertCode_get m base n k]
    by_cases hk : base + n = k
    · have h1 : base ≤ k ∧ k < base + (n + 1) := by omega
      have hsub : k - base = n := by omega
      simp [hk, h1, hsub]
    · have hiff : (base ≤ k ∧ k < base + (n + 1)) ↔ (base ≤ k ∧ k < base + n) := by omega
      simp [hk, hiff]

private def insertConst (m : Std.ExtHashMap Nat (BitVec 8)) (base : Nat) (v : Nat → BitVec 8) :
    Nat → Std.ExtHashMap Nat (BitVec 8)
  | 0 => m
  | n + 1 => (insertConst m base v n).insert (base + n) (v (base + n))

private theorem insertConst_get (m : Std.ExtHashMap Nat (BitVec 8)) (base : Nat) (v : Nat → BitVec 8) :
    ∀ n k, (insertConst m base v n).get? k =
      if base ≤ k ∧ k < base + n then some (v k) else m.get? k
  | 0, k => by
    simp only [insertConst]
    split
    · omega
    · rfl
  | n + 1, k => by
    simp only [insertConst]
    change ((insertConst m base v n).insert (base + n) (v (base + n)))[k]? = _
    rw [Std.ExtHashMap.getElem?_insert]
    change (if base + n == k then some (v (base + n)) else (insertConst m base v n).get? k) = _
    rw [insertConst_get m base v n k]
    by_cases hk : base + n = k
    · have h1 : base ≤ k ∧ k < base + (n + 1) := by omega
      simp [hk, h1]
    · have hiff : (base ≤ k ∧ k < base + (n + 1)) ↔ (base ≤ k ∧ k < base + n) := by omega
      simp [hk, hiff]

private def wInitMem : Std.ExtHashMap Nat (BitVec 8) :=
  insertConst
    (insertConst
      (insertConst (insertCode ∅ 0x80001000 34) 0x80001022 (fun _ => 0#8) 2)
      0x80020000 (fun k => if k = 0x80020000 + STORE_SLOT_DURATION_MS_OFFSET then 1#8 else 0#8) STORE_FIXED)
    0x80030000 (fun _ => 0#8) 8

private theorem wInitMem_get (p : Addr) (hp : wCanRead p 1 = true) :
    wInitMem.get? p.toNat = some (wRefMem p) := by
  have hsf : STORE_FIXED = 2224 := rfl
  have hdur : STORE_SLOT_DURATION_MS_OFFSET = 416 := rfl
  simp only [wInitMem, insertConst_get, insertCode_get]
  simp only [wCanRead, beq_self_eq_true, Bool.true_and, Bool.or_eq_true,
    Bool.and_eq_true, decide_eq_true_eq] at hp
  rcases hp with (hCode | hS) | hO
  · by_cases hlt : p.toNat < 0x80001022
    · have hc : 0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + 34 := ⟨hCode.1, by omega⟩
      have hMemEq : wRefMem p = linkedByte false (p.toNat - 0x80001000) := by
        dsimp only [wRefMem]; simp only [hc.1, hc.2, and_self, ↓reduceIte]
      rw [hMemEq]
      have hpad : ¬(0x80001022 ≤ p.toNat ∧ p.toNat < 0x80001022 + 2) := by omega
      have hs : ¬(0x80020000 ≤ p.toNat ∧ p.toNat < 0x80020000 + STORE_FIXED) := by omega
      have ho : ¬(0x80030000 ≤ p.toNat ∧ p.toNat < 0x80030000 + 8) := by omega
      simp only [hc.1, hc.2, hpad, hs, ho, and_self, ↓reduceIte]
    · have hNC : ¬(0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + 34) := by omega
      have hNDur : p.toNat ≠ 0x80020000 + STORE_SLOT_DURATION_MS_OFFSET := by omega
      have hMemEq : wRefMem p = 0#8 := by
        dsimp only [wRefMem]; simp only [hNC, hNDur, ↓reduceIte]
      rw [hMemEq]
      have hpad : 0x80001022 ≤ p.toNat ∧ p.toNat < 0x80001022 + 2 := ⟨by omega, by omega⟩
      have hs : ¬(0x80020000 ≤ p.toNat ∧ p.toNat < 0x80020000 + STORE_FIXED) := by omega
      have ho : ¬(0x80030000 ≤ p.toNat ∧ p.toNat < 0x80030000 + 8) := by omega
      simp only [hpad.1, hpad.2, hs, ho, and_self, ↓reduceIte]
  · have hNC : ¬(0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + 34) := by omega
    have hho : ¬(0x80030000 ≤ p.toNat ∧ p.toNat < 0x80030000 + 8) := by omega
    dsimp only [wRefMem]
    simp only [hNC, hS.1, hS.2, hho, and_self, ↓reduceIte]
  · have hNC : ¬(0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + 34) := by omega
    have hNDur : p.toNat ≠ 0x80020000 + STORE_SLOT_DURATION_MS_OFFSET := by omega
    have hMemEq : wRefMem p = 0#8 := by
      dsimp only [wRefMem]; simp only [hNC, hNDur, ↓reduceIte]
    rw [hMemEq]
    simp only [hO.1, hO.2, and_self, ↓reduceIte]

private def wSail : SailMachine := scalarStateInit wCPU.pc wCPU.reg wInitMem

private def wEnv : Env :=
  { sail := wSail
    cpu := wCPU
    base := wBase
    textBytes := 34
    entryOffset := 0
    bound := 0
    calleeName := fun _ => ""
    view := StateAgrees wCanRead wSail wCPU
    board := Board wBase wSail
    placed := Placed false wBase wCPU ∧
      wCanRead (wBase + 34#64) 1 = true ∧ wCanRead (wBase + 35#64) 1 = true
    imageRead := ∀ p, Within wBase.toNat 34 p → wCanRead p 1 = true
    canRead := wCanRead
    canWrite := wCanWrite
    execRun := SailWalk wCanRead }

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  have hsf : STORE_FIXED = 2224 := rfl
  have hdur_off : STORE_SLOT_DURATION_MS_OFFSET = 416 := rfl
  have hBoardW : Board wBase wSail := scalarStateInit_board wCPU.pc wCPU.reg wInitMem
  have hRegsW : RegistersAgree wSail wCPU := scalarStateInit_regsAgree wCPU wInitMem
  have hRamW : RAMAgrees wCanRead wRefMem wSail := fun p hp => wInitMem_get p hp
  have hViewW : StateAgrees wCanRead wSail wCPU := ⟨hRegsW, hRamW⟩
  have hPlacedW : Placed false wBase wCPU ∧
      wCanRead (wBase + 34#64) 1 = true ∧ wCanRead (wBase + 35#64) 1 = true := by
    refine ⟨⟨⟨by decide, by decide⟩, by decide, fun i hi => ?_⟩, by decide, by decide⟩
    have hIn : 0x80001000 ≤ (wBase + BitVec.ofNat 64 i).toNat ∧
        (wBase + BitVec.ofNat 64 i).toNat < 0x80001000 + 34 := by
      have hwb : wBase.toNat = 0x80001000 := by decide
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, hwb, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
      omega
    have hSub : (wBase + BitVec.ofNat 64 i).toNat - 0x80001000 = i := by
      have hwb : wBase.toNat = 0x80001000 := by decide
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, hwb, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
      omega
    dsimp only [wCPU, wRefMem]
    simp only [hIn.1, hIn.2, and_self, ↓reduceIte, hSub]
  have hImgReadW : ∀ p, Within wBase.toNat 34 p → wCanRead p 1 = true := by
    intro p hp
    unfold Within at hp
    have hwb : wBase.toNat = 0x80001000 := by decide
    rw [hwb] at hp
    simp only [wCanRead, beq_self_eq_true, Bool.true_and, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq]
    exact Or.inl (Or.inl ⟨hp.1, by omega⟩)
  have hHasImW : HasImage wEnv ⟨none, .mainnet, some .phase0, 0⟩ :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun p hp => by
      simp only [wEnv, wCanRead, beq_self_eq_true, Bool.true_and, Bool.or_eq_true,
        Bool.and_eq_true, decide_eq_true_eq] at hp
      rcases hp with (h | h) | h <;> exact ⟨by omega, by omega⟩, rfl⟩
  have hFixW : fixEnv wEnv := ⟨⟨none, .mainnet, some .phase0, 0⟩, by simp [variants], hHasImW⟩
  have hPMW : PresetMatch wEnv wArgs.preset :=
    ⟨⟨none, .mainnet, some .phase0, 0⟩, by simp [variants], rfl, hHasImW⟩
  have hdur_nz : 0 < slotDurationMs wRefMem wArgs := by
    unfold slotDurationMs u64At readLE byteAt
    have h0 : wRefMem (addr (wArgs.store + STORE_SLOT_DURATION_MS_OFFSET)) = 1#8 := by
      have ha : (addr (wArgs.store + STORE_SLOT_DURATION_MS_OFFSET)).toNat =
          0x80020000 + STORE_SLOT_DURATION_MS_OFFSET := by decide
      dsimp only [wRefMem]; simp only [ha]
      have hnc : ¬(0x80001000 ≤ 0x80020000 + STORE_SLOT_DURATION_MS_OFFSET ∧
          0x80020000 + STORE_SLOT_DURATION_MS_OFFSET < 0x80001000 + 34) := by omega
      simp only [hnc, ↓reduceIte]
    change 0 < (wRefMem (addr (wArgs.store + STORE_SLOT_DURATION_MS_OFFSET))).toNat + _
    rw [h0]
    have : (1#8 : BitVec 8).toNat = 1 := rfl
    rw [this]; omega
  refine ⟨wEnv, wRefMem, wArgs, ?_, ⟨⟨hFixW, ?_⟩, hPMW⟩⟩
  · refine ⟨by decide, by unfold Fits STORE_FIXED STORE_CONFIG_OFFSET CONFIG_SIZE wArgs; decide,
      by decide, by unfold Fits wArgs; decide,
      by unfold Apart STORE_FIXED STORE_CONFIG_OFFSET CONFIG_SIZE; dsimp [wArgs]; omega,
      hdur_nz⟩
  · refine ⟨hBoardW, hViewW, hPlacedW, hImgReadW, fun _ => rfl, rfl, by decide, ?_, ?_,
      by simp only [wEnv, wCPU, CPU.reg, wRegFn, wSp]; decide, rfl,
      ⟨by simp only [wEnv, wCPU, CPU.reg, wRegFn, wSp, spec, GetCurrentStoreEpoch.spec]; decide,
       by simp only [wEnv, wCPU, CPU.reg, wRegFn, wSp]; decide⟩,
      by simp only [wEnv, wCPU, CPU.reg, wRegFn, wRa]; decide, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi
      simp only [argsList, GetCurrentStoreEpoch.argsList, List.length_cons, List.length_nil] at hi
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
        simp [wEnv, wCPU, CPU.reg, wRegFn, argsList, GetCurrentStoreEpoch.argsList, wArgs]
    · intro x hx
      simp only [argsList, GetCurrentStoreEpoch.argsList, wArgs, List.mem_cons,
        List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> decide
    · intro p hp
      exfalso
      simp only [stack, wEnv, wCPU, CPU.reg, wRegFn, wSp] at hp
      omega
    · intro p hp hImg
      change writable wRefMem wArgs p at hp
      unfold writable Within at hp
      simp only [wArgs] at hp
      unfold image Within at hImg
      have hwb : wBase.toNat = 0x80001000 := by decide
      simp only [wEnv] at hImg
      rw [hwb] at hImg
      omega
    · intro p hp
      exfalso
      simp only [stack, wEnv, wCPU, CPU.reg, wRegFn, wSp] at hp
      omega
    · intro p hp
      simp only [wEnv, wCanRead, beq_self_eq_true, Bool.true_and, Bool.or_eq_true,
        Bool.and_eq_true, decide_eq_true_eq]
      change readable wRefMem wArgs p at hp
      unfold readable Within at hp
      simp only [wArgs] at hp
      exact Or.inl (Or.inr hp)
    · intro p hp
      change writable wRefMem wArgs p at hp
      unfold writable Within at hp
      simp only [wArgs] at hp
      refine ⟨?_, ?_⟩
      · simp only [wEnv, wCanRead, beq_self_eq_true, Bool.true_and, Bool.or_eq_true,
          Bool.and_eq_true, decide_eq_true_eq]
        exact Or.inr hp
      · simp only [wEnv, wCanWrite, beq_self_eq_true, Bool.true_and,
          Bool.and_eq_true, decide_eq_true_eq]
        exact hp

end Witness

end Lantern.Proofs.RISCV64.lantern_get_current_store_epoch

namespace Lantern.RISCV64.lantern_get_current_store_epoch

abbrev machine : Lantern.Contract.Machine Lantern.Reference.GetCurrentStoreEpoch.Args :=
  Lantern.Proofs.RISCV64.lantern_get_current_store_epoch.machine

abbrev stepBound : Lantern.Reference.Memory → Lantern.Reference.GetCurrentStoreEpoch.Args → Nat :=
  Lantern.Proofs.RISCV64.lantern_get_current_store_epoch.stepBound

theorem equal :
    Lantern.Reference.GetCurrentStoreEpoch.spec.Equal .riscv64 stepBound machine :=
  Lantern.Proofs.RISCV64.lantern_get_current_store_epoch.equal

theorem publicTrace :
    Lantern.Reference.GetCurrentStoreEpoch.spec.PublicTrace machine :=
  Lantern.Proofs.RISCV64.lantern_get_current_store_epoch.publicTrace

theorem nonVacuity :
    ∃ e m a, Lantern.Reference.GetCurrentStoreEpoch.spec.entry m a ∧
      machine.admissible e m a :=
  Lantern.Proofs.RISCV64.lantern_get_current_store_epoch.nonVacuity

end Lantern.RISCV64.lantern_get_current_store_epoch
