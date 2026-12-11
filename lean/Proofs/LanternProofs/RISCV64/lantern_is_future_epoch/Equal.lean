import LanternReference.IsFutureEpoch
import LanternModels.RISCV64
import LanternModels.RISCV64.lantern_is_future_epochImage
import LanternProofs.RISCV64.Contract
import LanternProofs.RISCV64.Helpers
import LanternProofs.RISCV64.SailDataHelpers

/-!
Formal verification of `lantern_is_future_epoch` on RISC-V (`RV64GC`, LP64D)
against `Lantern.Reference.IsFutureEpoch.spec` across `mainnet` (`bytes0`) and
`minimal` (`bytes1`) presets and all 8 forks (`phase0`..`gloas`), patching the
two `R_RISCV_BRANCH` relocations (`+0x8 → .local+0xe`, `+0x10 → .local+0x26`).
-/
noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_is_future_epoch

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models.RISCV64
open Lantern.Models.RISCV64.lantern_is_future_epoch
open Lantern.Reference
open Lantern.Reference.IsFutureEpoch
open Lantern.Contract
open Lantern.Proofs.RISCV64
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.SailData.Mem

abbrev spec := Lantern.Reference.IsFutureEpoch.spec
abbrev argsList := Lantern.Reference.IsFutureEpoch.argsList

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 11

/-! ### Linked Code Images (`R_RISCV_BRANCH` at `+0x8 → .local+0xe`, `+0x10 → .local+0x26`) -/

def linkedByte (isMinimal : Bool) (i : Nat) : BitVec 8 :=
  let raw : UInt8 :=
    if isMinimal then
      if h : i < bytes1.size then bytes1[i] else 0
    else
      if h : i < bytes0.size then bytes0[i] else 0
  let relocs := if isMinimal then relocations1 else relocations0
  let patched : UInt8 :=
    if relocs = [⟨0x8, ".local+0xe", "R_RISCV_BRANCH"⟩, ⟨0x10, ".local+0x26", "R_RISCV_BRANCH"⟩] then
      if i = 0x09 then 0xf3
      else if i = 0x11 then 0xeb
      else raw
    else raw
  BitVec.ofNat 8 patched.toNat

private def halfAt (isMinimal : Bool) (off : Nat) : BitVec 16 :=
  (linkedByte isMinimal (off + 1)).append (linkedByte isMinimal off)

private def wordAt (isMinimal : Bool) (off : Nat) : BitVec 32 :=
  (((linkedByte isMinimal (off + 3)).append (linkedByte isMinimal (off + 2))).append
    (linkedByte isMinimal (off + 1))).append (linkedByte isMinimal off)

private theorem lw_00 (b : Bool) : wordAt b 0x00 = 0x28053803#32 := by cases b <;> decide
private theorem lw_04 (b : Bool) : wordAt b 0x04 = 0x010606b3#32 := by cases b <;> decide
private theorem lw_08 (b : Bool) : wordAt b 0x08 = 0x0106f363#32 := by cases b <;> decide
private theorem lh_0e (b : Bool) : halfAt b 0x0e = 0x6918#16 := by cases b <;> decide
private theorem lw_10 (b : Bool) : wordAt b 0x10 = 0x00e6eb63#32 := by cases b <;> decide
private theorem lh_14 (b : Bool) : halfAt b 0x14 = 0x8e99#16 := by cases b <;> decide
private theorem lw_16 (b : Bool) : wordAt b 0x16 = 0x1a053703#32 := by cases b <;> decide
private theorem lw_1a (b : Bool) : wordAt b 0x1a = 0x02e6d6b3#32 := by cases b <;> decide
private theorem lh_1e_false : halfAt false 0x1e = 0x8295#16 := by decide
private theorem lh_1e_true  : halfAt true  0x1e = 0x828d#16 := by decide
private theorem lw_20 (b : Bool) : wordAt b 0x20 = 0x00b6b533#32 := by cases b <;> decide
private theorem lh_24 (b : Bool) : halfAt b 0x24 = 0x8082#16 := by cases b <;> decide
private theorem lh_26 (b : Bool) : halfAt b 0x26 = 0x4505#16 := by cases b <;> decide
private theorem lh_28 (b : Bool) : halfAt b 0x28 = 0x8082#16 := by cases b <;> decide

private theorem nrvc_00 (b : Bool) : isRVC (halfAt b 0x00) = false := by cases b <;> decide
private theorem nrvc_04 (b : Bool) : isRVC (halfAt b 0x04) = false := by cases b <;> decide
private theorem nrvc_08 (b : Bool) : isRVC (halfAt b 0x08) = false := by cases b <;> decide
private theorem nrvc_10 (b : Bool) : isRVC (halfAt b 0x10) = false := by cases b <;> decide
private theorem nrvc_16 (b : Bool) : isRVC (halfAt b 0x16) = false := by cases b <;> decide
private theorem nrvc_1a (b : Bool) : isRVC (halfAt b 0x1a) = false := by cases b <;> decide
private theorem nrvc_20 (b : Bool) : isRVC (halfAt b 0x20) = false := by cases b <;> decide

/-! ### Decoded Instructions -/

private abbrev i00 : instruction := .Make_instruction_L (.LOAD (640#12, .Regidx 10#5, .Regidx 16#5, false, 8))
private abbrev i04 : instruction := .Make_instruction_R (.RTYPE (.Regidx 16#5, .Regidx 12#5, .Regidx 13#5, .ADD))
private abbrev i08 : instruction := .Make_instruction_B (.BTYPE (6#13, .Regidx 16#5, .Regidx 13#5, .BGEU))
private abbrev i0e : instruction := .Make_instruction_C (.C_LD (2#5, .Cregidx 2#3, .Cregidx 6#3))
private abbrev i10 : instruction := .Make_instruction_B (.BTYPE (22#13, .Regidx 14#5, .Regidx 13#5, .BLTU))
private abbrev i14 : instruction := .Make_instruction_C (.C_SUB (.Cregidx 5#3, .Cregidx 6#3))
private abbrev i16 : instruction := .Make_instruction_L (.LOAD (416#12, .Regidx 10#5, .Regidx 14#5, false, 8))
private abbrev i1a : instruction := .Make_instruction_D (.DIV (.Regidx 14#5, .Regidx 13#5, .Regidx 13#5, true))
private abbrev i1e (isMinimal : Bool) : instruction :=
  .Make_instruction_C (.C_SRLI (if isMinimal then 3#6 else 5#6, .Cregidx 5#3))
private abbrev i20 : instruction := .Make_instruction_R (.RTYPE (.Regidx 11#5, .Regidx 13#5, .Regidx 10#5, .SLTU))
private abbrev i24 : instruction := .Make_instruction_C (.C_JR (.Regidx 1#5))
private abbrev i26 : instruction := .Make_instruction_C (.C_LI (1#6, .Regidx 10#5))

private theorem run_ext_m_ok (m : SailMachine) (b : ScalarBoard m) :
    (currentlyEnabled .Ext_M).run m = .ok true m := by
  have hm := b.misa
  rw [currentlyEnabled.eq_def]
  simp [hartSupports, run_andM, run_map, run_readRegister m hm]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_00 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x28053803#32).run m = .ok i00 m := by
  unfold ext_decode encdec_backwards i00
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_04 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x010606b3#32).run m = .ok i04 m := by
  unfold ext_decode encdec_backwards i04
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_08 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0106f363#32).run m = .ok i08 m := by
  unfold ext_decode encdec_backwards i08
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_0e (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x6918#16).run m = .ok i0e m := by
  unfold ext_decode_compressed encdec_compressed_backwards i0e
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_10 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00e6eb63#32).run m = .ok i10 m := by
  unfold ext_decode encdec_backwards i10
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_14 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x8e99#16).run m = .ok i14 m := by
  unfold ext_decode_compressed encdec_compressed_backwards i14
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_16 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x1a053703#32).run m = .ok i16 m := by
  unfold ext_decode encdec_backwards i16
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_1a (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x02e6d6b3#32).run m = .ok i1a m := by
  unfold ext_decode encdec_backwards i1a
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, run_ext_m_ok m b, Sail.BitVec.extractLsb, BitVec.extractLsb,
    ite_false, ite_true]
  rfl

private theorem dec_1e_false (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x8295#16).run m = .ok (i1e false) m := by
  unfold ext_decode_compressed encdec_compressed_backwards i1e
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

private theorem dec_1e_true (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x828d#16).run m = .ok (i1e true) m := by
  unfold ext_decode_compressed encdec_compressed_backwards i1e
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_20 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00b6b533#32).run m = .ok i20 m := by
  unfold ext_decode encdec_backwards i20
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_24 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x8082#16).run m = .ok i24 m := by
  unfold ext_decode_compressed encdec_compressed_backwards i24
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg, zero_extend,
    Sail.BitVec.zeroExtend, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb,
    run_zca_ok m b.bare]

private theorem dec_26 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x4505#16).run m = .ok i26 m := by
  unfold ext_decode_compressed encdec_compressed_backwards i26
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

/-! ### Contract Machine Setup -/

def Board (_base : Addr) (m : SailMachine) : Prop :=
  ScalarBoard m

def Placed (isMinimal : Bool) (base : Addr) (s : CPU) : Prop :=
  RAMWindow base 44 ∧ base.toNat % 4 = 0 ∧
  ∀ i < 42, s.mem (base + BitVec.ofNat 64 i) = linkedByte isMinimal i

def instRet : instruction → Bool
  | .Make_instruction_C (.C_JR (.Regidx 1#5)) => true
  | _ => false

def dataAccessesAt (s : CPU) : instruction → List DataAccess
  | .Make_instruction_C (.C_LD (2#5, .Cregidx 2#3, _)) =>
      [{ write := false, address := s.reg 10#5 + 16#64, bytes := 8 }]
  | .Make_instruction_L (.LOAD (imm, .Regidx base, _, false, 8)) =>
      [{ write := false, address := s.reg base + imm.signExtend 64, bytes := 8 }]
  | _ => []

def cpuStep (s : CPU) : instruction → CPU
  | .Make_instruction_L (.LOAD (640#12, .Regidx 10#5, .Regidx 16#5, false, 8)) =>
      cpuPut (cpuAdvance s 4) 16#5 (read64Mem s.mem (s.reg 10#5 + 640#64))
  | .Make_instruction_R (.RTYPE (.Regidx 16#5, .Regidx 12#5, .Regidx 13#5, .ADD)) =>
      cpuPut (cpuAdvance s 4) 13#5 (s.reg 12#5 + s.reg 16#5)
  | .Make_instruction_B (.BTYPE (6#13, .Regidx 16#5, .Regidx 13#5, .BGEU)) =>
      { s with pc := if (s.reg 16#5).toNat ≤ (s.reg 13#5).toNat then s.pc + 6#64 else (cpuAdvance s 4).pc }
  | .Make_instruction_C (.C_LD (2#5, .Cregidx 2#3, .Cregidx 6#3)) =>
      cpuPut (cpuAdvance s 2) 14#5 (read64Mem s.mem (s.reg 10#5 + 16#64))
  | .Make_instruction_B (.BTYPE (22#13, .Regidx 14#5, .Regidx 13#5, .BLTU)) =>
      { s with pc := if (s.reg 13#5).toNat < (s.reg 14#5).toNat then s.pc + 22#64 else (cpuAdvance s 4).pc }
  | .Make_instruction_C (.C_SUB (.Cregidx 5#3, .Cregidx 6#3)) =>
      cpuPut (cpuAdvance s 2) 13#5 (s.reg 13#5 - s.reg 14#5)
  | .Make_instruction_L (.LOAD (416#12, .Regidx 10#5, .Regidx 14#5, false, 8)) =>
      cpuPut (cpuAdvance s 4) 14#5 (read64Mem s.mem (s.reg 10#5 + 416#64))
  | .Make_instruction_D (.DIV (.Regidx 14#5, .Regidx 13#5, .Regidx 13#5, true)) =>
      let q := if s.reg 14#5 = 0#64 then 0xffffffffffffffff#64
        else BitVec.ofNat 64 ((s.reg 13#5).toNat / (s.reg 14#5).toNat)
      cpuPut (cpuAdvance s 4) 13#5 q
  | .Make_instruction_C (.C_SRLI (sh, .Cregidx 5#3)) =>
      cpuPut (cpuAdvance s 2) 13#5 (s.reg 13#5 >>> sh.toNat)
  | .Make_instruction_R (.RTYPE (.Regidx 11#5, .Regidx 13#5, .Regidx 10#5, .SLTU)) =>
      cpuPut (cpuAdvance s 4) 10#5 (if (s.reg 13#5).toNat < (s.reg 11#5).toNat then 1#64 else 0#64)
  | .Make_instruction_C (.C_LI (1#6, .Regidx 10#5)) =>
      cpuPut (cpuAdvance s 2) 10#5 1#64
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
  e.textBytes = 42 ∧
  e.entryOffset = 0 ∧
  e.view = StateAgrees e.canRead e.sail e.cpu ∧
  e.board = Board e.base e.sail ∧
  e.placed = (Placed isMin e.base e.cpu ∧
    e.canRead (e.base + 42#64) 1 = true ∧ e.canRead (e.base + 43#64) 1 = true) ∧
  e.imageRead = (∀ p, Within e.base.toNat 42 p → e.canRead p 1 = true) ∧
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
    (hWin : RAMWindow base 44)
    (hImgRead : ∀ p, Within base.toNat 42 p → canRead p 1 = true)
    (hPad42 : canRead (base + 42#64) 1 = true)
    (hPad43 : canRead (base + 43#64) 1 = true)
    (off k : Nat) (hk : off + k ≤ 44) :
    canReadSpan canRead (base + BitVec.ofNat 64 off) k = true := by
  apply canReadSpan_of
  intro j hj
  have hAdd : base + BitVec.ofNat 64 off + BitVec.ofNat 64 j =
      base + BitVec.ofNat 64 (off + j) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [hAdd]
  by_cases hlt42 : off + j < 42
  · apply hImgRead
    unfold Within
    have hNoWrap := hWin.noWrap
    have h1 : off + j < 2 ^ 64 := by omega
    have h2 : base.toNat + (off + j) < 2 ^ 64 := by omega
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]
    omega
  · rcases (by omega : off + j = 42 ∨ off + j = 43) with heq | heq <;>
    · rw [heq]; first | exact hPad42 | exact hPad43

private theorem pc_align4_iff (base : Addr) (hBase4 : base.toNat % 4 = 0)
    (hWin : RAMWindow base 44) (off : Nat) (hoff : off < 44) :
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
    (hWin : RAMWindow base 44) (off : Nat) (hoff : off < 44) (heven : off % 2 = 0) :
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
  have hdiv_lt : (s.reg rs1).toNat / (s.reg rs2).toNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (s.reg rs1).isLt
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

private theorem cpuStep_i00 (s : CPU) :
    cpuStep s i00 = cpuPut (cpuAdvance s 4) 16#5 (read64Mem s.mem (s.reg 10#5 + 640#64)) := rfl
private theorem cpuStep_i04 (s : CPU) :
    cpuStep s i04 = cpuPut (cpuAdvance s 4) 13#5 (s.reg 12#5 + s.reg 16#5) := rfl
private theorem cpuStep_i08 (s : CPU) :
    cpuStep s i08 =
      { s with pc := if (s.reg 16#5).toNat ≤ (s.reg 13#5).toNat then s.pc + 6#64 else (cpuAdvance s 4).pc } := rfl
private theorem cpuStep_i0e (s : CPU) :
    cpuStep s i0e = cpuPut (cpuAdvance s 2) 14#5 (read64Mem s.mem (s.reg 10#5 + 16#64)) := rfl
private theorem cpuStep_i10 (s : CPU) :
    cpuStep s i10 =
      { s with pc := if (s.reg 13#5).toNat < (s.reg 14#5).toNat then s.pc + 22#64 else (cpuAdvance s 4).pc } := rfl
private theorem cpuStep_i14 (s : CPU) :
    cpuStep s i14 = cpuPut (cpuAdvance s 2) 13#5 (s.reg 13#5 - s.reg 14#5) := rfl
private theorem cpuStep_i16 (s : CPU) :
    cpuStep s i16 = cpuPut (cpuAdvance s 4) 14#5 (read64Mem s.mem (s.reg 10#5 + 416#64)) := rfl
private theorem cpuStep_i1a (s : CPU) :
    cpuStep s i1a = cpuPut (cpuAdvance s 4) 13#5
      (if s.reg 14#5 = 0#64 then 0xffffffffffffffff#64
       else BitVec.ofNat 64 ((s.reg 13#5).toNat / (s.reg 14#5).toNat)) := rfl
private theorem cpuStep_i1e (isMinimal : Bool) (s : CPU) :
    cpuStep s (i1e isMinimal) =
      cpuPut (cpuAdvance s 2) 13#5 (s.reg 13#5 >>> (if isMinimal then 3 else 5)) := by
  cases isMinimal <;> rfl
private theorem cpuStep_i20 (s : CPU) :
    cpuStep s i20 = cpuPut (cpuAdvance s 4) 10#5 (if (s.reg 13#5).toNat < (s.reg 11#5).toNat then 1#64 else 0#64) := rfl
private theorem cpuStep_i24 (s : CPU) :
    cpuStep s i24 = { s with pc := s.reg 1#5 } := rfl
private theorem cpuStep_i26 (s : CPU) :
    cpuStep s i26 = cpuPut (cpuAdvance s 2) 10#5 1#64 := rfl

/-! ### Per-Instruction Step Theorems -/

private theorem step_00 (canRead : Addr → Nat → Bool) (isMinimal : Bool)
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hplaced : Placed isMinimal base s)
    (hImgRead : ∀ p, Within base.toNat 42 p → canRead p 1 = true)
    (hPad42 : canRead (base + 42#64) 1 = true) (hPad43 : canRead (base + 43#64) 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 0)
    (hwinD : RAMWindow (s.reg 10#5 + 640#64) 8)
    (halD : (s.reg 10#5 + 640#64).toNat % 8 = 0)
    (hmapD : canReadSpan canRead (s.reg 10#5 + 640#64) 8 = true) :
    let s1 := cpuStep s i00
    ∃ m1, stepScalar.run m = .ok (some i00) m1 ∧
      ScalarBoard m1 ∧ StateAgrees canRead m1 s1 := by
  have hWin := hplaced.1
  have hBase4 := hplaced.2.1
  have hMem := hplaced.2.2
  have hpc2 : s.pc.toNat % 2 = 0 := by
    rw [hpc]; exact pc_mod2_at base hBase4 hWin 0 (by decide) (by decide)
  have hread4 : readValue s.mem s.pc 4 = 0x28053803#32 := by
    rw [hpc, readValue_code_4 s base 42 (linkedByte isMinimal) 0 (by decide) hMem]
    exact lw_00 isMinimal
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, readValue_code_2 s base 42 (linkedByte isMinimal) 0 (by decide) hMem]
    exact nrvc_00 isMinimal
  have h640 : (640#12 : BitVec 12).signExtend 64 = 640#64 := rfl
  have hexec : (executeSupported i00).run (setNextPC m (cpuAdvance s 4).pc) =
      .ok (.Retire_Success ())
        (writeGpr (setNextPC m (cpuAdvance s 4).pc) 16#5 (read64Mem s.mem (s.reg 10#5 + 640#64))) := by
    have hb1 := hboard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 4).pc)
    have hr1 := hagree.regs.next (cpuAdvance s 4).pc
    have hram1 := hagree.ram.of_mem_eq (after := setNextPC m (cpuAdvance s 4).pc) rfl
    simpa [i00, h640] using execute_LOAD8_RAM _ s 10#5 16#5 640#12 hb1 hr1 hram1
      (by simpa [h640] using hwinD) (by simpa [h640] using halD) (by simpa [h640] using hmapD)
  obtain ⟨m1, hret, hboard1, hagree1⟩ :=
    retire_gpr m s hagree hboard 4 i00 16#5 (read64Mem s.mem (s.reg 10#5 + 640#64)) hexec
  have hstep := stepScalar_base m m1 s hagree hboard hpc2
    (by rw [hpc]; exact hWin.offset (k := 0) (size := 4) (by decide))
    (fun _ => by rw [hpc]; exact codeSpan_ok hWin hImgRead hPad42 hPad43 0 4 (by decide))
    (fun _ => by rw [hpc]; exact codeSpan_ok hWin hImgRead hPad42 hPad43 0 2 (by decide))
    (fun _ => by
      rw [hpc, BitVec.add_assoc, show BitVec.ofNat 64 0 + 2#64 = BitVec.ofNat 64 2 from rfl]
      exact codeSpan_ok hWin hImgRead hPad42 hPad43 2 2 (by decide))
    0x28053803#32 hread4 hnrvc i00 (dec_00 m hboard) hret
  rw [← cpuStep_i00 s] at hagree1
  exact ⟨m1, hstep, hboard1, hagree1⟩

private theorem step_04 (canRead : Addr → Nat → Bool) (isMinimal : Bool)
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hplaced : Placed isMinimal base s)
    (hImgRead : ∀ p, Within base.toNat 42 p → canRead p 1 = true)
    (hPad42 : canRead (base + 42#64) 1 = true) (hPad43 : canRead (base + 43#64) 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 4) :
    let s1 := cpuStep s i04
    ∃ m1, stepScalar.run m = .ok (some i04) m1 ∧
      ScalarBoard m1 ∧ StateAgrees canRead m1 s1 := by
  have hWin := hplaced.1
  have hBase4 := hplaced.2.1
  have hMem := hplaced.2.2
  have hpc2 : s.pc.toNat % 2 = 0 := by
    rw [hpc]; exact pc_mod2_at base hBase4 hWin 4 (by decide) (by decide)
  have hread4 : readValue s.mem s.pc 4 = 0x010606b3#32 := by
    rw [hpc, readValue_code_4 s base 42 (linkedByte isMinimal) 4 (by decide) hMem]
    exact lw_04 isMinimal
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, readValue_code_2 s base 42 (linkedByte isMinimal) 4 (by decide) hMem]
    exact nrvc_04 isMinimal
  have hexec : (executeSupported i04).run (setNextPC m (cpuAdvance s 4).pc) =
      .ok (.Retire_Success ())
        (writeGpr (setNextPC m (cpuAdvance s 4).pc) 13#5 (s.reg 12#5 + s.reg 16#5)) :=
    exec_RTYPE _ s (hagree.regs.next _) 16#5 12#5 13#5 .ADD
  obtain ⟨m1, hret, hboard1, hagree1⟩ :=
    retire_gpr m s hagree hboard 4 i04 13#5 (s.reg 12#5 + s.reg 16#5) hexec
  have hstep := stepScalar_base m m1 s hagree hboard hpc2
    (by rw [hpc]; exact hWin.offset (k := 4) (size := 4) (by decide))
    (fun _ => by rw [hpc]; exact codeSpan_ok hWin hImgRead hPad42 hPad43 4 4 (by decide))
    (fun _ => by rw [hpc]; exact codeSpan_ok hWin hImgRead hPad42 hPad43 4 2 (by decide))
    (fun _ => by
      rw [hpc, BitVec.add_assoc, show BitVec.ofNat 64 4 + 2#64 = BitVec.ofNat 64 6 from rfl]
      exact codeSpan_ok hWin hImgRead hPad42 hPad43 6 2 (by decide))
    0x010606b3#32 hread4 hnrvc i04 (dec_04 m hboard) hret
  rw [← cpuStep_i04 s] at hagree1
  exact ⟨m1, hstep, hboard1, hagree1⟩

private theorem step_08 (canRead : Addr → Nat → Bool) (isMinimal : Bool)
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hplaced : Placed isMinimal base s)
    (hImgRead : ∀ p, Within base.toNat 42 p → canRead p 1 = true)
    (hPad42 : canRead (base + 42#64) 1 = true) (hPad43 : canRead (base + 43#64) 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 8) :
    let s1 := cpuStep s i08
    ∃ m1, stepScalar.run m = .ok (some i08) m1 ∧
      ScalarBoard m1 ∧ StateAgrees canRead m1 s1 := by
  have hWin := hplaced.1
  have hBase4 := hplaced.2.1
  have hMem := hplaced.2.2
  have hpc2 : s.pc.toNat % 2 = 0 := by
    rw [hpc]; exact pc_mod2_at base hBase4 hWin 8 (by decide) (by decide)
  have hread4 : readValue s.mem s.pc 4 = 0x0106f363#32 := by
    rw [hpc, readValue_code_4 s base 42 (linkedByte isMinimal) 8 (by decide) hMem]
    exact lw_08 isMinimal
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, readValue_code_2 s base 42 (linkedByte isMinimal) 8 (by decide) hMem]
    exact nrvc_08 isMinimal
  have hse6 : (6#13 : BitVec 13).signExtend 64 = 6#64 := rfl
  let next := setNextPC m (cpuAdvance s 4).pc
  have hexec : (executeSupported i08).run next =
      .ok (.Retire_Success ())
        (if decide ((s.reg 16#5).toNat ≤ (s.reg 13#5).toNat) then setNextPC next (s.pc + 6#64)
         else next) := by
    have hb1 := hboard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 4).pc)
    have hr1 := hagree.regs.next (cpuAdvance s 4).pc
    have hpc2' : s.pc.toNat % 2 = 0 := hpc2
    have he := run_BTYPE_BGEU next s hr1 hb1 13#5 16#5 6#13 (by rw [hse6]; decide) hpc2'
    rw [hse6] at he
    by_cases hge : (s.reg 16#5).toNat ≤ (s.reg 13#5).toNat <;> simp [hge] at he ⊢ <;> exact he
  obtain ⟨m1, hret, hboard1, hagree1⟩ :=
    retire_branch m s hagree hboard 4 i08 (decide ((s.reg 16#5).toNat ≤ (s.reg 13#5).toNat))
      (s.pc + 6#64) hexec
  have hstep := stepScalar_base m m1 s hagree hboard hpc2
    (by rw [hpc]; exact hWin.offset (k := 8) (size := 4) (by decide))
    (fun _ => by rw [hpc]; exact codeSpan_ok hWin hImgRead hPad42 hPad43 8 4 (by decide))
    (fun _ => by rw [hpc]; exact codeSpan_ok hWin hImgRead hPad42 hPad43 8 2 (by decide))
    (fun _ => by
      rw [hpc, BitVec.add_assoc, show BitVec.ofNat 64 8 + 2#64 = BitVec.ofNat 64 10 from rfl]
      exact codeSpan_ok hWin hImgRead hPad42 hPad43 10 2 (by decide))
    0x0106f363#32 hread4 hnrvc i08 (dec_08 m hboard) hret
  have hcpu_eq : { s with
      pc := if decide ((s.reg 16#5).toNat ≤ (s.reg 13#5).toNat) = true then s.pc + 6#64
            else (cpuAdvance s 4).pc } = cpuStep s i08 := by
    by_cases hge : (s.reg 16#5).toNat ≤ (s.reg 13#5).toNat <;> simp [cpuStep_i08, hge]
  rw [hcpu_eq] at hagree1
  exact ⟨m1, hstep, hboard1, hagree1⟩

private theorem step_0e (canRead : Addr → Nat → Bool) (isMinimal : Bool)
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hplaced : Placed isMinimal base s)
    (hImgRead : ∀ p, Within base.toNat 42 p → canRead p 1 = true)
    (hPad42 : canRead (base + 42#64) 1 = true) (hPad43 : canRead (base + 43#64) 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 14)
    (hwinG : RAMWindow (s.reg 10#5 + 16#64) 8)
    (halG : (s.reg 10#5 + 16#64).toNat % 8 = 0)
    (hmapG : canReadSpan canRead (s.reg 10#5 + 16#64) 8 = true) :
    let s1 := cpuStep s i0e
    ∃ m1, stepScalar.run m = .ok (some i0e) m1 ∧
      ScalarBoard m1 ∧ StateAgrees canRead m1 s1 := by
  have hWin := hplaced.1
  have hBase4 := hplaced.2.1
  have hMem := hplaced.2.2
  have hpc2 : s.pc.toNat % 2 = 0 := by
    rw [hpc]; exact pc_mod2_at base hBase4 hWin 14 (by decide) (by decide)
  have hread2 : readValue s.mem s.pc 2 = 0x6918#16 := by
    rw [hpc, readValue_code_2 s base 42 (linkedByte isMinimal) 14 (by decide) hMem]
    exact lh_0e isMinimal
  let exp : instruction := .Make_instruction_L (.LOAD (16#12, .Regidx 10#5, .Regidx 14#5, false, 8))
  let next := setNextPC m (cpuAdvance s 2).pc
  have hexpand : (executeSupported i0e).run next = .ok (.ExecuteAs exp) next := by
    simp [executeSupported, executeScalar, exp, creg2reg_idx, zero_extend, Sail.BitVec.zeroExtend]
  have h16 : (16#12 : BitVec 12).signExtend 64 = 16#64 := rfl
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ()) (writeGpr next 14#5 (read64Mem s.mem (s.reg 10#5 + 16#64))) := by
    have hb1 := hboard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 2).pc)
    have hr1 := hagree.regs.next (cpuAdvance s 2).pc
    have hram1 := hagree.ram.of_mem_eq (after := next) rfl
    simpa [exp, h16] using execute_LOAD8_RAM next s 10#5 14#5 16#12 hb1 hr1 hram1
      (by simpa [h16] using hwinG) (by simpa [h16] using halG) (by simpa [h16] using hmapG)
  obtain ⟨m1, hret, hboard1, hagree1⟩ :=
    retire_gpr_expanded m s hagree hboard 2 i0e exp 14#5 (read64Mem s.mem (s.reg 10#5 + 16#64)) hexpand hexec
  have hstep := stepScalar_rvc m m1 s hagree hboard hpc2
    (by rw [hpc]; exact hWin.offset (k := 14) (size := 2) (by decide))
    (fun _ => by rw [hpc]; exact hWin.offset (k := 14) (size := 4) (by decide))
    (fun _ => by rw [hpc]; exact codeSpan_ok hWin hImgRead hPad42 hPad43 14 2 (by decide))
    (fun _ => by rw [hpc]; exact codeSpan_ok hWin hImgRead hPad42 hPad43 14 4 (by decide))
    0x6918#16 hread2 (by decide) i0e (dec_0e m hboard) hret
  rw [← cpuStep_i0e s] at hagree1
  exact ⟨m1, hstep, hboard1, hagree1⟩

private theorem step_10 (canRead : Addr → Nat → Bool) (isMinimal : Bool)
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hplaced : Placed isMinimal base s)
    (hImgRead : ∀ p, Within base.toNat 42 p → canRead p 1 = true)
    (hPad42 : canRead (base + 42#64) 1 = true) (hPad43 : canRead (base + 43#64) 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 16) :
    let s1 := cpuStep s i10
    ∃ m1, stepScalar.run m = .ok (some i10) m1 ∧
      ScalarBoard m1 ∧ StateAgrees canRead m1 s1 := by
  have hWin := hplaced.1
  have hBase4 := hplaced.2.1
  have hMem := hplaced.2.2
  have hpc2 : s.pc.toNat % 2 = 0 := by
    rw [hpc]; exact pc_mod2_at base hBase4 hWin 16 (by decide) (by decide)
  have hread4 : readValue s.mem s.pc 4 = 0x00e6eb63#32 := by
    rw [hpc, readValue_code_4 s base 42 (linkedByte isMinimal) 16 (by decide) hMem]
    exact lw_10 isMinimal
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, readValue_code_2 s base 42 (linkedByte isMinimal) 16 (by decide) hMem]
    exact nrvc_10 isMinimal
  have hse22 : (22#13 : BitVec 13).signExtend 64 = 22#64 := rfl
  have htgt : s.pc + (22#13 : BitVec 13).signExtend 64 = base + BitVec.ofNat 64 38 := by
    rw [hpc, hse22, BitVec.add_assoc]; rfl
  have hal_tgt : Sail.BitVec.access (s.pc + (22#13 : BitVec 13).signExtend 64) 0 = 0#1 := by
    rw [htgt]
    have htgt2 : (base + BitVec.ofNat 64 38).toNat % 2 = 0 :=
      pc_mod2_at base hBase4 hWin 38 (by decide) (by decide)
    have hb : (base + BitVec.ofNat 64 38)[0] = false := by
      rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero, htgt2]; rfl
    exact congrArg BitVec.ofBool hb
  let next := setNextPC m (cpuAdvance s 4).pc
  have hexec : (executeSupported i10).run next =
      .ok (.Retire_Success ())
        (if decide ((s.reg 13#5).toNat < (s.reg 14#5).toNat) then setNextPC next (s.pc + 22#64)
         else next) := by
    have hb1 := (hboard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 4).pc)).bare
    have hr1 := hagree.regs.next (cpuAdvance s 4).pc
    have he := exec_BLTU next s hr1 hb1 22#13 14#5 13#5 hal_tgt
    rw [hse22] at he
    by_cases hlt : (s.reg 13#5).toNat < (s.reg 14#5).toNat <;> simp [hlt] at he ⊢ <;> exact he
  obtain ⟨m1, hret, hboard1, hagree1⟩ :=
    retire_branch m s hagree hboard 4 i10 (decide ((s.reg 13#5).toNat < (s.reg 14#5).toNat))
      (s.pc + 22#64) hexec
  have hstep := stepScalar_base m m1 s hagree hboard hpc2
    (by rw [hpc]; exact hWin.offset (k := 16) (size := 4) (by decide))
    (fun _ => by rw [hpc]; exact codeSpan_ok hWin hImgRead hPad42 hPad43 16 4 (by decide))
    (fun _ => by rw [hpc]; exact codeSpan_ok hWin hImgRead hPad42 hPad43 16 2 (by decide))
    (fun _ => by
      rw [hpc, BitVec.add_assoc, show BitVec.ofNat 64 16 + 2#64 = BitVec.ofNat 64 18 from rfl]
      exact codeSpan_ok hWin hImgRead hPad42 hPad43 18 2 (by decide))
    0x00e6eb63#32 hread4 hnrvc i10 (dec_10 m hboard) hret
  have hcpu_eq : { s with
      pc := if decide ((s.reg 13#5).toNat < (s.reg 14#5).toNat) = true then s.pc + 22#64
            else (cpuAdvance s 4).pc } = cpuStep s i10 := by
    by_cases hlt : (s.reg 13#5).toNat < (s.reg 14#5).toNat <;> simp [cpuStep_i10, hlt]
  rw [hcpu_eq] at hagree1
  exact ⟨m1, hstep, hboard1, hagree1⟩

private theorem step_14 (canRead : Addr → Nat → Bool) (isMinimal : Bool)
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hplaced : Placed isMinimal base s)
    (hImgRead : ∀ p, Within base.toNat 42 p → canRead p 1 = true)
    (hPad42 : canRead (base + 42#64) 1 = true) (hPad43 : canRead (base + 43#64) 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 20) :
    let s1 := cpuStep s i14
    ∃ m1, stepScalar.run m = .ok (some i14) m1 ∧
      ScalarBoard m1 ∧ StateAgrees canRead m1 s1 := by
  have hWin := hplaced.1
  have hBase4 := hplaced.2.1
  have hMem := hplaced.2.2
  have hpc2 : s.pc.toNat % 2 = 0 := by
    rw [hpc]; exact pc_mod2_at base hBase4 hWin 20 (by decide) (by decide)
  have hread2 : readValue s.mem s.pc 2 = 0x8e99#16 := by
    rw [hpc, readValue_code_2 s base 42 (linkedByte isMinimal) 20 (by decide) hMem]
    exact lh_14 isMinimal
  let exp : instruction := .Make_instruction_R (.RTYPE (.Regidx 14#5, .Regidx 13#5, .Regidx 13#5, .SUB))
  let next := setNextPC m (cpuAdvance s 2).pc
  have hexpand : (executeSupported i14).run next = .ok (.ExecuteAs exp) next := by
    simp [executeSupported, executeScalar, exp, creg2reg_idx, zero_extend, Sail.BitVec.zeroExtend]
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ()) (writeGpr next 13#5 (s.reg 13#5 - s.reg 14#5)) :=
    exec_RTYPE next s (hagree.regs.next _) 14#5 13#5 13#5 .SUB
  obtain ⟨m1, hret, hboard1, hagree1⟩ :=
    retire_gpr_expanded m s hagree hboard 2 i14 exp 13#5 (s.reg 13#5 - s.reg 14#5) hexpand hexec
  have hstep := stepScalar_rvc m m1 s hagree hboard hpc2
    (by rw [hpc]; exact hWin.offset (k := 20) (size := 2) (by decide))
    (fun _ => by rw [hpc]; exact hWin.offset (k := 20) (size := 4) (by decide))
    (fun _ => by rw [hpc]; exact codeSpan_ok hWin hImgRead hPad42 hPad43 20 2 (by decide))
    (fun _ => by rw [hpc]; exact codeSpan_ok hWin hImgRead hPad42 hPad43 20 4 (by decide))
    0x8e99#16 hread2 (by decide) i14 (dec_14 m hboard) hret
  rw [← cpuStep_i14 s] at hagree1
  exact ⟨m1, hstep, hboard1, hagree1⟩

private theorem step_16 (canRead : Addr → Nat → Bool) (isMinimal : Bool)
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hplaced : Placed isMinimal base s)
    (hImgRead : ∀ p, Within base.toNat 42 p → canRead p 1 = true)
    (hPad42 : canRead (base + 42#64) 1 = true) (hPad43 : canRead (base + 43#64) 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 22)
    (hwinSD : RAMWindow (s.reg 10#5 + 416#64) 8)
    (halSD : (s.reg 10#5 + 416#64).toNat % 8 = 0)
    (hmapSD : canReadSpan canRead (s.reg 10#5 + 416#64) 8 = true) :
    let s1 := cpuStep s i16
    ∃ m1, stepScalar.run m = .ok (some i16) m1 ∧
      ScalarBoard m1 ∧ StateAgrees canRead m1 s1 := by
  have hWin := hplaced.1
  have hBase4 := hplaced.2.1
  have hMem := hplaced.2.2
  have hpc2 : s.pc.toNat % 2 = 0 := by
    rw [hpc]; exact pc_mod2_at base hBase4 hWin 22 (by decide) (by decide)
  have hread4 : readValue s.mem s.pc 4 = 0x1a053703#32 := by
    rw [hpc, readValue_code_4 s base 42 (linkedByte isMinimal) 22 (by decide) hMem]
    exact lw_16 isMinimal
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, readValue_code_2 s base 42 (linkedByte isMinimal) 22 (by decide) hMem]
    exact nrvc_16 isMinimal
  have h416 : (416#12 : BitVec 12).signExtend 64 = 416#64 := rfl
  have hexec : (executeSupported i16).run (setNextPC m (cpuAdvance s 4).pc) =
      .ok (.Retire_Success ())
        (writeGpr (setNextPC m (cpuAdvance s 4).pc) 14#5 (read64Mem s.mem (s.reg 10#5 + 416#64))) := by
    have hb1 := hboard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 4).pc)
    have hr1 := hagree.regs.next (cpuAdvance s 4).pc
    have hram1 := hagree.ram.of_mem_eq (after := setNextPC m (cpuAdvance s 4).pc) rfl
    simpa [i16, h416] using execute_LOAD8_RAM _ s 10#5 14#5 416#12 hb1 hr1 hram1
      (by simpa [h416] using hwinSD) (by simpa [h416] using halSD) (by simpa [h416] using hmapSD)
  obtain ⟨m1, hret, hboard1, hagree1⟩ :=
    retire_gpr m s hagree hboard 4 i16 14#5 (read64Mem s.mem (s.reg 10#5 + 416#64)) hexec
  have hstep := stepScalar_base m m1 s hagree hboard hpc2
    (by rw [hpc]; exact hWin.offset (k := 22) (size := 4) (by decide))
    (fun h => by rw [hpc, pc_align4_iff base hBase4 hWin 22 (by decide)] at h; contradiction)
    (fun _ => by rw [hpc]; exact codeSpan_ok hWin hImgRead hPad42 hPad43 22 2 (by decide))
    (fun _ => by
      rw [hpc, BitVec.add_assoc, show BitVec.ofNat 64 22 + 2#64 = BitVec.ofNat 64 24 from rfl]
      exact codeSpan_ok hWin hImgRead hPad42 hPad43 24 2 (by decide))
    0x1a053703#32 hread4 hnrvc i16 (dec_16 m hboard) hret
  rw [← cpuStep_i16 s] at hagree1
  exact ⟨m1, hstep, hboard1, hagree1⟩

private theorem step_1a (canRead : Addr → Nat → Bool) (isMinimal : Bool)
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hplaced : Placed isMinimal base s)
    (hImgRead : ∀ p, Within base.toNat 42 p → canRead p 1 = true)
    (hPad42 : canRead (base + 42#64) 1 = true) (hPad43 : canRead (base + 43#64) 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 26)
    (hnz : s.reg 14#5 ≠ 0#64) :
    let s1 := cpuStep s i1a
    ∃ m1, stepScalar.run m = .ok (some i1a) m1 ∧
      ScalarBoard m1 ∧ StateAgrees canRead m1 s1 := by
  have hWin := hplaced.1
  have hBase4 := hplaced.2.1
  have hMem := hplaced.2.2
  have hpc2 : s.pc.toNat % 2 = 0 := by
    rw [hpc]; exact pc_mod2_at base hBase4 hWin 26 (by decide) (by decide)
  have hread4 : readValue s.mem s.pc 4 = 0x02e6d6b3#32 := by
    rw [hpc, readValue_code_4 s base 42 (linkedByte isMinimal) 26 (by decide) hMem]
    exact lw_1a isMinimal
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, readValue_code_2 s base 42 (linkedByte isMinimal) 26 (by decide) hMem]
    exact nrvc_1a isMinimal
  have hexec : (executeSupported i1a).run (setNextPC m (cpuAdvance s 4).pc) =
      .ok (.Retire_Success ())
        (writeGpr (setNextPC m (cpuAdvance s 4).pc) 13#5
          (BitVec.ofNat 64 ((s.reg 13#5).toNat / (s.reg 14#5).toNat))) :=
    exec_DIVU _ s (hagree.regs.next _) 14#5 13#5 13#5 hnz
  obtain ⟨m1, hret, hboard1, hagree1⟩ :=
    retire_gpr m s hagree hboard 4 i1a 13#5
      (BitVec.ofNat 64 ((s.reg 13#5).toNat / (s.reg 14#5).toNat)) hexec
  have hstep := stepScalar_base m m1 s hagree hboard hpc2
    (by rw [hpc]; exact hWin.offset (k := 26) (size := 4) (by decide))
    (fun h => by rw [hpc, pc_align4_iff base hBase4 hWin 26 (by decide)] at h; contradiction)
    (fun _ => by rw [hpc]; exact codeSpan_ok hWin hImgRead hPad42 hPad43 26 2 (by decide))
    (fun _ => by
      rw [hpc, BitVec.add_assoc, show BitVec.ofNat 64 26 + 2#64 = BitVec.ofNat 64 28 from rfl]
      exact codeSpan_ok hWin hImgRead hPad42 hPad43 28 2 (by decide))
    0x02e6d6b3#32 hread4 hnrvc i1a (dec_1a m hboard) hret
  have hcpu_eq : cpuPut (cpuAdvance s 4) 13#5
      (BitVec.ofNat 64 ((s.reg 13#5).toNat / (s.reg 14#5).toNat)) = cpuStep s i1a := by
    simp [cpuStep_i1a, hnz]
  rw [hcpu_eq] at hagree1
  exact ⟨m1, hstep, hboard1, hagree1⟩

private theorem step_1e (canRead : Addr → Nat → Bool) (isMinimal : Bool)
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hplaced : Placed isMinimal base s)
    (hImgRead : ∀ p, Within base.toNat 42 p → canRead p 1 = true)
    (hPad42 : canRead (base + 42#64) 1 = true) (hPad43 : canRead (base + 43#64) 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 30) :
    let s1 := cpuStep s (i1e isMinimal)
    ∃ m1, stepScalar.run m = .ok (some (i1e isMinimal)) m1 ∧
      ScalarBoard m1 ∧ StateAgrees canRead m1 s1 := by
  have hWin := hplaced.1
  have hBase4 := hplaced.2.1
  have hMem := hplaced.2.2
  let sh : BitVec 6 := if isMinimal then 3#6 else 5#6
  let hw16 : BitVec 16 := if isMinimal then 0x828d#16 else 0x8295#16
  let exp : instruction := .Make_instruction_S (.SHIFTIOP (sh, .Regidx 13#5, .Regidx 13#5, .SRLI))
  have hpc2 : s.pc.toNat % 2 = 0 := by
    rw [hpc]; exact pc_mod2_at base hBase4 hWin 30 (by decide) (by decide)
  have hread2 : readValue s.mem s.pc 2 = hw16 := by
    rw [hpc, readValue_code_2 s base 42 (linkedByte isMinimal) 30 (by decide) hMem]
    cases isMinimal
    · exact lh_1e_false
    · exact lh_1e_true
  have hrvc : isRVC hw16 = true := by cases isMinimal <;> decide
  have hdec : (ext_decode_compressed hw16).run m = .ok (i1e isMinimal) m := by
    cases isMinimal
    · exact dec_1e_false m hboard
    · exact dec_1e_true m hboard
  let next := setNextPC m (cpuAdvance s 2).pc
  have hexpand : (executeSupported (i1e isMinimal)).run next = .ok (.ExecuteAs exp) next := by
    cases isMinimal <;>
      simp [exp, sh, executeSupported, executeScalar, creg2reg_idx, zero_extend,
        Sail.BitVec.zeroExtend]
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ()) (writeGpr next 13#5 (s.reg 13#5 >>> sh.toNat)) :=
    exec_SHIFTIOP next s (hagree.regs.next (cpuAdvance s 2).pc) sh 13#5 13#5 .SRLI
  obtain ⟨m1, hret, hboard1, hagree1⟩ :=
    retire_gpr_expanded m s hagree hboard 2 (i1e isMinimal) exp 13#5 (s.reg 13#5 >>> sh.toNat)
      hexpand hexec
  have hstep := stepScalar_rvc m m1 s hagree hboard hpc2
    (by rw [hpc]; exact hWin.offset (k := 30) (size := 2) (by decide))
    (fun _ => by rw [hpc]; exact hWin.offset (k := 30) (size := 4) (by decide))
    (fun _ => by rw [hpc]; exact codeSpan_ok hWin hImgRead hPad42 hPad43 30 2 (by decide))
    (fun _ => by rw [hpc]; exact codeSpan_ok hWin hImgRead hPad42 hPad43 30 4 (by decide))
    hw16 hread2 hrvc (i1e isMinimal) hdec hret
  have hcpu_eq : cpuPut (cpuAdvance s 2) 13#5 (s.reg 13#5 >>> sh.toNat) = cpuStep s (i1e isMinimal) := by
    cases isMinimal <;> simp [sh, cpuStep_i1e] <;> rfl
  rw [hcpu_eq] at hagree1
  exact ⟨m1, hstep, hboard1, hagree1⟩

private theorem step_20 (canRead : Addr → Nat → Bool) (isMinimal : Bool)
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hplaced : Placed isMinimal base s)
    (hImgRead : ∀ p, Within base.toNat 42 p → canRead p 1 = true)
    (hPad42 : canRead (base + 42#64) 1 = true) (hPad43 : canRead (base + 43#64) 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 32) :
    let s1 := cpuStep s i20
    ∃ m1, stepScalar.run m = .ok (some i20) m1 ∧
      ScalarBoard m1 ∧ StateAgrees canRead m1 s1 := by
  have hWin := hplaced.1
  have hBase4 := hplaced.2.1
  have hMem := hplaced.2.2
  have hpc2 : s.pc.toNat % 2 = 0 := by
    rw [hpc]; exact pc_mod2_at base hBase4 hWin 32 (by decide) (by decide)
  have hread4 : readValue s.mem s.pc 4 = 0x00b6b533#32 := by
    rw [hpc, readValue_code_4 s base 42 (linkedByte isMinimal) 32 (by decide) hMem]
    exact lw_20 isMinimal
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, readValue_code_2 s base 42 (linkedByte isMinimal) 32 (by decide) hMem]
    exact nrvc_20 isMinimal
  let res : Addr := if (s.reg 13#5).toNat < (s.reg 11#5).toNat then 1#64 else 0#64
  have hexec : (executeSupported i20).run (setNextPC m (cpuAdvance s 4).pc) =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m (cpuAdvance s 4).pc) 10#5 res) :=
    exec_RTYPE _ s (hagree.regs.next _) 11#5 13#5 10#5 .SLTU
  obtain ⟨m1, hret, hboard1, hagree1⟩ :=
    retire_gpr m s hagree hboard 4 i20 10#5 res hexec
  have hstep := stepScalar_base m m1 s hagree hboard hpc2
    (by rw [hpc]; exact hWin.offset (k := 32) (size := 4) (by decide))
    (fun _ => by rw [hpc]; exact codeSpan_ok hWin hImgRead hPad42 hPad43 32 4 (by decide))
    (fun _ => by rw [hpc]; exact codeSpan_ok hWin hImgRead hPad42 hPad43 32 2 (by decide))
    (fun _ => by
      rw [hpc, BitVec.add_assoc, show BitVec.ofNat 64 32 + 2#64 = BitVec.ofNat 64 34 from rfl]
      exact codeSpan_ok hWin hImgRead hPad42 hPad43 34 2 (by decide))
    0x00b6b533#32 hread4 hnrvc i20 (dec_20 m hboard) hret
  rw [← cpuStep_i20 s] at hagree1
  exact ⟨m1, hstep, hboard1, hagree1⟩

private theorem step_26 (canRead : Addr → Nat → Bool) (isMinimal : Bool)
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hplaced : Placed isMinimal base s)
    (hImgRead : ∀ p, Within base.toNat 42 p → canRead p 1 = true)
    (hPad42 : canRead (base + 42#64) 1 = true) (hPad43 : canRead (base + 43#64) 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 38) :
    let s1 := cpuStep s i26
    ∃ m1, stepScalar.run m = .ok (some i26) m1 ∧
      ScalarBoard m1 ∧ StateAgrees canRead m1 s1 := by
  have hWin := hplaced.1
  have hMem := hplaced.2.2
  let exp : instruction := .Make_instruction_I (.ITYPE (1#12, zreg, .Regidx 10#5, .ADDI))
  have hpc2 : s.pc.toNat % 2 = 0 := by
    rw [hpc]; exact pc_mod2_at base hplaced.2.1 hWin 38 (by decide) (by decide)
  have hread2 : readValue s.mem s.pc 2 = 0x4505#16 := by
    rw [hpc, readValue_code_2 s base 42 (linkedByte isMinimal) 38 (by decide) hMem]
    exact lh_26 isMinimal
  let next := setNextPC m (cpuAdvance s 2).pc
  have hexpand : (executeSupported i26).run next = .ok (.ExecuteAs exp) next := by
    simp [executeSupported, executeScalar, exp, sign_extend, Sail.BitVec.signExtend]
  have hexec : (executeSupported exp).run next = .ok (.Retire_Success ()) (writeGpr next 10#5 1#64) := by
    have hr1 := hagree.regs.next (cpuAdvance s 2).pc
    have hz : zreg = .Regidx 0#5 := rfl
    have h0 : s.reg 0#5 = 0#64 := by simp [CPU.reg]
    have he := exec_ITYPE next s hr1 1#12 0#5 10#5 .ADDI
    simp only [exp, hz]
    simpa [h0] using he
  obtain ⟨m1, hret, hboard1, hagree1⟩ :=
    retire_gpr_expanded m s hagree hboard 2 i26 exp 10#5 1#64 hexpand hexec
  have hstep := stepScalar_rvc m m1 s hagree hboard hpc2
    (by rw [hpc]; exact hWin.offset (k := 38) (size := 2) (by decide))
    (fun _ => by rw [hpc]; exact hWin.offset (k := 38) (size := 4) (by decide))
    (fun _ => by rw [hpc]; exact codeSpan_ok hWin hImgRead hPad42 hPad43 38 2 (by decide))
    (fun _ => by rw [hpc]; exact codeSpan_ok hWin hImgRead hPad42 hPad43 38 4 (by decide))
    0x4505#16 hread2 (by decide) i26 (dec_26 m hboard) hret
  rw [← cpuStep_i26 s] at hagree1
  exact ⟨m1, hstep, hboard1, hagree1⟩

private theorem step_ret (canRead : Addr → Nat → Bool) (isMinimal : Bool)
    (m : SailMachine) (s : CPU) (base : Addr) (off : Nat) (hoff : off = 36 ∨ off = 40)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hplaced : Placed isMinimal base s)
    (hImgRead : ∀ p, Within base.toNat 42 p → canRead p 1 = true)
    (hPad42 : canRead (base + 42#64) 1 = true) (hPad43 : canRead (base + 43#64) 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off)
    (hra : (s.reg 1#5).toNat % 2 = 0) :
    let s1 := cpuStep s i24
    ∃ m1, stepScalar.run m = .ok (some i24) m1 ∧
      ScalarBoard m1 ∧ StateAgrees canRead m1 s1 := by
  have hWin := hplaced.1
  have hMem := hplaced.2.2
  let exp : instruction := .Make_instruction_J (.JALR (0#12, .Regidx 1#5, zreg))
  have hoff_lt : off < 44 := by rcases hoff with rfl | rfl <;> decide
  have hoff_even : off % 2 = 0 := by rcases hoff with rfl | rfl <;> decide
  have hpc2 : s.pc.toNat % 2 = 0 := by
    rw [hpc]; exact pc_mod2_at base hplaced.2.1 hWin off hoff_lt hoff_even
  have hread2 : readValue s.mem s.pc 2 = 0x8082#16 := by
    rcases hoff with rfl | rfl
    · rw [hpc, readValue_code_2 s base 42 (linkedByte isMinimal) 36 (by decide) hMem]
      exact lh_24 isMinimal
    · rw [hpc, readValue_code_2 s base 42 (linkedByte isMinimal) 40 (by decide) hMem]
      exact lh_28 isMinimal
  let next := setNextPC m (cpuAdvance s 2).pc
  have hexpand : (executeSupported i24).run next = .ok (.ExecuteAs exp) next := by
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
    retire_jump_expanded m s hagree hboard 2 i24 exp (s.reg 1#5) hexpand hexec
  have hstep := stepScalar_rvc m m1 s hagree hboard hpc2
    (by rw [hpc]; rcases hoff with rfl | rfl <;> exact hWin.offset (size := 2) (by decide))
    (fun _ => by rw [hpc]; rcases hoff with rfl | rfl <;> exact hWin.offset (size := 4) (by decide))
    (fun _ => by rw [hpc]; rcases hoff with rfl | rfl <;> exact codeSpan_ok hWin hImgRead hPad42 hPad43 _ 2 (by decide))
    (fun _ => by rw [hpc]; rcases hoff with rfl | rfl <;> exact codeSpan_ok hWin hImgRead hPad42 hPad43 _ 4 (by decide))
    0x8082#16 hread2 (by decide) i24 (dec_24 m hboard) hret
  rw [← cpuStep_i24 s] at hagree1
  exact ⟨m1, hstep, hboard1, hagree1⟩

/-! ### Main Evaluation & Contract Proofs -/

private theorem mem_dataBytes_iff (e : Env) (w : Bool) (evs : List Contract.Event)
    (p : Lantern.Reference.Address) (hp : p ∈ Contract.dataBytes e w evs) :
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

private theorem eval_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args) (beforeGenesis : Bool)
    (hbranch : if beforeGenesis = true
      then a.currentTimeMs + maxGossipClockDisparity m a < genesisTimeMs m a
      else genesisTimeMs m a ≤ a.currentTimeMs + maxGossipClockDisparity m a)
    (hent : spec.entry m a) (hpm : PresetMatch e a.preset)
    (hadm : Admissible (argsList a) (spec.stackBound .riscv64 m a)
      (spec.readable m a) (spec.writable m a) e m) :
    let latest := a.currentTimeMs + maxGossipClockDisparity m a
    let expFlag :=
      if ((latest - genesisTimeMs m a) / slotDurationMs m a) >>> log2SlotsPerEpoch a.preset < a.epoch
      then 1 else 0
    ∃ fSail fCpu evs, SailWalk e.canRead e.sail e.cpu fSail fCpu evs ∧
      evs.flatMap Contract.Event.accesses =
        (if beforeGenesis = true then
          [{ write := false, address := addr (a.store + STORE_MAX_DISPARITY_OFFSET), bytes := 8 },
           { write := false, address := addr (a.store + STORE_GENESIS_TIME_MS_OFFSET), bytes := 8 }]
        else
          [{ write := false, address := addr (a.store + STORE_MAX_DISPARITY_OFFSET), bytes := 8 },
           { write := false, address := addr (a.store + STORE_GENESIS_TIME_MS_OFFSET), bytes := 8 },
           { write := false, address := addr (a.store + STORE_SLOT_DURATION_MS_OFFSET), bytes := 8 }]) ∧
      (project e fCpu evs).status = (if beforeGenesis = true then 1 else expFlag) ∧
      (project e fCpu evs).calls = [] ∧
      (project e fCpu evs).stack = 0 ∧
      (if beforeGenesis = true then evs.length = 7 else evs.length = 11) ∧
      (∀ p, fCpu.mem p = m p) ∧
      (∀ p ∈ (project e fCpu evs).reads, spec.readable m a p) ∧
      (project e fCpu evs).writes = [] ∧
      Contract.Returned e ⟨fSail, fCpu⟩ := by
  rcases hent with ⟨_ha_s, hfit_s, hep_lt, htime_lt, hdur_nz, hnoOv⟩
  obtain ⟨v, hv, hp_v, him⟩ := hpm
  have hMin_eq := variant_imageIdx_eq hv hp_v
  let isMin := decide (a.preset = .minimal)
  rcases him with ⟨htb, heoff, hview_eq, hboard_eq, hplaced_eq, himg_eq, hCanRW, _⟩
  have hboard : ScalarBoard e.sail := by
    have hb := hadm.board; rw [hboard_eq] at hb; exact hb
  have hagree : StateAgrees e.canRead e.sail e.cpu := by
    have hv' := hadm.view; rw [hview_eq] at hv'; exact hv'
  have hpl_all : Placed isMin e.base e.cpu ∧
      e.canRead (e.base + 42#64) 1 = true ∧ e.canRead (e.base + 43#64) 1 = true := by
    have hpl := hadm.placed; rw [hplaced_eq, hMin_eq] at hpl; exact hpl
  obtain ⟨hplaced, hPad42, hPad43⟩ := hpl_all
  have hImgRead : ∀ p, Within e.base.toNat 42 p → e.canRead p 1 = true := by
    have hi := hadm.imageRead; rw [himg_eq] at hi; exact hi

  let s0 := e.cpu
  have hpc0 : s0.pc = e.base + BitVec.ofNat 64 0 := by simpa [heoff] using hadm.pc
  have ha0 : s0.reg 10#5 = addr a.store :=
    hadm.argRegs 0 (by simp [argsList, IsFutureEpoch.argsList])
  have ha1 : s0.reg 11#5 = addr a.epoch :=
    hadm.argRegs 1 (by simp [argsList, IsFutureEpoch.argsList])
  have ha2 : s0.reg 12#5 = addr a.currentTimeMs :=
    hadm.argRegs 2 (by simp [argsList, IsFutureEpoch.argsList])
  have hra : (s0.reg 1#5).toNat % 2 = 0 := hadm.raEven

  have hsf : STORE_FIXED = 2224 := rfl
  have hdisp_off : STORE_MAX_DISPARITY_OFFSET = 640 := rfl
  have hgen_off : STORE_GENESIS_TIME_MS_OFFSET = 16 := rfl
  have hdur_off : STORE_SLOT_DURATION_MS_OFFSET = 416 := rfl
  have hfit_store_nat : a.store + STORE_FIXED ≤ 2 ^ 64 := by
    unfold Fits at hfit_s; exact hfit_s
  have hfit_disp : Fits (a.store + STORE_MAX_DISPARITY_OFFSET) 8 := by unfold Fits; omega
  have hfit_gen : Fits (a.store + STORE_GENESIS_TIME_MS_OFFSET) 8 := by unfold Fits; omega
  have hfit_dur : Fits (a.store + STORE_SLOT_DURATION_MS_OFFSET) 8 := by unfold Fits; omega

  have haddr_disp : s0.reg 10#5 + 640#64 = addr (a.store + STORE_MAX_DISPARITY_OFFSET) := by
    rw [ha0, hdisp_off]; exact addr_add_nat a.store 640 (by omega)
  have haddr_gen : s0.reg 10#5 + 16#64 = addr (a.store + STORE_GENESIS_TIME_MS_OFFSET) := by
    rw [ha0, hgen_off]; exact addr_add_nat a.store 16 (by omega)
  have haddr_dur : s0.reg 10#5 + 416#64 = addr (a.store + STORE_SLOT_DURATION_MS_OFFSET) := by
    rw [ha0, hdur_off]; exact addr_add_nat a.store 416 (by omega)

  have hcan_disp : ∀ j < 8, e.canRead (addr (a.store + STORE_MAX_DISPARITY_OFFSET) + BitVec.ofNat 64 j) 1 = true := by
    intro j hj
    apply hadm.readPerm
    rw [addr_add_nat _ j (by omega)]
    dsimp only [spec, IsFutureEpoch.spec, readable, Within, addr, Lantern.Reference.addr]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  have hcan_gen : ∀ j < 8, e.canRead (addr (a.store + STORE_GENESIS_TIME_MS_OFFSET) + BitVec.ofNat 64 j) 1 = true := by
    intro j hj
    apply hadm.readPerm
    rw [addr_add_nat _ j (by omega)]
    dsimp only [spec, IsFutureEpoch.spec, readable, Within, addr, Lantern.Reference.addr]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  have hcan_dur : ∀ j < 8, e.canRead (addr (a.store + STORE_SLOT_DURATION_MS_OFFSET) + BitVec.ofNat 64 j) 1 = true := by
    intro j hj
    apply hadm.readPerm
    rw [addr_add_nat _ j (by omega)]
    dsimp only [spec, IsFutureEpoch.spec, readable, Within, addr, Lantern.Reference.addr]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega

  have hwinD : RAMWindow (s0.reg 10#5 + 640#64) 8 := by
    rw [haddr_disp]
    exact ramWindow8_of (by dsimp only [addr, Lantern.Reference.addr]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show a.store + STORE_MAX_DISPARITY_OFFSET < 2 ^ 64 by omega)]; omega)
      hCanRW hcan_disp
  have halD : (s0.reg 10#5 + 640#64).toNat % 8 = 0 := by
    rw [haddr_disp]
    dsimp only [addr, Lantern.Reference.addr]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show a.store + STORE_MAX_DISPARITY_OFFSET < 2 ^ 64 by omega)]
    omega
  have hmapD : canReadSpan e.canRead (s0.reg 10#5 + 640#64) 8 = true := by
    rw [haddr_disp]; exact canReadSpan_of 8 hcan_disp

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

  -- Step 0 (off 0): ld a6, 640(a0)
  obtain ⟨m1, hstep0, hboard1, hagree1_0⟩ :=
    step_00 e.canRead isMin e.sail s0 e.base hagree hboard hplaced hImgRead hPad42 hPad43 hpc0
      hwinD halD hmapD
  obtain ⟨s1, hs1_eq⟩ : ∃ s1 : CPU, s1 = cpuStep s0 i00 := ⟨_, rfl⟩
  have hagree1 : StateAgrees e.canRead m1 s1 := hs1_eq ▸ hagree1_0
  have hs1_def : s1 = cpuPut (cpuAdvance s0 4) 16#5 (read64Mem s0.mem (s0.reg 10#5 + 640#64)) := by
    rw [hs1_eq, cpuStep_i00]
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 4 := by
    rw [hs1_def, cpuPut_pc]; simp [cpuAdvance, hpc0]
  have hs1_mem : s1.mem = s0.mem := by rw [hs1_def, cpuPut_mem, cpuAdvance_mem]
  have hs1_placed : Placed isMin e.base s1 :=
    ⟨hplaced.1, hplaced.2.1, fun i hi => by rw [hs1_mem]; exact hplaced.2.2 i hi⟩
  have hs1_a0 : s1.reg 10#5 = addr a.store := by rw [hs1_def, cpuPut_reg]; simp [ha0]
  have hs1_a1 : s1.reg 11#5 = addr a.epoch := by rw [hs1_def, cpuPut_reg]; simp [ha1]
  have hs1_a2 : s1.reg 12#5 = addr a.currentTimeMs := by rw [hs1_def, cpuPut_reg]; simp [ha2]
  have hs1_a6 : s1.reg 16#5 = BitVec.ofNat 64 (maxGossipClockDisparity m a) := by
    rw [hs1_def, cpuPut_reg]
    simp only [show ¬((16#5 : Reg) = 0) by decide, ↓reduceIte, haddr_disp]
    rw [show s0.mem = m from funext hadm.memory,
      read64Mem_eq_ofNat_u64At m (a.store + STORE_MAX_DISPARITY_OFFSET) hfit_disp]
    rfl
  have hs1_reg_ne : ∀ r : Reg, r ≠ 16#5 → s1.reg r = s0.reg r := by
    intro r hr; rw [hs1_def, cpuPut_reg_ne _ _ _ _ hr]; rfl

  -- Step 1 (off 4): add a3, a2, a6
  obtain ⟨m2, hstep1, hboard2, hagree2_0⟩ :=
    step_04 e.canRead isMin m1 s1 e.base hagree1 hboard1 hs1_placed hImgRead hPad42 hPad43 hs1_pc
  obtain ⟨s2, hs2_eq⟩ : ∃ s2 : CPU, s2 = cpuStep s1 i04 := ⟨_, rfl⟩
  have hagree2 : StateAgrees e.canRead m2 s2 := hs2_eq ▸ hagree2_0
  have hs2_def : s2 = cpuPut (cpuAdvance s1 4) 13#5 (s1.reg 12#5 + s1.reg 16#5) := by
    rw [hs2_eq, cpuStep_i04]
  have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 8 := by
    rw [hs2_def, cpuPut_pc]; simp [cpuAdvance, hs1_pc, BitVec.add_assoc]
  have hs2_mem : s2.mem = s0.mem := by rw [hs2_def, cpuPut_mem, cpuAdvance_mem, hs1_mem]
  have hs2_placed : Placed isMin e.base s2 :=
    ⟨hplaced.1, hplaced.2.1, fun i hi => by rw [hs2_mem]; exact hplaced.2.2 i hi⟩
  have hs2_a0 : s2.reg 10#5 = addr a.store := by rw [hs2_def, cpuPut_reg]; simp [hs1_a0]
  have hs2_a1 : s2.reg 11#5 = addr a.epoch := by rw [hs2_def, cpuPut_reg]; simp [hs1_a1]
  have hs2_a6 : s2.reg 16#5 = BitVec.ofNat 64 (maxGossipClockDisparity m a) := by
    rw [hs2_def, cpuPut_reg]; simp [hs1_a6]
  have hs2_a3 : s2.reg 13#5 = BitVec.ofNat 64 (a.currentTimeMs + maxGossipClockDisparity m a) := by
    rw [hs2_def, cpuPut_reg]
    simp only [show ¬((13#5 : Reg) = 0) by decide, ↓reduceIte, hs1_a2, hs1_a6]
    dsimp only [addr, Lantern.Reference.addr]
    exact (BitVec.ofNat_add _ _).symm
  have hs2_a3_toNat : (s2.reg 13#5).toNat = a.currentTimeMs + maxGossipClockDisparity m a := by
    rw [hs2_a3, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnoOv]
  have hs2_a6_toNat : (s2.reg 16#5).toNat = maxGossipClockDisparity m a := by
    rw [hs2_a6, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (maxGossipClockDisparity_lt m a)]
  have hs2_reg_ne : ∀ r : Reg, r ≠ 13#5 → s2.reg r = s1.reg r := by
    intro r hr; rw [hs2_def, cpuPut_reg_ne _ _ _ _ hr]; rfl

  -- Step 2 (off 8): bgeu a3, a6, +6 (always taken under `hnoOv`)
  obtain ⟨m3, hstep2, hboard3, hagree3_0⟩ :=
    step_08 e.canRead isMin m2 s2 e.base hagree2 hboard2 hs2_placed hImgRead hPad42 hPad43 hs2_pc
  obtain ⟨s3, hs3_eq⟩ : ∃ s3 : CPU, s3 = cpuStep s2 i08 := ⟨_, rfl⟩
  have hagree3 : StateAgrees e.canRead m3 s3 := hs3_eq ▸ hagree3_0
  have hs3_def : s3 =
      { s2 with pc := if (s2.reg 16#5).toNat ≤ (s2.reg 13#5).toNat then s2.pc + 6#64 else (cpuAdvance s2 4).pc } := by
    rw [hs3_eq, cpuStep_i08]
  have hbgeu_taken : (s2.reg 16#5).toNat ≤ (s2.reg 13#5).toNat := by
    rw [hs2_a6_toNat, hs2_a3_toNat]; omega
  have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 14 := by
    rw [hs3_def]; simp only [hbgeu_taken, ↓reduceIte, hs2_pc, BitVec.add_assoc]
    exact congrArg (e.base + ·) (by decide)
  have hs3_mem : s3.mem = s0.mem := by rw [hs3_def]; exact hs2_mem
  have hs3_placed : Placed isMin e.base s3 :=
    ⟨hplaced.1, hplaced.2.1, fun i hi => by rw [hs3_mem]; exact hplaced.2.2 i hi⟩
  have hs3_reg : ∀ r, s3.reg r = s2.reg r := fun r => by rw [hs3_def]; rfl
  have hs3_a0 : s3.reg 10#5 = addr a.store := by rw [hs3_reg, hs2_a0]
  have hs3_a1 : s3.reg 11#5 = addr a.epoch := by rw [hs3_reg, hs2_a1]
  have hs3_a3 : s3.reg 13#5 = BitVec.ofNat 64 (a.currentTimeMs + maxGossipClockDisparity m a) := by
    rw [hs3_reg, hs2_a3]
  have hs3_a3_toNat : (s3.reg 13#5).toNat = a.currentTimeMs + maxGossipClockDisparity m a := by
    rw [hs3_reg, hs2_a3_toNat]

  -- Step 3 (off 14): c.ld a4, 16(a0)
  obtain ⟨m4, hstep3, hboard4, hagree4_0⟩ :=
    step_0e e.canRead isMin m3 s3 e.base hagree3 hboard3 hs3_placed hImgRead hPad42 hPad43 hs3_pc
      (by rw [hs3_a0, ← ha0]; exact hwinG) (by rw [hs3_a0, ← ha0]; exact halG)
      (by rw [hs3_a0, ← ha0]; exact hmapG)
  obtain ⟨s4, hs4_eq⟩ : ∃ s4 : CPU, s4 = cpuStep s3 i0e := ⟨_, rfl⟩
  have hagree4 : StateAgrees e.canRead m4 s4 := hs4_eq ▸ hagree4_0
  have hs4_def : s4 = cpuPut (cpuAdvance s3 2) 14#5 (read64Mem s3.mem (s3.reg 10#5 + 16#64)) := by
    rw [hs4_eq, cpuStep_i0e]
  have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 16 := by
    rw [hs4_def, cpuPut_pc]; simp [cpuAdvance, hs3_pc, BitVec.add_assoc]
  have hs4_mem : s4.mem = s0.mem := by rw [hs4_def, cpuPut_mem, cpuAdvance_mem, hs3_mem]
  have hs4_placed : Placed isMin e.base s4 :=
    ⟨hplaced.1, hplaced.2.1, fun i hi => by rw [hs4_mem]; exact hplaced.2.2 i hi⟩
  have hs4_a0 : s4.reg 10#5 = addr a.store := by rw [hs4_def, cpuPut_reg]; simp [hs3_a0]
  have hs4_a1 : s4.reg 11#5 = addr a.epoch := by rw [hs4_def, cpuPut_reg]; simp [hs3_a1]
  have hs4_a3 : s4.reg 13#5 = BitVec.ofNat 64 (a.currentTimeMs + maxGossipClockDisparity m a) := by
    rw [hs4_def, cpuPut_reg]; simp [hs3_a3]
  have hs4_a3_toNat : (s4.reg 13#5).toNat = a.currentTimeMs + maxGossipClockDisparity m a := by
    rw [hs4_a3, ← hs3_a3, hs3_a3_toNat]
  have hs4_a4 : s4.reg 14#5 = BitVec.ofNat 64 (genesisTimeMs m a) := by
    rw [hs4_def, cpuPut_reg]
    simp only [show ¬((14#5 : Reg) = 0) by decide, ↓reduceIte, hs3_mem, hs3_a0, ← ha0, haddr_gen]
    rw [show s0.mem = m from funext hadm.memory,
      read64Mem_eq_ofNat_u64At m (a.store + STORE_GENESIS_TIME_MS_OFFSET) hfit_gen]
    rfl
  have hs4_a4_toNat : (s4.reg 14#5).toNat = genesisTimeMs m a := by
    rw [hs4_a4, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (genesisTimeMs_lt m a)]
  have hs4_reg_ne : ∀ r : Reg, r ≠ 14#5 → s4.reg r = s3.reg r := by
    intro r hr; rw [hs4_def, cpuPut_reg_ne _ _ _ _ hr]; rfl

  -- Step 4 (off 16): bltu a3, a4, +22
  obtain ⟨m5, hstep4, hboard5, hagree5_0⟩ :=
    step_10 e.canRead isMin m4 s4 e.base hagree4 hboard4 hs4_placed hImgRead hPad42 hPad43 hs4_pc
  obtain ⟨s5, hs5_eq⟩ : ∃ s5 : CPU, s5 = cpuStep s4 i10 := ⟨_, rfl⟩
  have hagree5 : StateAgrees e.canRead m5 s5 := hs5_eq ▸ hagree5_0
  have hs5_def : s5 =
      { s4 with pc := if (s4.reg 13#5).toNat < (s4.reg 14#5).toNat then s4.pc + 22#64 else (cpuAdvance s4 4).pc } := by
    rw [hs5_eq, cpuStep_i10]
  have hs5_mem : s5.mem = s0.mem := by rw [hs5_def]; exact hs4_mem
  have hs5_placed : Placed isMin e.base s5 :=
    ⟨hplaced.1, hplaced.2.1, fun i hi => by rw [hs5_mem]; exact hplaced.2.2 i hi⟩
  have hs5_reg : ∀ r, s5.reg r = s4.reg r := fun r => by rw [hs5_def]; rfl
  have hs5_a0 : s5.reg 10#5 = addr a.store := by rw [hs5_reg, hs4_a0]
  have hs5_a1 : s5.reg 11#5 = addr a.epoch := by rw [hs5_reg, hs4_a1]
  have hs5_a3 : s5.reg 13#5 = BitVec.ofNat 64 (a.currentTimeMs + maxGossipClockDisparity m a) := by
    rw [hs5_reg, hs4_a3]
  have hs5_a4 : s5.reg 14#5 = BitVec.ofNat 64 (genesisTimeMs m a) := by
    rw [hs5_reg, hs4_a4]
  have hcond_eq : (s4.reg 13#5).toNat < (s4.reg 14#5).toNat ↔
      a.currentTimeMs + maxGossipClockDisparity m a < genesisTimeMs m a := by
    rw [hs4_a3_toNat, hs4_a4_toNat]

  have hacc0 : dataAccessesAt s0 i00 = [⟨false, addr (a.store + STORE_MAX_DISPARITY_OFFSET), 8⟩] := by
    simp [dataAccessesAt, haddr_disp]
  have hacc1 : dataAccessesAt s1 i04 = [] := rfl
  have hacc2 : dataAccessesAt s2 i08 = [] := rfl
  have hacc3 : dataAccessesAt s3 i0e = [⟨false, addr (a.store + STORE_GENESIS_TIME_MS_OFFSET), 8⟩] := by
    simp [dataAccessesAt, hs3_a0, ← ha0, haddr_gen]
  have hacc4 : dataAccessesAt s4 i10 = [] := rfl

  have hread_disp_mem : ∀ p ∈ ({ write := false, address := addr (a.store + STORE_MAX_DISPARITY_OFFSET), bytes := 8 } : DataAccess).addresses,
      spec.readable m a p := by
    intro p hp
    simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
    obtain ⟨j, hj, rfl⟩ := hp
    rw [addr_add_nat _ j (by omega)]
    dsimp only [spec, IsFutureEpoch.spec, readable, Within, addr, Lantern.Reference.addr]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  have hread_gen_mem : ∀ p ∈ ({ write := false, address := addr (a.store + STORE_GENESIS_TIME_MS_OFFSET), bytes := 8 } : DataAccess).addresses,
      spec.readable m a p := by
    intro p hp
    simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
    obtain ⟨j, hj, rfl⟩ := hp
    rw [addr_add_nat _ j (by omega)]
    dsimp only [spec, IsFutureEpoch.spec, readable, Within, addr, Lantern.Reference.addr]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  have hread_dur_mem : ∀ p ∈ ({ write := false, address := addr (a.store + STORE_SLOT_DURATION_MS_OFFSET), bytes := 8 } : DataAccess).addresses,
      spec.readable m a p := by
    intro p hp
    simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
    obtain ⟨j, hj, rfl⟩ := hp
    rw [addr_add_nat _ j (by omega)]
    dsimp only [spec, IsFutureEpoch.spec, readable, Within, addr, Lantern.Reference.addr]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega

  cases beforeGenesis
  · -- After-genesis path (`genesisTimeMs ≤ latest`, branch not taken -> +0x14, 11 steps)
    have hle : genesisTimeMs m a ≤ a.currentTimeMs + maxGossipClockDisparity m a := by
      simpa using hbranch
    have hnot_lt : ¬((s4.reg 13#5).toNat < (s4.reg 14#5).toNat) := by
      rw [hcond_eq]; omega
    have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 20 := by
      rw [hs5_def]; simp only [hnot_lt, ↓reduceIte, cpuAdvance, hs4_pc, BitVec.add_assoc]
      exact congrArg (e.base + ·) (by decide)

    -- Step 5 (off 20): c.sub a3, a4
    obtain ⟨m6, hstep5, hboard6, hagree6_0⟩ :=
      step_14 e.canRead isMin m5 s5 e.base hagree5 hboard5 hs5_placed hImgRead hPad42 hPad43 hs5_pc
    obtain ⟨s6, hs6_eq⟩ : ∃ s6 : CPU, s6 = cpuStep s5 i14 := ⟨_, rfl⟩
    have hagree6 : StateAgrees e.canRead m6 s6 := hs6_eq ▸ hagree6_0
    have hs6_def : s6 = cpuPut (cpuAdvance s5 2) 13#5 (s5.reg 13#5 - s5.reg 14#5) := by
      rw [hs6_eq, cpuStep_i14]
    have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 22 := by
      rw [hs6_def, cpuPut_pc]; simp [cpuAdvance, hs5_pc, BitVec.add_assoc]
    have hs6_mem : s6.mem = s0.mem := by rw [hs6_def, cpuPut_mem, cpuAdvance_mem, hs5_mem]
    have hs6_placed : Placed isMin e.base s6 :=
      ⟨hplaced.1, hplaced.2.1, fun i hi => by rw [hs6_mem]; exact hplaced.2.2 i hi⟩
    have hs6_a0 : s6.reg 10#5 = addr a.store := by rw [hs6_def, cpuPut_reg]; simp [hs5_a0]
    have hs6_a1 : s6.reg 11#5 = addr a.epoch := by rw [hs6_def, cpuPut_reg]; simp [hs5_a1]
    have hs6_a3 : s6.reg 13#5 =
        BitVec.ofNat 64 (a.currentTimeMs + maxGossipClockDisparity m a) -
        BitVec.ofNat 64 (genesisTimeMs m a) := by
      rw [hs6_def, cpuPut_reg]
      simp only [show ¬((13#5 : Reg) = 0) by decide, ↓reduceIte, hs5_a3, hs5_a4]
    have hs6_a3_toNat : (s6.reg 13#5).toNat =
        a.currentTimeMs + maxGossipClockDisparity m a - genesisTimeMs m a := by
      rw [hs6_a3, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hnoOv, Nat.mod_eq_of_lt (genesisTimeMs_lt m a)]
      rw [show 2 ^ 64 - genesisTimeMs m a + (a.currentTimeMs + maxGossipClockDisparity m a) =
          (a.currentTimeMs + maxGossipClockDisparity m a - genesisTimeMs m a) + 2 ^ 64 by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hs6_reg_ne : ∀ r : Reg, r ≠ 13#5 → s6.reg r = s5.reg r := by
      intro r hr; rw [hs6_def, cpuPut_reg_ne _ _ _ _ hr]; rfl

    -- Step 6 (off 22): ld a4, 416(a0)
    obtain ⟨m7, hstep6, hboard7, hagree7_0⟩ :=
      step_16 e.canRead isMin m6 s6 e.base hagree6 hboard6 hs6_placed hImgRead hPad42 hPad43 hs6_pc
        (by rw [hs6_a0, ← ha0]; exact hwinSD) (by rw [hs6_a0, ← ha0]; exact halSD)
        (by rw [hs6_a0, ← ha0]; exact hmapSD)
    obtain ⟨s7, hs7_eq⟩ : ∃ s7 : CPU, s7 = cpuStep s6 i16 := ⟨_, rfl⟩
    have hagree7 : StateAgrees e.canRead m7 s7 := hs7_eq ▸ hagree7_0
    have hs7_def : s7 = cpuPut (cpuAdvance s6 4) 14#5 (read64Mem s6.mem (s6.reg 10#5 + 416#64)) := by
      rw [hs7_eq, cpuStep_i16]
    have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 26 := by
      rw [hs7_def, cpuPut_pc]; simp [cpuAdvance, hs6_pc, BitVec.add_assoc]
    have hs7_mem : s7.mem = s0.mem := by rw [hs7_def, cpuPut_mem, cpuAdvance_mem, hs6_mem]
    have hs7_placed : Placed isMin e.base s7 :=
      ⟨hplaced.1, hplaced.2.1, fun i hi => by rw [hs7_mem]; exact hplaced.2.2 i hi⟩
    have hs7_a1 : s7.reg 11#5 = addr a.epoch := by rw [hs7_def, cpuPut_reg]; simp [hs6_a1]
    have hs7_a3 : s7.reg 13#5 =
        BitVec.ofNat 64 (a.currentTimeMs + maxGossipClockDisparity m a) -
        BitVec.ofNat 64 (genesisTimeMs m a) := by
      rw [hs7_def, cpuPut_reg]; simp [hs6_a3]
    have hs7_a3_toNat : (s7.reg 13#5).toNat =
        a.currentTimeMs + maxGossipClockDisparity m a - genesisTimeMs m a := by
      rw [hs7_a3, ← hs6_a3, hs6_a3_toNat]
    have hs7_a4 : s7.reg 14#5 = BitVec.ofNat 64 (slotDurationMs m a) := by
      rw [hs7_def, cpuPut_reg]
      simp only [show ¬((14#5 : Reg) = 0) by decide, ↓reduceIte, hs6_mem, hs6_a0, ← ha0, haddr_dur]
      rw [show s0.mem = m from funext hadm.memory,
        read64Mem_eq_ofNat_u64At m (a.store + STORE_SLOT_DURATION_MS_OFFSET) hfit_dur]
      rfl
    have hs7_a4_nz : s7.reg 14#5 ≠ 0#64 := by
      rw [hs7_a4]
      intro h0
      have htn := congrArg BitVec.toNat h0
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (slotDurationMs_lt m a)] at htn
      exact absurd htn (Nat.ne_of_gt hdur_nz)
    have hs7_reg_ne : ∀ r : Reg, r ≠ 14#5 → s7.reg r = s6.reg r := by
      intro r hr; rw [hs7_def, cpuPut_reg_ne _ _ _ _ hr]; rfl

    -- Step 7 (off 26): divu a3, a3, a4
    obtain ⟨m8, hstep7, hboard8, hagree8_0⟩ :=
      step_1a e.canRead isMin m7 s7 e.base hagree7 hboard7 hs7_placed hImgRead hPad42 hPad43 hs7_pc hs7_a4_nz
    obtain ⟨s8, hs8_eq⟩ : ∃ s8 : CPU, s8 = cpuStep s7 i1a := ⟨_, rfl⟩
    have hagree8 : StateAgrees e.canRead m8 s8 := hs8_eq ▸ hagree8_0
    have hs8_def : s8 = cpuPut (cpuAdvance s7 4) 13#5
        (BitVec.ofNat 64 ((s7.reg 13#5).toNat / (s7.reg 14#5).toNat)) := by
      rw [hs8_eq, cpuStep_i1a]; simp [hs7_a4_nz]
    have hs8_pc : s8.pc = e.base + BitVec.ofNat 64 30 := by
      rw [hs8_def, cpuPut_pc]; simp [cpuAdvance, hs7_pc, BitVec.add_assoc]
    have hs8_mem : s8.mem = s0.mem := by rw [hs8_def, cpuPut_mem, cpuAdvance_mem, hs7_mem]
    have hs8_placed : Placed isMin e.base s8 :=
      ⟨hplaced.1, hplaced.2.1, fun i hi => by rw [hs8_mem]; exact hplaced.2.2 i hi⟩
    have hs8_a1 : s8.reg 11#5 = addr a.epoch := by rw [hs8_def, cpuPut_reg]; simp [hs7_a1]
    have hs8_a3 : s8.reg 13#5 =
        BitVec.ofNat 64 ((a.currentTimeMs + maxGossipClockDisparity m a - genesisTimeMs m a) / slotDurationMs m a) := by
      rw [hs8_def, cpuPut_reg]
      simp only [show ¬((13#5 : Reg) = 0) by decide, ↓reduceIte, hs7_a3_toNat, hs7_a4,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (slotDurationMs_lt m a)]
    have hs8_reg_ne : ∀ r : Reg, r ≠ 13#5 → s8.reg r = s7.reg r := by
      intro r hr; rw [hs8_def, cpuPut_reg_ne _ _ _ _ hr]; rfl

    -- Step 8 (off 30): c.srli a3, log2SlotsPerEpoch a.preset
    obtain ⟨m9, hstep8, hboard9, hagree9_0⟩ :=
      step_1e e.canRead isMin m8 s8 e.base hagree8 hboard8 hs8_placed hImgRead hPad42 hPad43 hs8_pc
    obtain ⟨s9, hs9_eq⟩ : ∃ s9 : CPU, s9 = cpuStep s8 (i1e isMin) := ⟨_, rfl⟩
    have hagree9 : StateAgrees e.canRead m9 s9 := hs9_eq ▸ hagree9_0
    have hsh_eq : (if isMin = true then 3 else 5) = log2SlotsPerEpoch a.preset := by
      cases hp : a.preset <;> simp [isMin, hp, log2SlotsPerEpoch]
    have hs9_def : s9 = cpuPut (cpuAdvance s8 2) 13#5 (s8.reg 13#5 >>> log2SlotsPerEpoch a.preset) := by
      rw [hs9_eq, cpuStep_i1e, hsh_eq]
    have hs9_pc : s9.pc = e.base + BitVec.ofNat 64 32 := by
      rw [hs9_def, cpuPut_pc]; simp [cpuAdvance, hs8_pc, BitVec.add_assoc]
    have hs9_mem : s9.mem = s0.mem := by rw [hs9_def, cpuPut_mem, cpuAdvance_mem, hs8_mem]
    have hs9_placed : Placed isMin e.base s9 :=
      ⟨hplaced.1, hplaced.2.1, fun i hi => by rw [hs9_mem]; exact hplaced.2.2 i hi⟩
    have hs9_a1 : s9.reg 11#5 = addr a.epoch := by rw [hs9_def, cpuPut_reg]; simp [hs8_a1]
    have hdiv_lt : (a.currentTimeMs + maxGossipClockDisparity m a - genesisTimeMs m a) / slotDurationMs m a < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
    have hsh_lt : ((a.currentTimeMs + maxGossipClockDisparity m a - genesisTimeMs m a) / slotDurationMs m a) >>>
        log2SlotsPerEpoch a.preset < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) hdiv_lt
    have hs9_a3 : s9.reg 13#5 =
        BitVec.ofNat 64 (((a.currentTimeMs + maxGossipClockDisparity m a - genesisTimeMs m a) / slotDurationMs m a) >>>
          log2SlotsPerEpoch a.preset) := by
      rw [hs9_def, cpuPut_reg]
      simp only [show ¬((13#5 : Reg) = 0) by decide, ↓reduceIte, hs8_a3]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hdiv_lt, Nat.mod_eq_of_lt hsh_lt]
    have hs9_reg_ne : ∀ r : Reg, r ≠ 13#5 → s9.reg r = s8.reg r := by
      intro r hr; rw [hs9_def, cpuPut_reg_ne _ _ _ _ hr]; rfl

    -- Step 9 (off 32): sltu a0, a3, a1
    obtain ⟨m10, hstep9, hboard10, hagree10_0⟩ :=
      step_20 e.canRead isMin m9 s9 e.base hagree9 hboard9 hs9_placed hImgRead hPad42 hPad43 hs9_pc
    obtain ⟨s10, hs10_eq⟩ : ∃ s10 : CPU, s10 = cpuStep s9 i20 := ⟨_, rfl⟩
    have hagree10 : StateAgrees e.canRead m10 s10 := hs10_eq ▸ hagree10_0
    have hs10_def : s10 = cpuPut (cpuAdvance s9 4) 10#5
        (if (s9.reg 13#5).toNat < (s9.reg 11#5).toNat then 1#64 else 0#64) := by
      rw [hs10_eq, cpuStep_i20]
    have hs10_pc : s10.pc = e.base + BitVec.ofNat 64 36 := by
      rw [hs10_def, cpuPut_pc]; simp [cpuAdvance, hs9_pc, BitVec.add_assoc]
    have hs10_mem : s10.mem = s0.mem := by rw [hs10_def, cpuPut_mem, cpuAdvance_mem, hs9_mem]
    have hs10_placed : Placed isMin e.base s10 :=
      ⟨hplaced.1, hplaced.2.1, fun i hi => by rw [hs10_mem]; exact hplaced.2.2 i hi⟩
    have hs10_a0 : s10.reg 10#5 =
        if ((a.currentTimeMs + maxGossipClockDisparity m a - genesisTimeMs m a) / slotDurationMs m a) >>>
            log2SlotsPerEpoch a.preset < a.epoch
        then 1#64 else 0#64 := by
      rw [hs10_def, cpuPut_reg]
      simp only [show ¬((10#5 : Reg) = 0) by decide, ↓reduceIte, hs9_a3, hs9_a1,
        addr, Lantern.Reference.addr, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hsh_lt, Nat.mod_eq_of_lt hep_lt]
    have hs10_reg_ne : ∀ r : Reg, r ≠ 10#5 → s10.reg r = s9.reg r := by
      intro r hr; rw [hs10_def, cpuPut_reg_ne _ _ _ _ hr]; rfl

    have hreg_kept : ∀ r : Nat, r ∈ lp64dPreservedRegs →
        s10.reg (BitVec.ofNat 5 r) = s0.reg (BitVec.ofNat 5 r) := by
      intro r hr
      have hne10 : BitVec.ofNat 5 r ≠ 10#5 := by
        simp [lp64dPreservedRegs] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have hne13 : BitVec.ofNat 5 r ≠ 13#5 := by
        simp [lp64dPreservedRegs] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have hne14 : BitVec.ofNat 5 r ≠ 14#5 := by
        simp [lp64dPreservedRegs] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have hne16 : BitVec.ofNat 5 r ≠ 16#5 := by
        simp [lp64dPreservedRegs] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [hs10_reg_ne _ hne10, hs9_reg_ne _ hne13, hs8_reg_ne _ hne13,
        hs7_reg_ne _ hne14, hs6_reg_ne _ hne13, hs5_reg, hs4_reg_ne _ hne14,
        hs3_reg, hs2_reg_ne _ hne13, hs1_reg_ne _ hne16]
    have hs10_ra_eq : s10.reg 1#5 = s0.reg 1#5 := by
      rw [hs10_reg_ne 1#5 (by decide), hs9_reg_ne 1#5 (by decide), hs8_reg_ne 1#5 (by decide),
        hs7_reg_ne 1#5 (by decide), hs6_reg_ne 1#5 (by decide), hs5_reg, hs4_reg_ne 1#5 (by decide),
        hs3_reg, hs2_reg_ne 1#5 (by decide), hs1_reg_ne 1#5 (by decide)]
    have hs10_ra : (s10.reg 1#5).toNat % 2 = 0 := by rw [hs10_ra_eq]; exact hra

    -- Step 10 (off 36): c.jr ra
    obtain ⟨m11, hstep10, _hboard11, hagree11_0⟩ :=
      step_ret e.canRead isMin m10 s10 e.base 36 (Or.inl rfl) hagree10 hboard10 hs10_placed
        hImgRead hPad42 hPad43 hs10_pc hs10_ra
    obtain ⟨fCpu, hfCpu_eq⟩ : ∃ fCpu : CPU, fCpu = cpuStep s10 i24 := ⟨_, rfl⟩
    have hagree11 : StateAgrees e.canRead m11 fCpu := hfCpu_eq ▸ hagree11_0
    have hfCpu_def : fCpu = { s10 with pc := s10.reg 1#5 } := by rw [hfCpu_eq, cpuStep_i24]
    let evs : List Contract.Event :=
      [⟨s0.pc, s0.reg 2#5, dataAccessesAt s0 i00, none⟩,
       ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 i04, none⟩,
       ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 i08, none⟩,
       ⟨s3.pc, s3.reg 2#5, dataAccessesAt s3 i0e, none⟩,
       ⟨s4.pc, s4.reg 2#5, dataAccessesAt s4 i10, none⟩,
       ⟨s5.pc, s5.reg 2#5, dataAccessesAt s5 i14, none⟩,
       ⟨s6.pc, s6.reg 2#5, dataAccessesAt s6 i16, none⟩,
       ⟨s7.pc, s7.reg 2#5, dataAccessesAt s7 i1a, none⟩,
       ⟨s8.pc, s8.reg 2#5, dataAccessesAt s8 (i1e isMin), none⟩,
       ⟨s9.pc, s9.reg 2#5, dataAccessesAt s9 i20, none⟩,
       ⟨s10.pc, s10.reg 2#5, dataAccessesAt s10 i24, none⟩]
    have hwalk : SailWalk e.canRead e.sail e.cpu m11 fCpu evs :=
      .step rfl hstep0 hs1_eq hagree1
        (.step rfl hstep1 hs2_eq hagree2
          (.step rfl hstep2 hs3_eq hagree3
            (.step rfl hstep3 hs4_eq hagree4
              (.step rfl hstep4 hs5_eq hagree5
                (.step rfl hstep5 hs6_eq hagree6
                  (.step rfl hstep6 hs7_eq hagree7
                    (.step rfl hstep7 hs8_eq hagree8
                      (.step rfl hstep8 hs9_eq hagree9
                        (.step rfl hstep9 hs10_eq hagree10
                          (.last rfl hstep10 hfCpu_eq hagree11))))))))))
    have hacc : evs.flatMap Contract.Event.accesses =
        [⟨false, addr (a.store + STORE_MAX_DISPARITY_OFFSET), 8⟩,
         ⟨false, addr (a.store + STORE_GENESIS_TIME_MS_OFFSET), 8⟩,
         ⟨false, addr (a.store + STORE_SLOT_DURATION_MS_OFFSET), 8⟩] := by
      have hacc6 : dataAccessesAt s6 i16 = [⟨false, addr (a.store + STORE_SLOT_DURATION_MS_OFFSET), 8⟩] := by
        simp [dataAccessesAt, hs6_a0, ← ha0, haddr_dur]
      dsimp only [evs]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [hacc0, hacc1, hacc2, hacc3, hacc4, hacc6]
      cases isMin <;> simp [dataAccessesAt]
    have hcalls : Contract.calls e evs = [] := rfl
    have hstk : Contract.stackUse e evs = 0 := by
      have hsp1 : s1.reg 2#5 = s0.reg 2#5 := hs1_reg_ne 2#5 (by decide)
      have hsp2 : s2.reg 2#5 = s0.reg 2#5 := by rw [hs2_reg_ne 2#5 (by decide), hsp1]
      have hsp3 : s3.reg 2#5 = s0.reg 2#5 := by rw [hs3_reg, hsp2]
      have hsp4 : s4.reg 2#5 = s0.reg 2#5 := by rw [hs4_reg_ne 2#5 (by decide), hsp3]
      have hsp5 : s5.reg 2#5 = s0.reg 2#5 := by rw [hs5_reg, hsp4]
      have hsp6 : s6.reg 2#5 = s0.reg 2#5 := by rw [hs6_reg_ne 2#5 (by decide), hsp5]
      have hsp7 : s7.reg 2#5 = s0.reg 2#5 := by rw [hs7_reg_ne 2#5 (by decide), hsp6]
      have hsp8 : s8.reg 2#5 = s0.reg 2#5 := by rw [hs8_reg_ne 2#5 (by decide), hsp7]
      have hsp9 : s9.reg 2#5 = s0.reg 2#5 := by rw [hs9_reg_ne 2#5 (by decide), hsp8]
      have hsp10 : s10.reg 2#5 = s0.reg 2#5 := by rw [hs10_reg_ne 2#5 (by decide), hsp9]
      have hsub : e.cpu.reg 2 - e.cpu.reg 2#5 = 0#64 := BitVec.sub_self _
      simp only [Contract.stackUse, evs, hsp1, hsp2, hsp3, hsp4, hsp5, hsp6, hsp7, hsp8, hsp9, hsp10,
        s0, List.map_cons, List.map_nil, hsub, BitVec.toNat_ofNat, List.foldl_cons, List.foldl_nil]; rfl
    have hstatus : (fCpu.reg 10).toNat =
        if ((a.currentTimeMs + maxGossipClockDisparity m a - genesisTimeMs m a) / slotDurationMs m a) >>>
            log2SlotsPerEpoch a.preset < a.epoch
        then 1 else 0 := by
      rw [hfCpu_def]; change (s10.reg 10#5).toNat = _; rw [hs10_a0]
      split <;> rfl
    have hmem_f : ∀ p, fCpu.mem p = m p := fun p => by
      rw [hfCpu_def]; dsimp only; rw [hs10_mem]; exact hadm.memory p
    have hwrites_nil : Contract.dataBytes e true evs = [] := by
      refine List.eq_nil_iff_forall_not_mem.mpr fun p hp => ?_
      obtain ⟨acc, hmem, hwr, _⟩ := mem_dataBytes_iff e true evs p hp
      rw [hacc] at hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl <;> cases hwr
    refine ⟨m11, fCpu, evs, hwalk, ?_, ?_, ?_, ?_, ?_, hmem_f, ?_, ?_, ?_⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact hacc
    · simp only [Bool.false_eq_true, ↓reduceIte, Contract.project, hstatus]
    · simp only [Contract.project, hcalls]
    · simp only [Contract.project, hstk]
    · simp only [Bool.false_eq_true, ↓reduceIte, evs]; rfl
    · intro p hp
      obtain ⟨acc, hmem, _, hp_acc⟩ := mem_dataBytes_iff e false evs p hp
      rw [hacc] at hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl
      · exact hread_disp_mem p hp_acc
      · exact hread_gen_mem p hp_acc
      · exact hread_dur_mem p hp_acc
    · exact hwrites_nil
    · refine ⟨?_, fun r hr => ?_⟩
      · rw [hfCpu_def]; exact hs10_ra_eq
      · rw [hfCpu_def]; exact hreg_kept r hr

  · -- Before-genesis path (`latest < genesisTimeMs`, branch taken -> +0x26, 7 steps)
    have hlt : a.currentTimeMs + maxGossipClockDisparity m a < genesisTimeMs m a := by
      simpa using hbranch
    have hlt_s4 : (s4.reg 13#5).toNat < (s4.reg 14#5).toNat := hcond_eq.mpr hlt
    have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 38 := by
      rw [hs5_def]; simp only [hlt_s4, ↓reduceIte, hs4_pc, BitVec.add_assoc]
      exact congrArg (e.base + ·) (by decide)

    -- Step 5 (off 38): c.li a0, 1
    obtain ⟨m6, hstep5, hboard6, hagree6_0⟩ :=
      step_26 e.canRead isMin m5 s5 e.base hagree5 hboard5 hs5_placed hImgRead hPad42 hPad43 hs5_pc
    obtain ⟨s6, hs6_eq⟩ : ∃ s6 : CPU, s6 = cpuStep s5 i26 := ⟨_, rfl⟩
    have hagree6 : StateAgrees e.canRead m6 s6 := hs6_eq ▸ hagree6_0
    have hs6_def : s6 = cpuPut (cpuAdvance s5 2) 10#5 1#64 := by rw [hs6_eq, cpuStep_i26]
    have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 40 := by
      rw [hs6_def, cpuPut_pc]; simp [cpuAdvance, hs5_pc, BitVec.add_assoc]
    have hs6_mem : s6.mem = s0.mem := by rw [hs6_def, cpuPut_mem, cpuAdvance_mem, hs5_mem]
    have hs6_placed : Placed isMin e.base s6 :=
      ⟨hplaced.1, hplaced.2.1, fun i hi => by rw [hs6_mem]; exact hplaced.2.2 i hi⟩
    have hs6_a0 : s6.reg 10#5 = 1#64 := by
      rw [hs6_def, cpuPut_reg]
      simp only [show ¬((10#5 : Reg) = 0) by decide, ↓reduceIte]
    have hs6_reg_ne : ∀ r : Reg, r ≠ 10#5 → s6.reg r = s5.reg r := by
      intro r hr; rw [hs6_def, cpuPut_reg_ne _ _ _ _ hr]; rfl

    have hreg_kept : ∀ r : Nat, r ∈ lp64dPreservedRegs →
        s6.reg (BitVec.ofNat 5 r) = s0.reg (BitVec.ofNat 5 r) := by
      intro r hr
      have hne10 : BitVec.ofNat 5 r ≠ 10#5 := by
        simp [lp64dPreservedRegs] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have hne13 : BitVec.ofNat 5 r ≠ 13#5 := by
        simp [lp64dPreservedRegs] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have hne14 : BitVec.ofNat 5 r ≠ 14#5 := by
        simp [lp64dPreservedRegs] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have hne16 : BitVec.ofNat 5 r ≠ 16#5 := by
        simp [lp64dPreservedRegs] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [hs6_reg_ne _ hne10, hs5_reg, hs4_reg_ne _ hne14, hs3_reg,
        hs2_reg_ne _ hne13, hs1_reg_ne _ hne16]
    have hs6_ra_eq : s6.reg 1#5 = s0.reg 1#5 := by
      rw [hs6_reg_ne 1#5 (by decide), hs5_reg, hs4_reg_ne 1#5 (by decide), hs3_reg,
        hs2_reg_ne 1#5 (by decide), hs1_reg_ne 1#5 (by decide)]
    have hs6_ra : (s6.reg 1#5).toNat % 2 = 0 := by rw [hs6_ra_eq]; exact hra

    -- Step 6 (off 40): c.jr ra
    obtain ⟨m7, hstep6, _hboard7, hagree7_0⟩ :=
      step_ret e.canRead isMin m6 s6 e.base 40 (Or.inr rfl) hagree6 hboard6 hs6_placed
        hImgRead hPad42 hPad43 hs6_pc hs6_ra
    obtain ⟨fCpu, hfCpu_eq⟩ : ∃ fCpu : CPU, fCpu = cpuStep s6 i24 := ⟨_, rfl⟩
    have hagree7 : StateAgrees e.canRead m7 fCpu := hfCpu_eq ▸ hagree7_0
    have hfCpu_def : fCpu = { s6 with pc := s6.reg 1#5 } := by rw [hfCpu_eq, cpuStep_i24]
    let evs : List Contract.Event :=
      [⟨s0.pc, s0.reg 2#5, dataAccessesAt s0 i00, none⟩,
       ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 i04, none⟩,
       ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 i08, none⟩,
       ⟨s3.pc, s3.reg 2#5, dataAccessesAt s3 i0e, none⟩,
       ⟨s4.pc, s4.reg 2#5, dataAccessesAt s4 i10, none⟩,
       ⟨s5.pc, s5.reg 2#5, dataAccessesAt s5 i26, none⟩,
       ⟨s6.pc, s6.reg 2#5, dataAccessesAt s6 i24, none⟩]
    have hwalk : SailWalk e.canRead e.sail e.cpu m7 fCpu evs :=
      .step rfl hstep0 hs1_eq hagree1
        (.step rfl hstep1 hs2_eq hagree2
          (.step rfl hstep2 hs3_eq hagree3
            (.step rfl hstep3 hs4_eq hagree4
              (.step rfl hstep4 hs5_eq hagree5
                (.step rfl hstep5 hs6_eq hagree6
                  (.last rfl hstep6 hfCpu_eq hagree7))))))
    have hacc : evs.flatMap Contract.Event.accesses =
        [⟨false, addr (a.store + STORE_MAX_DISPARITY_OFFSET), 8⟩,
         ⟨false, addr (a.store + STORE_GENESIS_TIME_MS_OFFSET), 8⟩] := by
      dsimp only [evs]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [hacc0, hacc1, hacc2, hacc3, hacc4]
      simp [dataAccessesAt]
    have hcalls : Contract.calls e evs = [] := rfl
    have hstk : Contract.stackUse e evs = 0 := by
      have hsp1 : s1.reg 2#5 = s0.reg 2#5 := hs1_reg_ne 2#5 (by decide)
      have hsp2 : s2.reg 2#5 = s0.reg 2#5 := by rw [hs2_reg_ne 2#5 (by decide), hsp1]
      have hsp3 : s3.reg 2#5 = s0.reg 2#5 := by rw [hs3_reg, hsp2]
      have hsp4 : s4.reg 2#5 = s0.reg 2#5 := by rw [hs4_reg_ne 2#5 (by decide), hsp3]
      have hsp5 : s5.reg 2#5 = s0.reg 2#5 := by rw [hs5_reg, hsp4]
      have hsp6 : s6.reg 2#5 = s0.reg 2#5 := by rw [hs6_reg_ne 2#5 (by decide), hsp5]
      have hsub : e.cpu.reg 2 - e.cpu.reg 2#5 = 0#64 := BitVec.sub_self _
      simp only [Contract.stackUse, evs, hsp1, hsp2, hsp3, hsp4, hsp5, hsp6, s0,
        List.map_cons, List.map_nil, hsub, BitVec.toNat_ofNat, List.foldl_cons, List.foldl_nil]; rfl
    have hstatus : (fCpu.reg 10).toNat = 1 := by
      rw [hfCpu_def]; change (s6.reg 10#5).toNat = 1; rw [hs6_a0]; rfl
    have hmem_f : ∀ p, fCpu.mem p = m p := fun p => by
      rw [hfCpu_def]; dsimp only; rw [hs6_mem]; exact hadm.memory p
    have hwrites_nil : Contract.dataBytes e true evs = [] := by
      refine List.eq_nil_iff_forall_not_mem.mpr fun p hp => ?_
      obtain ⟨acc, hmem, hwr, _⟩ := mem_dataBytes_iff e true evs p hp
      rw [hacc] at hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl <;> cases hwr
    refine ⟨m7, fCpu, evs, hwalk, ?_, ?_, ?_, ?_, ?_, hmem_f, ?_, ?_, ?_⟩
    · simp only [↓reduceIte]; exact hacc
    · simp only [↓reduceIte, Contract.project, hstatus]
    · simp only [Contract.project, hcalls]
    · simp only [Contract.project, hstk]
    · simp only [↓reduceIte, evs]; rfl
    · intro p hp
      obtain ⟨acc, hmem, _, hp_acc⟩ := mem_dataBytes_iff e false evs p hp
      rw [hacc] at hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · exact hread_disp_mem p hp_acc
      · exact hread_gen_mem p hp_acc
    · exact hwrites_nil
    · refine ⟨?_, fun r hr => ?_⟩
      · rw [hfCpu_def]; exact hs6_ra_eq
      · rw [hfCpu_def]; exact hreg_kept r hr

theorem equal : spec.Equal .riscv64 stepBound machine := by
  intro e m a hent ⟨⟨hfix, hadm⟩, hpm⟩
  rcases hent with ⟨ha_s, hfit_s, hep_lt, htime_lt, hdur_nz, hnoOv⟩
  have hExecEq : e.execRun = SailWalk e.canRead := by
    obtain ⟨_, _, him⟩ := hfix
    exact him.2.2.2.2.2.2.2
  by_cases hbefore : a.currentTimeMs + maxGossipClockDisparity m a < genesisTimeMs m a
  · obtain ⟨fSail, fCpu, evs, hwalk, _, hstatus, hcalls, hstk, hlen, hmem_f, hreads, hwrites, hret⟩ :=
      eval_fn e m a true hbefore ⟨ha_s, hfit_s, hep_lt, htime_lt, hdur_nz, hnoOv⟩ hpm hadm
    have hguar : spec.Guarantees .riscv64 stepBound (machine.stack e) m a (project e fCpu evs) :=
      { result := by
          dsimp only [spec, IsFutureEpoch.spec]
          rw [result_before_genesis htime_lt hnoOv hbefore]
          exact ⟨hmem_f, hstatus⟩
        writes := fun p hp => by rw [hwrites] at hp; cases hp
        reads := fun p hp => Or.inl (hreads p hp)
        unchanged := fun p _ _ _ => hmem_f p
        rollback := fun _ p hs => False.elim hs
        noFailedEffects := fun _ => rfl
        calls := fun c hc => by rw [hcalls] at hc; cases hc
        stack := by rw [hstk]; simp only [spec, IsFutureEpoch.spec]; decide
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
  · have hafter : genesisTimeMs m a ≤ a.currentTimeMs + maxGossipClockDisparity m a := by omega
    obtain ⟨fSail, fCpu, evs, hwalk, _, hstatus, hcalls, hstk, hlen, hmem_f, hreads, hwrites, hret⟩ :=
      eval_fn e m a false hafter ⟨ha_s, hfit_s, hep_lt, htime_lt, hdur_nz, hnoOv⟩ hpm hadm
    have hguar : spec.Guarantees .riscv64 stepBound (machine.stack e) m a (project e fCpu evs) :=
      { result := by
          dsimp only [spec, IsFutureEpoch.spec]
          rw [result_after_genesis hep_lt htime_lt hnoOv hafter hdur_nz]
          exact ⟨hmem_f, hstatus⟩
        writes := fun p hp => by rw [hwrites] at hp; cases hp
        reads := fun p hp => Or.inl (hreads p hp)
        unchanged := fun p _ _ _ => hmem_f p
        rollback := fun _ p hs => False.elim hs
        noFailedEffects := fun _ => rfl
        calls := fun c hc => by rw [hcalls] at hc; cases hc
        stack := by rw [hstk]; simp only [spec, IsFutureEpoch.spec]; decide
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
  have hdisp_eq : maxGossipClockDisparity m₁ a = maxGossipClockDisparity m₂ a :=
    u64At_store_eq STORE_MAX_DISPARITY_OFFSET
      (by unfold STORE_MAX_DISPARITY_OFFSET STORE_FIXED STORE_CONFIG_OFFSET CONFIG_SIZE
          unfold CONFIG_MAXIMUM_GOSSIP_CLOCK_DISPARITY_OFFSET; decide)
      hent1.2.1 hnonsec
  have hgen_eq : genesisTimeMs m₁ a = genesisTimeMs m₂ a :=
    u64At_store_eq STORE_GENESIS_TIME_MS_OFFSET
      (by unfold STORE_GENESIS_TIME_MS_OFFSET STORE_FIXED STORE_CONFIG_OFFSET CONFIG_SIZE; decide)
      hent1.2.1 hnonsec
  by_cases hb1 : a.currentTimeMs + maxGossipClockDisparity m₁ a < genesisTimeMs m₁ a
  · have hb2 : a.currentTimeMs + maxGossipClockDisparity m₂ a < genesisTimeMs m₂ a := by
      rw [← hdisp_eq, ← hgen_eq]; exact hb1
    obtain ⟨_f1S, _f1C, evs1, hwalk1, hev1, _hst1, hc1, _, hlen1, _⟩ :=
      eval_fn e₁ m₁ a true hb1 hent1 hpm1 hadm1
    obtain ⟨_f2S, _f2C, evs2, hwalk2, hev2, _hst2, hc2, _, hlen2, _⟩ :=
      eval_fn e₂ m₂ a true hb2 hent2 hpm2 hadm2
    obtain ⟨rfl, rfl, rfl⟩ := SailWalk.unique hwalk1 hw1'
    obtain ⟨rfl, rfl, rfl⟩ := SailWalk.unique hwalk2 hw2'
    have hdb : ∀ b, Contract.dataBytes e₁ b evs1 = Contract.dataBytes e₂ b evs2 := fun b =>
      dataBytes_eq_of_accesses e₁ e₂ b evs1 evs2 (hev1.trans hev2.symm) hbase htb hsb hsp
    simp only [↓reduceIte] at hlen1 hlen2
    refine ⟨hdb false, hdb true, hc1.trans hc2.symm, rfl, ?_⟩
    simp only [Contract.project, hlen1, hlen2]
  · have hafter1 : genesisTimeMs m₁ a ≤ a.currentTimeMs + maxGossipClockDisparity m₁ a := by omega
    have hafter2 : genesisTimeMs m₂ a ≤ a.currentTimeMs + maxGossipClockDisparity m₂ a := by
      rw [← hdisp_eq, ← hgen_eq]; exact hafter1
    obtain ⟨_f1S, _f1C, evs1, hwalk1, hev1, _hst1, hc1, _, hlen1, _⟩ :=
      eval_fn e₁ m₁ a false hafter1 hent1 hpm1 hadm1
    obtain ⟨_f2S, _f2C, evs2, hwalk2, hev2, _hst2, hc2, _, hlen2, _⟩ :=
      eval_fn e₂ m₂ a false hafter2 hent2 hpm2 hadm2
    obtain ⟨rfl, rfl, rfl⟩ := SailWalk.unique hwalk1 hw1'
    obtain ⟨rfl, rfl, rfl⟩ := SailWalk.unique hwalk2 hw2'
    have hdb : ∀ b, Contract.dataBytes e₁ b evs1 = Contract.dataBytes e₂ b evs2 := fun b =>
      dataBytes_eq_of_accesses e₁ e₂ b evs1 evs2 (hev1.trans hev2.symm) hbase htb hsb hsp
    simp only [Bool.false_eq_true, ↓reduceIte] at hlen1 hlen2
    refine ⟨hdb false, hdb true, hc1.trans hc2.symm, rfl, ?_⟩
    simp only [Contract.project, hlen1, hlen2]

section Witness

private def wBase : Addr := 0x80001000#64
private def wArgs : Args := ⟨.mainnet, 0x80020000, 10, 100⟩

private def wRefMem : Lantern.Reference.Memory := fun p =>
  if 0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + 42 then
    linkedByte false (p.toNat - 0x80001000)
  else if p.toNat = 0x80020000 + STORE_SLOT_DURATION_MS_OFFSET then 1#8
  else 0#8

private def wSp : Addr := 0x80050000#64
private def wRa : Addr := 0x80002000#64

private def wRegFn : Reg → Addr
  | 1#5 => wRa
  | 2#5 => wSp
  | 10#5 => addr wArgs.store
  | 11#5 => addr wArgs.epoch
  | 12#5 => addr wArgs.currentTimeMs
  | _ => 0#64

private def wCPU : CPU := { pc := wBase, regs := wRegFn, mem := wRefMem }

private def wCanRead (p : Addr) (n : Nat) : Bool :=
  (n == 1) &&
  ((0x80001000 ≤ p.toNat && p.toNat < 0x80001000 + 44) ||
   (0x80020000 ≤ p.toNat && p.toNat < 0x80020000 + STORE_FIXED))

private def wCanWrite (_ : Addr) (_ : Nat) : Bool := false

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
    (insertConst (insertCode ∅ 0x80001000 42) 0x8000102a (fun _ => 0#8) 2)
    0x80020000 (fun k => if k = 0x80020000 + STORE_SLOT_DURATION_MS_OFFSET then 1#8 else 0#8) STORE_FIXED

private theorem wInitMem_get (p : Addr) (hp : wCanRead p 1 = true) :
    wInitMem.get? p.toNat = some (wRefMem p) := by
  have hsf : STORE_FIXED = 2224 := rfl
  have hdur : STORE_SLOT_DURATION_MS_OFFSET = 416 := rfl
  simp only [wInitMem, insertConst_get, insertCode_get]
  simp only [wCanRead, beq_self_eq_true, Bool.true_and, Bool.or_eq_true,
    Bool.and_eq_true, decide_eq_true_eq] at hp
  rcases hp with hCode | hS
  · by_cases hlt : p.toNat < 0x8000102a
    · have hc : 0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + 42 := ⟨hCode.1, by omega⟩
      have hMemEq : wRefMem p = linkedByte false (p.toNat - 0x80001000) := by
        dsimp only [wRefMem]; simp only [hc.1, hc.2, and_self, ↓reduceIte]
      rw [hMemEq]
      have hpad : ¬(0x8000102a ≤ p.toNat ∧ p.toNat < 0x8000102a + 2) := by omega
      have hs : ¬(0x80020000 ≤ p.toNat ∧ p.toNat < 0x80020000 + STORE_FIXED) := by omega
      simp only [hc.1, hc.2, hpad, hs, and_self, ↓reduceIte]
    · have hNC : ¬(0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + 42) := by omega
      have hNDur : p.toNat ≠ 0x80020000 + STORE_SLOT_DURATION_MS_OFFSET := by omega
      have hMemEq : wRefMem p = 0#8 := by
        dsimp only [wRefMem]; simp only [hNC, hNDur, ↓reduceIte]
      rw [hMemEq]
      have hpad : 0x8000102a ≤ p.toNat ∧ p.toNat < 0x8000102a + 2 := ⟨by omega, by omega⟩
      have hs : ¬(0x80020000 ≤ p.toNat ∧ p.toNat < 0x80020000 + STORE_FIXED) := by omega
      simp only [hpad.1, hpad.2, hs, and_self, ↓reduceIte]
  · have hNC : ¬(0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + 42) := by omega
    dsimp only [wRefMem]
    simp only [hNC, hS.1, hS.2, and_self, ↓reduceIte]

private def wSail : SailMachine := scalarStateInit wCPU.pc wCPU.reg wInitMem

private def wEnv : Env :=
  { sail := wSail
    cpu := wCPU
    base := wBase
    textBytes := 42
    entryOffset := 0
    bound := 0
    calleeName := fun _ => ""
    view := StateAgrees wCanRead wSail wCPU
    board := Board wBase wSail
    placed := Placed false wBase wCPU ∧
      wCanRead (wBase + 42#64) 1 = true ∧ wCanRead (wBase + 43#64) 1 = true
    imageRead := ∀ p, Within wBase.toNat 42 p → wCanRead p 1 = true
    canRead := wCanRead
    canWrite := wCanWrite
    execRun := SailWalk wCanRead }

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  have hsf : STORE_FIXED = 2224 := rfl
  have hdur_off : STORE_SLOT_DURATION_MS_OFFSET = 416 := rfl
  have hdisp_off : STORE_MAX_DISPARITY_OFFSET = 640 := rfl
  have hBoardW : Board wBase wSail := scalarStateInit_board wCPU.pc wCPU.reg wInitMem
  have hRegsW : RegistersAgree wSail wCPU := scalarStateInit_regsAgree wCPU wInitMem
  have hRamW : RAMAgrees wCanRead wRefMem wSail := fun p hp => wInitMem_get p hp
  have hViewW : StateAgrees wCanRead wSail wCPU := ⟨hRegsW, hRamW⟩
  have hPlacedW : Placed false wBase wCPU ∧
      wCanRead (wBase + 42#64) 1 = true ∧ wCanRead (wBase + 43#64) 1 = true := by
    refine ⟨⟨⟨by decide, by decide⟩, by decide, fun i hi => ?_⟩, by decide, by decide⟩
    have hIn : 0x80001000 ≤ (wBase + BitVec.ofNat 64 i).toNat ∧
        (wBase + BitVec.ofNat 64 i).toNat < 0x80001000 + 42 := by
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
  have hImgReadW : ∀ p, Within wBase.toNat 42 p → wCanRead p 1 = true := by
    intro p hp
    unfold Within at hp
    have hwb : wBase.toNat = 0x80001000 := by decide
    rw [hwb] at hp
    simp only [wCanRead, beq_self_eq_true, Bool.true_and, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq]
    exact Or.inl ⟨hp.1, by omega⟩
  have hHasImW : HasImage wEnv ⟨none, .mainnet, some .phase0, 0⟩ :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun p hp => by
      simp only [wEnv, wCanRead, beq_self_eq_true, Bool.true_and, Bool.or_eq_true,
        Bool.and_eq_true, decide_eq_true_eq] at hp
      rcases hp with h | h <;> exact ⟨by omega, by omega⟩, rfl⟩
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
          0x80020000 + STORE_SLOT_DURATION_MS_OFFSET < 0x80001000 + 42) := by omega
      simp only [hnc, ↓reduceIte]
    change 0 < (wRefMem (addr (wArgs.store + STORE_SLOT_DURATION_MS_OFFSET))).toNat + _
    rw [h0]
    have : (1#8 : BitVec 8).toNat = 1 := rfl
    rw [this]; omega
  have hdisp_zero : maxGossipClockDisparity wRefMem wArgs = 0 := by
    have hbyte : ∀ i, i < 8 → byteAt wRefMem (wArgs.store + STORE_MAX_DISPARITY_OFFSET + i) = 0 := by
      intro i hi
      have hnc : ¬(0x80001000 ≤ (addr (wArgs.store + STORE_MAX_DISPARITY_OFFSET + i)).toNat ∧
          (addr (wArgs.store + STORE_MAX_DISPARITY_OFFSET + i)).toNat < 0x80001000 + 42) := by
        dsimp only [addr, Lantern.Reference.addr, wArgs]
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        omega
      have hnd : (addr (wArgs.store + STORE_MAX_DISPARITY_OFFSET + i)).toNat ≠
          0x80020000 + STORE_SLOT_DURATION_MS_OFFSET := by
        dsimp only [addr, Lantern.Reference.addr, wArgs]
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        omega
      unfold byteAt
      have hmem0 : wRefMem (addr (wArgs.store + STORE_MAX_DISPARITY_OFFSET + i)) = 0#8 := by
        dsimp only [wRefMem]; simp only [hnc, hnd, ↓reduceIte]
      rw [hmem0]; rfl
    have hrl : ∀ base n, (∀ i, i < n → byteAt wRefMem (base + i) = 0) →
        readLE wRefMem base n = 0 := by
      intro base n
      induction n generalizing base with
      | zero => intro _; rfl
      | succ k ih =>
        intro hb
        unfold readLE
        have hb0 : byteAt wRefMem base = 0 := by simpa using hb 0 (by omega)
        have hbk : readLE wRefMem (base + 1) k = 0 :=
          ih (base + 1) fun i hi => by
            rw [Nat.add_assoc]
            exact hb (1 + i) (by omega)
        rw [hb0, hbk]
        rfl
    exact hrl (wArgs.store + STORE_MAX_DISPARITY_OFFSET) 8 hbyte
  refine ⟨wEnv, wRefMem, wArgs, ?_, ⟨⟨hFixW, ?_⟩, hPMW⟩⟩
  · refine ⟨by decide, by unfold Fits STORE_FIXED STORE_CONFIG_OFFSET CONFIG_SIZE wArgs; decide,
      by decide, by decide, hdur_nz, ?_⟩
    rw [hdisp_zero]; dsimp only [wArgs]; decide
  · refine ⟨hBoardW, hViewW, hPlacedW, hImgReadW, fun _ => rfl, rfl, by decide, ?_, ?_,
      by simp only [wEnv, wCPU, CPU.reg, wRegFn, wSp]; decide, rfl,
      ⟨by simp only [wEnv, wCPU, CPU.reg, wRegFn, wSp, spec, IsFutureEpoch.spec, stackBytes]; decide,
       by simp only [wEnv, wCPU, CPU.reg, wRegFn, wSp]; decide⟩,
      by simp only [wEnv, wCPU, CPU.reg, wRegFn, wRa]; decide, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi
      simp only [argsList, IsFutureEpoch.argsList, List.length_cons, List.length_nil] at hi
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
        simp [wEnv, wCPU, CPU.reg, wRegFn, argsList, IsFutureEpoch.argsList, wArgs]
    · intro x hx
      simp only [argsList, IsFutureEpoch.argsList, wArgs, List.mem_cons,
        List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> decide
    · intro p hp
      exfalso
      simp only [stack, wEnv, wCPU, CPU.reg, wRegFn, wSp] at hp
      omega
    · intro p hp _
      exact False.elim hp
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
      exact Or.inr hp
    · intro p hp
      exact False.elim hp

end Witness

end Lantern.Proofs.RISCV64.lantern_is_future_epoch

namespace Lantern.RISCV64.lantern_is_future_epoch

abbrev machine : Lantern.Contract.Machine Lantern.Reference.IsFutureEpoch.Args :=
  Lantern.Proofs.RISCV64.lantern_is_future_epoch.machine

abbrev stepBound : Lantern.Reference.Memory → Lantern.Reference.IsFutureEpoch.Args → Nat :=
  Lantern.Proofs.RISCV64.lantern_is_future_epoch.stepBound

theorem equal :
    Lantern.Reference.IsFutureEpoch.spec.Equal .riscv64 stepBound machine :=
  Lantern.Proofs.RISCV64.lantern_is_future_epoch.equal

theorem publicTrace :
    Lantern.Reference.IsFutureEpoch.spec.PublicTrace machine :=
  Lantern.Proofs.RISCV64.lantern_is_future_epoch.publicTrace

theorem nonVacuity :
    ∃ e m a, Lantern.Reference.IsFutureEpoch.spec.entry m a ∧
      machine.admissible e m a :=
  Lantern.Proofs.RISCV64.lantern_is_future_epoch.nonVacuity

end Lantern.RISCV64.lantern_is_future_epoch
