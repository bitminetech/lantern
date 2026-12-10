import LanternModels.RISCV64
import LanternModels.RISCV64.lantern_get_current_slotImage
import LanternProofs.RISCV64.Contract
import LanternProofs.RISCV64.Helpers
import LanternProofs.RISCV64.SailDataHelpers
import LanternReference.GetCurrentSlot

/-!
Formal verification of `lantern_get_current_slot` on RISC-V (`RV64GC`, LP64D)
against `Lantern.Reference.GetCurrentSlot.spec`, executing on the pinned Sail model
(`Lantern.Models.RISCV64.stepScalar`) over `bytes0` with the `R_RISCV_BRANCH`
relocation at `+0x6 -> .local+0x1c` resolved.
-/
noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_get_current_slot

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Lantern.Models.RISCV64
open Lantern.Models.RISCV64.lantern_get_current_slot (bytes0 relocations0)
open Lantern.Proofs.RISCV64
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.SailData.Mem
open Lantern.Reference
open Lantern.Reference.GetCurrentSlot
open Lantern.Contract

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 9

private theorem bytes0_size : bytes0.size = 32 := by decide

/-- Apply `R_RISCV_BRANCH` relocation `⟨0x6, ".local+0x1c", "R_RISCV_BRANCH"⟩`:
    `0x01066063` (`bltu a2, a6, 0`) at `0x6` resolves to `0x01066b63` (`bltu a2, a6, +22`),
    patching byte `0x7` from `0x60` to `0x6b`. -/
private def imgByte (i : Nat) : BitVec 8 :=
  let raw : UInt8 := if h : i < bytes0.size then bytes0[i] else 0
  let patched : UInt8 :=
    if relocations0 = [⟨0x6, ".local+0x1c", "R_RISCV_BRANCH"⟩] ∧ i = 0x7 then
      0x6b
    else
      raw
  BitVec.ofNat 8 patched.toNat

private def imgHalf (off : Nat) : BitVec 16 :=
  (imgByte (off + 1)).append (imgByte off)

private def imgWord (off : Nat) : BitVec 32 :=
  (((imgByte (off + 3)).append (imgByte (off + 2))).append (imgByte (off + 1))).append (imgByte off)

private theorem ih_00 : imgHalf 0x00 = 0x6510#16 := by decide
private theorem iw_02 : imgWord 0x02 = 0x01053803#32 := by decide
private theorem iw_06 : imgWord 0x06 = 0x01066b63#32 := by decide
private theorem iw_0a : imgWord 0x0a = 0x41060633#32 := by decide
private theorem iw_0e : imgWord 0x0e = 0x1a053803#32 := by decide
private theorem iw_12 : imgWord 0x12 = 0x03065633#32 := by decide
private theorem ih_16 : imgHalf 0x16 = 0xe190#16 := by decide
private theorem ih_18 : imgHalf 0x18 = 0x4501#16 := by decide
private theorem ih_1a : imgHalf 0x1a = 0x8082#16 := by decide
private theorem ih_1c : imgHalf 0x1c = 0x4511#16 := by decide
private theorem ih_1e : imgHalf 0x1e = 0x8082#16 := by decide

private abbrev i00 : instruction := .Make_instruction_C (.C_LD (1#5, .Cregidx 2#3, .Cregidx 4#3))
private abbrev i02 : instruction := .Make_instruction_L (.LOAD (16#12, .Regidx 10#5, .Regidx 16#5, false, 8))
private abbrev i06 : instruction := .Make_instruction_B (.BTYPE (22#13, .Regidx 16#5, .Regidx 12#5, .BLTU))
private abbrev i0a : instruction := .Make_instruction_R (.RTYPE (.Regidx 16#5, .Regidx 12#5, .Regidx 12#5, .SUB))
private abbrev i0e : instruction := .Make_instruction_L (.LOAD (416#12, .Regidx 10#5, .Regidx 16#5, false, 8))
private abbrev i12 : instruction := .Make_instruction_D (.DIV (.Regidx 16#5, .Regidx 12#5, .Regidx 12#5, true))
private abbrev i16 : instruction := .Make_instruction_C (.C_SD (0#5, .Cregidx 3#3, .Cregidx 4#3))
private abbrev i18 : instruction := .Make_instruction_C (.C_LI (0#6, .Regidx 10#5))
private abbrev i1c : instruction := .Make_instruction_C (.C_LI (4#6, .Regidx 10#5))
private abbrev iRet : instruction := .Make_instruction_C (.C_JR (.Regidx 1#5))

/-! ### Exact Instruction Decodes -/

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
    (ext_decode 0x01066b63#32).run m = .ok i06 m := by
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

private theorem dec_16 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0xe190#16).run m = .ok i16 m := by
  unfold ext_decode_compressed encdec_compressed_backwards i16
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

private theorem dec_18 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x4501#16).run m = .ok i18 m := by
  unfold ext_decode_compressed encdec_compressed_backwards i18
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

private theorem dec_1c (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x4511#16).run m = .ok i1c m := by
  unfold ext_decode_compressed encdec_compressed_backwards i1c
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

private theorem dec_ret (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x8082#16).run m = .ok iRet m := by
  unfold ext_decode_compressed encdec_compressed_backwards iRet
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg, zero_extend,
    Sail.BitVec.zeroExtend, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb,
    run_zca_ok m b.bare]

/-! ### Generic `DIVU` Execution Lemma -/

private theorem exec_DIVU (m : SailMachine) (s : CPU) (hagree : RegistersAgree m s)
    (rs2 rs1 rd : Reg) (hrs2 : s.reg rs2 ≠ 0#64) :
    (executeSupported (.Make_instruction_D (.DIV (.Regidx rs2, .Regidx rs1, .Regidx rd, true)))).run m =
      .ok (.Retire_Success ())
        (writeGpr m rd (BitVec.ofNat 64 ((s.reg rs1).toNat / (s.reg rs2).toNat))) := by
  have hnz : (s.reg rs2).toNat ≠ 0 := by
    intro hz; apply hrs2; exact BitVec.eq_of_toNat_eq (by simpa using hz)
  have hne0 : (Sail.BitVec.toNatInt (s.reg rs2) == (0 : Int)) = false := by
    simp [Sail.BitVec.toNatInt, BEq.beq, hnz]
  have htb : to_bits_truncate (l := 64)
      (Int.tdiv (Sail.BitVec.toNatInt (s.reg rs1)) (Sail.BitVec.toNatInt (s.reg rs2))) =
      BitVec.ofNat 64 ((s.reg rs1).toNat / (s.reg rs2).toNat) := by
    simp only [Sail.BitVec.toNatInt]
    have ht : (Int.ofNat (s.reg rs1).toNat).tdiv (Int.ofNat (s.reg rs2).toNat) =
        Int.ofNat ((s.reg rs1).toNat / (s.reg rs2).toNat) := rfl
    rw [ht]
    apply BitVec.eq_of_toNat_eq
    simp only [to_bits_truncate, Sail.get_slice_int, BitVec.extractLsb'_toNat,
      BitVec.toNat_ofInt, BitVec.toNat_ofNat]
    have hq : (s.reg rs1).toNat / (s.reg rs2).toNat < 2 ^ (0 + 64 + 1) := by
      have := Nat.div_le_self (s.reg rs1).toNat (s.reg rs2).toNat
      have := (s.reg rs1).isLt
      omega
    have hcast : (Int.ofNat ((s.reg rs1).toNat / (s.reg rs2).toNat) : Int) % ((2 ^ (0 + 64 + 1) : Nat) : Int) =
        Int.ofNat ((s.reg rs1).toNat / (s.reg rs2).toNat) :=
      Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr hq)
    rw [hcast]
    rfl
  simp only [executeSupported, executeScalar, Option.getD_some, execute_DIV,
    run_bind, run_readGpr m s hagree, ↓reduceIte, hne0, Bool.false_eq_true,
    Functions.not, Bool.not_true, Bool.false_and, htb, run_writeGpr, RETIRE_SUCCESS, run_pure]

/-! ### Symbolic CPU Execution & Walk -/

def instRet : instruction → Bool
  | .Make_instruction_C (.C_JR (.Regidx 1#5)) => true
  | _ => false

def dataAccessesAt (s : CPU) : instruction → List DataAccess
  | .Make_instruction_C (.C_LD (1#5, .Cregidx 2#3, .Cregidx 4#3)) =>
      [⟨false, s.reg 10#5 + 8#64, 8⟩]
  | .Make_instruction_L (.LOAD (16#12, .Regidx 10#5, .Regidx 16#5, false, 8)) =>
      [⟨false, s.reg 10#5 + 16#64, 8⟩]
  | .Make_instruction_L (.LOAD (416#12, .Regidx 10#5, .Regidx 16#5, false, 8)) =>
      [⟨false, s.reg 10#5 + 416#64, 8⟩]
  | .Make_instruction_C (.C_SD (0#5, .Cregidx 3#3, .Cregidx 4#3)) =>
      [⟨true, s.reg 11#5, 8⟩]
  | _ => []

def cpuStep (s : CPU) : instruction → CPU
  | .Make_instruction_C (.C_LD (1#5, .Cregidx 2#3, .Cregidx 4#3)) =>
      cpuPut (cpuAdvance s 2) 12#5 (read64Mem s.mem (s.reg 10#5 + 8#64))
  | .Make_instruction_L (.LOAD (16#12, .Regidx 10#5, .Regidx 16#5, false, 8)) =>
      cpuPut (cpuAdvance s 4) 16#5 (read64Mem s.mem (s.reg 10#5 + 16#64))
  | .Make_instruction_B (.BTYPE (22#13, .Regidx 16#5, .Regidx 12#5, .BLTU)) =>
      { s with pc := if (s.reg 12#5).toNat < (s.reg 16#5).toNat then s.pc + 22#64 else (cpuAdvance s 4).pc }
  | .Make_instruction_R (.RTYPE (.Regidx 16#5, .Regidx 12#5, .Regidx 12#5, .SUB)) =>
      cpuPut (cpuAdvance s 4) 12#5 (s.reg 12#5 - s.reg 16#5)
  | .Make_instruction_L (.LOAD (416#12, .Regidx 10#5, .Regidx 16#5, false, 8)) =>
      cpuPut (cpuAdvance s 4) 16#5 (read64Mem s.mem (s.reg 10#5 + 416#64))
  | .Make_instruction_D (.DIV (.Regidx 16#5, .Regidx 12#5, .Regidx 12#5, true)) =>
      cpuPut (cpuAdvance s 4) 12#5 (BitVec.ofNat 64 ((s.reg 12#5).toNat / (s.reg 16#5).toNat))
  | .Make_instruction_C (.C_SD (0#5, .Cregidx 3#3, .Cregidx 4#3)) =>
      { cpuAdvance s 2 with mem := store64Mem s.mem (s.reg 11#5) (s.reg 12#5) }
  | .Make_instruction_C (.C_LI (0#6, .Regidx 10#5)) =>
      cpuPut (cpuAdvance s 2) 10#5 0#64
  | .Make_instruction_C (.C_LI (4#6, .Regidx 10#5)) =>
      cpuPut (cpuAdvance s 2) 10#5 4#64
  | .Make_instruction_C (.C_JR (.Regidx 1#5)) =>
      { s with pc := s.reg 1#5 }
  | _ => s

private theorem cpuStep_i00 (s : CPU) :
    cpuStep s i00 = cpuPut (cpuAdvance s 2) 12#5 (read64Mem s.mem (s.reg 10#5 + 8#64)) := rfl
private theorem cpuStep_i02 (s : CPU) :
    cpuStep s i02 = cpuPut (cpuAdvance s 4) 16#5 (read64Mem s.mem (s.reg 10#5 + 16#64)) := rfl
private theorem cpuStep_i06 (s : CPU) :
    cpuStep s i06 =
      { s with pc := if (s.reg 12#5).toNat < (s.reg 16#5).toNat then s.pc + 22#64 else (cpuAdvance s 4).pc } := rfl
private theorem cpuStep_i0a (s : CPU) :
    cpuStep s i0a = cpuPut (cpuAdvance s 4) 12#5 (s.reg 12#5 - s.reg 16#5) := rfl
private theorem cpuStep_i0e (s : CPU) :
    cpuStep s i0e = cpuPut (cpuAdvance s 4) 16#5 (read64Mem s.mem (s.reg 10#5 + 416#64)) := rfl
private theorem cpuStep_i12 (s : CPU) :
    cpuStep s i12 = cpuPut (cpuAdvance s 4) 12#5 (BitVec.ofNat 64 ((s.reg 12#5).toNat / (s.reg 16#5).toNat)) := rfl
private theorem cpuStep_i16 (s : CPU) :
    cpuStep s i16 = { cpuAdvance s 2 with mem := store64Mem s.mem (s.reg 11#5) (s.reg 12#5) } := rfl
private theorem cpuStep_i16_reg (s : CPU) (r : Reg) : (cpuStep s i16).reg r = s.reg r := rfl
private theorem cpuStep_i18 (s : CPU) :
    cpuStep s i18 = cpuPut (cpuAdvance s 2) 10#5 0#64 := rfl
private theorem cpuStep_i1c (s : CPU) :
    cpuStep s i1c = cpuPut (cpuAdvance s 2) 10#5 4#64 := rfl
private theorem cpuStep_ret (s : CPU) :
    cpuStep s iRet = { s with pc := s.reg 1#5 } := rfl

abbrev SailWalk := GenericSailWalk instRet dataAccessesAt cpuStep

private theorem SailWalk.unique {canRead : Addr → Nat → Bool}
    {m m₁' m₂' : SailMachine} {s s₁' s₂' : CPU} {evs₁ evs₂ : List Event}
    (w₁ : SailWalk canRead m s m₁' s₁' evs₁) (w₂ : SailWalk canRead m s m₂' s₂' evs₂) :
    m₁' = m₂' ∧ s₁' = s₂' ∧ evs₁ = evs₂ :=
  GenericSailWalk.unique w₁ w₂

def fixEnv (e : Env) : Prop :=
  e.textBytes = bytes0.size ∧
  e.entryOffset = 0 ∧
  e.board = ScalarBoard e.sail ∧
  e.view = StateAgrees e.canRead e.sail e.cpu ∧
  e.placed = (RAMWindow e.base bytes0.size ∧ e.base.toNat % 4 = 0 ∧
    ∀ i < bytes0.size, e.cpu.mem (e.base + BitVec.ofNat 64 i) = imgByte i) ∧
  e.imageRead = (∀ p, Within e.base.toNat bytes0.size p → e.canRead p 1 = true) ∧
  (∀ a, e.canRead a 1 = true → RAMWindow a 1) ∧
  e.execRun = SailWalk e.canRead

def machine : Lantern.Contract.Machine Args :=
  Lantern.Proofs.RISCV64.Contract.machine spec argsList fixEnv

/-! ### Memory, Image & Address Helpers -/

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

private theorem img_read2 {base : Addr} {mem : Lantern.Reference.Memory}
    (himg : ∀ i < bytes0.size, mem (base + BitVec.ofNat 64 i) = imgByte i)
    (off : Nat) (hoff : off + 2 ≤ bytes0.size) :
    readValue mem (base + BitVec.ofNat 64 off) 2 = imgHalf off :=
  readValue_code_2 ⟨base, fun _ => 0#64, mem⟩ base bytes0.size imgByte off (by omega) himg

private theorem img_read4 {base : Addr} {mem : Lantern.Reference.Memory}
    (himg : ∀ i < bytes0.size, mem (base + BitVec.ofNat 64 i) = imgByte i)
    (off : Nat) (hoff : off + 4 ≤ bytes0.size) :
    readValue mem (base + BitVec.ofNat 64 off) 4 = imgWord off :=
  readValue_code_4 ⟨base, fun _ => 0#64, mem⟩ base bytes0.size imgByte off (by omega) himg

private theorem fetch_map {canRead : Addr → Nat → Bool}
    (base : Addr) (himgRead : ∀ p, Within base.toNat bytes0.size p → canRead p 1 = true)
    (hwin : RAMWindow base bytes0.size) (off k : Nat) (hk : off + k ≤ bytes0.size) :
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

private theorem pc_mod2 (base : Addr) (hba : base.toNat % 4 = 0) (hwin : RAMWindow base bytes0.size)
    (off : Nat) (hoff : off < bytes0.size) (heven : off % 2 = 0) :
    (base + BitVec.ofNat 64 off).toNat % 2 = 0 := by
  have hno := hwin.noWrap
  rw [BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : base.toNat + off < 2 ^ 64)]
  omega

private theorem retire_store_8_expanded {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (agree : StateAgrees canRead m s) (board : ScalarBoard m)
    (bytes : Nat) (i : instruction) (src base : Reg) (imm : BitVec 12)
    (win : RAMWindow (s.reg base + imm.signExtend 64) 8)
    (aligned : (s.reg base + imm.signExtend 64).toNat % 8 = 0)
    (hexpand : (executeSupported i).run (setNextPC m (cpuAdvance s bytes).pc) =
      .ok (.ExecuteAs (.Make_instruction_S (.STORE (imm, .Regidx src, .Regidx base, 8))))
        (setNextPC m (cpuAdvance s bytes).pc)) :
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
  · dsimp only [next, pc] at hexec hexpand
    simp only [retireScalar, run_bind, run_get_arch_pc m s agree.regs, run_set_next_pc, ← cpuAdvance_pc]
    simp only [hexpand, run_bind, hexec, run_pure]
    dsimp only [pc]
    rw [run_tick_pc _ (cpuAdvance s bytes).pc (by rw [hregs]; exact lookup_setNextPC m _)]
  · exact (boardNext.of_regs_eq hregs).of_system (SystemRegistersAgree.setPC written pc)
  · exact ⟨((SailData.RegistersAgree.of_regs_eq regsNext hregs).setPC pc).pc,
      ((SailData.RegistersAgree.of_regs_eq regsNext hregs).setPC pc).gprs⟩
  · exact hram'.of_mem_eq rfl

/-! ### Opaque Per-Instruction Step Lemmas (`step_00` .. `step_1e`) -/

private theorem step_00 {canRead : Addr → Nat → Bool}
    (m0 : SailMachine) (s0 : CPU) (base : Addr) (a : Args)
    (hfit_s : Fits a.store STORE_FIXED) (hs_al : a.store % 8 = 0)
    (hagree : StateAgrees canRead m0 s0) (hboard : ScalarBoard m0)
    (hwin : RAMWindow base bytes0.size) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < bytes0.size, s0.mem (base + BitVec.ofNat 64 i) = imgByte i)
    (himgRead : ∀ p, Within base.toNat bytes0.size p → canRead p 1 = true)
    (hrw : ∀ p, canRead p 1 = true → RAMWindow p 1)
    (hpc : s0.pc = base + BitVec.ofNat 64 0)
    (ha0 : s0.reg 10#5 = addr a.store)
    (hperm : ∀ j < 8, canRead (addr (a.store + 8) + BitVec.ofNat 64 j) 1 = true) :
    ∃ m1, stepScalar.run m0 = .ok (some i00) m1 ∧
      ScalarBoard m1 ∧ StateAgrees canRead m1 (cpuStep s0 i00) := by
  have hpc_m2 : s0.pc.toNat % 2 = 0 := by
    rw [hpc]; exact pc_mod2 base hba hwin 0 (by rw [bytes0_size]; omega) (by decide)
  have hwin2 : RAMWindow s0.pc 2 := by
    rw [hpc]; exact hwin.offset (k := 0) (size := 2) (by rw [bytes0_size]; omega)
  have hwin4 : is_aligned_vaddr (.Virtaddr s0.pc) 4 = true → RAMWindow s0.pc 4 := by
    intro _; rw [hpc]; exact hwin.offset (k := 0) (size := 4) (by rw [bytes0_size]; omega)
  have hmap2 : is_aligned_vaddr (.Virtaddr s0.pc) 4 = false → canReadSpan canRead s0.pc 2 = true := by
    intro _; rw [hpc]; exact fetch_map base himgRead hwin 0 2 (by rw [bytes0_size]; omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s0.pc) 4 = true → canReadSpan canRead s0.pc 4 = true := by
    intro _; rw [hpc]; exact fetch_map base himgRead hwin 0 4 (by rw [bytes0_size]; omega)
  have hread2 : readValue s0.mem s0.pc 2 = 0x6510#16 := by
    rw [hpc, img_read2 himg 0 (by rw [bytes0_size]; omega), ih_00]
  have hrvc : isRVC 0x6510#16 = true := by decide
  have hdec := dec_00 m0 hboard
  have hfit8 : Fits (a.store + 8) 8 := by unfold Fits STORE_FIXED STORE_CONFIG CONFIG_SIZE at *; omega
  have haddr_eq : addr a.store + 8#64 = addr (a.store + 8) :=
    addr_add_nat a.store 8 (by unfold Fits at hfit8; omega)
  have h8_se : (8#12 : BitVec 12).signExtend 64 = 8#64 := by decide
  have hwin_t : RAMWindow (s0.reg 10#5 + (8#12 : BitVec 12).signExtend 64) 8 := by
    rw [ha0, h8_se, haddr_eq]
    exact ramWindow8_of
      (by unfold Fits at hfit8; simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a.store + 8 < 2 ^ 64)]; omega)
      hrw hperm
  have hal_t : (s0.reg 10#5 + (8#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
    rw [ha0, h8_se, haddr_eq]
    rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit8; omega : a.store + 8 < 2 ^ 64)]
    omega
  have hspan_t : canReadSpan canRead (s0.reg 10#5 + (8#12 : BitVec 12).signExtend 64) 8 = true := by
    rw [ha0, h8_se, haddr_eq]
    exact canReadSpan_of 8 hperm
  let exp : instruction := .Make_instruction_L (.LOAD (8#12, .Regidx 10#5, .Regidx 12#5, false, 8))
  have hret := retire_gpr_expanded m0 s0 hagree hboard 2 i00 exp 12#5 (read64Mem s0.mem (s0.reg 10#5 + 8#64))
    (by
      unfold executeSupported executeScalar
      simp [exp, creg2reg_idx, zero_extend, Sail.BitVec.zeroExtend])
    (by
      have hbd := hboard.of_system (SystemRegistersAgree.setNextPC m0 (cpuAdvance s0 2).pc)
      have hrg := hagree.regs.next (cpuAdvance s0 2).pc
      have hrm := hagree.ram.of_mem_eq (after := setNextPC m0 (cpuAdvance s0 2).pc) rfl
      have hexec := execute_LOAD8_RAM (setNextPC m0 (cpuAdvance s0 2).pc) s0 10#5 12#5 8#12
        hbd hrg hrm hwin_t hal_t hspan_t
      simpa [exp, h8_se] using hexec)
  obtain ⟨m1, hm1, hb1, hag1⟩ := hret
  refine ⟨m1, stepScalar_rvc m0 m1 s0 hagree hboard hpc_m2 hwin2 hwin4 hmap2 hmap4
    0x6510#16 hread2 hrvc i00 hdec hm1, hb1, ?_⟩
  simpa [cpuStep] using hag1

private theorem step_02 {canRead : Addr → Nat → Bool}
    (m1 : SailMachine) (s1 : CPU) (base : Addr) (a : Args)
    (hfit_s : Fits a.store STORE_FIXED) (hs_al : a.store % 8 = 0)
    (hagree : StateAgrees canRead m1 s1) (hboard : ScalarBoard m1)
    (hwin : RAMWindow base bytes0.size) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < bytes0.size, s1.mem (base + BitVec.ofNat 64 i) = imgByte i)
    (himgRead : ∀ p, Within base.toNat bytes0.size p → canRead p 1 = true)
    (hrw : ∀ p, canRead p 1 = true → RAMWindow p 1)
    (hpc : s1.pc = base + BitVec.ofNat 64 2)
    (ha0 : s1.reg 10#5 = addr a.store)
    (hperm : ∀ j < 8, canRead (addr (a.store + 16) + BitVec.ofNat 64 j) 1 = true) :
    ∃ m2, stepScalar.run m1 = .ok (some i02) m2 ∧
      ScalarBoard m2 ∧ StateAgrees canRead m2 (cpuStep s1 i02) := by
  have hpc_m2 : s1.pc.toNat % 2 = 0 := by
    rw [hpc]; exact pc_mod2 base hba hwin 2 (by rw [bytes0_size]; omega) (by decide)
  have hwin4 : RAMWindow s1.pc 4 := by
    rw [hpc]; exact hwin.offset (k := 2) (size := 4) (by rw [bytes0_size]; omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s1.pc) 4 = true → canReadSpan canRead s1.pc 4 = true := by
    intro _; rw [hpc]; exact fetch_map base himgRead hwin 2 4 (by rw [bytes0_size]; omega)
  have hmap2a : is_aligned_vaddr (.Virtaddr s1.pc) 4 = false → canReadSpan canRead s1.pc 2 = true := by
    intro _; rw [hpc]; exact fetch_map base himgRead hwin 2 2 (by rw [bytes0_size]; omega)
  have hmap2b : is_aligned_vaddr (.Virtaddr s1.pc) 4 = false →
      canReadSpan canRead (s1.pc + 2#64) 2 = true := by
    intro _; rw [hpc, BitVec.add_assoc, show BitVec.ofNat 64 2 + 2#64 = BitVec.ofNat 64 4 from rfl]
    exact fetch_map base himgRead hwin 4 2 (by rw [bytes0_size]; omega)
  have hread4 : readValue s1.mem s1.pc 4 = 0x01053803#32 := by
    rw [hpc, img_read4 himg 2 (by rw [bytes0_size]; omega), iw_02]
  have hnotrvc : isRVC (readValue s1.mem s1.pc 2) = false := by
    rw [hpc, img_read2 himg 2 (by rw [bytes0_size]; omega)]; decide
  have hdec := dec_02 m1 hboard
  have hfit16 : Fits (a.store + 16) 8 := by unfold Fits STORE_FIXED STORE_CONFIG CONFIG_SIZE at *; omega
  have haddr_eq : addr a.store + 16#64 = addr (a.store + 16) :=
    addr_add_nat a.store 16 (by unfold Fits at hfit16; omega)
  have h16_se : (16#12 : BitVec 12).signExtend 64 = 16#64 := by decide
  have hwin_g : RAMWindow (s1.reg 10#5 + (16#12 : BitVec 12).signExtend 64) 8 := by
    rw [ha0, h16_se, haddr_eq]
    exact ramWindow8_of
      (by unfold Fits at hfit16; simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a.store + 16 < 2 ^ 64)]; omega)
      hrw hperm
  have hal_g : (s1.reg 10#5 + (16#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
    rw [ha0, h16_se, haddr_eq]
    rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit16; omega : a.store + 16 < 2 ^ 64)]
    omega
  have hspan_g : canReadSpan canRead (s1.reg 10#5 + (16#12 : BitVec 12).signExtend 64) 8 = true := by
    rw [ha0, h16_se, haddr_eq]
    exact canReadSpan_of 8 hperm
  have hret := retire_gpr m1 s1 hagree hboard 4 i02 16#5 (read64Mem s1.mem (s1.reg 10#5 + 16#64)) (by
    have hbd := hboard.of_system (SystemRegistersAgree.setNextPC m1 (cpuAdvance s1 4).pc)
    have hrg := hagree.regs.next (cpuAdvance s1 4).pc
    have hrm := hagree.ram.of_mem_eq (after := setNextPC m1 (cpuAdvance s1 4).pc) rfl
    have hexec := execute_LOAD8_RAM (setNextPC m1 (cpuAdvance s1 4).pc) s1 10#5 16#5 16#12
      hbd hrg hrm hwin_g hal_g hspan_g
    simpa [i02, h16_se] using hexec)
  obtain ⟨m2, hm2, hb2, hag2⟩ := hret
  refine ⟨m2, stepScalar_base m1 m2 s1 hagree hboard hpc_m2 hwin4 hmap4 hmap2a hmap2b
    0x01053803#32 hread4 hnotrvc i02 hdec hm2, hb2, ?_⟩
  simpa [cpuStep] using hag2

private theorem step_06 {canRead : Addr → Nat → Bool}
    (m2 : SailMachine) (s2 : CPU) (base : Addr)
    (hagree : StateAgrees canRead m2 s2) (hboard : ScalarBoard m2)
    (hwin : RAMWindow base bytes0.size) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < bytes0.size, s2.mem (base + BitVec.ofNat 64 i) = imgByte i)
    (himgRead : ∀ p, Within base.toNat bytes0.size p → canRead p 1 = true)
    (hpc : s2.pc = base + BitVec.ofNat 64 6) :
    ∃ m3, stepScalar.run m2 = .ok (some i06) m3 ∧
      ScalarBoard m3 ∧ StateAgrees canRead m3 (cpuStep s2 i06) := by
  have hpc_m2 : s2.pc.toNat % 2 = 0 := by
    rw [hpc]; exact pc_mod2 base hba hwin 6 (by rw [bytes0_size]; omega) (by decide)
  have hwin4 : RAMWindow s2.pc 4 := by
    rw [hpc]; exact hwin.offset (k := 6) (size := 4) (by rw [bytes0_size]; omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s2.pc) 4 = true → canReadSpan canRead s2.pc 4 = true := by
    intro _; rw [hpc]; exact fetch_map base himgRead hwin 6 4 (by rw [bytes0_size]; omega)
  have hmap2a : is_aligned_vaddr (.Virtaddr s2.pc) 4 = false → canReadSpan canRead s2.pc 2 = true := by
    intro _; rw [hpc]; exact fetch_map base himgRead hwin 6 2 (by rw [bytes0_size]; omega)
  have hmap2b : is_aligned_vaddr (.Virtaddr s2.pc) 4 = false →
      canReadSpan canRead (s2.pc + 2#64) 2 = true := by
    intro _; rw [hpc, BitVec.add_assoc, show BitVec.ofNat 64 6 + 2#64 = BitVec.ofNat 64 8 from rfl]
    exact fetch_map base himgRead hwin 8 2 (by rw [bytes0_size]; omega)
  have hread4 : readValue s2.mem s2.pc 4 = 0x01066b63#32 := by
    rw [hpc, img_read4 himg 6 (by rw [bytes0_size]; omega), iw_06]
  have hnotrvc : isRVC (readValue s2.mem s2.pc 2) = false := by
    rw [hpc, img_read2 himg 6 (by rw [bytes0_size]; omega)]; decide
  have hdec := dec_06 m2 hboard
  have htgt_m2 : (s2.pc + (22#13 : BitVec 13).signExtend 64).toNat % 2 = 0 := by
    rw [hpc, BitVec.add_assoc,
      show BitVec.ofNat 64 6 + (22#13 : BitVec 13).signExtend 64 = BitVec.ofNat 64 28 from by decide]
    exact pc_mod2 base hba hwin 28 (by rw [bytes0_size]; omega) (by decide)
  have haligned : Sail.BitVec.access (s2.pc + (22#13 : BitVec 13).signExtend 64) 0 = 0#1 := by
    have h0 : (s2.pc + (22#13 : BitVec 13).signExtend 64)[0] = false := by
      simp only [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero, htgt_m2]; rfl
    exact congrArg BitVec.ofBool h0
  have hret := retire_branch m2 s2 hagree hboard 4 i06
    (decide ((s2.reg 12#5).toNat < (s2.reg 16#5).toNat))
    (s2.pc + (22#13 : BitVec 13).signExtend 64) (by
      have hbd := (hboard.of_system (SystemRegistersAgree.setNextPC m2 (cpuAdvance s2 4).pc)).bare
      have hrg := hagree.regs.next (cpuAdvance s2 4).pc
      have hexec := exec_BLTU (setNextPC m2 (cpuAdvance s2 4).pc) s2 hrg hbd 22#13 16#5 12#5 haligned
      simpa [i06] using hexec)
  obtain ⟨m3, hm3, hb3, hag3⟩ := hret
  refine ⟨m3, stepScalar_base m2 m3 s2 hagree hboard hpc_m2 hwin4 hmap4 hmap2a hmap2b
    0x01066b63#32 hread4 hnotrvc i06 hdec hm3, hb3, ?_⟩
  dsimp only [cpuStep]
  rw [show ((22#13 : BitVec 13).signExtend 64 : BitVec 64) = 22#64 from by decide] at hag3
  by_cases hlt : (s2.reg 12#5).toNat < (s2.reg 16#5).toNat
  · simpa [hlt] using hag3
  · simpa [hlt] using hag3

private theorem step_0a {canRead : Addr → Nat → Bool}
    (m3 : SailMachine) (s3 : CPU) (base : Addr)
    (hagree : StateAgrees canRead m3 s3) (hboard : ScalarBoard m3)
    (hwin : RAMWindow base bytes0.size) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < bytes0.size, s3.mem (base + BitVec.ofNat 64 i) = imgByte i)
    (himgRead : ∀ p, Within base.toNat bytes0.size p → canRead p 1 = true)
    (hpc : s3.pc = base + BitVec.ofNat 64 10) :
    ∃ m4, stepScalar.run m3 = .ok (some i0a) m4 ∧
      ScalarBoard m4 ∧ StateAgrees canRead m4 (cpuStep s3 i0a) := by
  have hpc_m2 : s3.pc.toNat % 2 = 0 := by
    rw [hpc]; exact pc_mod2 base hba hwin 10 (by rw [bytes0_size]; omega) (by decide)
  have hwin4 : RAMWindow s3.pc 4 := by
    rw [hpc]; exact hwin.offset (k := 10) (size := 4) (by rw [bytes0_size]; omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s3.pc) 4 = true → canReadSpan canRead s3.pc 4 = true := by
    intro _; rw [hpc]; exact fetch_map base himgRead hwin 10 4 (by rw [bytes0_size]; omega)
  have hmap2a : is_aligned_vaddr (.Virtaddr s3.pc) 4 = false → canReadSpan canRead s3.pc 2 = true := by
    intro _; rw [hpc]; exact fetch_map base himgRead hwin 10 2 (by rw [bytes0_size]; omega)
  have hmap2b : is_aligned_vaddr (.Virtaddr s3.pc) 4 = false →
      canReadSpan canRead (s3.pc + 2#64) 2 = true := by
    intro _; rw [hpc, BitVec.add_assoc, show BitVec.ofNat 64 10 + 2#64 = BitVec.ofNat 64 12 from rfl]
    exact fetch_map base himgRead hwin 12 2 (by rw [bytes0_size]; omega)
  have hread4 : readValue s3.mem s3.pc 4 = 0x41060633#32 := by
    rw [hpc, img_read4 himg 10 (by rw [bytes0_size]; omega), iw_0a]
  have hnotrvc : isRVC (readValue s3.mem s3.pc 2) = false := by
    rw [hpc, img_read2 himg 10 (by rw [bytes0_size]; omega)]; decide
  have hdec := dec_0a m3 hboard
  have hret := retire_gpr m3 s3 hagree hboard 4 i0a 12#5 (s3.reg 12#5 - s3.reg 16#5) (by
    have hrg := hagree.regs.next (cpuAdvance s3 4).pc
    have hexec := exec_RTYPE (setNextPC m3 (cpuAdvance s3 4).pc) s3 hrg 16#5 12#5 12#5 .SUB
    simpa [i0a] using hexec)
  obtain ⟨m4, hm4, hb4, hag4⟩ := hret
  refine ⟨m4, stepScalar_base m3 m4 s3 hagree hboard hpc_m2 hwin4 hmap4 hmap2a hmap2b
    0x41060633#32 hread4 hnotrvc i0a hdec hm4, hb4, ?_⟩
  simpa [cpuStep] using hag4

private theorem step_0e {canRead : Addr → Nat → Bool}
    (m4 : SailMachine) (s4 : CPU) (base : Addr) (a : Args)
    (hfit_s : Fits a.store STORE_FIXED) (hs_al : a.store % 8 = 0)
    (hagree : StateAgrees canRead m4 s4) (hboard : ScalarBoard m4)
    (hwin : RAMWindow base bytes0.size) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < bytes0.size, s4.mem (base + BitVec.ofNat 64 i) = imgByte i)
    (himgRead : ∀ p, Within base.toNat bytes0.size p → canRead p 1 = true)
    (hrw : ∀ p, canRead p 1 = true → RAMWindow p 1)
    (hpc : s4.pc = base + BitVec.ofNat 64 14)
    (ha0 : s4.reg 10#5 = addr a.store)
    (hperm : ∀ j < 8, canRead (addr (a.store + 416) + BitVec.ofNat 64 j) 1 = true) :
    ∃ m5, stepScalar.run m4 = .ok (some i0e) m5 ∧
      ScalarBoard m5 ∧ StateAgrees canRead m5 (cpuStep s4 i0e) := by
  have hpc_m2 : s4.pc.toNat % 2 = 0 := by
    rw [hpc]; exact pc_mod2 base hba hwin 14 (by rw [bytes0_size]; omega) (by decide)
  have hwin4 : RAMWindow s4.pc 4 := by
    rw [hpc]; exact hwin.offset (k := 14) (size := 4) (by rw [bytes0_size]; omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s4.pc) 4 = true → canReadSpan canRead s4.pc 4 = true := by
    intro _; rw [hpc]; exact fetch_map base himgRead hwin 14 4 (by rw [bytes0_size]; omega)
  have hmap2a : is_aligned_vaddr (.Virtaddr s4.pc) 4 = false → canReadSpan canRead s4.pc 2 = true := by
    intro _; rw [hpc]; exact fetch_map base himgRead hwin 14 2 (by rw [bytes0_size]; omega)
  have hmap2b : is_aligned_vaddr (.Virtaddr s4.pc) 4 = false →
      canReadSpan canRead (s4.pc + 2#64) 2 = true := by
    intro _; rw [hpc, BitVec.add_assoc, show BitVec.ofNat 64 14 + 2#64 = BitVec.ofNat 64 16 from rfl]
    exact fetch_map base himgRead hwin 16 2 (by rw [bytes0_size]; omega)
  have hread4 : readValue s4.mem s4.pc 4 = 0x1a053803#32 := by
    rw [hpc, img_read4 himg 14 (by rw [bytes0_size]; omega), iw_0e]
  have hnotrvc : isRVC (readValue s4.mem s4.pc 2) = false := by
    rw [hpc, img_read2 himg 14 (by rw [bytes0_size]; omega)]; decide
  have hdec := dec_0e m4 hboard
  have hfit416 : Fits (a.store + 416) 8 := by unfold Fits STORE_FIXED STORE_CONFIG CONFIG_SIZE at *; omega
  have haddr_eq : addr a.store + 416#64 = addr (a.store + 416) :=
    addr_add_nat a.store 416 (by unfold Fits at hfit416; omega)
  have h416_se : (416#12 : BitVec 12).signExtend 64 = 416#64 := by decide
  have hwin_d : RAMWindow (s4.reg 10#5 + (416#12 : BitVec 12).signExtend 64) 8 := by
    rw [ha0, h416_se, haddr_eq]
    exact ramWindow8_of
      (by unfold Fits at hfit416; simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a.store + 416 < 2 ^ 64)]; omega)
      hrw hperm
  have hal_d : (s4.reg 10#5 + (416#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
    rw [ha0, h416_se, haddr_eq]
    rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit416; omega : a.store + 416 < 2 ^ 64)]
    omega
  have hspan_d : canReadSpan canRead (s4.reg 10#5 + (416#12 : BitVec 12).signExtend 64) 8 = true := by
    rw [ha0, h416_se, haddr_eq]
    exact canReadSpan_of 8 hperm
  have hret := retire_gpr m4 s4 hagree hboard 4 i0e 16#5 (read64Mem s4.mem (s4.reg 10#5 + 416#64)) (by
    have hbd := hboard.of_system (SystemRegistersAgree.setNextPC m4 (cpuAdvance s4 4).pc)
    have hrg := hagree.regs.next (cpuAdvance s4 4).pc
    have hrm := hagree.ram.of_mem_eq (after := setNextPC m4 (cpuAdvance s4 4).pc) rfl
    have hexec := execute_LOAD8_RAM (setNextPC m4 (cpuAdvance s4 4).pc) s4 10#5 16#5 416#12
      hbd hrg hrm hwin_d hal_d hspan_d
    simpa [i0e, h416_se] using hexec)
  obtain ⟨m5, hm5, hb5, hag5⟩ := hret
  refine ⟨m5, stepScalar_base m4 m5 s4 hagree hboard hpc_m2 hwin4 hmap4 hmap2a hmap2b
    0x1a053803#32 hread4 hnotrvc i0e hdec hm5, hb5, ?_⟩
  simpa [cpuStep] using hag5

private theorem step_12 {canRead : Addr → Nat → Bool}
    (m5 : SailMachine) (s5 : CPU) (base : Addr)
    (hagree : StateAgrees canRead m5 s5) (hboard : ScalarBoard m5)
    (hwin : RAMWindow base bytes0.size) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < bytes0.size, s5.mem (base + BitVec.ofNat 64 i) = imgByte i)
    (himgRead : ∀ p, Within base.toNat bytes0.size p → canRead p 1 = true)
    (hpc : s5.pc = base + BitVec.ofNat 64 18)
    (hnz : s5.reg 16#5 ≠ 0#64) :
    ∃ m6, stepScalar.run m5 = .ok (some i12) m6 ∧
      ScalarBoard m6 ∧ StateAgrees canRead m6 (cpuStep s5 i12) := by
  have hpc_m2 : s5.pc.toNat % 2 = 0 := by
    rw [hpc]; exact pc_mod2 base hba hwin 18 (by rw [bytes0_size]; omega) (by decide)
  have hwin4 : RAMWindow s5.pc 4 := by
    rw [hpc]; exact hwin.offset (k := 18) (size := 4) (by rw [bytes0_size]; omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s5.pc) 4 = true → canReadSpan canRead s5.pc 4 = true := by
    intro _; rw [hpc]; exact fetch_map base himgRead hwin 18 4 (by rw [bytes0_size]; omega)
  have hmap2a : is_aligned_vaddr (.Virtaddr s5.pc) 4 = false → canReadSpan canRead s5.pc 2 = true := by
    intro _; rw [hpc]; exact fetch_map base himgRead hwin 18 2 (by rw [bytes0_size]; omega)
  have hmap2b : is_aligned_vaddr (.Virtaddr s5.pc) 4 = false →
      canReadSpan canRead (s5.pc + 2#64) 2 = true := by
    intro _; rw [hpc, BitVec.add_assoc, show BitVec.ofNat 64 18 + 2#64 = BitVec.ofNat 64 20 from rfl]
    exact fetch_map base himgRead hwin 20 2 (by rw [bytes0_size]; omega)
  have hread4 : readValue s5.mem s5.pc 4 = 0x03065633#32 := by
    rw [hpc, img_read4 himg 18 (by rw [bytes0_size]; omega), iw_12]
  have hnotrvc : isRVC (readValue s5.mem s5.pc 2) = false := by
    rw [hpc, img_read2 himg 18 (by rw [bytes0_size]; omega)]; decide
  have hdec := dec_12 m5 hboard
  let val := BitVec.ofNat 64 ((s5.reg 12#5).toNat / (s5.reg 16#5).toNat)
  have hret := retire_gpr m5 s5 hagree hboard 4 i12 12#5 val (by
    have hrg := hagree.regs.next (cpuAdvance s5 4).pc
    exact exec_DIVU (setNextPC m5 (cpuAdvance s5 4).pc) s5 hrg 16#5 12#5 12#5 hnz)
  obtain ⟨m6, hm6, hb6, hag6⟩ := hret
  refine ⟨m6, stepScalar_base m5 m6 s5 hagree hboard hpc_m2 hwin4 hmap4 hmap2a hmap2b
    0x03065633#32 hread4 hnotrvc i12 hdec hm6, hb6, ?_⟩
  simpa [cpuStep] using hag6

private theorem step_16 {canRead : Addr → Nat → Bool}
    (m6 : SailMachine) (s6 : CPU) (base : Addr) (a : Args)
    (hfit_o : Fits a.out 8) (ho_al : a.out % 8 = 0)
    (hagree : StateAgrees canRead m6 s6) (hboard : ScalarBoard m6)
    (hwin : RAMWindow base bytes0.size) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < bytes0.size, s6.mem (base + BitVec.ofNat 64 i) = imgByte i)
    (himgRead : ∀ p, Within base.toNat bytes0.size p → canRead p 1 = true)
    (hrw : ∀ p, canRead p 1 = true → RAMWindow p 1)
    (hpc : s6.pc = base + BitVec.ofNat 64 22)
    (ha1 : s6.reg 11#5 = addr a.out)
    (hperm_o : ∀ j < 8, canRead (addr a.out + BitVec.ofNat 64 j) 1 = true) :
    ∃ m7, stepScalar.run m6 = .ok (some i16) m7 ∧
      ScalarBoard m7 ∧ StateAgrees canRead m7 (cpuStep s6 i16) := by
  have hpc_m2 : s6.pc.toNat % 2 = 0 := by
    rw [hpc]; exact pc_mod2 base hba hwin 22 (by rw [bytes0_size]; omega) (by decide)
  have hwin2 : RAMWindow s6.pc 2 := by
    rw [hpc]; exact hwin.offset (k := 22) (size := 2) (by rw [bytes0_size]; omega)
  have hAlignFalse : is_aligned_vaddr (.Virtaddr s6.pc) 4 = false := by
    have hno := hwin.noWrap; rw [bytes0_size] at hno
    rw [hpc, is_aligned_offset_eq base bytes0.size 22 hba hno (by rw [bytes0_size]; omega)]
    decide
  have hwin4 : is_aligned_vaddr (.Virtaddr s6.pc) 4 = true → RAMWindow s6.pc 4 := by
    intro hAlign; rw [hAlignFalse] at hAlign; cases hAlign
  have hmap2 : is_aligned_vaddr (.Virtaddr s6.pc) 4 = false → canReadSpan canRead s6.pc 2 = true := by
    intro _; rw [hpc]; exact fetch_map base himgRead hwin 22 2 (by rw [bytes0_size]; omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s6.pc) 4 = true → canReadSpan canRead s6.pc 4 = true := by
    intro hAlign; rw [hAlignFalse] at hAlign; cases hAlign
  have hread2 : readValue s6.mem s6.pc 2 = 0xe190#16 := by
    rw [hpc, img_read2 himg 22 (by rw [bytes0_size]; omega), ih_16]
  have hrvc : isRVC 0xe190#16 = true := by decide
  have hdec := dec_16 m6 hboard
  have hwin_o : RAMWindow (s6.reg 11#5 + (0#12 : BitVec 12).signExtend 64) 8 := by
    rw [ha1]; simp only [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]
    exact ramWindow8_of
      (by unfold Fits at hfit_o; simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a.out < 2 ^ 64)]; omega)
      hrw hperm_o
  have hal_o : (s6.reg 11#5 + (0#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
    rw [ha1]; simp only [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]
    simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit_o; omega : a.out < 2 ^ 64), ho_al]
  obtain ⟨m7, hm7, hb7, hag7⟩ := retire_store_8_expanded m6 s6 hagree hboard 2 i16 12#5 11#5 0#12
    hwin_o hal_o (by
      unfold executeSupported executeScalar
      simp [creg2reg_idx, zero_extend, Sail.BitVec.zeroExtend])
  refine ⟨m7, stepScalar_rvc m6 m7 s6 hagree hboard hpc_m2 hwin2 hwin4 hmap2 hmap4
    0xe190#16 hread2 hrvc i16 hdec hm7, hb7, ?_⟩
  rw [cpuStep_i16]
  unfold cpuAdvance store64Mem
  dsimp only at hag7 ⊢
  simpa [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero] using hag7

private theorem step_18 {canRead : Addr → Nat → Bool}
    (m7 : SailMachine) (s7 : CPU) (base : Addr)
    (hagree : StateAgrees canRead m7 s7) (hboard : ScalarBoard m7)
    (hwin : RAMWindow base bytes0.size) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < bytes0.size, s7.mem (base + BitVec.ofNat 64 i) = imgByte i)
    (himgRead : ∀ p, Within base.toNat bytes0.size p → canRead p 1 = true)
    (hpc : s7.pc = base + BitVec.ofNat 64 24) :
    ∃ m8, stepScalar.run m7 = .ok (some i18) m8 ∧
      ScalarBoard m8 ∧ StateAgrees canRead m8 (cpuStep s7 i18) := by
  have hpc_m2 : s7.pc.toNat % 2 = 0 := by
    rw [hpc]; exact pc_mod2 base hba hwin 24 (by rw [bytes0_size]; omega) (by decide)
  have hwin2 : RAMWindow s7.pc 2 := by
    rw [hpc]; exact hwin.offset (k := 24) (size := 2) (by rw [bytes0_size]; omega)
  have hwin4 : is_aligned_vaddr (.Virtaddr s7.pc) 4 = true → RAMWindow s7.pc 4 := by
    intro _; rw [hpc]; exact hwin.offset (k := 24) (size := 4) (by rw [bytes0_size]; omega)
  have hmap2 : is_aligned_vaddr (.Virtaddr s7.pc) 4 = false → canReadSpan canRead s7.pc 2 = true := by
    intro _; rw [hpc]; exact fetch_map base himgRead hwin 24 2 (by rw [bytes0_size]; omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s7.pc) 4 = true → canReadSpan canRead s7.pc 4 = true := by
    intro _; rw [hpc]; exact fetch_map base himgRead hwin 24 4 (by rw [bytes0_size]; omega)
  have hread2 : readValue s7.mem s7.pc 2 = 0x4501#16 := by
    rw [hpc, img_read2 himg 24 (by rw [bytes0_size]; omega), ih_18]
  have hrvc : isRVC 0x4501#16 = true := by decide
  have hdec := dec_18 m7 hboard
  let exp : instruction := .Make_instruction_I (.ITYPE ((0#6 : BitVec 6).signExtend 12, zreg, .Regidx 10#5, .ADDI))
  have hret := retire_gpr_expanded m7 s7 hagree hboard 2 i18 exp 10#5 0#64
    (by simp [executeSupported, executeScalar, exp, sign_extend, Sail.BitVec.signExtend])
    (by
      have hrg := hagree.regs.next (cpuAdvance s7 2).pc
      have hexec := exec_ITYPE (setNextPC m7 (cpuAdvance s7 2).pc) s7 hrg
        ((0#6 : BitVec 6).signExtend 12) 0#5 10#5 .ADDI
      have hzero : s7.reg 0#5 = 0#64 := rfl
      have hz : zreg = .Regidx 0#5 := by simp [zreg, zero_extend, Sail.BitVec.zeroExtend]
      dsimp only [exp]; rw [hz]
      simpa [hzero, show ((0#6 : BitVec 6).signExtend 12).signExtend 64 = 0#64 from by decide] using hexec)
  obtain ⟨m8, hm8, hb8, hag8⟩ := hret
  refine ⟨m8, stepScalar_rvc m7 m8 s7 hagree hboard hpc_m2 hwin2 hwin4 hmap2 hmap4
    0x4501#16 hread2 hrvc i18 hdec hm8, hb8, ?_⟩
  simpa [cpuStep] using hag8

private theorem step_1c {canRead : Addr → Nat → Bool}
    (m3 : SailMachine) (s3 : CPU) (base : Addr)
    (hagree : StateAgrees canRead m3 s3) (hboard : ScalarBoard m3)
    (hwin : RAMWindow base bytes0.size) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < bytes0.size, s3.mem (base + BitVec.ofNat 64 i) = imgByte i)
    (himgRead : ∀ p, Within base.toNat bytes0.size p → canRead p 1 = true)
    (hpc : s3.pc = base + BitVec.ofNat 64 28) :
    ∃ m4, stepScalar.run m3 = .ok (some i1c) m4 ∧
      ScalarBoard m4 ∧ StateAgrees canRead m4 (cpuStep s3 i1c) := by
  have hpc_m2 : s3.pc.toNat % 2 = 0 := by
    rw [hpc]; exact pc_mod2 base hba hwin 28 (by rw [bytes0_size]; omega) (by decide)
  have hwin2 : RAMWindow s3.pc 2 := by
    rw [hpc]; exact hwin.offset (k := 28) (size := 2) (by rw [bytes0_size]; omega)
  have hwin4 : is_aligned_vaddr (.Virtaddr s3.pc) 4 = true → RAMWindow s3.pc 4 := by
    intro _; rw [hpc]; exact hwin.offset (k := 28) (size := 4) (by rw [bytes0_size]; omega)
  have hmap2 : is_aligned_vaddr (.Virtaddr s3.pc) 4 = false → canReadSpan canRead s3.pc 2 = true := by
    intro _; rw [hpc]; exact fetch_map base himgRead hwin 28 2 (by rw [bytes0_size]; omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s3.pc) 4 = true → canReadSpan canRead s3.pc 4 = true := by
    intro _; rw [hpc]; exact fetch_map base himgRead hwin 28 4 (by rw [bytes0_size]; omega)
  have hread2 : readValue s3.mem s3.pc 2 = 0x4511#16 := by
    rw [hpc, img_read2 himg 28 (by rw [bytes0_size]; omega), ih_1c]
  have hrvc : isRVC 0x4511#16 = true := by decide
  have hdec := dec_1c m3 hboard
  let exp : instruction := .Make_instruction_I (.ITYPE ((4#6 : BitVec 6).signExtend 12, zreg, .Regidx 10#5, .ADDI))
  have hret := retire_gpr_expanded m3 s3 hagree hboard 2 i1c exp 10#5 4#64
    (by simp [executeSupported, executeScalar, exp, sign_extend, Sail.BitVec.signExtend])
    (by
      have hrg := hagree.regs.next (cpuAdvance s3 2).pc
      have hexec := exec_ITYPE (setNextPC m3 (cpuAdvance s3 2).pc) s3 hrg
        ((4#6 : BitVec 6).signExtend 12) 0#5 10#5 .ADDI
      have hzero : s3.reg 0#5 = 0#64 := rfl
      have hz : zreg = .Regidx 0#5 := by simp [zreg, zero_extend, Sail.BitVec.zeroExtend]
      dsimp only [exp]; rw [hz]
      simpa [hzero, show ((4#6 : BitVec 6).signExtend 12).signExtend 64 = 4#64 from by decide] using hexec)
  obtain ⟨m4, hm4, hb4, hag4⟩ := hret
  refine ⟨m4, stepScalar_rvc m3 m4 s3 hagree hboard hpc_m2 hwin2 hwin4 hmap2 hmap4
    0x4511#16 hread2 hrvc i1c hdec hm4, hb4, ?_⟩
  simpa [cpuStep] using hag4

private theorem step_ret_at {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (off : Nat)
    (hoff_bound : off + 2 ≤ bytes0.size) (hoff_even : off % 2 = 0)
    (hnot4 : off % 4 ≠ 0) (hw_eq : imgHalf off = 0x8082#16)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hwin : RAMWindow base bytes0.size) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < bytes0.size, s.mem (base + BitVec.ofNat 64 i) = imgByte i)
    (himgRead : ∀ p, Within base.toNat bytes0.size p → canRead p 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off)
    (hra : (s.reg 1#5).toNat % 2 = 0) :
    ∃ m', stepScalar.run m = .ok (some iRet) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iRet) := by
  have hpc_m2 : s.pc.toNat % 2 = 0 := by
    rw [hpc]; exact pc_mod2 base hba hwin off (by omega) hoff_even
  have hwin2 : RAMWindow s.pc 2 := by
    rw [hpc]; exact hwin.offset (k := off) (size := 2) hoff_bound
  have hAlignFalse : is_aligned_vaddr (.Virtaddr s.pc) 4 = false := by
    have hno := hwin.noWrap
    rw [hpc, is_aligned_offset_eq base bytes0.size off hba hno (by omega)]
    simp [hnot4]
  have hwin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := by
    intro hAlign; rw [hAlignFalse] at hAlign; cases hAlign
  have hmap2 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := by
    intro _; rw [hpc]; exact fetch_map base himgRead hwin off 2 hoff_bound
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := by
    intro hAlign; rw [hAlignFalse] at hAlign; cases hAlign
  have hread2 : readValue s.mem s.pc 2 = 0x8082#16 := by
    rw [hpc, img_read2 himg off hoff_bound, hw_eq]
  have hrvc : isRVC 0x8082#16 = true := by decide
  have hdec := dec_ret m hboard
  let exp : instruction := .Make_instruction_J (.JALR (0#12, .Regidx 1#5, .Regidx 0#5))
  have hret := retire_jump_expanded m s hagree hboard 2 iRet exp (s.reg 1#5)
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
    0x8082#16 hread2 hrvc iRet hdec hm', hb', ?_⟩
  simpa [cpuStep] using hag'

/-! ### Full Function Evaluation, `equal`, `publicTrace`, `nonVacuity` -/

private theorem reg_pres_write {s e0 : CPU} {d : Reg} {n : Nat}
    (hd : d = 10#5 ∨ d = 12#5 ∨ d = 16#5) (v : Addr)
    (hpres : ∀ r ∈ lp64dPreservedRegs, s.reg (BitVec.ofNat 5 r) = e0.reg (BitVec.ofNat 5 r)) :
    ∀ r ∈ lp64dPreservedRegs, (cpuPut (cpuAdvance s n) d v).reg (BitVec.ofNat 5 r) = e0.reg (BitVec.ofNat 5 r) := by
  intro r hr
  rw [cpuPut_reg]
  have hne : BitVec.ofNat 5 r ≠ d := by
    simp [lp64dPreservedRegs] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    · rcases hd with rfl | rfl | rfl <;> decide
  have hne0 : BitVec.ofNat 5 r ≠ 0#5 := by
    simp [lp64dPreservedRegs] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  simp [hne, hne0]; exact hpres r hr

private theorem eval_fn (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (underflow : Bool)
    (huf : if underflow = true then timeMs m a < genesisTimeMs m a else genesisTimeMs m a ≤ timeMs m a)
    (hent : spec.entry m a) (hfix : fixEnv e)
    (hadm : Contract.Admissible (argsList a) (spec.stackBound .riscv64 m a)
      (spec.readable m a) (spec.writable m a) e m) :
    ∃ (f : Contract.Final) (evs : List Event),
      SailWalk e.canRead e.sail e.cpu f.sail f.cpu evs ∧
      Contract.project e f.cpu evs =
        { status := if underflow then Status.INVALID_OVERFLOW else Status.OK
          after := f.cpu.mem
          reads := Contract.dataBytes e false evs
          writes := Contract.dataBytes e true evs
          calls := []
          effects := []
          stack := 0
          steps := if underflow then 5 else 9 } ∧
      (underflow = false → ∀ p, f.cpu.mem p =
        store64Mem m (addr a.out) (BitVec.ofNat 64 ((timeMs m a - genesisTimeMs m a) / slotDurationMs m a)) p) ∧
      (underflow = true → f.cpu.mem = m) ∧
      (∀ p, ¬spec.writable m a p → f.cpu.mem p = m p) ∧
      (∀ p ∈ Contract.dataBytes e false evs, spec.readable m a p) ∧
      (∀ p ∈ Contract.dataBytes e true evs, spec.writable m a p) ∧
      Contract.Returned e f ∧
      Contract.dataBytes e false evs =
        (if underflow then
          ((DataAccess.addresses ⟨false, addr (a.store + 8), 8⟩ ++
            DataAccess.addresses ⟨false, addr (a.store + 16), 8⟩).filter
            fun p => !decide (Contract.stack e p) && !decide (Contract.image e p))
        else
          ((DataAccess.addresses ⟨false, addr (a.store + 8), 8⟩ ++
            DataAccess.addresses ⟨false, addr (a.store + 16), 8⟩ ++
            DataAccess.addresses ⟨false, addr (a.store + 416), 8⟩).filter
            fun p => !decide (Contract.stack e p) && !decide (Contract.image e p))) ∧
      Contract.dataBytes e true evs =
        (if underflow then []
        else
          ((DataAccess.addresses ⟨true, addr a.out, 8⟩).filter
            fun p => !decide (Contract.stack e p) && !decide (Contract.image e p))) := by
  rcases hfix with ⟨htb, heo, hbd, hag, hpl, himgR, hrw, _⟩
  obtain ⟨hwin, hba, himg_s0⟩ : RAMWindow e.base bytes0.size ∧ e.base.toNat % 4 = 0 ∧
      ∀ i < bytes0.size, e.cpu.mem (e.base + BitVec.ofNat 64 i) = imgByte i := hpl ▸ hadm.placed
  have hfit_s : Fits a.store STORE_FIXED := hent.2.1
  have hs_al : a.store % 8 = 0 := hent.1
  have hfit_o : Fits a.out 8 := hent.2.2.2.1
  have ho_al : a.out % 8 = 0 := hent.2.2.1
  have hnz_d : slotDurationMs m a ≠ 0 := hent.2.2.2.2.2
  have hfit8 : Fits (a.store + 8) 8 := by unfold Fits STORE_FIXED STORE_CONFIG CONFIG_SIZE at *; omega
  have hfit16 : Fits (a.store + 16) 8 := by unfold Fits STORE_FIXED STORE_CONFIG CONFIG_SIZE at *; omega
  have hfit416 : Fits (a.store + 416) 8 := by unfold Fits STORE_FIXED STORE_CONFIG CONFIG_SIZE at *; omega
  have hperm8 : ∀ j < 8, e.canRead (addr (a.store + 8) + BitVec.ofNat 64 j) 1 = true :=
    fun j hj => hadm.readPerm _ (addr_within_sub hfit_s (off := 8) (by unfold STORE_FIXED STORE_CONFIG CONFIG_SIZE; omega) hj)
  have hperm16 : ∀ j < 8, e.canRead (addr (a.store + 16) + BitVec.ofNat 64 j) 1 = true :=
    fun j hj => hadm.readPerm _ (addr_within_sub hfit_s (off := 16) (by unfold STORE_FIXED STORE_CONFIG CONFIG_SIZE; omega) hj)
  have hperm416 : ∀ j < 8, e.canRead (addr (a.store + 416) + BitVec.ofNat 64 j) 1 = true :=
    fun j hj => hadm.readPerm _ (addr_within_sub hfit_s (off := 416) (by unfold STORE_FIXED STORE_CONFIG CONFIG_SIZE; omega) hj)
  have hperm_o : ∀ j < 8, e.canRead (addr a.out + BitVec.ofNat 64 j) 1 = true :=
    fun j hj => (hadm.writePerm _ (show spec.writable m a (addr a.out + BitVec.ofNat 64 j) by simpa [spec, writable, Nat.add_zero] using addr_within_sub hfit_o (off := 0) (by omega) hj)).1
  have hmem0 : ∀ p, e.cpu.mem p = m p := hadm.memory
  have hpc0 : e.cpu.pc = e.base + BitVec.ofNat 64 0 := by
    simpa [heo] using hadm.pc
  have ha0 : e.cpu.reg 10#5 = addr a.store := by
    simpa [argsList, addr, Lantern.Reference.addr] using hadm.argRegs 0 (by simp [argsList])
  have ha1 : e.cpu.reg 11#5 = addr a.out := by
    simpa [argsList, addr, Lantern.Reference.addr] using hadm.argRegs 1 (by simp [argsList])
  have hbd' : ScalarBoard e.sail := hbd ▸ hadm.board
  have hag' : StateAgrees e.canRead e.sail e.cpu := hag ▸ hadm.view
  have himgR' : ∀ p, Within e.base.toNat bytes0.size p → e.canRead p 1 = true := by
    intro p hp; exact (himgR ▸ hadm.imageRead) p hp
  have hrw' : ∀ p, e.canRead p 1 = true → RAMWindow p 1 := hrw
  -- Step 0 (off 0): c.ld a2, 8(a0)
  obtain ⟨m1, hm1, hb1, hag1⟩ := step_00 e.sail e.cpu e.base a hfit_s hs_al hag' hbd' hwin hba
    himg_s0 himgR' hrw' hpc0 ha0 hperm8
  obtain ⟨s1, hs1_eq⟩ : ∃ s1 : CPU, s1 = cpuStep e.cpu i00 := ⟨_, rfl⟩
  rw [← hs1_eq] at hag1
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 2 := by
    rw [hs1_eq, cpuStep_i00, cpuPut_pc, cpuAdvance_pc, hpc0, BitVec.add_assoc]
    exact congrArg (e.base + ·) (by decide)
  have hs1_mem : s1.mem = e.cpu.mem := by rw [hs1_eq, cpuStep_i00, cpuPut_mem, cpuAdvance_mem]
  have hs1_a0 : s1.reg 10#5 = addr a.store := by rw [hs1_eq, cpuStep_i00, cpuPut_reg]; simp [ha0]
  have hs1_a1 : s1.reg 11#5 = addr a.out := by rw [hs1_eq, cpuStep_i00, cpuPut_reg]; simp [ha1]
  have hs1_ra : s1.reg 1#5 = e.cpu.reg 1#5 := by rw [hs1_eq, cpuStep_i00, cpuPut_reg]; simp
  have hs1_sp : s1.reg 2#5 = e.cpu.reg 2#5 := by rw [hs1_eq, cpuStep_i00, cpuPut_reg]; simp
  have hs1_a2 : s1.reg 12#5 = BitVec.ofNat 64 (timeMs m a) := by
    rw [hs1_eq, cpuStep_i00, cpuPut_reg]; simp only [BitVec.reduceEq, ↓reduceIte, ha0]
    rw [addr_add_nat a.store 8 (by unfold Fits at hfit8; omega)]
    rw [show e.cpu.mem = m from funext hmem0]
    exact read64Mem_eq_ofNat_u64At m (a.store + 8) hfit8
  have hs1_pres : ∀ r ∈ lp64dPreservedRegs, s1.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    rw [hs1_eq, cpuStep_i00]; exact reg_pres_write (Or.inr (Or.inl rfl)) _ (fun _ _ => rfl)
  -- Step 1 (off 2): ld a6, 16(a0)
  have hs1_img : ∀ i < bytes0.size, s1.mem (e.base + BitVec.ofNat 64 i) = imgByte i :=
    hs1_mem ▸ himg_s0
  obtain ⟨m2, hm2, hb2, hag2⟩ := step_02 m1 s1 e.base a hfit_s hs_al hag1 hb1 hwin hba
    hs1_img himgR' hrw' hs1_pc hs1_a0 hperm16
  obtain ⟨s2, hs2_eq⟩ : ∃ s2 : CPU, s2 = cpuStep s1 i02 := ⟨_, rfl⟩
  rw [← hs2_eq] at hag2
  have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 6 := by
    rw [hs2_eq, cpuStep_i02, cpuPut_pc, cpuAdvance_pc, hs1_pc, BitVec.add_assoc]
    exact congrArg (e.base + ·) (by decide)
  have hs2_mem : s2.mem = e.cpu.mem := by
    rw [hs2_eq, cpuStep_i02, cpuPut_mem, cpuAdvance_mem, hs1_mem]
  have hs2_a0 : s2.reg 10#5 = addr a.store := by rw [hs2_eq, cpuStep_i02, cpuPut_reg]; simp [hs1_a0]
  have hs2_a1 : s2.reg 11#5 = addr a.out := by rw [hs2_eq, cpuStep_i02, cpuPut_reg]; simp [hs1_a1]
  have hs2_ra : s2.reg 1#5 = e.cpu.reg 1#5 := by rw [hs2_eq, cpuStep_i02, cpuPut_reg]; simp [hs1_ra]
  have hs2_sp : s2.reg 2#5 = e.cpu.reg 2#5 := by rw [hs2_eq, cpuStep_i02, cpuPut_reg]; simp [hs1_sp]
  have hs2_a2 : s2.reg 12#5 = BitVec.ofNat 64 (timeMs m a) := by
    rw [hs2_eq, cpuStep_i02, cpuPut_reg]; simp [hs1_a2]
  have hs2_a6 : s2.reg 16#5 = BitVec.ofNat 64 (genesisTimeMs m a) := by
    rw [hs2_eq, cpuStep_i02, cpuPut_reg]; simp only [BitVec.reduceEq, ↓reduceIte, hs1_a0]
    rw [addr_add_nat a.store 16 (by unfold Fits at hfit16; omega)]
    rw [show s1.mem = m from funext (fun p => by rw [hs1_mem, hmem0 p])]
    exact read64Mem_eq_ofNat_u64At m (a.store + 16) hfit16
  have hs2_pres : ∀ r ∈ lp64dPreservedRegs, s2.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    rw [hs2_eq, cpuStep_i02]; exact reg_pres_write (Or.inr (Or.inr rfl)) _ hs1_pres
  -- Step 2 (off 6): bltu a2, a6, +22
  have hs2_img : ∀ i < bytes0.size, s2.mem (e.base + BitVec.ofNat 64 i) = imgByte i :=
    hs2_mem ▸ himg_s0
  obtain ⟨m3, hm3, hb3, hag3⟩ := step_06 m2 s2 e.base hag2 hb2 hwin hba hs2_img himgR' hs2_pc
  obtain ⟨s3, hs3_eq⟩ : ∃ s3 : CPU, s3 = cpuStep s2 i06 := ⟨_, rfl⟩
  rw [← hs3_eq] at hag3
  have hs3_mem : s3.mem = e.cpu.mem := by rw [hs3_eq, cpuStep_i06]; exact hs2_mem
  have hs3_a0 : s3.reg 10#5 = addr a.store := by rw [hs3_eq, cpuStep_i06]; exact hs2_a0
  have hs3_a1 : s3.reg 11#5 = addr a.out := by rw [hs3_eq, cpuStep_i06]; exact hs2_a1
  have hs3_ra : s3.reg 1#5 = e.cpu.reg 1#5 := by rw [hs3_eq, cpuStep_i06]; exact hs2_ra
  have hs3_sp : s3.reg 2#5 = e.cpu.reg 2#5 := by rw [hs3_eq, cpuStep_i06]; exact hs2_sp
  have hs3_a2 : s3.reg 12#5 = BitVec.ofNat 64 (timeMs m a) := by rw [hs3_eq, cpuStep_i06]; exact hs2_a2
  have hs3_a6 : s3.reg 16#5 = BitVec.ofNat 64 (genesisTimeMs m a) := by rw [hs3_eq, cpuStep_i06]; exact hs2_a6
  have hs3_pres : ∀ r ∈ lp64dPreservedRegs, s3.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; rw [hs3_eq, cpuStep_i06]; exact hs2_pres r hr
  have hlt_t : timeMs m a < 2 ^ 64 := GetCurrentSlot.u64At_lt m (a.store + STORE_TIME_MS)
  have hlt_g : genesisTimeMs m a < 2 ^ 64 := GetCurrentSlot.u64At_lt m (a.store + STORE_GENESIS_TIME_MS)
  have hlt_d : slotDurationMs m a < 2 ^ 64 := GetCurrentSlot.u64At_lt m (a.store + STORE_SLOT_DURATION_MS)
  have hcmp_nat : ((s2.reg 12#5).toNat < (s2.reg 16#5).toNat) ↔ timeMs m a < genesisTimeMs m a := by
    rw [hs2_a2, hs2_a6, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hlt_t, Nat.mod_eq_of_lt hlt_g]
  cases underflow
  · -- Underflow = false: genesisTimeMs ≤ timeMs
    have hle : genesisTimeMs m a ≤ timeMs m a := huf
    have hnbr : ¬((s2.reg 12#5).toNat < (s2.reg 16#5).toNat) := fun h => by
      have := hcmp_nat.mp h; omega
    have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 10 := by
      rw [hs3_eq, cpuStep_i06]; dsimp only
      rw [ite_eq_right hnbr]; dsimp only [cpuAdvance]; rw [hs2_pc, BitVec.add_assoc]
      exact congrArg (e.base + ·) (by decide)
    -- Step 3 (off 10): sub a2, a2, a6
    have hs3_img : ∀ i < bytes0.size, s3.mem (e.base + BitVec.ofNat 64 i) = imgByte i :=
      hs3_mem ▸ himg_s0
    obtain ⟨m4, hm4, hb4, hag4⟩ := step_0a m3 s3 e.base hag3 hb3 hwin hba hs3_img himgR' hs3_pc
    obtain ⟨s4, hs4_eq⟩ : ∃ s4 : CPU, s4 = cpuStep s3 i0a := ⟨_, rfl⟩
    rw [← hs4_eq] at hag4
    have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 14 := by
      rw [hs4_eq, cpuStep_i0a, cpuPut_pc, cpuAdvance_pc, hs3_pc, BitVec.add_assoc]
      exact congrArg (e.base + ·) (by decide)
    have hs4_mem : s4.mem = e.cpu.mem := by
      rw [hs4_eq, cpuStep_i0a, cpuPut_mem, cpuAdvance_mem, hs3_mem]
    have hs4_a0 : s4.reg 10#5 = addr a.store := by rw [hs4_eq, cpuStep_i0a, cpuPut_reg]; simp [hs3_a0]
    have hs4_a1 : s4.reg 11#5 = addr a.out := by rw [hs4_eq, cpuStep_i0a, cpuPut_reg]; simp [hs3_a1]
    have hs4_ra : s4.reg 1#5 = e.cpu.reg 1#5 := by rw [hs4_eq, cpuStep_i0a, cpuPut_reg]; simp [hs3_ra]
    have hs4_sp : s4.reg 2#5 = e.cpu.reg 2#5 := by rw [hs4_eq, cpuStep_i0a, cpuPut_reg]; simp [hs3_sp]
    have hs4_a2 : s4.reg 12#5 = BitVec.ofNat 64 (timeMs m a - genesisTimeMs m a) := by
      rw [hs4_eq, cpuStep_i0a, cpuPut_reg]
      simp only [BitVec.reduceEq, ↓reduceIte, hs3_a2, hs3_a6]
      apply BitVec.eq_of_toNat_eq
      have hsub_le : BitVec.ofNat 64 (genesisTimeMs m a) ≤ BitVec.ofNat 64 (timeMs m a) := by
        change (BitVec.ofNat 64 (genesisTimeMs m a)).toNat ≤ (BitVec.ofNat 64 (timeMs m a)).toNat
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt_g, Nat.mod_eq_of_lt hlt_t]
        exact hle
      rw [BitVec.toNat_sub_of_le hsub_le, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hlt_t, Nat.mod_eq_of_lt hlt_g, Nat.mod_eq_of_lt (by omega)]
    have hs4_pres : ∀ r ∈ lp64dPreservedRegs, s4.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      rw [hs4_eq, cpuStep_i0a]; exact reg_pres_write (Or.inr (Or.inl rfl)) _ hs3_pres
    -- Step 4 (off 14): ld a6, 416(a0)
    have hs4_img : ∀ i < bytes0.size, s4.mem (e.base + BitVec.ofNat 64 i) = imgByte i :=
      hs4_mem ▸ himg_s0
    obtain ⟨m5, hm5, hb5, hag5⟩ := step_0e m4 s4 e.base a hfit_s hs_al hag4 hb4 hwin hba
      hs4_img himgR' hrw' hs4_pc hs4_a0 hperm416
    obtain ⟨s5, hs5_eq⟩ : ∃ s5 : CPU, s5 = cpuStep s4 i0e := ⟨_, rfl⟩
    rw [← hs5_eq] at hag5
    have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 18 := by
      rw [hs5_eq, cpuStep_i0e, cpuPut_pc, cpuAdvance_pc, hs4_pc, BitVec.add_assoc]
      exact congrArg (e.base + ·) (by decide)
    have hs5_mem : s5.mem = e.cpu.mem := by
      rw [hs5_eq, cpuStep_i0e, cpuPut_mem, cpuAdvance_mem, hs4_mem]
    have hs5_a1 : s5.reg 11#5 = addr a.out := by rw [hs5_eq, cpuStep_i0e, cpuPut_reg]; simp [hs4_a1]
    have hs5_ra : s5.reg 1#5 = e.cpu.reg 1#5 := by rw [hs5_eq, cpuStep_i0e, cpuPut_reg]; simp [hs4_ra]
    have hs5_sp : s5.reg 2#5 = e.cpu.reg 2#5 := by rw [hs5_eq, cpuStep_i0e, cpuPut_reg]; simp [hs4_sp]
    have hs5_a2 : s5.reg 12#5 = BitVec.ofNat 64 (timeMs m a - genesisTimeMs m a) := by
      rw [hs5_eq, cpuStep_i0e, cpuPut_reg]; simp [hs4_a2]
    have hs5_a6 : s5.reg 16#5 = BitVec.ofNat 64 (slotDurationMs m a) := by
      rw [hs5_eq, cpuStep_i0e, cpuPut_reg]; simp only [BitVec.reduceEq, ↓reduceIte, hs4_a0]
      rw [addr_add_nat a.store 416 (by unfold Fits at hfit416; omega)]
      rw [show s4.mem = m from funext (fun p => by rw [hs4_mem, hmem0 p])]
      exact read64Mem_eq_ofNat_u64At m (a.store + 416) hfit416
    have hs5_a6_nz : s5.reg 16#5 ≠ 0#64 := by
      rw [hs5_a6]
      intro h0
      apply hnz_d
      have h0' := congrArg BitVec.toNat h0
      simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt_d] using h0'
    have hs5_pres : ∀ r ∈ lp64dPreservedRegs, s5.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      rw [hs5_eq, cpuStep_i0e]; exact reg_pres_write (Or.inr (Or.inr rfl)) _ hs4_pres
    -- Step 5 (off 18): divu a2, a2, a6
    have hs5_img : ∀ i < bytes0.size, s5.mem (e.base + BitVec.ofNat 64 i) = imgByte i :=
      hs5_mem ▸ himg_s0
    obtain ⟨m6, hm6, hb6, hag6⟩ := step_12 m5 s5 e.base hag5 hb5 hwin hba hs5_img himgR' hs5_pc hs5_a6_nz
    obtain ⟨s6, hs6_eq⟩ : ∃ s6 : CPU, s6 = cpuStep s5 i12 := ⟨_, rfl⟩
    rw [← hs6_eq] at hag6
    have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 22 := by
      rw [hs6_eq, cpuStep_i12, cpuPut_pc, cpuAdvance_pc, hs5_pc, BitVec.add_assoc]
      exact congrArg (e.base + ·) (by decide)
    have hs6_mem : s6.mem = e.cpu.mem := by
      rw [hs6_eq, cpuStep_i12, cpuPut_mem, cpuAdvance_mem, hs5_mem]
    have hs6_a1 : s6.reg 11#5 = addr a.out := by rw [hs6_eq, cpuStep_i12, cpuPut_reg]; simp [hs5_a1]
    have hs6_ra : s6.reg 1#5 = e.cpu.reg 1#5 := by rw [hs6_eq, cpuStep_i12, cpuPut_reg]; simp [hs5_ra]
    have hs6_sp : s6.reg 2#5 = e.cpu.reg 2#5 := by rw [hs6_eq, cpuStep_i12, cpuPut_reg]; simp [hs5_sp]
    have hs6_a2 : s6.reg 12#5 = BitVec.ofNat 64 ((timeMs m a - genesisTimeMs m a) / slotDurationMs m a) := by
      rw [hs6_eq, cpuStep_i12, cpuPut_reg]
      simp only [BitVec.reduceEq, ↓reduceIte, hs5_a2, hs5_a6, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : timeMs m a - genesisTimeMs m a < 2 ^ 64),
        Nat.mod_eq_of_lt hlt_d]
    have hs6_pres : ∀ r ∈ lp64dPreservedRegs, s6.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      rw [hs6_eq, cpuStep_i12]; exact reg_pres_write (Or.inr (Or.inl rfl)) _ hs5_pres
    -- Step 6 (off 22): c.sd a2, 0(a1)
    have hs6_img : ∀ i < bytes0.size, s6.mem (e.base + BitVec.ofNat 64 i) = imgByte i :=
      hs6_mem ▸ himg_s0
    obtain ⟨m7, hm7, hb7, hag7⟩ := step_16 m6 s6 e.base a hfit_o ho_al hag6 hb6 hwin hba
      hs6_img himgR' hrw' hs6_pc hs6_a1 hperm_o
    obtain ⟨s7, hs7_eq⟩ : ∃ s7 : CPU, s7 = cpuStep s6 i16 := ⟨_, rfl⟩
    rw [← hs7_eq] at hag7
    have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 24 := by
      rw [hs7_eq, cpuStep_i16]; dsimp only [cpuAdvance]; rw [hs6_pc, BitVec.add_assoc]
      exact congrArg (e.base + ·) (by decide)
    have hs7_mem : ∀ p, s7.mem p =
        store64Mem m (addr a.out) (BitVec.ofNat 64 ((timeMs m a - genesisTimeMs m a) / slotDurationMs m a)) p := by
      intro p
      rw [hs7_eq, cpuStep_i16]; dsimp only
      rw [hs6_a1, hs6_a2]
      simp only [store64Mem, hs6_mem, hmem0 p]
    have hapart_code : ∀ q, Within a.out 8 q → ¬Within e.base.toNat bytes0.size q := by
      intro q hq hc
      apply hadm.dataApart q hq
      show Within e.base.toNat e.textBytes q
      rw [htb]; exact hc
    have hs7_img : ∀ i < bytes0.size, s7.mem (e.base + BitVec.ofNat 64 i) = imgByte i := by
      intro i hi
      rw [hs7_mem]
      have hnw : ¬Within a.out 8 (e.base + BitVec.ofNat 64 i) := by
        intro hw
        apply hapart_code _ hw
        unfold Within
        have hno := hwin.noWrap
        have hi32 : i < 32 := by rw [bytes0_size] at hi; exact hi
        rw [bytes0_size] at hno
        have hnat : (e.base + BitVec.ofNat 64 i).toNat = e.base.toNat + i := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : e.base.toNat + i < 2 ^ 64)]
        rw [hnat]
        exact ⟨Nat.le_add_right _ _, by omega⟩
      rw [store64Mem_outside m a.out _ hfit_o _ hnw, ← hmem0]
      exact himg_s0 i hi
    have hs7_ra : s7.reg 1#5 = e.cpu.reg 1#5 := by rw [hs7_eq, cpuStep_i16_reg]; exact hs6_ra
    have hs7_sp : s7.reg 2#5 = e.cpu.reg 2#5 := by rw [hs7_eq, cpuStep_i16_reg]; exact hs6_sp
    have hs7_pres : ∀ r ∈ lp64dPreservedRegs, s7.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) :=
      fun r hr => by rw [hs7_eq, cpuStep_i16_reg]; exact hs6_pres r hr
    -- Step 7 (off 24): c.li a0, 0
    obtain ⟨m8, hm8, hb8, hag8⟩ := step_18 m7 s7 e.base hag7 hb7 hwin hba hs7_img himgR' hs7_pc
    obtain ⟨s8, hs8_eq⟩ : ∃ s8 : CPU, s8 = cpuStep s7 i18 := ⟨_, rfl⟩
    rw [← hs8_eq] at hag8
    have hs8_pc : s8.pc = e.base + BitVec.ofNat 64 26 := by
      rw [hs8_eq, cpuStep_i18, cpuPut_pc, cpuAdvance_pc, hs7_pc, BitVec.add_assoc]
      exact congrArg (e.base + ·) (by decide)
    have hs8_mem : s8.mem = s7.mem := by rw [hs8_eq, cpuStep_i18, cpuPut_mem, cpuAdvance_mem]
    have hs8_a0 : s8.reg 10#5 = 0#64 := by rw [hs8_eq, cpuStep_i18, cpuPut_reg]; simp
    have hs8_ra : s8.reg 1#5 = e.cpu.reg 1#5 := by rw [hs8_eq, cpuStep_i18, cpuPut_reg]; simp [hs7_ra]
    have hs8_sp : s8.reg 2#5 = e.cpu.reg 2#5 := by rw [hs8_eq, cpuStep_i18, cpuPut_reg]; simp [hs7_sp]
    have hs8_pres : ∀ r ∈ lp64dPreservedRegs, s8.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      rw [hs8_eq, cpuStep_i18]; exact reg_pres_write (Or.inl rfl) _ hs7_pres
    -- Step 8 (off 26): c.jr ra
    have hra_even : (s8.reg 1#5).toNat % 2 = 0 := by rw [hs8_ra]; exact hadm.raEven
    obtain ⟨m9, hm9, hb9, hag9⟩ := step_ret_at m8 s8 e.base 26 (by rw [bytes0_size]; omega)
      (by decide) (by decide) ih_1a hag8 hb8 hwin hba (hs8_mem ▸ hs7_img) himgR' hs8_pc hra_even
    obtain ⟨s9, hs9_eq⟩ : ∃ s9 : CPU, s9 = cpuStep s8 iRet := ⟨_, rfl⟩
    rw [← hs9_eq] at hag9
    let evs : List Event :=
      [⟨e.cpu.pc, e.cpu.reg 2#5, dataAccessesAt e.cpu i00, none⟩,
       ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 i02, none⟩,
       ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 i06, none⟩,
       ⟨s3.pc, s3.reg 2#5, dataAccessesAt s3 i0a, none⟩,
       ⟨s4.pc, s4.reg 2#5, dataAccessesAt s4 i0e, none⟩,
       ⟨s5.pc, s5.reg 2#5, dataAccessesAt s5 i12, none⟩,
       ⟨s6.pc, s6.reg 2#5, dataAccessesAt s6 i16, none⟩,
       ⟨s7.pc, s7.reg 2#5, dataAccessesAt s7 i18, none⟩,
       ⟨s8.pc, s8.reg 2#5, dataAccessesAt s8 iRet, none⟩]
    have hwalk : SailWalk e.canRead e.sail e.cpu m9 s9 evs :=
      .step (by decide) hm1 hs1_eq hag1
        (.step (by decide) hm2 hs2_eq hag2
          (.step (by decide) hm3 hs3_eq hag3
            (.step (by decide) hm4 hs4_eq hag4
              (.step (by decide) hm5 hs5_eq hag5
                (.step (by decide) hm6 hs6_eq hag6
                  (.step (by decide) hm7 hs7_eq hag7
                    (.step (by decide) hm8 hs8_eq hag8
                      (.last rfl hm9 hs9_eq hag9))))))))
    have ha0_off8 : e.cpu.reg 10#5 + 8#64 = addr (a.store + 8) := by
      rw [ha0]; exact addr_add_nat a.store 8 (by unfold Fits at hfit8; omega)
    have hs1_off16 : s1.reg 10#5 + 16#64 = addr (a.store + 16) := by
      rw [hs1_a0]; exact addr_add_nat a.store 16 (by unfold Fits at hfit16; omega)
    have hs4_off416 : s4.reg 10#5 + 416#64 = addr (a.store + 416) := by
      rw [hs4_a0]; exact addr_add_nat a.store 416 (by unfold Fits at hfit416; omega)
    have hreads_eq : Contract.dataBytes e false evs =
        ((DataAccess.addresses ⟨false, addr (a.store + 8), 8⟩ ++
          DataAccess.addresses ⟨false, addr (a.store + 16), 8⟩ ++
          DataAccess.addresses ⟨false, addr (a.store + 416), 8⟩).filter
          fun p => !decide (Contract.stack e p) && !decide (Contract.image e p)) := by
      unfold Contract.dataBytes
      simp [evs, dataAccessesAt, ha0_off8, hs1_off16, hs4_off416, hs6_a1, List.filter_append, List.append_assoc]
    have hwrites_eq : Contract.dataBytes e true evs =
        ((DataAccess.addresses ⟨true, addr a.out, 8⟩).filter
          fun p => !decide (Contract.stack e p) && !decide (Contract.image e p)) := by
      unfold Contract.dataBytes
      simp [evs, dataAccessesAt, ha0_off8, hs1_off16, hs4_off416, hs6_a1]
    have hreads : ∀ p ∈ Contract.dataBytes e false evs, spec.readable m a p := by
      intro p hp; rw [hreads_eq, List.mem_filter] at hp
      simp [DataAccess.addresses, List.mem_append] at hp
      rcases hp.1 with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
      · exact show spec.readable m a _ from addr_within_sub hfit_s (off := 8) (by unfold STORE_FIXED STORE_CONFIG CONFIG_SIZE; omega) hj
      · exact show spec.readable m a _ from addr_within_sub hfit_s (off := 16) (by unfold STORE_FIXED STORE_CONFIG CONFIG_SIZE; omega) hj
      · exact show spec.readable m a _ from addr_within_sub hfit_s (off := 416) (by unfold STORE_FIXED STORE_CONFIG CONFIG_SIZE; omega) hj
    have hwrites : ∀ p ∈ Contract.dataBytes e true evs, spec.writable m a p := by
      intro p hp; rw [hwrites_eq, List.mem_filter] at hp
      simp [DataAccess.addresses] at hp
      rcases hp.1 with ⟨j, hj, rfl⟩
      exact show spec.writable m a _ by simpa [spec, writable, Nat.add_zero] using addr_within_sub hfit_o (off := 0) (by omega) hj
    have hstatus : (s9.reg 10#5).toNat = 0 := by
      rw [hs9_eq, cpuStep_ret]; change (s8.reg 10#5).toNat = 0; rw [hs8_a0]; rfl
    have hcalls : Contract.calls e evs = [] := by simp [Contract.calls, evs]
    have hstk : Contract.stackUse e evs = 0 := by
      simp [Contract.stackUse, evs, hs1_sp, hs2_sp, hs3_sp, hs4_sp, hs5_sp, hs6_sp, hs7_sp, hs8_sp]
      have hlt := (e.cpu.reg 2#5).isLt; omega
    have hproj : Contract.project e s9 evs =
        { status := Status.OK
          after := s9.mem
          reads := Contract.dataBytes e false evs
          writes := Contract.dataBytes e true evs
          calls := []
          effects := []
          stack := 0
          steps := 9 } := by
      unfold Contract.project
      rw [show (s9.reg 10).toNat = Status.OK from hstatus, hcalls, hstk]
      rfl
    have hmem_final : ∀ p, s9.mem p =
        store64Mem m (addr a.out) (BitVec.ofNat 64 ((timeMs m a - genesisTimeMs m a) / slotDurationMs m a)) p := by
      intro p; rw [hs9_eq, cpuStep_ret]; exact (hs8_mem ▸ hs7_mem p)
    have hunchanged : ∀ p, ¬spec.writable m a p → s9.mem p = m p := by
      intro p hnw; rw [hmem_final p, store64Mem_outside m a.out _ hfit_o p hnw]
    have hret : Contract.Returned e ⟨m9, s9⟩ := by
      refine ⟨?_, ?_⟩
      · rw [hs9_eq, cpuStep_ret]; exact hs8_ra
      · intro r hr; rw [hs9_eq, cpuStep_ret]; exact hs8_pres r hr
    refine ⟨⟨m9, s9⟩, evs, hwalk, hproj, fun _ => hmem_final, fun hneg => by simp at hneg,
      hunchanged, hreads, hwrites, hret, by simpa using hreads_eq, by simpa using hwrites_eq⟩
  · -- Underflow = true: timeMs < genesisTimeMs
    have hlt : timeMs m a < genesisTimeMs m a := huf
    have hbr : (s2.reg 12#5).toNat < (s2.reg 16#5).toNat := hcmp_nat.mpr hlt
    have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 28 := by
      rw [hs3_eq, cpuStep_i06]; dsimp only
      rw [ite_eq_left hbr, hs2_pc, BitVec.add_assoc]
      exact congrArg (e.base + ·) (by decide)
    -- Step 3 (off 28): c.li a0, 4
    have hs3_img : ∀ i < bytes0.size, s3.mem (e.base + BitVec.ofNat 64 i) = imgByte i :=
      hs3_mem ▸ himg_s0
    obtain ⟨m4, hm4, hb4, hag4⟩ := step_1c m3 s3 e.base hag3 hb3 hwin hba hs3_img himgR' hs3_pc
    obtain ⟨s4, hs4_eq⟩ : ∃ s4 : CPU, s4 = cpuStep s3 i1c := ⟨_, rfl⟩
    rw [← hs4_eq] at hag4
    have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 30 := by
      rw [hs4_eq, cpuStep_i1c, cpuPut_pc, cpuAdvance_pc, hs3_pc, BitVec.add_assoc]
      exact congrArg (e.base + ·) (by decide)
    have hs4_mem : s4.mem = e.cpu.mem := by
      rw [hs4_eq, cpuStep_i1c, cpuPut_mem, cpuAdvance_mem, hs3_mem]
    have hs4_a0 : s4.reg 10#5 = 4#64 := by rw [hs4_eq, cpuStep_i1c, cpuPut_reg]; simp
    have hs4_ra : s4.reg 1#5 = e.cpu.reg 1#5 := by rw [hs4_eq, cpuStep_i1c, cpuPut_reg]; simp [hs3_ra]
    have hs4_sp : s4.reg 2#5 = e.cpu.reg 2#5 := by rw [hs4_eq, cpuStep_i1c, cpuPut_reg]; simp [hs3_sp]
    have hs4_pres : ∀ r ∈ lp64dPreservedRegs, s4.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      rw [hs4_eq, cpuStep_i1c]; exact reg_pres_write (Or.inl rfl) _ hs3_pres
    -- Step 4 (off 30): c.jr ra
    have hra_even : (s4.reg 1#5).toNat % 2 = 0 := by rw [hs4_ra]; exact hadm.raEven
    obtain ⟨m5, hm5, hb5, hag5⟩ := step_ret_at m4 s4 e.base 30 (by rw [bytes0_size]; omega)
      (by decide) (by decide) ih_1e hag4 hb4 hwin hba (hs4_mem ▸ himg_s0) himgR' hs4_pc hra_even
    obtain ⟨s5, hs5_eq⟩ : ∃ s5 : CPU, s5 = cpuStep s4 iRet := ⟨_, rfl⟩
    rw [← hs5_eq] at hag5
    let evs : List Event :=
      [⟨e.cpu.pc, e.cpu.reg 2#5, dataAccessesAt e.cpu i00, none⟩,
       ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 i02, none⟩,
       ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 i06, none⟩,
       ⟨s3.pc, s3.reg 2#5, dataAccessesAt s3 i1c, none⟩,
       ⟨s4.pc, s4.reg 2#5, dataAccessesAt s4 iRet, none⟩]
    have hwalk : SailWalk e.canRead e.sail e.cpu m5 s5 evs :=
      .step (by decide) hm1 hs1_eq hag1
        (.step (by decide) hm2 hs2_eq hag2
          (.step (by decide) hm3 hs3_eq hag3
            (.step (by decide) hm4 hs4_eq hag4
              (.last rfl hm5 hs5_eq hag5))))
    have ha0_off8 : e.cpu.reg 10#5 + 8#64 = addr (a.store + 8) := by
      rw [ha0]; exact addr_add_nat a.store 8 (by unfold Fits at hfit8; omega)
    have hs1_off16 : s1.reg 10#5 + 16#64 = addr (a.store + 16) := by
      rw [hs1_a0]; exact addr_add_nat a.store 16 (by unfold Fits at hfit16; omega)
    have hreads_eq : Contract.dataBytes e false evs =
        ((DataAccess.addresses ⟨false, addr (a.store + 8), 8⟩ ++
          DataAccess.addresses ⟨false, addr (a.store + 16), 8⟩).filter
          fun p => !decide (Contract.stack e p) && !decide (Contract.image e p)) := by
      unfold Contract.dataBytes
      simp [evs, dataAccessesAt, ha0_off8, hs1_off16, List.filter_append]
    have hwrites_eq : Contract.dataBytes e true evs = [] := by
      unfold Contract.dataBytes
      simp [evs, dataAccessesAt]
    have hreads : ∀ p ∈ Contract.dataBytes e false evs, spec.readable m a p := by
      intro p hp; rw [hreads_eq, List.mem_filter] at hp
      simp [DataAccess.addresses, List.mem_append] at hp
      rcases hp.1 with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
      · exact show spec.readable m a _ from addr_within_sub hfit_s (off := 8) (by unfold STORE_FIXED STORE_CONFIG CONFIG_SIZE; omega) hj
      · exact show spec.readable m a _ from addr_within_sub hfit_s (off := 16) (by unfold STORE_FIXED STORE_CONFIG CONFIG_SIZE; omega) hj
    have hwrites : ∀ p ∈ Contract.dataBytes e true evs, spec.writable m a p := by
      intro p hp; rw [hwrites_eq] at hp; cases hp
    have hstatus : (s5.reg 10#5).toNat = Status.INVALID_OVERFLOW := by
      rw [hs5_eq, cpuStep_ret]; change (s4.reg 10#5).toNat = 4; rw [hs4_a0]; rfl
    have hcalls : Contract.calls e evs = [] := by simp [Contract.calls, evs]
    have hstk : Contract.stackUse e evs = 0 := by
      simp [Contract.stackUse, evs, hs1_sp, hs2_sp, hs3_sp, hs4_sp]
      have hlt := (e.cpu.reg 2#5).isLt; omega
    have hproj : Contract.project e s5 evs =
        { status := Status.INVALID_OVERFLOW
          after := s5.mem
          reads := Contract.dataBytes e false evs
          writes := Contract.dataBytes e true evs
          calls := []
          effects := []
          stack := 0
          steps := 5 } := by
      unfold Contract.project
      rw [show (s5.reg 10).toNat = Status.INVALID_OVERFLOW from hstatus, hcalls, hstk]
      rfl
    have hmem_final : s5.mem = m := by
      funext p; rw [hs5_eq, cpuStep_ret]; exact hs4_mem ▸ hmem0 p
    have hunchanged : ∀ p, ¬spec.writable m a p → s5.mem p = m p := by
      intro p _; rw [hmem_final]
    have hret : Contract.Returned e ⟨m5, s5⟩ := by
      refine ⟨?_, ?_⟩
      · rw [hs5_eq, cpuStep_ret]; exact hs4_ra
      · intro r hr; rw [hs5_eq, cpuStep_ret]; exact hs4_pres r hr
    refine ⟨⟨m5, s5⟩, evs, hwalk, hproj, fun hpos => by simp at hpos, fun _ => hmem_final,
      hunchanged, hreads, hwrites, hret, by simpa using hreads_eq, by simpa using hwrites_eq⟩

theorem equal : spec.Equal .riscv64 stepBound machine := by
  intro (e : Contract.Env) m a hent ⟨hfix, hadm⟩
  have hfit_o : Fits a.out 8 := hent.2.2.2.1
  by_cases huf : timeMs m a < genesisTimeMs m a
  · obtain ⟨f, evs, hwalk, hproj, _, hmem_uf, hunchanged, hreads, hwrites, hret, _, _⟩ :=
      eval_fn e m a true huf hent hfix hadm
    have hwalk_exec : e.execRun e.sail e.cpu f.sail f.cpu evs := by
      rw [hfix.2.2.2.2.2.2.2]; exact hwalk
    refine ⟨⟨f, Contract.project e f.cpu evs, ⟨evs, hwalk_exec, rfl⟩⟩, ?_⟩
    rintro f' run ⟨evs', hwalk', rfl⟩
    have hwalk'' : e.execRun e.sail e.cpu f'.sail f'.cpu evs' := hwalk'
    rw [hfix.2.2.2.2.2.2.2] at hwalk''
    obtain ⟨hm_eq, hs_eq, rfl⟩ := SailWalk.unique hwalk hwalk''
    have hf_eq : f' = f := by cases f'; cases f; cases hm_eq; cases hs_eq; rfl
    subst hf_eq
    rw [hproj]
    refine ⟨?_, hret⟩
    refine
      { result := by
          dsimp only [spec]
          rw [result_underflow huf]
          simp only [↓reduceIte]
        writes := fun p hp => Or.inl (hwrites p hp)
        reads := fun p hp => Or.inl (hreads p hp)
        unchanged := fun p hnw _ _ => hunchanged p hnw
        rollback := fun _ p _ => congrFun (hmem_uf rfl) p
        noFailedEffects := fun _ => rfl
        calls := fun c hc => by simp at hc
        stack := Nat.zero_le _
        steps := by dsimp only [stepBound]; decide
        effects := rfl }
  · have hle : genesisTimeMs m a ≤ timeMs m a := by omega
    obtain ⟨f, evs, hwalk, hproj, hmem_ok, _, hunchanged, hreads, hwrites, hret, _, _⟩ :=
      eval_fn e m a false hle hent hfix hadm
    have hwalk_exec : e.execRun e.sail e.cpu f.sail f.cpu evs := by
      rw [hfix.2.2.2.2.2.2.2]; exact hwalk
    refine ⟨⟨f, Contract.project e f.cpu evs, ⟨evs, hwalk_exec, rfl⟩⟩, ?_⟩
    rintro f' run ⟨evs', hwalk', rfl⟩
    have hwalk'' : e.execRun e.sail e.cpu f'.sail f'.cpu evs' := hwalk'
    rw [hfix.2.2.2.2.2.2.2] at hwalk''
    obtain ⟨hm_eq, hs_eq, rfl⟩ := SailWalk.unique hwalk hwalk''
    have hf_eq : f' = f := by cases f'; cases f; cases hm_eq; cases hs_eq; rfl
    subst hf_eq
    rw [hproj]
    refine ⟨?_, hret⟩
    refine
      { result := by
          dsimp only [spec]
          rw [result_ok hle hent.2.2.2.2.2]
          refine ⟨rfl, ?_⟩
          have hm : f'.cpu.mem =
              store64Mem m (addr a.out) (BitVec.ofNat 64 ((timeMs m a - genesisTimeMs m a) / slotDurationMs m a)) := by
            funext p; exact hmem_ok rfl p
          have hdiv_lt : (timeMs m a - genesisTimeMs m a) / slotDurationMs m a < 2 ^ 64 := by
            have := Nat.div_le_self (timeMs m a - genesisTimeMs m a) (slotDurationMs m a)
            have := GetCurrentSlot.u64At_lt m (a.store + STORE_TIME_MS)
            change timeMs m a < 2 ^ 64 at this
            omega
          unfold HoldsU64; rw [hm, u64At_store64Mem m a.out _ hfit_o, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdiv_lt]; exact ⟨hdiv_lt, rfl⟩
        writes := fun p hp => Or.inl (hwrites p hp)
        reads := fun p hp => Or.inl (hreads p hp)
        unchanged := fun p hnw _ _ => hunchanged p hnw
        rollback := fun hst _ _ => absurd rfl hst
        noFailedEffects := fun hst => absurd rfl hst
        calls := fun c hc => by simp at hc
        stack := Nat.zero_le _
        steps := by dsimp only [stepBound]; decide
        effects := rfl }

theorem publicTrace : spec.PublicTrace machine := by
  intro (e₁ : Contract.Env) (e₂ : Contract.Env) m₁ m₂ a f₁ f₂ r₁ r₂
    hent₁ hent₂ ⟨hfix₁, hadm₁⟩ ⟨hfix₂, hadm₂⟩ hpub hagree ⟨evs₁, hw₁, hr₁⟩ ⟨evs₂, hw₂, hr₂⟩
  have hfit_s : Fits a.store STORE_FIXED := hent₁.2.1
  unfold Fits STORE_FIXED STORE_CONFIG CONFIG_SIZE at hfit_s
  have hmem_at : ∀ off, off + 8 ≤ 2224 → ∀ i < 8, m₁ (addr (a.store + off + i)) = m₂ (addr (a.store + off + i)) := by
    intro off hoff i hi
    have hr : spec.readable m₁ a (addr (a.store + off + i)) := by
      simp [spec, readable, STORE_FIXED, STORE_CONFIG, CONFIG_SIZE, Within, addr,
        Nat.mod_eq_of_lt (by omega : a.store + off + i < 2 ^ 64)]
      omega
    exact hagree _ hr (fun h => h)
  have heq_t : timeMs m₁ a = timeMs m₂ a := by
    have hm := hmem_at 8 (by omega)
    have hm0 : m₁ (addr (a.store + 8)) = m₂ (addr (a.store + 8)) := by simpa using hm 0 (by omega)
    simp only [timeMs, STORE_TIME_MS, u64At, readLE, byteAt]
    rw [show a.store + 8 + 1 + 1 = a.store + 8 + 2 from rfl,
      show a.store + 8 + 2 + 1 = a.store + 8 + 3 from rfl,
      show a.store + 8 + 3 + 1 = a.store + 8 + 4 from rfl,
      show a.store + 8 + 4 + 1 = a.store + 8 + 5 from rfl,
      show a.store + 8 + 5 + 1 = a.store + 8 + 6 from rfl,
      show a.store + 8 + 6 + 1 = a.store + 8 + 7 from rfl,
      hm0, hm 1 (by omega), hm 2 (by omega), hm 3 (by omega),
      hm 4 (by omega), hm 5 (by omega), hm 6 (by omega), hm 7 (by omega)]
  have heq_g : genesisTimeMs m₁ a = genesisTimeMs m₂ a := by
    have hm := hmem_at 16 (by omega)
    have hm0 : m₁ (addr (a.store + 16)) = m₂ (addr (a.store + 16)) := by simpa using hm 0 (by omega)
    simp only [genesisTimeMs, STORE_GENESIS_TIME_MS, u64At, readLE, byteAt]
    rw [show a.store + 16 + 1 + 1 = a.store + 16 + 2 from rfl,
      show a.store + 16 + 2 + 1 = a.store + 16 + 3 from rfl,
      show a.store + 16 + 3 + 1 = a.store + 16 + 4 from rfl,
      show a.store + 16 + 4 + 1 = a.store + 16 + 5 from rfl,
      show a.store + 16 + 5 + 1 = a.store + 16 + 6 from rfl,
      show a.store + 16 + 6 + 1 = a.store + 16 + 7 from rfl,
      hm0, hm 1 (by omega), hm 2 (by omega), hm 3 (by omega),
      hm 4 (by omega), hm 5 (by omega), hm 6 (by omega), hm 7 (by omega)]
  have hw₁' : SailWalk e₁.canRead e₁.sail e₁.cpu f₁.sail f₁.cpu evs₁ := by
    rw [← hfix₁.2.2.2.2.2.2.2]; exact hw₁
  have hw₂' : SailWalk e₂.canRead e₂.sail e₂.cpu f₂.sail f₂.cpu evs₂ := by
    rw [← hfix₂.2.2.2.2.2.2.2]; exact hw₂
  subst hr₁; subst hr₂
  obtain ⟨hbase, htb, _, hbound, _, _, hsp, _⟩ := hpub
  have hstk_eq : ∀ p, Contract.stack e₁ p ↔ Contract.stack e₂ p := by
    intro p; simp only [Contract.stack, hsp, hbound]
  have himg_eq : ∀ p, Contract.image e₁ p ↔ Contract.image e₂ p := by
    intro p; simp only [Contract.image, hbase, htb]
  have hfilt_eq : ∀ p,
      (!decide (Contract.stack e₁ p) && !decide (Contract.image e₁ p)) =
      (!decide (Contract.stack e₂ p) && !decide (Contract.image e₂ p)) := by
    intro p
    by_cases hs : Contract.stack e₁ p <;> by_cases hi : Contract.image e₁ p
    · have hs2 : Contract.stack e₂ p := (hstk_eq p).mp hs
      have hi2 : Contract.image e₂ p := (himg_eq p).mp hi
      simp [hs, hi, hs2, hi2]
    · have hs2 : Contract.stack e₂ p := (hstk_eq p).mp hs
      have hi2 : ¬Contract.image e₂ p := fun h => hi ((himg_eq p).mpr h)
      simp [hs, hi, hs2, hi2]
    · have hs2 : ¬Contract.stack e₂ p := fun h => hs ((hstk_eq p).mpr h)
      have hi2 : Contract.image e₂ p := (himg_eq p).mp hi
      simp [hs, hi, hs2, hi2]
    · have hs2 : ¬Contract.stack e₂ p := fun h => hs ((hstk_eq p).mpr h)
      have hi2 : ¬Contract.image e₂ p := fun h => hi ((himg_eq p).mpr h)
      simp [hs, hi, hs2, hi2]
  by_cases huf : timeMs m₁ a < genesisTimeMs m₁ a
  · have huf2 : timeMs m₂ a < genesisTimeMs m₂ a := by rw [← heq_t, ← heq_g]; exact huf
    obtain ⟨f₁', evs₁', hwalk₁, hproj₁, _, _, _, _, _, _, hreads₁, hwrites₁⟩ :=
      eval_fn e₁ m₁ a true huf hent₁ hfix₁ hadm₁
    obtain ⟨f₂', evs₂', hwalk₂, hproj₂, _, _, _, _, _, _, hreads₂, hwrites₂⟩ :=
      eval_fn e₂ m₂ a true huf2 hent₂ hfix₂ hadm₂
    obtain ⟨hm₁, hs₁, rfl⟩ := SailWalk.unique hwalk₁ hw₁'
    obtain ⟨hm₂, hs₂, rfl⟩ := SailWalk.unique hwalk₂ hw₂'
    have hf₁ : f₁ = f₁' := by cases f₁; cases f₁'; cases hm₁; cases hs₁; rfl
    have hf₂ : f₂ = f₂' := by cases f₂; cases f₂'; cases hm₂; cases hs₂; rfl
    subst hf₁; subst hf₂
    rw [hproj₁, hproj₂]
    dsimp only
    refine ⟨?_, ?_, rfl, rfl, rfl⟩
    · rw [hreads₁, hreads₂]; simp only [hfilt_eq]
    · rw [hwrites₁, hwrites₂]; simp only [hfilt_eq]
  · have huf2 : ¬(timeMs m₂ a < genesisTimeMs m₂ a) := by rw [← heq_t, ← heq_g]; exact huf
    obtain ⟨f₁', evs₁', hwalk₁, hproj₁, _, _, _, _, _, _, hreads₁, hwrites₁⟩ :=
      eval_fn e₁ m₁ a false (show genesisTimeMs m₁ a ≤ timeMs m₁ a by omega) hent₁ hfix₁ hadm₁
    obtain ⟨f₂', evs₂', hwalk₂, hproj₂, _, _, _, _, _, _, hreads₂, hwrites₂⟩ :=
      eval_fn e₂ m₂ a false (show genesisTimeMs m₂ a ≤ timeMs m₂ a by omega) hent₂ hfix₂ hadm₂
    obtain ⟨hm₁, hs₁, rfl⟩ := SailWalk.unique hwalk₁ hw₁'
    obtain ⟨hm₂, hs₂, rfl⟩ := SailWalk.unique hwalk₂ hw₂'
    have hf₁ : f₁ = f₁' := by cases f₁; cases f₁'; cases hm₁; cases hs₁; rfl
    have hf₂ : f₂ = f₂' := by cases f₂; cases f₂'; cases hm₂; cases hs₂; rfl
    subst hf₁; subst hf₂
    rw [hproj₁, hproj₂]
    dsimp only
    refine ⟨?_, ?_, rfl, rfl, rfl⟩
    · rw [hreads₁, hreads₂]; simp only [hfilt_eq]
    · rw [hwrites₁, hwrites₂]; simp only [hfilt_eq]

private def nvBase : Addr := 0x80001000#64
private def nvSp : Addr := 0x80010000#64
private def nvRa : Addr := 0x80008000#64
private def nvArgs : Args := ⟨0x80020000, 0x80021000⟩

private def nvCanRead : Addr → Nat → Bool := fun p n =>
  if n == 1 then
    decide ((0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001020) ∨
            (0x80020000 ≤ p.toNat ∧ p.toNat < 0x800208b0) ∨
            (0x80021000 ≤ p.toNat ∧ p.toNat < 0x80021008))
  else false

private def nvCanWrite : Addr → Nat → Bool := fun p n =>
  if n == 1 then decide (0x80021000 ≤ p.toNat ∧ p.toNat < 0x80021008)
  else false

private def nvMem : Lantern.Reference.Memory := fun p =>
  if 0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001020 then imgByte (p.toNat - 0x80001000)
  else if p.toNat = 0x800201a0 then 1#8
  else 0#8

private def nvCpu : CPU :=
  { pc := nvBase
    regs := fun r =>
      if r = 1#5 then nvRa
      else if r = 2#5 then nvSp
      else if r = 10#5 then addr nvArgs.store
      else if r = 11#5 then addr nvArgs.out
      else 0#64
    mem := nvMem }

private def nvAddrs : List Nat :=
  (List.range 32).map (0x80001000 + ·) ++
  (List.range 2224).map (0x80020000 + ·) ++
  (List.range 8).map (0x80021000 + ·)

private def nvMemMap : Std.ExtHashMap Nat (BitVec 8) :=
  Std.ExtHashMap.ofList (nvAddrs.map fun q => (q, nvMem (BitVec.ofNat 64 q)))

private def nvSail : SailMachine :=
  scalarStateInit nvCpu.pc nvCpu.reg nvMemMap

private theorem range_map_pairwise_lt (n s : Nat) :
    ((List.range n).map (s + ·)).Pairwise (· < ·) := by
  induction n generalizing s with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [List.pairwise_cons, List.mem_map, List.mem_range, Function.comp_def, Nat.add_zero]
    refine ⟨fun y ⟨k, _, hy⟩ => by omega, ?_⟩
    simpa [Function.comp_def, Nat.add_assoc, Nat.add_comm 1] using ih (s + 1)

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  have hboard : ScalarBoard nvSail := scalarStateInit_board nvCpu.pc nvCpu.reg nvMemMap
  have hregs : RegistersAgree nvSail nvCpu := scalarStateInit_regsAgree nvCpu nvMemMap
  have hpw12 : (((List.range 32).map (0x80001000 + ·)) ++
      ((List.range 2224).map (0x80020000 + ·))).Pairwise (· < ·) := by
    rw [List.pairwise_append]
    refine ⟨range_map_pairwise_lt 32 0x80001000, range_map_pairwise_lt 2224 0x80020000, ?_⟩
    intro x hx y hy
    simp only [List.mem_map, List.mem_range] at hx hy
    rcases hx with ⟨kx, hkx, rfl⟩
    rcases hy with ⟨ky, hky, rfl⟩
    omega
  have hpw_lt : nvAddrs.Pairwise (· < ·) := by
    unfold nvAddrs
    rw [List.pairwise_append]
    refine ⟨hpw12, range_map_pairwise_lt 8 0x80021000, ?_⟩
    intro x hx y hy
    simp only [List.mem_append, List.mem_map, List.mem_range] at hx hy
    rcases hy with ⟨ky, hky, rfl⟩
    rcases hx with ⟨kx, hkx, rfl⟩ | ⟨kx, hkx, rfl⟩ <;> omega
  have hnodup : nvAddrs.Pairwise (fun x y => (x == y) = false) :=
    hpw_lt.imp (fun h => by simp [BEq.beq]; omega)
  have hram : RAMAgrees nvCanRead nvCpu.mem nvSail := by
    intro p hp
    have hp' : (0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001020) ∨
        (0x80020000 ≤ p.toNat ∧ p.toNat < 0x800208b0) ∨
        (0x80021000 ≤ p.toNat ∧ p.toNat < 0x80021008) := by
      simpa [nvCanRead] using hp
    have hmem_in : p.toNat ∈ nvAddrs := by
      simp only [nvAddrs, List.mem_append, List.mem_map, List.mem_range]
      rcases hp' with h | h | h
      · left; left; exact ⟨p.toNat - 0x80001000, by omega, by omega⟩
      · left; right; exact ⟨p.toNat - 0x80020000, by omega, by omega⟩
      · right; exact ⟨p.toNat - 0x80021000, by omega, by omega⟩
    have hkv : (p.toNat, nvMem p) ∈ nvAddrs.map fun q => (q, nvMem (BitVec.ofNat 64 q)) :=
      List.mem_map.mpr ⟨p.toNat, hmem_in, by simp⟩
    have hpair : (nvAddrs.map fun q => (q, nvMem (BitVec.ofNat 64 q))).Pairwise
        (fun x y => (x.1 == y.1) = false) := by
      rw [List.pairwise_map]; exact hnodup
    have hmap : nvSail.mem.get? p.toNat =
        (Std.ExtHashMap.ofList (nvAddrs.map fun q => (q, nvMem (BitVec.ofNat 64 q))))[p.toNat]? := rfl
    rw [hmap]
    exact Std.ExtHashMap.getElem?_ofList_of_mem (beq_self_eq_true p.toNat) hpair hkv
  have hdur_nz : slotDurationMs nvMem nvArgs ≠ 0 := by
    have hbyte0 : (byteAt nvMem (nvArgs.store + STORE_SLOT_DURATION_MS)).toNat = 1 := by
      unfold byteAt nvArgs STORE_SLOT_DURATION_MS STORE_CONFIG CONFIG_SLOT_DURATION_MS nvMem
      have haddr : (addr (0x80020000 + (296 + 120))).toNat = 0x800201a0 := by decide
      rw [haddr]
      decide
    intro h0
    have hu : slotDurationMs nvMem nvArgs =
        (byteAt nvMem (nvArgs.store + STORE_SLOT_DURATION_MS)).toNat + 256 * readLE nvMem (nvArgs.store + STORE_SLOT_DURATION_MS + 1) 7 := by
      unfold slotDurationMs u64At readLE; rfl
    omega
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
        ∀ i < bytes0.size, nvCpu.mem (nvBase + BitVec.ofNat 64 i) = imgByte i
      imageRead := ∀ p, Within nvBase.toNat bytes0.size p → nvCanRead p 1 = true
      canRead := nvCanRead
      canWrite := nvCanWrite
      execRun := SailWalk nvCanRead }
  have hplaced : RAMWindow nvBase bytes0.size ∧ nvBase.toNat % 4 = 0 ∧
      ∀ i < bytes0.size, nvCpu.mem (nvBase + BitVec.ofNat 64 i) = imgByte i := by
    refine ⟨by decide, by decide, fun i hi => ?_⟩
    have hi32 : i < 32 := by rw [bytes0_size] at hi; exact hi
    have hnat : (nvBase + BitVec.ofNat 64 i).toNat = 0x80001000 + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, show nvBase.toNat = 0x80001000 from rfl,
        Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 0x80001000 + i < 2 ^ 64)]
    have hc : 0x80001000 ≤ 0x80001000 + i ∧ 0x80001000 + i < 0x80001020 := by omega
    simp [nvCpu, nvMem, hnat, hc]
  refine ⟨e, nvMem, nvArgs, ⟨by decide, by unfold Fits STORE_FIXED nvArgs; decide, by decide,
    by unfold Fits nvArgs; decide, by unfold Apart STORE_FIXED nvArgs; decide, hdur_nz⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun a ha => by
      have ha' : (0x80001000 ≤ a.toNat ∧ a.toNat < 0x80001020) ∨
          (0x80020000 ≤ a.toNat ∧ a.toNat < 0x800208b0) ∨
          (0x80021000 ≤ a.toNat ∧ a.toNat < 0x80021008) := by
        simpa [e, nvCanRead] using ha
      rcases ha' with h | h | h <;> exact ⟨by omega, by omega⟩, rfl⟩,
    ⟨hboard, ⟨hregs, hram⟩, hplaced, fun p hp => by
      simp only [Within, nvBase, bytes0_size] at hp
      have : 0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001020 := by
        rw [show (0x80001000#64).toNat = 0x80001000 from rfl] at hp; omega
      simp [nvCanRead, this],
      fun _ => rfl, rfl, by decide, fun i hi => by
        match i with
        | 0 => rfl
        | 1 => rfl
        | n + 2 => simp [argsList] at hi; omega,
      fun x hx => by simp [argsList, nvArgs] at hx; rcases hx with rfl | rfl <;> decide,
      by decide, rfl, by decide, by decide,
      fun p hp => by simp [Contract.stack, e, nvCpu] at hp; omega,
      fun p hp hc => by
        change 0x80021000 ≤ p.toNat ∧ p.toNat < 0x80021008 at hp
        change 0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + 32 at hc
        omega,
      fun p hp => by simp [Contract.stack, e, nvCpu] at hp; omega,
      fun p hp => by
        change 0x80020000 ≤ p.toNat ∧ p.toNat < 0x80020000 + STORE_FIXED at hp
        have hp' : 0x80020000 ≤ p.toNat ∧ p.toNat < 0x800208b0 := by unfold STORE_FIXED at hp; exact hp
        dsimp only [e, nvCanRead]
        simp [hp'.1, hp'.2],
      fun p hp => by
        change 0x80021000 ≤ p.toNat ∧ p.toNat < 0x80021008 at hp
        dsimp only [e, nvCanRead, nvCanWrite]
        simp [hp.1, hp.2]⟩⟩

end Lantern.Proofs.RISCV64.lantern_get_current_slot

namespace Lantern.RISCV64.lantern_get_current_slot

abbrev machine : Lantern.Contract.Machine Lantern.Reference.GetCurrentSlot.Args :=
  Lantern.Proofs.RISCV64.lantern_get_current_slot.machine

abbrev stepBound : Lantern.Reference.Memory → Lantern.Reference.GetCurrentSlot.Args → Nat :=
  Lantern.Proofs.RISCV64.lantern_get_current_slot.stepBound

theorem equal : Lantern.Reference.GetCurrentSlot.spec.Equal .riscv64 stepBound machine :=
  Lantern.Proofs.RISCV64.lantern_get_current_slot.equal

theorem publicTrace : Lantern.Reference.GetCurrentSlot.spec.PublicTrace machine :=
  Lantern.Proofs.RISCV64.lantern_get_current_slot.publicTrace

theorem nonVacuity :
    ∃ e m a, Lantern.Reference.GetCurrentSlot.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.RISCV64.lantern_get_current_slot.nonVacuity

end Lantern.RISCV64.lantern_get_current_slot
end
