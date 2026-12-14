import LanternReference.ComputeSubnetForDataColumnSidecar
import LanternModels.RISCV64
import LanternModels.RISCV64.lantern_compute_subnet_for_data_column_sidecarImage
import LanternProofs.RISCV64.Contract
import LanternProofs.RISCV64.Helpers
import LanternProofs.RISCV64.SailDataHelpers

/-!
Formal verification of `lantern_compute_subnet_for_data_column_sidecar` on RISC-V
(`RV64GC`, LP64D) against `Lantern.Reference.ComputeSubnetForDataColumnSidecar.spec`,
covering `fulu` and `gloas` across `mainnet` and `minimal` presets over the pinned
`LeanRV64D` Sail model (`stepScalar`).
-/
noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_compute_subnet_for_data_column_sidecar

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models.RISCV64
open Lantern.Models.RISCV64.lantern_compute_subnet_for_data_column_sidecar
open Lantern.Reference
open Lantern.Reference.ComputeSubnetForDataColumnSidecar
open Lantern.Contract
open Lantern.Proofs.RISCV64
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.SailData.Mem

abbrev spec := Lantern.Reference.ComputeSubnetForDataColumnSidecar.spec
abbrev argsList := Lantern.Reference.ComputeSubnetForDataColumnSidecar.argsList

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 7

/-! ### Linked Code Image (Applying `R_RISCV_BRANCH` at `+0x4 → .local+0x18`) -/

/-- Linked byte at offset `i` for `bytes0`, applying `⟨0x4, ".local+0x18", "R_RISCV_BRANCH"⟩`:
    patches `0x00028063` (`beq t0, x0, 0`) at `+0x4` to `0x00028a63` (`beq t0, x0, +20`, target `+0x18`). -/
def linkedByte (i : Nat) : BitVec 8 :=
  let raw : UInt8 := if h : i < bytes0.size then bytes0[i] else 0
  let patched : UInt8 :=
    if relocations0 = [⟨0x4, ".local+0x18", "R_RISCV_BRANCH"⟩] ∧ i = 0x5 then 0x8a
    else raw
  BitVec.ofNat 8 patched.toNat

private theorem bytes0_size : bytes0.size = 28 := by decide

private def halfAt (off : Nat) : BitVec 16 :=
  (linkedByte (off + 1)).append (linkedByte off)

private def wordAt (off : Nat) : BitVec 32 :=
  (((linkedByte (off + 3)).append (linkedByte (off + 2))).append
    (linkedByte (off + 1))).append (linkedByte off)

private theorem lw_00 : wordAt 0 = 0x1385b283#32 := by decide
private theorem lw_04 : wordAt 4 = 0x00028a63#32 := by decide
private theorem lw_08 : wordAt 8 = 0x00053303#32 := by decide
private theorem lw_0c : wordAt 12 = 0x02537333#32 := by decide
private theorem lw_10 : wordAt 16 = 0x00663023#32 := by decide
private theorem lh_14 : halfAt 20 = 0x4501#16 := by decide
private theorem lh_16 : halfAt 22 = 0x8082#16 := by decide
private theorem lh_18 : halfAt 24 = 0x4511#16 := by decide
private theorem lh_1a : halfAt 26 = 0x8082#16 := by decide

private theorem nrvc_00 : isRVC (halfAt 0) = false := by decide
private theorem nrvc_04 : isRVC (halfAt 4) = false := by decide
private theorem nrvc_08 : isRVC (halfAt 8) = false := by decide
private theorem nrvc_0c : isRVC (halfAt 12) = false := by decide
private theorem nrvc_10 : isRVC (halfAt 16) = false := by decide

/-! ### Decoded Instructions -/

private abbrev i00 : instruction :=
  .Make_instruction_L (.LOAD (0x138#12, .Regidx 11#5, .Regidx 5#5, false, 8))
private abbrev i04 : instruction :=
  .Make_instruction_B (.BTYPE (20#13, .Regidx 0#5, .Regidx 5#5, .BEQ))
private abbrev i08 : instruction :=
  .Make_instruction_L (.LOAD (0#12, .Regidx 10#5, .Regidx 6#5, false, 8))
private abbrev i0c : instruction :=
  .Make_instruction_R (.REM (.Regidx 5#5, .Regidx 6#5, .Regidx 6#5, true))
private abbrev i10 : instruction :=
  .Make_instruction_S (.STORE (0#12, .Regidx 6#5, .Regidx 12#5, 8))
private abbrev i14 : instruction := .Make_instruction_C (.C_LI (0#6, .Regidx 10#5))
private abbrev i16 : instruction := .Make_instruction_C (.C_JR (.Regidx 1#5))
private abbrev i18 : instruction := .Make_instruction_C (.C_LI (4#6, .Regidx 10#5))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_00 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x1385b283#32).run m = .ok i00 m := by
  unfold ext_decode encdec_backwards i00
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_04 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00028a63#32).run m = .ok i04 m := by
  unfold ext_decode encdec_backwards i04
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_08 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00053303#32).run m = .ok i08 m := by
  unfold ext_decode encdec_backwards i08
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem run_ext_m_ok (m : SailMachine) (b : ScalarBoard m) :
    (currentlyEnabled .Ext_M).run m = .ok true m := by
  have hm := b.misa
  rw [currentlyEnabled.eq_def]
  simp [hartSupports, run_andM, run_map, run_readRegister m hm]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_0c (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x02537333#32).run m = .ok i0c m := by
  unfold ext_decode encdec_backwards i0c
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, run_ext_m_ok m b, Sail.BitVec.extractLsb, BitVec.extractLsb,
    ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_10 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00663023#32).run m = .ok i10 m := by
  unfold ext_decode encdec_backwards i10
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_14 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x4501#16).run m = .ok i14 m := by
  unfold ext_decode_compressed encdec_compressed_backwards i14
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

private theorem dec_16 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x8082#16).run m = .ok i16 m := by
  unfold ext_decode_compressed encdec_compressed_backwards i16
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg, zero_extend,
    Sail.BitVec.zeroExtend, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb,
    run_zca_ok m b.bare]

private theorem dec_18 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x4511#16).run m = .ok i18 m := by
  unfold ext_decode_compressed encdec_compressed_backwards i18
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

/-! ### Contract Machine Setup -/

def Board (_base : Addr) (m : SailMachine) : Prop :=
  ScalarBoard m

def Placed (base : Addr) (s : CPU) : Prop :=
  RAMWindow base 28 ∧ base.toNat % 4 = 0 ∧
  ∀ i < 28, s.mem (base + BitVec.ofNat 64 i) = linkedByte i

def instRet : instruction → Bool
  | .Make_instruction_C (.C_JR (.Regidx 1#5)) => true
  | _ => false

def dataAccessesAt (s : CPU) : instruction → List DataAccess
  | .Make_instruction_L (.LOAD (imm, .Regidx base, _, false, 8)) =>
      [{ write := false, address := s.reg base + imm.signExtend 64, bytes := 8 }]
  | .Make_instruction_S (.STORE (imm, _, .Regidx base, 8)) =>
      [{ write := true, address := s.reg base + imm.signExtend 64, bytes := 8 }]
  | _ => []

def cpuStep (s : CPU) : instruction → CPU
  | .Make_instruction_L (.LOAD (0x138#12, .Regidx 11#5, .Regidx 5#5, false, 8)) =>
      cpuPut (cpuAdvance s 4) 5#5 (read64Mem s.mem (s.reg 11#5 + 0x138#64))
  | .Make_instruction_B (.BTYPE (20#13, .Regidx 0#5, .Regidx 5#5, .BEQ)) =>
      { s with pc := if s.reg 5#5 = 0#64 then s.pc + 20#64 else (cpuAdvance s 4).pc }
  | .Make_instruction_L (.LOAD (0#12, .Regidx 10#5, .Regidx 6#5, false, 8)) =>
      cpuPut (cpuAdvance s 4) 6#5 (read64Mem s.mem (s.reg 10#5))
  | .Make_instruction_R (.REM (.Regidx 5#5, .Regidx 6#5, .Regidx 6#5, true)) =>
      let remVal := if s.reg 5#5 = 0#64 then s.reg 6#5
        else BitVec.ofNat 64 ((s.reg 6#5).toNat % (s.reg 5#5).toNat)
      cpuPut (cpuAdvance s 4) 6#5 remVal
  | .Make_instruction_S (.STORE (0#12, .Regidx 6#5, .Regidx 12#5, 8)) =>
      { cpuAdvance s 4 with mem := store64Mem s.mem (s.reg 12#5) (s.reg 6#5) }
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

def HasImage (e : Env) : Prop :=
  e.textBytes = 28 ∧
  e.entryOffset = 0 ∧
  e.view = StateAgrees e.canRead e.sail e.cpu ∧
  e.board = Board e.base e.sail ∧
  e.placed = Placed e.base e.cpu ∧
  e.imageRead = (∀ p, Within e.base.toNat 28 p → e.canRead p 1 = true) ∧
  (∀ a, e.canRead a 1 = true → RAMWindow a 1) ∧
  e.execRun = SailWalk e.canRead

def fixEnv (e : Env) : Prop :=
  HasImage e

def machine : Lantern.Contract.Machine Args :=
  Lantern.Proofs.RISCV64.Contract.machine spec argsList fixEnv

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
    (hWin : RAMWindow base 28)
    (hImgRead : ∀ p, Within base.toNat 28 p → canRead p 1 = true)
    (off k : Nat) (hk : off + k ≤ 28) :
    canReadSpan canRead (base + BitVec.ofNat 64 off) k = true := by
  apply canReadSpan_of
  intro j hj
  have hAdd : base + BitVec.ofNat 64 off + BitVec.ofNat 64 j =
      base + BitVec.ofNat 64 (off + j) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [hAdd]
  apply hImgRead
  unfold Within
  have hNoWrap := hWin.noWrap
  have h1 : off + j < 2 ^ 64 := by omega
  have h2 : base.toNat + (off + j) < 2 ^ 64 := by omega
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]
  omega

private theorem pc_align4_iff (base : Addr) (hBase4 : base.toNat % 4 = 0)
    (hWin : RAMWindow base 28) (off : Nat) (hoff : off < 28) :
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
    (hWin : RAMWindow base 28) (off : Nat) (hoff : off < 28) (heven : off % 2 = 0) :
    (base + BitVec.ofNat 64 off).toNat % 2 = 0 := by
  have hNoWrap := hWin.noWrap
  have h1 : off < 2 ^ 64 := by omega
  have h2 : base.toNat + off < 2 ^ 64 := by omega
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]
  omega

private theorem exec_REMU (m : SailMachine) (s : CPU) (hagree : RegistersAgree m s)
    (rs2 rs1 rd : Reg) (hnz : s.reg rs2 ≠ 0#64) :
    let v : Addr := BitVec.ofNat 64 ((s.reg rs1).toNat % (s.reg rs2).toNat)
    (executeSupported (.Make_instruction_R (.REM (.Regidx rs2, .Regidx rs1, .Regidx rd, true)))).run m =
      .ok (.Retire_Success ()) (writeGpr m rd v) := by
  have hnz_int : Sail.BitVec.toNatInt (s.reg rs2) ≠ (0 : Int) := by
    intro h0
    apply hnz
    apply BitVec.eq_of_toNat_eq
    exact Int.ofNat.inj h0
  have hmod_lt : (s.reg rs1).toNat % (s.reg rs2).toNat < 2 ^ 64 := by
    have hpos : 0 < (s.reg rs2).toNat := by
      rcases Nat.eq_zero_or_pos (s.reg rs2).toNat with h0 | hp
      · exact absurd (BitVec.eq_of_toNat_eq h0) hnz
      · exact hp
    exact Nat.lt_of_lt_of_le (Nat.mod_lt _ hpos) (Nat.le_of_lt (s.reg rs2).isLt)
  have htrunc : to_bits_truncate (l := 64)
      (Int.tmod (Sail.BitVec.toNatInt (s.reg rs1)) (Sail.BitVec.toNatInt (s.reg rs2))) =
      BitVec.ofNat 64 ((s.reg rs1).toNat % (s.reg rs2).toNat) := by
    apply BitVec.eq_of_toNat_eq
    have htmod : Int.tmod (Sail.BitVec.toNatInt (s.reg rs1)) (Sail.BitVec.toNatInt (s.reg rs2)) =
        (((s.reg rs1).toNat % (s.reg rs2).toNat : Nat) : Int) := by
      change Int.tmod (Int.ofNat (s.reg rs1).toNat) (Int.ofNat (s.reg rs2).toNat) = _
      rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast, ← Int.ofNat_tmod]
    rw [htmod]
    simp only [to_bits_truncate, Sail.get_slice_int, BitVec.extractLsb', BitVec.toNat_ofNat,
      Nat.shiftRight_zero, BitVec.toNat_ofInt]
    have hmod65 : (((s.reg rs1).toNat % (s.reg rs2).toNat : Nat) : Int) %
        ((2 ^ (0 + 64 + 1) : Nat) : Int) =
        (((s.reg rs1).toNat % (s.reg rs2).toNat : Nat) : Int) := by
      change (((s.reg rs1).toNat % (s.reg rs2).toNat : Nat) : Int) % (2 ^ 65 : Int) = _
      omega
    rw [hmod65, Int.toNat_natCast, Nat.mod_eq_of_lt hmod_lt]
  simp [executeSupported, executeScalar, execute_REM, run_map, run_readGpr m s hagree,
    run_writeGpr, hnz_int, htrunc, RETIRE_SUCCESS]

/-! ### Per-Instruction Step Theorems (`step_00` .. `step_1a`) -/

private theorem step_00 (canRead : Addr → Nat → Bool)
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hplaced : Placed base s)
    (hImgRead : ∀ p, Within base.toNat 28 p → canRead p 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 0)
    (hwinD : RAMWindow (s.reg 11#5 + 0x138#64) 8)
    (halD : (s.reg 11#5 + 0x138#64).toNat % 8 = 0)
    (hmapD : canReadSpan canRead (s.reg 11#5 + 0x138#64) 8 = true) :
    let s1 := cpuStep s i00
    ∃ m1, stepScalar.run m = .ok (some i00) m1 ∧
      ScalarBoard m1 ∧ StateAgrees canRead m1 s1 := by
  have hWin := hplaced.1
  have hBase4 := hplaced.2.1
  have hMem := hplaced.2.2
  have himm_se : (0x138#12 : BitVec 12).signExtend 64 = 0x138#64 := by decide
  have hread4 : readValue s.mem s.pc 4 = 0x1385b283#32 := by
    rw [hpc, readValue_code_4 s base 28 linkedByte 0 (by decide) hMem]
    exact lw_00
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, readValue_code_2 s base 28 linkedByte 0 (by decide) hMem]
    exact nrvc_00
  have hexec : (executeSupported i00).run (setNextPC m (cpuAdvance s 4).pc) =
      .ok (.Retire_Success ())
        (writeGpr (setNextPC m (cpuAdvance s 4).pc) 5#5
          (read64Mem s.mem (s.reg 11#5 + (0x138#12 : BitVec 12).signExtend 64))) := by
    have hb1 := hboard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 4).pc)
    have hr1 := hagree.regs.next (cpuAdvance s 4).pc
    have hram1 := hagree.ram.of_mem_eq (after := setNextPC m (cpuAdvance s 4).pc) rfl
    exact execute_LOAD8_RAM _ s 11#5 5#5 0x138#12 hb1 hr1 hram1
      (by simpa [himm_se] using hwinD) (by simpa [himm_se] using halD) (by simpa [himm_se] using hmapD)
  obtain ⟨m1, hret, hboard1, hagree1⟩ :=
    retire_gpr m s hagree hboard 4 i00 5#5
      (read64Mem s.mem (s.reg 11#5 + (0x138#12 : BitVec 12).signExtend 64)) hexec
  have hpc2 : s.pc.toNat % 2 = 0 := by
    rw [hpc]; exact pc_mod2_at base hBase4 hWin 0 (by decide) (by decide)
  have hstep := stepScalar_base m m1 s hagree hboard hpc2
    (by rw [hpc]; exact hWin.offset (k := 0) (size := 4) (by decide))
    (fun _ => by rw [hpc]; exact codeSpan_ok hWin hImgRead 0 4 (by decide))
    (fun hna => by exfalso; rw [hpc, pc_align4_iff base hBase4 hWin 0 (by decide)] at hna; revert hna; decide)
    (fun hna => by exfalso; rw [hpc, pc_align4_iff base hBase4 hWin 0 (by decide)] at hna; revert hna; decide)
    0x1385b283#32 hread4 hnrvc i00 (dec_00 m hboard) hret
  have hcpu : cpuPut (cpuAdvance s 4) 5#5 (read64Mem s.mem (s.reg 11#5 + (0x138#12 : BitVec 12).signExtend 64)) =
      cpuStep s i00 := by
    simp [cpuStep, himm_se]
  rw [hcpu] at hagree1
  exact ⟨m1, hstep, hboard1, hagree1⟩

private theorem step_04 (canRead : Addr → Nat → Bool)
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hplaced : Placed base s)
    (hImgRead : ∀ p, Within base.toNat 28 p → canRead p 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 4) :
    let s1 := cpuStep s i04
    ∃ m1, stepScalar.run m = .ok (some i04) m1 ∧
      ScalarBoard m1 ∧ StateAgrees canRead m1 s1 := by
  have hWin := hplaced.1
  have hBase4 := hplaced.2.1
  have hMem := hplaced.2.2
  have hpc2 : s.pc.toNat % 2 = 0 := by
    rw [hpc]; exact pc_mod2_at base hBase4 hWin 4 (by decide) (by decide)
  have hread4 : readValue s.mem s.pc 4 = 0x00028a63#32 := by
    rw [hpc, readValue_code_4 s base 28 linkedByte 4 (by decide) hMem]
    exact lw_04
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, readValue_code_2 s base 28 linkedByte 4 (by decide) hMem]
    exact nrvc_04
  let next := setNextPC m (cpuAdvance s 4).pc
  have hexec : (executeSupported i04).run next =
      .ok (.Retire_Success ())
        (if decide (s.reg 5#5 = 0#64) then setNextPC next (s.pc + 20#64) else next) := by
    have hb1 := hboard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 4).pc)
    have hr1 := hagree.regs.next (cpuAdvance s 4).pc
    have he := run_BTYPE_BEQ next s hr1 hb1 5#5 0#5 20#13 (by decide) hpc2
    have h0 : s.reg 0#5 = 0#64 := by simp [CPU.reg]
    have h20 : (20#13 : BitVec 13).signExtend 64 = 20#64 := by decide
    have hz : zreg = .Regidx 0#5 := rfl
    simp only [i04]
    rw [h20] at he
    have heq_cond : (s.reg 5#5 = s.reg 0#5) ↔ (s.reg 5#5 = 0#64) := by rw [h0]
    by_cases hc : s.reg 5#5 = 0#64
    · simp only [hc, decide_true, ↓reduceIte]
      simpa [heq_cond.mpr hc] using he
    · simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hc0 : ¬(s.reg 5#5 = s.reg 0#5) := mt heq_cond.mp hc
      simpa [hc0] using he
  obtain ⟨m1, hret, hboard1, hagree1⟩ :=
    retire_branch m s hagree hboard 4 i04 (decide (s.reg 5#5 = 0#64)) (s.pc + 20#64) hexec
  have hstep := stepScalar_base m m1 s hagree hboard hpc2
    (by rw [hpc]; exact hWin.offset (k := 4) (size := 4) (by decide))
    (fun _ => by rw [hpc]; exact codeSpan_ok hWin hImgRead 4 4 (by decide))
    (fun hna => by exfalso; rw [hpc, pc_align4_iff base hBase4 hWin 4 (by decide)] at hna; revert hna; decide)
    (fun hna => by exfalso; rw [hpc, pc_align4_iff base hBase4 hWin 4 (by decide)] at hna; revert hna; decide)
    0x00028a63#32 hread4 hnrvc i04 (dec_04 m hboard) hret
  have hcpu : { s with pc := if decide (s.reg 5#5 = 0#64) = true then s.pc + 20#64 else (cpuAdvance s 4).pc } =
      cpuStep s i04 := by
    simp [cpuStep, cpuAdvance]
  rw [hcpu] at hagree1
  exact ⟨m1, hstep, hboard1, hagree1⟩

private theorem step_08 (canRead : Addr → Nat → Bool)
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hplaced : Placed base s)
    (hImgRead : ∀ p, Within base.toNat 28 p → canRead p 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 8)
    (hwinB : RAMWindow (s.reg 10#5) 8)
    (halB : (s.reg 10#5).toNat % 8 = 0)
    (hmapB : canReadSpan canRead (s.reg 10#5) 8 = true) :
    let s1 := cpuStep s i08
    ∃ m1, stepScalar.run m = .ok (some i08) m1 ∧
      ScalarBoard m1 ∧ StateAgrees canRead m1 s1 := by
  have hWin := hplaced.1
  have hBase4 := hplaced.2.1
  have hMem := hplaced.2.2
  have h0 : (0#12 : BitVec 12).signExtend 64 = 0#64 := rfl
  have hread4 : readValue s.mem s.pc 4 = 0x00053303#32 := by
    rw [hpc, readValue_code_4 s base 28 linkedByte 8 (by decide) hMem]
    exact lw_08
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, readValue_code_2 s base 28 linkedByte 8 (by decide) hMem]
    exact nrvc_08
  have hexec : (executeSupported i08).run (setNextPC m (cpuAdvance s 4).pc) =
      .ok (.Retire_Success ())
        (writeGpr (setNextPC m (cpuAdvance s 4).pc) 6#5 (read64Mem s.mem (s.reg 10#5))) := by
    have hb1 := hboard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 4).pc)
    have hr1 := hagree.regs.next (cpuAdvance s 4).pc
    have hram1 := hagree.ram.of_mem_eq (after := setNextPC m (cpuAdvance s 4).pc) rfl
    simpa [h0, BitVec.add_zero] using
      execute_LOAD8_RAM _ s 10#5 6#5 0#12 hb1 hr1 hram1
        (by simpa [h0, BitVec.add_zero] using hwinB)
        (by simpa [h0, BitVec.add_zero] using halB)
        (by simpa [h0, BitVec.add_zero] using hmapB)
  obtain ⟨m1, hret, hboard1, hagree1⟩ :=
    retire_gpr m s hagree hboard 4 i08 6#5 (read64Mem s.mem (s.reg 10#5)) hexec
  have hpc2 : s.pc.toNat % 2 = 0 := by
    rw [hpc]; exact pc_mod2_at base hBase4 hWin 8 (by decide) (by decide)
  have hstep := stepScalar_base m m1 s hagree hboard hpc2
    (by rw [hpc]; exact hWin.offset (k := 8) (size := 4) (by decide))
    (fun _ => by rw [hpc]; exact codeSpan_ok hWin hImgRead 8 4 (by decide))
    (fun hna => by exfalso; rw [hpc, pc_align4_iff base hBase4 hWin 8 (by decide)] at hna; revert hna; decide)
    (fun hna => by exfalso; rw [hpc, pc_align4_iff base hBase4 hWin 8 (by decide)] at hna; revert hna; decide)
    0x00053303#32 hread4 hnrvc i08 (dec_08 m hboard) hret
  exact ⟨m1, hstep, hboard1, hagree1⟩

private theorem step_0c (canRead : Addr → Nat → Bool)
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hplaced : Placed base s)
    (hImgRead : ∀ p, Within base.toNat 28 p → canRead p 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 12)
    (hnz : s.reg 5#5 ≠ 0#64) :
    let s1 := cpuStep s i0c
    ∃ m1, stepScalar.run m = .ok (some i0c) m1 ∧
      ScalarBoard m1 ∧ StateAgrees canRead m1 s1 := by
  have hWin := hplaced.1
  have hBase4 := hplaced.2.1
  have hMem := hplaced.2.2
  have hpc2 : s.pc.toNat % 2 = 0 := by
    rw [hpc]; exact pc_mod2_at base hBase4 hWin 12 (by decide) (by decide)
  have hread4 : readValue s.mem s.pc 4 = 0x02537333#32 := by
    rw [hpc, readValue_code_4 s base 28 linkedByte 12 (by decide) hMem]
    exact lw_0c
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, readValue_code_2 s base 28 linkedByte 12 (by decide) hMem]
    exact nrvc_0c
  let next := setNextPC m (cpuAdvance s 4).pc
  let val := BitVec.ofNat 64 ((s.reg 6#5).toNat % (s.reg 5#5).toNat)
  have hexec : (executeSupported i0c).run next = .ok (.Retire_Success ()) (writeGpr next 6#5 val) :=
    exec_REMU next s (hagree.regs.next (cpuAdvance s 4).pc) 5#5 6#5 6#5 hnz
  obtain ⟨m1, hret, hboard1, hagree1⟩ :=
    retire_gpr m s hagree hboard 4 i0c 6#5 val hexec
  have hstep := stepScalar_base m m1 s hagree hboard hpc2
    (by rw [hpc]; exact hWin.offset (k := 12) (size := 4) (by decide))
    (fun _ => by rw [hpc]; exact codeSpan_ok hWin hImgRead 12 4 (by decide))
    (fun hna => by exfalso; rw [hpc, pc_align4_iff base hBase4 hWin 12 (by decide)] at hna; revert hna; decide)
    (fun hna => by exfalso; rw [hpc, pc_align4_iff base hBase4 hWin 12 (by decide)] at hna; revert hna; decide)
    0x02537333#32 hread4 hnrvc i0c (dec_0c m hboard) hret
  have hcpu : cpuPut (cpuAdvance s 4) 6#5 val = cpuStep s i0c := by
    simp [cpuStep, val, hnz]
  rw [hcpu] at hagree1
  exact ⟨m1, hstep, hboard1, hagree1⟩

private theorem step_10 (canRead : Addr → Nat → Bool)
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hplaced : Placed base s)
    (hImgRead : ∀ p, Within base.toNat 28 p → canRead p 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 16)
    (hwinO : RAMWindow (s.reg 12#5) 8)
    (halO : (s.reg 12#5).toNat % 8 = 0) :
    let s1 := cpuStep s i10
    ∃ m1, stepScalar.run m = .ok (some i10) m1 ∧
      ScalarBoard m1 ∧ StateAgrees canRead m1 s1 := by
  have hWin := hplaced.1
  have hBase4 := hplaced.2.1
  have hMem := hplaced.2.2
  have h0 : (0#12 : BitVec 12).signExtend 64 = 0#64 := rfl
  have hpc2 : s.pc.toNat % 2 = 0 := by
    rw [hpc]; exact pc_mod2_at base hBase4 hWin 16 (by decide) (by decide)
  have hread4 : readValue s.mem s.pc 4 = 0x00663023#32 := by
    rw [hpc, readValue_code_4 s base 28 linkedByte 16 (by decide) hMem]
    exact lw_10
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, readValue_code_2 s base 28 linkedByte 16 (by decide) hMem]
    exact nrvc_10
  obtain ⟨m1, hret, hboard1, hagree1⟩ :=
    retire_store_8 m s hagree hboard 6#5 12#5 0#12
      (by simpa [h0, BitVec.add_zero] using hwinO)
      (by simpa [h0, BitVec.add_zero] using halO)
  have hstep := stepScalar_base m m1 s hagree hboard hpc2
    (by rw [hpc]; exact hWin.offset (k := 16) (size := 4) (by decide))
    (fun _ => by rw [hpc]; exact codeSpan_ok hWin hImgRead 16 4 (by decide))
    (fun hna => by exfalso; rw [hpc, pc_align4_iff base hBase4 hWin 16 (by decide)] at hna; revert hna; decide)
    (fun hna => by exfalso; rw [hpc, pc_align4_iff base hBase4 hWin 16 (by decide)] at hna; revert hna; decide)
    0x00663023#32 hread4 hnrvc i10 (dec_10 m hboard) hret
  have hcpu_eq : { s with
      pc := (cpuAdvance s 4).pc
      mem := fun p =>
        if p = s.reg 12#5 + (0#12 : BitVec 12).signExtend 64 + 7#64 then (s.reg 6#5).extractLsb' 56 8
        else if p = s.reg 12#5 + (0#12 : BitVec 12).signExtend 64 + 6#64 then (s.reg 6#5).extractLsb' 48 8
        else if p = s.reg 12#5 + (0#12 : BitVec 12).signExtend 64 + 5#64 then (s.reg 6#5).extractLsb' 40 8
        else if p = s.reg 12#5 + (0#12 : BitVec 12).signExtend 64 + 4#64 then (s.reg 6#5).extractLsb' 32 8
        else if p = s.reg 12#5 + (0#12 : BitVec 12).signExtend 64 + 3#64 then (s.reg 6#5).extractLsb' 24 8
        else if p = s.reg 12#5 + (0#12 : BitVec 12).signExtend 64 + 2#64 then (s.reg 6#5).extractLsb' 16 8
        else if p = s.reg 12#5 + (0#12 : BitVec 12).signExtend 64 + 1#64 then (s.reg 6#5).extractLsb' 8 8
        else if p = s.reg 12#5 + (0#12 : BitVec 12).signExtend 64 then (s.reg 6#5).extractLsb' 0 8
        else s.mem p } = cpuStep s i10 := by
    simp only [h0, BitVec.add_zero]
    rfl
  rw [hcpu_eq] at hagree1
  exact ⟨m1, hstep, hboard1, hagree1⟩

private theorem step_14 (canRead : Addr → Nat → Bool)
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hplaced : Placed base s)
    (hImgRead : ∀ p, Within base.toNat 28 p → canRead p 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 20) :
    let s1 := cpuStep s i14
    ∃ m1, stepScalar.run m = .ok (some i14) m1 ∧
      ScalarBoard m1 ∧ StateAgrees canRead m1 s1 := by
  have hWin := hplaced.1
  have hBase4 := hplaced.2.1
  have hMem := hplaced.2.2
  let exp : instruction := .Make_instruction_I (.ITYPE (0#12, zreg, .Regidx 10#5, .ADDI))
  have hpc2 : s.pc.toNat % 2 = 0 := by
    rw [hpc]; exact pc_mod2_at base hBase4 hWin 20 (by decide) (by decide)
  have hread2 : readValue s.mem s.pc 2 = 0x4501#16 := by
    rw [hpc, readValue_code_2 s base 28 linkedByte 20 (by decide) hMem]
    exact lh_14
  let next := setNextPC m (cpuAdvance s 2).pc
  have hexpand : (executeSupported i14).run next = .ok (.ExecuteAs exp) next := by
    simp [executeSupported, executeScalar, exp, sign_extend, Sail.BitVec.signExtend]
  have hexec : (executeSupported exp).run next = .ok (.Retire_Success ()) (writeGpr next 10#5 0#64) := by
    have hr1 := hagree.regs.next (cpuAdvance s 2).pc
    have hz : zreg = .Regidx 0#5 := rfl
    have h0 : s.reg 0#5 = 0#64 := by simp [CPU.reg]
    have he := exec_ITYPE next s hr1 0#12 0#5 10#5 .ADDI
    simp only [exp, hz]
    simpa [h0] using he
  obtain ⟨m1, hret, hboard1, hagree1⟩ :=
    retire_gpr_expanded m s hagree hboard 2 i14 exp 10#5 0#64 hexpand hexec
  have hstep := stepScalar_rvc m m1 s hagree hboard hpc2
    (by rw [hpc]; exact hWin.offset (k := 20) (size := 2) (by decide))
    (fun _ => by rw [hpc]; exact hWin.offset (k := 20) (size := 4) (by decide))
    (fun hna => by exfalso; rw [hpc, pc_align4_iff base hBase4 hWin 20 (by decide)] at hna; revert hna; decide)
    (fun _ => by rw [hpc]; exact codeSpan_ok hWin hImgRead 20 4 (by decide))
    0x4501#16 hread2 (by decide) i14 (dec_14 m hboard) hret
  exact ⟨m1, hstep, hboard1, hagree1⟩

private theorem step_18 (canRead : Addr → Nat → Bool)
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hplaced : Placed base s)
    (hImgRead : ∀ p, Within base.toNat 28 p → canRead p 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 24) :
    let s1 := cpuStep s i18
    ∃ m1, stepScalar.run m = .ok (some i18) m1 ∧
      ScalarBoard m1 ∧ StateAgrees canRead m1 s1 := by
  have hWin := hplaced.1
  have hBase4 := hplaced.2.1
  have hMem := hplaced.2.2
  let exp : instruction := .Make_instruction_I (.ITYPE (4#12, zreg, .Regidx 10#5, .ADDI))
  have hpc2 : s.pc.toNat % 2 = 0 := by
    rw [hpc]; exact pc_mod2_at base hBase4 hWin 24 (by decide) (by decide)
  have hread2 : readValue s.mem s.pc 2 = 0x4511#16 := by
    rw [hpc, readValue_code_2 s base 28 linkedByte 24 (by decide) hMem]
    exact lh_18
  let next := setNextPC m (cpuAdvance s 2).pc
  have hexpand : (executeSupported i18).run next = .ok (.ExecuteAs exp) next := by
    simp [executeSupported, executeScalar, exp, sign_extend, Sail.BitVec.signExtend]
  have hexec : (executeSupported exp).run next = .ok (.Retire_Success ()) (writeGpr next 10#5 4#64) := by
    have hr1 := hagree.regs.next (cpuAdvance s 2).pc
    have hz : zreg = .Regidx 0#5 := rfl
    have h0 : s.reg 0#5 = 0#64 := by simp [CPU.reg]
    have he := exec_ITYPE next s hr1 4#12 0#5 10#5 .ADDI
    simp only [exp, hz]
    simpa [h0] using he
  obtain ⟨m1, hret, hboard1, hagree1⟩ :=
    retire_gpr_expanded m s hagree hboard 2 i18 exp 10#5 4#64 hexpand hexec
  have hstep := stepScalar_rvc m m1 s hagree hboard hpc2
    (by rw [hpc]; exact hWin.offset (k := 24) (size := 2) (by decide))
    (fun _ => by rw [hpc]; exact hWin.offset (k := 24) (size := 4) (by decide))
    (fun hna => by exfalso; rw [hpc, pc_align4_iff base hBase4 hWin 24 (by decide)] at hna; revert hna; decide)
    (fun _ => by rw [hpc]; exact codeSpan_ok hWin hImgRead 24 4 (by decide))
    0x4511#16 hread2 (by decide) i18 (dec_18 m hboard) hret
  exact ⟨m1, hstep, hboard1, hagree1⟩

private theorem step_ret (canRead : Addr → Nat → Bool)
    (m : SailMachine) (s : CPU) (base : Addr) (off : Nat)
    (hoff : off = 22 ∨ off = 26)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hplaced : Placed base s)
    (hImgRead : ∀ p, Within base.toNat 28 p → canRead p 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off)
    (hra : (s.reg 1#5).toNat % 2 = 0) :
    let s1 := cpuStep s i16
    ∃ m1, stepScalar.run m = .ok (some i16) m1 ∧
      ScalarBoard m1 ∧ StateAgrees canRead m1 s1 := by
  have hWin := hplaced.1
  have hBase4 := hplaced.2.1
  have hMem := hplaced.2.2
  let exp : instruction := .Make_instruction_J (.JALR (0#12, .Regidx 1#5, zreg))
  have hpc2 : s.pc.toNat % 2 = 0 := by
    rcases hoff with rfl | rfl <;> (
      rw [hpc]; exact pc_mod2_at base hBase4 hWin _ (by decide) (by decide))
  have hread2 : readValue s.mem s.pc 2 = 0x8082#16 := by
    rcases hoff with rfl | rfl
    · rw [hpc, readValue_code_2 s base 28 linkedByte 22 (by decide) hMem]
      exact lh_16
    · rw [hpc, readValue_code_2 s base 28 linkedByte 26 (by decide) hMem]
      exact lh_1a
  let next := setNextPC m (cpuAdvance s 2).pc
  have hexpand : (executeSupported i16).run next = .ok (.ExecuteAs exp) next := by
    simp [executeSupported, executeScalar, exp, zeros]
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ())
        (writeGpr (setNextPC next (s.reg 1#5)) 0#5 (cpuAdvance s 2).pc) := by
    have hb1 := hboard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 2).pc)
    have hr1 := hagree.regs.next (cpuAdvance s 2).pc
    have hlink : next.regs.get? .nextPC = some (cpuAdvance s 2).pc :=
      lookup_setNextPC m (cpuAdvance s 2).pc
    have hz : zreg = .Regidx 0#5 := rfl
    simpa [exp, hz] using run_JALR_zero next s hr1 hb1 1#5 0#5 (cpuAdvance s 2).pc hlink hra
  obtain ⟨m1, hret, hboard1, hagree1⟩ :=
    retire_jump_expanded m s hagree hboard 2 i16 exp (s.reg 1#5) hexpand hexec
  have hstep := stepScalar_rvc m m1 s hagree hboard hpc2
    (by rcases hoff with rfl | rfl <;> rw [hpc] <;> exact hWin.offset (size := 2) (by decide))
    (fun ha => by exfalso; rcases hoff with rfl | rfl <;> rw [hpc, pc_align4_iff base hBase4 hWin _ (by decide)] at ha <;> revert ha <;> decide)
    (fun _ => by rcases hoff with rfl | rfl <;> rw [hpc] <;> exact codeSpan_ok hWin hImgRead _ 2 (by decide))
    (fun ha => by exfalso; rcases hoff with rfl | rfl <;> rw [hpc, pc_align4_iff base hBase4 hWin _ (by decide)] at ha <;> revert ha <;> decide)
    0x8082#16 hread2 (by decide) i16 (dec_16 m hboard) hret
  exact ⟨m1, hstep, hboard1, hagree1⟩

/-! ### Main Evaluation Theorem (`eval_fn`) -/

private theorem cpuPut_reg_ne (s : CPU) (d r : Reg) (v : Addr) (hne : r ≠ d) :
    (cpuPut s d v).reg r = s.reg r := by
  rw [cpuPut_reg]
  by_cases hr0 : r = 0#5
  · subst hr0; simp [CPU.reg]
  · simp [hr0, hne]

private theorem cpuStep_i00 (s : CPU) :
    cpuStep s i00 = cpuPut (cpuAdvance s 4) 5#5 (read64Mem s.mem (s.reg 11#5 + 0x138#64)) := rfl
private theorem cpuStep_i04 (s : CPU) :
    cpuStep s i04 = { s with pc := if s.reg 5#5 = 0#64 then s.pc + 20#64 else (cpuAdvance s 4).pc } := rfl
private theorem cpuStep_i08 (s : CPU) :
    cpuStep s i08 = cpuPut (cpuAdvance s 4) 6#5 (read64Mem s.mem (s.reg 10#5)) := rfl
private theorem cpuStep_i0c (s : CPU) (hnz : s.reg 5#5 ≠ 0#64) :
    cpuStep s i0c = cpuPut (cpuAdvance s 4) 6#5
      (BitVec.ofNat 64 ((s.reg 6#5).toNat % (s.reg 5#5).toNat)) := by
  simp [cpuStep, hnz]
private theorem cpuStep_i10 (s : CPU) :
    cpuStep s i10 = { cpuAdvance s 4 with mem := store64Mem s.mem (s.reg 12#5) (s.reg 6#5) } := rfl
private theorem cpuStep_i14 (s : CPU) :
    cpuStep s i14 = cpuPut (cpuAdvance s 2) 10#5 0#64 := rfl
private theorem cpuStep_i18 (s : CPU) :
    cpuStep s i18 = cpuPut (cpuAdvance s 2) 10#5 4#64 := rfl
private theorem cpuStep_i16 (s : CPU) :
    cpuStep s i16 = { s with pc := s.reg 1#5 } := rfl

private theorem mem_dataBytes_iff (e : Contract.Env) (write : Bool) (evs : List Contract.Event)
    (p : BitVec 64) :
    p ∈ Contract.dataBytes e write evs →
      ∃ acc ∈ evs.flatMap Contract.Event.accesses,
        acc.write = write ∧ p ∈ DataAccess.addresses acc := by
  intro hp
  unfold Contract.dataBytes at hp
  rw [List.mem_filter, List.mem_flatMap] at hp
  rcases hp with ⟨⟨acc, hmem, hp_acc⟩, _⟩
  rw [List.mem_filter] at hmem
  exact ⟨acc, hmem.1, beq_iff_eq.mp hmem.2, hp_acc⟩

private theorem eval_fn (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (isZero : Bool) (hisZ : isZero = decide (subnetCount m a = 0))
    (hent : spec.entry m a) (him : HasImage e)
    (hadm : Contract.Admissible (argsList a) (spec.stackBound .riscv64 m a)
      (spec.readable m a) (spec.writable m a) e m) :
    ∃ fSail fCpu evs,
      SailWalk e.canRead e.sail e.cpu fSail fCpu evs ∧
      evs.flatMap Contract.Event.accesses =
        (if isZero = false then
          [⟨false, addr (a.config + dataColumnSidecarSubnetCountOffset), 8⟩,
           ⟨false, addr a.columnIndex, 8⟩,
           ⟨true, addr a.out, 8⟩]
         else
          [⟨false, addr (a.config + dataColumnSidecarSubnetCountOffset), 8⟩]) ∧
      Contract.project e fCpu evs =
        { status := if isZero = true then Status.INVALID_OVERFLOW else Status.OK
          after := fCpu.mem
          reads := Contract.dataBytes e false evs
          writes := Contract.dataBytes e true evs
          calls := []
          effects := []
          stack := 0
          steps := if isZero = true then 4 else 7 } ∧
      evs.length = (if isZero = true then 4 else 7) ∧
      (isZero = false → fCpu.mem = store64Mem e.cpu.mem (addr a.out)
        (BitVec.ofNat 64 (u64At m a.columnIndex % subnetCount m a))) ∧
      (isZero = true → fCpu.mem = e.cpu.mem) ∧
      (∀ p, ¬spec.writable m a p → fCpu.mem p = m p) ∧
      (∀ p ∈ Contract.dataBytes e false evs, spec.readable m a p) ∧
      (∀ p ∈ Contract.dataBytes e true evs, spec.writable m a p) ∧
      Contract.Returned e ⟨fSail, fCpu⟩ := by
  rcases hent with ⟨_hfk_valid, ha_b, hfit_b, ha_c, hfit_c, ha_o, hfit_o, hap_ob, hap_oc⟩
  rcases him with ⟨htb, heoff, hview_eq, hboard_eq, hplaced_eq, himg_eq, hCanRW, _⟩
  have hboard : ScalarBoard e.sail := by
    have hb := hadm.board; rw [hboard_eq] at hb; exact hb
  have hagree : StateAgrees e.canRead e.sail e.cpu := by
    have hv' := hadm.view; rw [hview_eq] at hv'; exact hv'
  have hplaced : Placed e.base e.cpu := by
    have hpl := hadm.placed; rw [hplaced_eq] at hpl; exact hpl
  have hImgRead : ∀ p, Within e.base.toNat 28 p → e.canRead p 1 = true := by
    have hi := hadm.imageRead; rw [himg_eq] at hi; exact hi

  let s0 := e.cpu
  have hpc0 : s0.pc = e.base + BitVec.ofNat 64 0 := by simpa [heoff] using hadm.pc
  have ha0 : s0.reg 10#5 = addr a.columnIndex :=
    hadm.argRegs 0 (by simp [argsList, ComputeSubnetForDataColumnSidecar.argsList])
  have ha1 : s0.reg 11#5 = addr a.config :=
    hadm.argRegs 1 (by simp [argsList, ComputeSubnetForDataColumnSidecar.argsList])
  have ha2 : s0.reg 12#5 = addr a.out :=
    hadm.argRegs 2 (by simp [argsList, ComputeSubnetForDataColumnSidecar.argsList])
  have hra : (s0.reg 1#5).toNat % 2 = 0 := hadm.raEven

  have hoff : dataColumnSidecarSubnetCountOffset + 8 ≤ configSize := by decide
  have hcnt_fit : Fits (a.config + dataColumnSidecarSubnetCountOffset) 8 := by
    unfold Fits at hfit_c ⊢; omega
  have hdisp_addr : s0.reg 11#5 + 0x138#64 =
      addr (a.config + dataColumnSidecarSubnetCountOffset) := by
    rw [ha1]
    exact addr_add_nat a.config 0x138 (by unfold Fits at hcnt_fit; unfold dataColumnSidecarSubnetCountOffset at hcnt_fit; omega)

  have hcan_c : ∀ j < 8, e.canRead (addr (a.config + dataColumnSidecarSubnetCountOffset) + BitVec.ofNat 64 j) 1 = true := by
    intro j hj
    apply hadm.readPerm
    rw [addr_add_nat (a.config + dataColumnSidecarSubnetCountOffset) j (by unfold Fits at hcnt_fit; omega)]
    dsimp only [spec, ComputeSubnetForDataColumnSidecar.spec, readable, Within, addr, Lantern.Reference.addr]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hcnt_fit; omega)]
    right; omega
  have hwinD : RAMWindow (s0.reg 11#5 + 0x138#64) 8 := by
    rw [hdisp_addr]
    exact ramWindow8_of (by unfold Fits at hcnt_fit; simp [addr, Lantern.Reference.addr]; rw [Nat.mod_eq_of_lt (by omega)]; omega)
      hCanRW hcan_c
  have halD : (s0.reg 11#5 + 0x138#64).toNat % 8 = 0 := by
    rw [hdisp_addr]
    dsimp only [addr, Lantern.Reference.addr]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show a.config + dataColumnSidecarSubnetCountOffset < 2 ^ 64 by unfold Fits at hcnt_fit; omega)]
    unfold dataColumnSidecarSubnetCountOffset; omega
  have hmapD : canReadSpan e.canRead (s0.reg 11#5 + 0x138#64) 8 = true := by
    rw [hdisp_addr]; exact canReadSpan_of 8 hcan_c

  have hcan_b : ∀ j < 8, e.canRead (addr a.columnIndex + BitVec.ofNat 64 j) 1 = true := by
    intro j hj
    apply hadm.readPerm
    rw [addr_add_nat a.columnIndex j (by unfold Fits at hfit_b; omega)]
    dsimp only [spec, ComputeSubnetForDataColumnSidecar.spec, readable, Within, addr, Lantern.Reference.addr]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit_b; omega)]
    left; omega
  have hwinB : RAMWindow (addr a.columnIndex) 8 :=
    ramWindow8_of (by unfold Fits at hfit_b; simp [addr, Lantern.Reference.addr]; rw [Nat.mod_eq_of_lt (by omega)]; omega)
      hCanRW hcan_b
  have halB : (addr a.columnIndex).toNat % 8 = 0 := by
    dsimp only [addr, Lantern.Reference.addr]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show a.columnIndex < 2 ^ 64 by unfold Fits at hfit_b; omega)]
    exact ha_b
  have hmapB : canReadSpan e.canRead (addr a.columnIndex) 8 = true :=
    canReadSpan_of 8 hcan_b

  have hcan_o : ∀ j < 8, e.canRead (addr a.out + BitVec.ofNat 64 j) 1 = true := by
    intro j hj
    refine (hadm.writePerm _ ?_).1
    rw [addr_add_nat a.out j (by unfold Fits at hfit_o; omega)]
    dsimp only [spec, ComputeSubnetForDataColumnSidecar.spec, writable, Within, addr, Lantern.Reference.addr]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit_o; omega)]
    omega
  have hwinO : RAMWindow (addr a.out) 8 :=
    ramWindow8_of (by unfold Fits at hfit_o; simp [addr, Lantern.Reference.addr]; rw [Nat.mod_eq_of_lt (by omega)]; omega)
      hCanRW hcan_o
  have halO : (addr a.out).toNat % 8 = 0 := by
    dsimp only [addr, Lantern.Reference.addr]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show a.out < 2 ^ 64 by unfold Fits at hfit_o; omega)]
    exact ha_o

  -- Step 0: ld t0, 312(a1)
  obtain ⟨m1, hstep0, hboard1, hagree1_0⟩ :=
    step_00 e.canRead e.sail s0 e.base hagree hboard hplaced hImgRead
      hpc0 hwinD halD hmapD
  obtain ⟨s1, hs1_eq⟩ : ∃ s1 : CPU, s1 = cpuStep s0 i00 := ⟨_, rfl⟩
  have hagree1 : StateAgrees e.canRead m1 s1 := hs1_eq ▸ hagree1_0
  have hs1_def : s1 = cpuPut (cpuAdvance s0 4) 5#5 (read64Mem s0.mem (s0.reg 11#5 + 0x138#64)) := by
    rw [hs1_eq, cpuStep_i00]
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 4 := by
    rw [hs1_def, cpuPut_pc]; simp [cpuAdvance, hpc0]
  have hs1_mem : s1.mem = s0.mem := by rw [hs1_def, cpuPut_mem, cpuAdvance_mem]
  have hs1_placed : Placed e.base s1 :=
    ⟨hplaced.1, hplaced.2.1, fun i hi => by rw [hs1_mem]; exact hplaced.2.2 i hi⟩
  have hs1_t0 : s1.reg 5#5 = BitVec.ofNat 64 (subnetCount m a) := by
    have hval : read64Mem s0.mem (s0.reg 11#5 + 0x138#64) = BitVec.ofNat 64 (subnetCount m a) := by
      rw [hdisp_addr, show s0.mem = m from funext hadm.memory]
      exact read64Mem_eq_ofNat_u64At m _ hcnt_fit
    rw [hs1_def, cpuPut_reg]
    simp only [show ¬((5#5 : Reg) = 0) by decide, ↓reduceIte]
    exact hval
  have hs1_reg_ne : ∀ r : Reg, r ≠ 5#5 → s1.reg r = s0.reg r := by
    intro r hr
    rw [hs1_def, cpuPut_reg_ne _ _ _ _ hr]; rfl
  have hs1_a0 : s1.reg 10#5 = addr a.columnIndex := by rw [hs1_reg_ne 10#5 (by decide), ha0]
  have hs1_a2 : s1.reg 12#5 = addr a.out := by rw [hs1_reg_ne 12#5 (by decide), ha2]
  have hs1_ra : (s1.reg 1#5).toNat % 2 = 0 := by rw [hs1_reg_ne 1#5 (by decide)]; exact hra

  -- Step 1: beq t0, x0, +20
  obtain ⟨m2, hstep1, hboard2, hagree2_0⟩ :=
    step_04 e.canRead m1 s1 e.base hagree1 hboard1 hs1_placed hImgRead hs1_pc
  obtain ⟨s2, hs2_eq⟩ : ∃ s2 : CPU, s2 = cpuStep s1 i04 := ⟨_, rfl⟩
  have hagree2 : StateAgrees e.canRead m2 s2 := hs2_eq ▸ hagree2_0
  have hs2_def : s2 = { s1 with pc := if s1.reg 5#5 = 0#64 then s1.pc + 20#64 else (cpuAdvance s1 4).pc } := by
    rw [hs2_eq, cpuStep_i04]
  have hs2_mem : s2.mem = s0.mem := by rw [hs2_def]; exact hs1_mem
  have hs2_placed : Placed e.base s2 :=
    ⟨hplaced.1, hplaced.2.1, fun i hi => by rw [hs2_mem]; exact hplaced.2.2 i hi⟩
  have hs2_reg : ∀ r : Reg, s2.reg r = s1.reg r := fun r => by rw [hs2_def]; rfl
  have hcond_eq : decide (s1.reg 5#5 = 0#64) = isZero := by
    rw [hisZ, hs1_t0]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    constructor
    · intro h
      have := congrArg BitVec.toNat h
      simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (subnetCount_lt m a)] using this
    · intro hz; rw [hz]

  cases hiz : isZero
  · -- `isZero = false` (`subnetCount m a ≠ 0`)
    have hnz : subnetCount m a ≠ 0 := by
      have := hisZ; rw [hiz] at this; exact of_decide_eq_false this.symm
    have hs1_t0_f : decide (s1.reg 5#5 = 0#64) = false := by rw [hcond_eq, hiz]
    have hne0 : s1.reg 5#5 ≠ 0#64 := of_decide_eq_false hs1_t0_f
    have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 8 := by
      rw [hs2_def]; simp only [hne0, ↓reduceIte, cpuAdvance, hs1_pc, BitVec.add_assoc]
      exact congrArg (e.base + ·) (by decide)

    -- Step 2: ld t1, 0(a0)
    obtain ⟨m3, hstep2, hboard3, hagree3_0⟩ :=
      step_08 e.canRead m2 s2 e.base hagree2 hboard2 hs2_placed hImgRead
        hs2_pc (by rw [hs2_reg, hs1_a0]; exact hwinB) (by rw [hs2_reg, hs1_a0]; exact halB)
        (by rw [hs2_reg, hs1_a0]; exact hmapB)
    obtain ⟨s3, hs3_eq⟩ : ∃ s3 : CPU, s3 = cpuStep s2 i08 := ⟨_, rfl⟩
    have hagree3 : StateAgrees e.canRead m3 s3 := hs3_eq ▸ hagree3_0
    have hs3_def : s3 = cpuPut (cpuAdvance s2 4) 6#5 (read64Mem s2.mem (s2.reg 10#5)) := by
      rw [hs3_eq, cpuStep_i08]
    have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 12 := by
      rw [hs3_def, cpuPut_pc]; simp [cpuAdvance, hs2_pc, BitVec.add_assoc]
    have hs3_mem : s3.mem = s0.mem := by rw [hs3_def, cpuPut_mem, cpuAdvance_mem, hs2_mem]
    have hs3_placed : Placed e.base s3 :=
      ⟨hplaced.1, hplaced.2.1, fun i hi => by rw [hs3_mem]; exact hplaced.2.2 i hi⟩
    have hs3_t1 : s3.reg 6#5 = BitVec.ofNat 64 (u64At m a.columnIndex) := by
      rw [hs3_def, cpuPut_reg]
      simp only [show ¬((6#5 : Reg) = 0) by decide, ↓reduceIte, hs2_mem, hs2_reg, hs1_a0,
        show s0.mem = m from funext hadm.memory]
      exact read64Mem_eq_ofNat_u64At m a.columnIndex hfit_b
    have hs3_reg_ne : ∀ r : Reg, r ≠ 6#5 → s3.reg r = s2.reg r := by
      intro r hr
      rw [hs3_def, cpuPut_reg_ne _ _ _ _ hr]; rfl
    have hs3_t0 : s3.reg 5#5 = BitVec.ofNat 64 (subnetCount m a) := by
      rw [hs3_reg_ne 5#5 (by decide), hs2_reg, hs1_t0]
    have hs3_a2 : s3.reg 12#5 = addr a.out := by
      rw [hs3_reg_ne 12#5 (by decide), hs2_reg, hs1_a2]

    -- Step 3: remu t1, t1, t0
    have hs3_t0_nz : s3.reg 5#5 ≠ 0#64 := by
      rw [hs3_t0]; intro h0; apply hnz
      have := congrArg BitVec.toNat h0
      simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (subnetCount_lt m a)] using this
    obtain ⟨m4, hstep3, hboard4, hagree4_0⟩ :=
      step_0c e.canRead m3 s3 e.base hagree3 hboard3 hs3_placed hImgRead
        hs3_pc hs3_t0_nz
    obtain ⟨s4, hs4_eq⟩ : ∃ s4 : CPU, s4 = cpuStep s3 i0c := ⟨_, rfl⟩
    have hagree4 : StateAgrees e.canRead m4 s4 := hs4_eq ▸ hagree4_0
    have hs4_def : s4 = cpuPut (cpuAdvance s3 4) 6#5
        (BitVec.ofNat 64 ((s3.reg 6#5).toNat % (s3.reg 5#5).toNat)) := by
      rw [hs4_eq, cpuStep_i0c s3 hs3_t0_nz]
    have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 16 := by
      rw [hs4_def, cpuPut_pc]; simp [cpuAdvance, hs3_pc, BitVec.add_assoc]
    have hs4_mem : s4.mem = s0.mem := by rw [hs4_def, cpuPut_mem, cpuAdvance_mem, hs3_mem]
    have hs4_placed : Placed e.base s4 :=
      ⟨hplaced.1, hplaced.2.1, fun i hi => by rw [hs4_mem]; exact hplaced.2.2 i hi⟩
    have hs4_t1 : s4.reg 6#5 = BitVec.ofNat 64 (u64At m a.columnIndex % subnetCount m a) := by
      rw [hs4_def, cpuPut_reg]
      simp only [show ¬((6#5 : Reg) = 0) by decide, ↓reduceIte, hs3_t1, hs3_t0,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (ComputeSubnetForDataColumnSidecar.u64At_lt m a.columnIndex),
        Nat.mod_eq_of_lt (subnetCount_lt m a)]
    have hs4_reg_ne : ∀ r : Reg, r ≠ 6#5 → s4.reg r = s3.reg r := by
      intro r hr
      rw [hs4_def, cpuPut_reg_ne _ _ _ _ hr]; rfl
    have hs4_a2 : s4.reg 12#5 = addr a.out := by rw [hs4_reg_ne 12#5 (by decide), hs3_a2]

    -- Step 4: sd t1, 0(a2)
    obtain ⟨m5, hstep4, hboard5, hagree5_0⟩ :=
      step_10 e.canRead m4 s4 e.base hagree4 hboard4 hs4_placed hImgRead
        hs4_pc (by rw [hs4_a2]; exact hwinO) (by rw [hs4_a2]; exact halO)
    obtain ⟨s5, hs5_eq⟩ : ∃ s5 : CPU, s5 = cpuStep s4 i10 := ⟨_, rfl⟩
    have hagree5 : StateAgrees e.canRead m5 s5 := hs5_eq ▸ hagree5_0
    have hs5_def : s5 = { cpuAdvance s4 4 with mem := store64Mem s4.mem (s4.reg 12#5) (s4.reg 6#5) } := by
      rw [hs5_eq, cpuStep_i10]
    have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 20 := by
      rw [hs5_def]; simp [cpuAdvance, hs4_pc, BitVec.add_assoc]
    have hs5_mem : s5.mem = store64Mem s0.mem (addr a.out)
        (BitVec.ofNat 64 (u64At m a.columnIndex % subnetCount m a)) := by
      rw [hs5_def]; dsimp only; rw [hs4_mem, hs4_a2, hs4_t1]
    have hs5_placed : Placed e.base s5 := by
      refine ⟨hplaced.1, hplaced.2.1, fun i hi => ?_⟩
      rw [hs5_mem, store64Mem_outside s0.mem a.out _ hfit_o]
      · exact hplaced.2.2 i hi
      · intro hw
        apply hadm.dataApart _ hw
        change Within e.base.toNat e.textBytes (e.base + BitVec.ofNat 64 i)
        rw [htb]
        have hNoWrap := hplaced.1.noWrap
        unfold Within
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)]
        omega
    have hs5_reg : ∀ r : Reg, s5.reg r = s4.reg r := fun r => by rw [hs5_def]; rfl

    -- Step 5: c.li a0, 0
    obtain ⟨m6, hstep5, hboard6, hagree6_0⟩ :=
      step_14 e.canRead m5 s5 e.base hagree5 hboard5 hs5_placed hImgRead hs5_pc
    obtain ⟨s6, hs6_eq⟩ : ∃ s6 : CPU, s6 = cpuStep s5 i14 := ⟨_, rfl⟩
    have hagree6 : StateAgrees e.canRead m6 s6 := hs6_eq ▸ hagree6_0
    have hs6_def : s6 = cpuPut (cpuAdvance s5 2) 10#5 0#64 := by
      rw [hs6_eq, cpuStep_i14]
    have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 22 := by
      rw [hs6_def, cpuPut_pc]; simp [cpuAdvance, hs5_pc, BitVec.add_assoc]
    have hs6_mem : s6.mem = s5.mem := by rw [hs6_def, cpuPut_mem, cpuAdvance_mem]
    have hs6_placed : Placed e.base s6 :=
      ⟨hplaced.1, hplaced.2.1, fun i hi => by rw [hs6_mem]; exact hs5_placed.2.2 i hi⟩
    have hs6_a0 : s6.reg 10#5 = 0#64 := by
      rw [hs6_def, cpuPut_reg]
      simp only [show ¬((10#5 : Reg) = 0) by decide, ↓reduceIte]
    have hs6_reg_ne : ∀ r : Reg, r ≠ 10#5 → s6.reg r = s5.reg r := by
      intro r hr
      rw [hs6_def, cpuPut_reg_ne _ _ _ _ hr]; rfl

    have hreg_kept : ∀ r : Nat, r ∈ lp64dPreservedRegs →
        s6.reg (BitVec.ofNat 5 r) = s0.reg (BitVec.ofNat 5 r) := by
      intro r hr
      have hne10 : BitVec.ofNat 5 r ≠ 10#5 := by
        simp [lp64dPreservedRegs] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have hne6 : BitVec.ofNat 5 r ≠ 6#5 := by
        simp [lp64dPreservedRegs] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have hne5 : BitVec.ofNat 5 r ≠ 5#5 := by
        simp [lp64dPreservedRegs] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [hs6_reg_ne _ hne10, hs5_reg, hs4_reg_ne _ hne6, hs3_reg_ne _ hne6, hs2_reg,
        hs1_reg_ne _ hne5]
    have hs6_ra_eq : s6.reg 1#5 = s0.reg 1#5 := by
      rw [hs6_reg_ne 1#5 (by decide), hs5_reg, hs4_reg_ne 1#5 (by decide), hs3_reg_ne 1#5 (by decide), hs2_reg, hs1_reg_ne 1#5 (by decide)]
    have hs6_ra : (s6.reg 1#5).toNat % 2 = 0 := by rw [hs6_ra_eq]; exact hra

    -- Step 6: c.jr ra (at +0x16 = 22)
    obtain ⟨m7, hstep6, _hboard7, hagree7_0⟩ :=
      step_ret e.canRead m6 s6 e.base 22 (Or.inl rfl) hagree6 hboard6 hs6_placed hImgRead
        hs6_pc hs6_ra
    obtain ⟨fCpu, hfCpu_eq⟩ : ∃ fCpu : CPU, fCpu = cpuStep s6 i16 := ⟨_, rfl⟩
    have hagree7 : StateAgrees e.canRead m7 fCpu := hfCpu_eq ▸ hagree7_0
    have hfCpu_def : fCpu = { s6 with pc := s6.reg 1#5 } := by rw [hfCpu_eq, cpuStep_i16]
    let evs : List Contract.Event :=
      [⟨s0.pc, s0.reg 2#5, dataAccessesAt s0 i00, none⟩,
       ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 i04, none⟩,
       ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 i08, none⟩,
       ⟨s3.pc, s3.reg 2#5, dataAccessesAt s3 i0c, none⟩,
       ⟨s4.pc, s4.reg 2#5, dataAccessesAt s4 i10, none⟩,
       ⟨s5.pc, s5.reg 2#5, dataAccessesAt s5 i14, none⟩,
       ⟨s6.pc, s6.reg 2#5, dataAccessesAt s6 i16, none⟩]
    have hwalk : SailWalk e.canRead e.sail e.cpu m7 fCpu evs :=
      .step rfl hstep0 hs1_eq hagree1
        (.step rfl hstep1 hs2_eq hagree2
          (.step rfl hstep2 hs3_eq hagree3
            (.step rfl hstep3 hs4_eq hagree4
              (.step rfl hstep4 hs5_eq hagree5
                (.step rfl hstep5 hs6_eq hagree6
                  (.last rfl hstep6 hfCpu_eq hagree7))))))
    have hacc : evs.flatMap Contract.Event.accesses =
        [⟨false, addr (a.config + dataColumnSidecarSubnetCountOffset), 8⟩,
         ⟨false, addr a.columnIndex, 8⟩,
         ⟨true, addr a.out, 8⟩] := by
      have hi00_acc : dataAccessesAt s0 i00 =
          [⟨false, addr (a.config + dataColumnSidecarSubnetCountOffset), 8⟩] := by
        simp [dataAccessesAt, i00, show (0x138#12 : BitVec 12).signExtend 64 = 0x138#64 by decide,
          hdisp_addr]
      have hi08_acc : dataAccessesAt s2 i08 = [⟨false, addr a.columnIndex, 8⟩] := by
        simp [dataAccessesAt, i08, hs2_reg, hs1_a0, show (0#12 : BitVec 12).signExtend 64 = 0#64 by rfl,
          BitVec.add_zero]
      have hi10_acc : dataAccessesAt s4 i10 = [⟨true, addr a.out, 8⟩] := by
        simp [dataAccessesAt, i10, hs4_a2, show (0#12 : BitVec 12).signExtend 64 = 0#64 by rfl,
          BitVec.add_zero]
      dsimp only [evs]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [hi00_acc, hi08_acc, hi10_acc]
      simp [dataAccessesAt]
    have hcalls : Contract.calls e evs = [] := rfl
    have hstk : Contract.stackUse e evs = 0 := by
      have hsp1 : s1.reg 2#5 = s0.reg 2#5 := hs1_reg_ne 2#5 (by decide)
      have hsp2 : s2.reg 2#5 = s0.reg 2#5 := by rw [hs2_reg, hsp1]
      have hsp3 : s3.reg 2#5 = s0.reg 2#5 := by rw [hs3_reg_ne 2#5 (by decide), hsp2]
      have hsp4 : s4.reg 2#5 = s0.reg 2#5 := by rw [hs4_reg_ne 2#5 (by decide), hsp3]
      have hsp5 : s5.reg 2#5 = s0.reg 2#5 := by rw [hs5_reg, hsp4]
      have hsp6 : s6.reg 2#5 = s0.reg 2#5 := by rw [hs6_reg_ne 2#5 (by decide), hsp5]
      have hsub : e.cpu.reg 2 - e.cpu.reg 2#5 = 0#64 := BitVec.sub_self _
      simp only [Contract.stackUse, evs, hsp1, hsp2, hsp3, hsp4, hsp5, hsp6, s0, List.map_cons, List.map_nil, hsub, BitVec.toNat_ofNat, List.foldl_cons, List.foldl_nil]; rfl
    have hstatus : (fCpu.reg 10).toNat = Status.OK := by
      rw [hfCpu_def]; change (s6.reg 10#5).toNat = 0; rw [hs6_a0]; rfl
    have hf_mem : fCpu.mem = store64Mem s0.mem (addr a.out)
        (BitVec.ofNat 64 (u64At m a.columnIndex % subnetCount m a)) := by
      rw [hfCpu_def]; dsimp only; rw [hs6_mem, hs5_mem]
    refine ⟨m7, fCpu, evs, hwalk, ?_, ?_, ?_, (fun _ => hf_mem), (fun h => by cases h), ?_, ?_, ?_, ?_⟩
    · simp only [↓reduceIte]; exact hacc
    · simp only [Bool.false_eq_true, ↓reduceIte, Contract.project, hstatus, hcalls, hstk]; rfl
    · simp only [Bool.false_eq_true, ↓reduceIte]; rfl
    · intro p hnw
      rw [hf_mem, store64Mem_outside s0.mem a.out _ hfit_o p hnw]
      exact hadm.memory p
    · intro p hp
      obtain ⟨acc, hmem, hwr, hp_acc⟩ := mem_dataBytes_iff e false evs p hp
      rw [hacc] at hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl
      · right
        simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
        obtain ⟨j, hj, rfl⟩ := hp_acc
        rw [addr_add_nat (a.config + dataColumnSidecarSubnetCountOffset) j (by unfold Fits at hcnt_fit; omega)]
        dsimp only [spec, ComputeSubnetForDataColumnSidecar.spec, readable, Within, addr, Lantern.Reference.addr]
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hcnt_fit; omega)]
        omega
      · left
        simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
        obtain ⟨j, hj, rfl⟩ := hp_acc
        rw [addr_add_nat a.columnIndex j (by unfold Fits at hfit_b; omega)]
        dsimp only [spec, ComputeSubnetForDataColumnSidecar.spec, readable, Within, addr, Lantern.Reference.addr]
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit_b; omega)]
        omega
      · cases hwr
    · intro p hp
      obtain ⟨acc, hmem, hwr, hp_acc⟩ := mem_dataBytes_iff e true evs p hp
      rw [hacc] at hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl
      · cases hwr
      · cases hwr
      · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
        obtain ⟨j, hj, rfl⟩ := hp_acc
        rw [addr_add_nat a.out j (by unfold Fits at hfit_o; omega)]
        dsimp only [spec, ComputeSubnetForDataColumnSidecar.spec, writable, Within, addr, Lantern.Reference.addr]
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit_o; omega)]
        omega
    · refine ⟨?_, fun r hr => ?_⟩
      · rw [hfCpu_def]; exact hs6_ra_eq
      · rw [hfCpu_def]; exact hreg_kept r hr

  · -- `isZero = true` (`subnetCount m a = 0`)
    have hs1_t0_t : decide (s1.reg 5#5 = 0#64) = true := by rw [hcond_eq, hiz]
    have heq0 : s1.reg 5#5 = 0#64 := of_decide_eq_true hs1_t0_t
    have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 24 := by
      rw [hs2_def]; simp only [heq0, ↓reduceIte, hs1_pc, BitVec.add_assoc]
      exact congrArg (e.base + ·) (by decide)

    -- Step 2: c.li a0, 4
    obtain ⟨m3, hstep2, hboard3, hagree3_0⟩ :=
      step_18 e.canRead m2 s2 e.base hagree2 hboard2 hs2_placed hImgRead hs2_pc
    obtain ⟨s3, hs3_eq⟩ : ∃ s3 : CPU, s3 = cpuStep s2 i18 := ⟨_, rfl⟩
    have hagree3 : StateAgrees e.canRead m3 s3 := hs3_eq ▸ hagree3_0
    have hs3_def : s3 = cpuPut (cpuAdvance s2 2) 10#5 4#64 := by
      rw [hs3_eq, cpuStep_i18]
    have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 26 := by
      rw [hs3_def, cpuPut_pc]; simp [cpuAdvance, hs2_pc, BitVec.add_assoc]
    have hs3_mem : s3.mem = s0.mem := by rw [hs3_def, cpuPut_mem, cpuAdvance_mem, hs2_mem]
    have hs3_placed : Placed e.base s3 :=
      ⟨hplaced.1, hplaced.2.1, fun i hi => by rw [hs3_mem]; exact hplaced.2.2 i hi⟩
    have hs3_a0 : s3.reg 10#5 = 4#64 := by
      rw [hs3_def, cpuPut_reg]
      simp only [show ¬((10#5 : Reg) = 0) by decide, ↓reduceIte]
    have hs3_reg_ne : ∀ r : Reg, r ≠ 10#5 → s3.reg r = s2.reg r := by
      intro r hr
      rw [hs3_def, cpuPut_reg_ne _ _ _ _ hr]; rfl

    have hreg_kept : ∀ r : Nat, r ∈ lp64dPreservedRegs →
        s3.reg (BitVec.ofNat 5 r) = s0.reg (BitVec.ofNat 5 r) := by
      intro r hr
      have hne10 : BitVec.ofNat 5 r ≠ 10#5 := by
        simp [lp64dPreservedRegs] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have hne5 : BitVec.ofNat 5 r ≠ 5#5 := by
        simp [lp64dPreservedRegs] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [hs3_reg_ne _ hne10, hs2_reg, hs1_reg_ne _ hne5]
    have hs3_ra_eq : s3.reg 1#5 = s0.reg 1#5 := by
      rw [hs3_reg_ne 1#5 (by decide), hs2_reg, hs1_reg_ne 1#5 (by decide)]
    have hs3_ra : (s3.reg 1#5).toNat % 2 = 0 := by rw [hs3_ra_eq]; exact hra

    -- Step 3: c.jr ra (at +0x1a = 26)
    obtain ⟨m4, hstep3, _hboard4, hagree4_0⟩ :=
      step_ret e.canRead m3 s3 e.base 26 (Or.inr rfl) hagree3 hboard3 hs3_placed hImgRead
        hs3_pc hs3_ra
    obtain ⟨fCpu, hfCpu_eq⟩ : ∃ fCpu : CPU, fCpu = cpuStep s3 i16 := ⟨_, rfl⟩
    have hagree4 : StateAgrees e.canRead m4 fCpu := hfCpu_eq ▸ hagree4_0
    have hfCpu_def : fCpu = { s3 with pc := s3.reg 1#5 } := by rw [hfCpu_eq, cpuStep_i16]
    let evs : List Contract.Event :=
      [⟨s0.pc, s0.reg 2#5, dataAccessesAt s0 i00, none⟩,
       ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 i04, none⟩,
       ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 i18, none⟩,
       ⟨s3.pc, s3.reg 2#5, dataAccessesAt s3 i16, none⟩]
    have hwalk : SailWalk e.canRead e.sail e.cpu m4 fCpu evs :=
      .step rfl hstep0 hs1_eq hagree1
        (.step rfl hstep1 hs2_eq hagree2
          (.step rfl hstep2 hs3_eq hagree3
            (.last rfl hstep3 hfCpu_eq hagree4)))
    have hacc : evs.flatMap Contract.Event.accesses =
        [⟨false, addr (a.config + dataColumnSidecarSubnetCountOffset), 8⟩] := by
      have hi00_acc : dataAccessesAt s0 i00 =
          [⟨false, addr (a.config + dataColumnSidecarSubnetCountOffset), 8⟩] := by
        simp [dataAccessesAt, i00, show (0x138#12 : BitVec 12).signExtend 64 = 0x138#64 by decide,
          hdisp_addr]
      dsimp only [evs]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [hi00_acc]
      simp [dataAccessesAt]
    have hcalls : Contract.calls e evs = [] := rfl
    have hstk : Contract.stackUse e evs = 0 := by
      have hsp1 : s1.reg 2#5 = s0.reg 2#5 := hs1_reg_ne 2#5 (by decide)
      have hsp2 : s2.reg 2#5 = s0.reg 2#5 := by rw [hs2_reg, hsp1]
      have hsp3 : s3.reg 2#5 = s0.reg 2#5 := by rw [hs3_reg_ne 2#5 (by decide), hsp2]
      have hsub : e.cpu.reg 2 - e.cpu.reg 2#5 = 0#64 := BitVec.sub_self _
      simp only [Contract.stackUse, evs, hsp1, hsp2, hsp3, s0, List.map_cons, List.map_nil, hsub, BitVec.toNat_ofNat, List.foldl_cons, List.foldl_nil]; rfl
    have hstatus : (fCpu.reg 10).toNat = Status.INVALID_OVERFLOW := by
      rw [hfCpu_def]; change (s3.reg 10#5).toNat = 4; rw [hs3_a0]; rfl
    have hf_mem : fCpu.mem = s0.mem := by rw [hfCpu_def]; exact hs3_mem
    refine ⟨m4, fCpu, evs, hwalk, ?_, ?_, ?_, (fun h => by cases h), (fun _ => hf_mem), ?_, ?_, ?_, ?_⟩
    · simp only [Bool.true_eq_false, ↓reduceIte]; exact hacc
    · simp only [↓reduceIte, Contract.project, hstatus, hcalls, hstk]; rfl
    · simp only [↓reduceIte]; rfl
    · intro p _; rw [hf_mem]; exact hadm.memory p
    · intro p hp
      obtain ⟨acc, hmem, _hwr, hp_acc⟩ := mem_dataBytes_iff e false evs p hp
      rw [hacc, List.mem_singleton] at hmem
      subst hmem
      simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
      obtain ⟨j, hj, rfl⟩ := hp_acc
      right
      rw [addr_add_nat (a.config + dataColumnSidecarSubnetCountOffset) j (by unfold Fits at hcnt_fit; omega)]
      dsimp only [spec, ComputeSubnetForDataColumnSidecar.spec, readable, Within, addr, Lantern.Reference.addr]
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hcnt_fit; omega)]
      omega
    · intro p hp
      obtain ⟨acc, hmem, hwr, _hp_acc⟩ := mem_dataBytes_iff e true evs p hp
      rw [hacc, List.mem_singleton] at hmem
      subst hmem
      cases hwr
    · refine ⟨?_, fun r hr => ?_⟩
      · rw [hfCpu_def]; exact hs3_ra_eq
      · rw [hfCpu_def]; exact hreg_kept r hr

/-! ### Top-Level Contract Theorems -/

theorem equal : spec.Equal .riscv64 stepBound machine := by
  intro e m a hent ⟨him, hadm⟩
  have hexec_eq : e.execRun = SailWalk e.canRead := him.2.2.2.2.2.2.2
  by_cases hzc : subnetCount m a = 0
  · obtain ⟨fSail, fCpu, evs, hwalk, _hacc, hproj, hlen, _hf_nz, hf_z, hf_nw, hr_ok, hw_ok, hret⟩ :=
      eval_fn e m a true (by simp [hzc]) hent him hadm
    refine ⟨⟨⟨fSail, fCpu⟩, Contract.project e fCpu evs, evs, ?_, rfl⟩, ?_⟩
    · rw [hexec_eq]; exact hwalk
    · intro f' run' ⟨evs', hw', hproj'⟩
      rw [hexec_eq] at hw'
      obtain ⟨rfl, hcpu, rfl⟩ := SailWalk.unique hwalk hw'
      rw [hproj', ← hcpu, hproj]
      refine ⟨{
        result := by
          dsimp only [spec, ComputeSubnetForDataColumnSidecar.spec]
          rw [result_zero hzc]
          rfl
        writes := fun p hp => Or.inl (hw_ok p hp)
        reads := fun p hp => Or.inl (hr_ok p hp)
        unchanged := fun p hnw _ _ => hf_nw p hnw
        rollback := fun _ p hp => by dsimp only [spec, ComputeSubnetForDataColumnSidecar.spec] at hp
        noFailedEffects := fun _ => rfl
        calls := fun c hc => by simp at hc
        stack := by dsimp only [spec, ComputeSubnetForDataColumnSidecar.spec, stackBytes]; exact Nat.le_refl 0
        steps := by dsimp only [stepBound]; decide
        effects := rfl
      }, ?_⟩
      rcases f' with ⟨fSail', fCpu'⟩; dsimp at hcpu; subst hcpu; exact hret
  · obtain ⟨fSail, fCpu, evs, hwalk, _hacc, hproj, hlen, hf_nz, _hf_z, hf_nw, hr_ok, hw_ok, hret⟩ :=
      eval_fn e m a false (by simp [hzc]) hent him hadm
    refine ⟨⟨⟨fSail, fCpu⟩, Contract.project e fCpu evs, evs, ?_, rfl⟩, ?_⟩
    · rw [hexec_eq]; exact hwalk
    · intro f' run' ⟨evs', hw', hproj'⟩
      rw [hexec_eq] at hw'
      obtain ⟨rfl, hcpu, rfl⟩ := SailWalk.unique hwalk hw'
      rw [hproj', ← hcpu, hproj]
      refine ⟨{
        result := by
          dsimp only [spec, ComputeSubnetForDataColumnSidecar.spec]
          rw [result_nonzero hzc]
          refine ⟨rfl, Nat.lt_trans (Nat.mod_lt _ (Nat.pos_of_ne_zero hzc)) (subnetCount_lt m a), ?_⟩
          rw [hf_nz rfl, u64At_store64Mem e.cpu.mem a.out _ hent.2.2.2.2.2.2.1, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (Nat.pos_of_ne_zero hzc)) (subnetCount_lt m a))]
        writes := fun p hp => Or.inl (hw_ok p hp)
        reads := fun p hp => Or.inl (hr_ok p hp)
        unchanged := fun p hnw _ _ => hf_nw p hnw
        rollback := fun _ p hp => by dsimp only [spec, ComputeSubnetForDataColumnSidecar.spec] at hp
        noFailedEffects := fun _ => rfl
        calls := fun c hc => by simp at hc
        stack := by dsimp only [spec, ComputeSubnetForDataColumnSidecar.spec, stackBytes]; exact Nat.le_refl 0
        steps := by dsimp only [stepBound]; decide
        effects := rfl
      }, ?_⟩
      rcases f' with ⟨fSail', fCpu'⟩; dsimp at hcpu; subst hcpu; exact hret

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

private theorem subnetCount_eq_of_agree {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    (hent : spec.entry m₁ a)
    (hagree : ∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) :
    subnetCount m₁ a = subnetCount m₂ a := by
  have hfc : a.config + configSize ≤ 2 ^ 64 := hent.2.2.2.2.1
  have hoff : dataColumnSidecarSubnetCountOffset + 8 ≤ configSize := by decide
  have hcnt_fit : a.config + dataColumnSidecarSubnetCountOffset + 8 ≤ 2 ^ 64 := by omega
  have hbyteAt : ∀ i, i < 8 → byteAt m₁ (a.config + dataColumnSidecarSubnetCountOffset + i) =
      byteAt m₂ (a.config + dataColumnSidecarSubnetCountOffset + i) := by
    intro i hi
    unfold byteAt
    congr 1
    apply hagree
    · right
      dsimp only [Within, addr, Lantern.Reference.addr]
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega
    · dsimp only [spec, Spec.secret]; intro h; exact False.elim h
  exact readLE_agree m₁ m₂ (a.config + dataColumnSidecarSubnetCountOffset) 8 hbyteAt

private theorem dataBytes_eq_of_accesses (e₁ e₂ : Contract.Env) (write : Bool)
    (evs1 evs2 : List Contract.Event)
    (hacc : evs1.flatMap Contract.Event.accesses = evs2.flatMap Contract.Event.accesses)
    (hbase : e₁.base = e₂.base) (htb : e₁.textBytes = e₂.textBytes)
    (hbnd : e₁.bound = e₂.bound) (hsp : e₁.cpu.reg 2 = e₂.cpu.reg 2) :
    Contract.dataBytes e₁ write evs1 = Contract.dataBytes e₂ write evs2 := by
  have himg : ∀ p, Contract.image e₁ p ↔ Contract.image e₂ p := fun p => by
    simp only [Contract.image, hbase, htb]
  have hstk : ∀ p, Contract.stack e₁ p ↔ Contract.stack e₂ p := fun p => by
    simp only [Contract.stack, hsp, hbnd]
  unfold Contract.dataBytes
  rw [hacc]
  refine congrArg (List.filter · _) (funext fun p => ?_)
  have hs : decide (Contract.stack e₁ p) = decide (Contract.stack e₂ p) :=
    decide_eq_decide.mpr (hstk p)
  have hi : decide (Contract.image e₁ p) = decide (Contract.image e₂ p) :=
    decide_eq_decide.mpr (himg p)
  rw [hs, hi]

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hent1 hent2 ⟨him1, hadm1⟩ ⟨him2, hadm2⟩
    hpub hnonsec hex1 hex2
  rcases hex1 with ⟨evs1', hw1', rfl⟩
  rcases hex2 with ⟨evs2', hw2', rfl⟩
  have hexec1 : e₁.execRun = SailWalk e₁.canRead := him1.2.2.2.2.2.2.2
  have hexec2 : e₂.execRun = SailWalk e₂.canRead := him2.2.2.2.2.2.2.2
  rw [hexec1] at hw1'
  rw [hexec2] at hw2'
  obtain ⟨hbase, htb, _heoff, hbnd, _hpc, _hra, hsp, _harg⟩ := hpub
  have heq_cnt : subnetCount m₁ a = subnetCount m₂ a :=
    subnetCount_eq_of_agree hent1 hnonsec
  by_cases hzc : subnetCount m₁ a = 0
  · have hzc2 : subnetCount m₂ a = 0 := by rw [← heq_cnt]; exact hzc
    obtain ⟨_f1S, _f1C, evs1, hwalk1, hev1, hproj1, _⟩ :=
      eval_fn e₁ m₁ a true (by simp [hzc]) hent1 him1 hadm1
    obtain ⟨_f2S, _f2C, evs2, hwalk2, hev2, hproj2, _⟩ :=
      eval_fn e₂ m₂ a true (by simp [hzc2]) hent2 him2 hadm2
    obtain ⟨rfl, hcpu1, rfl⟩ := SailWalk.unique hwalk1 hw1'
    obtain ⟨rfl, hcpu2, rfl⟩ := SailWalk.unique hwalk2 hw2'
    have hdb : ∀ b, Contract.dataBytes e₁ b evs1 = Contract.dataBytes e₂ b evs2 := fun b =>
      dataBytes_eq_of_accesses e₁ e₂ b evs1 evs2 (hev1.trans hev2.symm) hbase htb hbnd hsp
    rw [← hcpu1, ← hcpu2, hproj1, hproj2, hdb false, hdb true]
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · have hzc2 : subnetCount m₂ a ≠ 0 := by rw [← heq_cnt]; exact hzc
    obtain ⟨_f1S, _f1C, evs1, hwalk1, hev1, hproj1, _⟩ :=
      eval_fn e₁ m₁ a false (by simp [hzc]) hent1 him1 hadm1
    obtain ⟨_f2S, _f2C, evs2, hwalk2, hev2, hproj2, _⟩ :=
      eval_fn e₂ m₂ a false (by simp [hzc2]) hent2 him2 hadm2
    obtain ⟨rfl, hcpu1, rfl⟩ := SailWalk.unique hwalk1 hw1'
    obtain ⟨rfl, hcpu2, rfl⟩ := SailWalk.unique hwalk2 hw2'
    have hdb : ∀ b, Contract.dataBytes e₁ b evs1 = Contract.dataBytes e₂ b evs2 := fun b =>
      dataBytes_eq_of_accesses e₁ e₂ b evs1 evs2 (hev1.trans hev2.symm) hbase htb hbnd hsp
    rw [← hcpu1, ← hcpu2, hproj1, hproj2, hdb false, hdb true]
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-! ### Non-Vacuity Witness -/

section Witness

private def wBase : Addr := 0x80001000#64
private def wArgs : Args := ⟨.mainnet, .fulu, 0x80020000, 0x80030000, 0x80040000⟩
private def wRa   : Addr := 0x80002000#64
private def wSp   : Addr := 0x80010000#64

private def wRefMem : Lantern.Reference.Memory := fun p =>
  if _h : 0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + 28 then
    linkedByte (p.toNat - 0x80001000)
  else 0#8

private def wRegFn : Reg → Addr
  | 1#5  => wRa
  | 2#5  => wSp
  | 10#5 => addr wArgs.columnIndex
  | 11#5 => addr wArgs.config
  | 12#5 => addr wArgs.out
  | _    => 0#64

private def wCPU : CPU := { pc := wBase, regs := wRegFn, mem := wRefMem }

private def wCanRead : Addr → Nat → Bool := fun p n =>
  n == 1 &&
  (((0x80001000 ≤ p.toNat && p.toNat < 0x80001000 + 28) ||
    (0x80020000 ≤ p.toNat && p.toNat < 0x80020000 + 8) ||
    (0x80030000 ≤ p.toNat && p.toNat < 0x80030000 + configSize)) ||
   (0x80040000 ≤ p.toNat && p.toNat < 0x80040000 + 8))

private def wCanWrite : Addr → Nat → Bool := fun p n =>
  n == 1 && (0x80040000 ≤ p.toNat && p.toNat < 0x80040000 + 8)

private def insertCode (m : Std.ExtHashMap Nat (BitVec 8)) (base : Nat) :
    Nat → Std.ExtHashMap Nat (BitVec 8)
  | 0 => m
  | n + 1 => (insertCode m base n).insert (base + n) (linkedByte n)

private def insertZeros (m : Std.ExtHashMap Nat (BitVec 8)) (base : Nat) :
    Nat → Std.ExtHashMap Nat (BitVec 8)
  | 0 => m
  | n + 1 => (insertZeros m base n).insert (base + n) 0#8

private theorem insertCode_get (m : Std.ExtHashMap Nat (BitVec 8)) (base : Nat) :
    ∀ n k, (insertCode m base n).get? k =
      if base ≤ k ∧ k < base + n then some (linkedByte (k - base)) else m.get? k
  | 0, k => by
    simp only [insertCode]
    split
    · omega
    · rfl
  | n + 1, k => by
    simp only [insertCode]
    change ((insertCode m base n).insert (base + n) (linkedByte n))[k]? = _
    rw [Std.ExtHashMap.getElem?_insert]
    change (if base + n == k then some (linkedByte n)
      else (insertCode m base n).get? k) = _
    rw [insertCode_get m base n k]
    by_cases hk : base + n = k
    · have h1 : base ≤ k ∧ k < base + (n + 1) := by omega
      have h2 : k - base = n := by omega
      simp [hk, h1, h2]
    · have hiff : (base ≤ k ∧ k < base + (n + 1)) ↔ (base ≤ k ∧ k < base + n) := by omega
      simp [hk, hiff]

private theorem insertZeros_get (m : Std.ExtHashMap Nat (BitVec 8)) (base : Nat) :
    ∀ n k, (insertZeros m base n).get? k =
      if base ≤ k ∧ k < base + n then some 0#8 else m.get? k
  | 0, k => by
    simp only [insertZeros]
    split
    · omega
    · rfl
  | n + 1, k => by
    simp only [insertZeros]
    change ((insertZeros m base n).insert (base + n) 0#8)[k]? = _
    rw [Std.ExtHashMap.getElem?_insert]
    change (if base + n == k then some 0#8 else (insertZeros m base n).get? k) = _
    rw [insertZeros_get m base n k]
    by_cases hk : base + n = k
    · have h1 : base ≤ k ∧ k < base + (n + 1) := by omega
      simp [hk, h1]
    · have hiff : (base ≤ k ∧ k < base + (n + 1)) ↔ (base ≤ k ∧ k < base + n) := by omega
      simp [hk, hiff]

private def wInitMem : Std.ExtHashMap Nat (BitVec 8) :=
  insertZeros (insertZeros (insertZeros
    (insertCode ∅ 0x80001000 28) 0x80020000 8) 0x80030000 configSize) 0x80040000 8

private theorem wInitMem_get (p : Addr) (hp : wCanRead p 1 = true) :
    wInitMem.get? p.toNat = some (wRefMem p) := by
  simp only [wInitMem, insertZeros_get, insertCode_get]
  simp only [wCanRead, beq_self_eq_true, Bool.true_and, Bool.or_eq_true,
    Bool.and_eq_true, decide_eq_true_eq] at hp
  rcases hp with ((hCode | hB) | hC) | hO
  · have hRef : wRefMem p = linkedByte (p.toNat - 0x80001000) := by
      have hR : 0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + 28 := ⟨hCode.1, hCode.2⟩
      dsimp only [wRefMem]; simp [hR]
    rw [hRef]
    have hc : 0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + 28 := ⟨hCode.1, hCode.2⟩
    have hb : ¬(0x80020000 ≤ p.toNat ∧ p.toNat < 0x80020000 + 8) := by omega
    have hcf : ¬(0x80030000 ≤ p.toNat ∧ p.toNat < 0x80030000 + configSize) := by
      dsimp [configSize]; omega
    have ho : ¬(0x80040000 ≤ p.toNat ∧ p.toNat < 0x80040000 + 8) := by omega
    simp only [hc.1, hc.2, hb, hcf, ho, and_self, ↓reduceIte]
  · have hRef : wRefMem p = 0#8 := by
      have hNR : ¬(0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + 28) := by omega
      dsimp only [wRefMem]; simp [hNR]
    rw [hRef]
    have hb : 0x80020000 ≤ p.toNat ∧ p.toNat < 0x80020000 + 8 := ⟨hB.1, hB.2⟩
    have hcf : ¬(0x80030000 ≤ p.toNat ∧ p.toNat < 0x80030000 + configSize) := by
      dsimp [configSize]; omega
    have ho : ¬(0x80040000 ≤ p.toNat ∧ p.toNat < 0x80040000 + 8) := by omega
    simp only [hb.1, hb.2, hcf, ho, and_self, ↓reduceIte]
  · have hRef : wRefMem p = 0#8 := by
      have hNR : ¬(0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + 28) := by omega
      dsimp only [wRefMem]; simp [hNR]
    rw [hRef]
    have hcf : 0x80030000 ≤ p.toNat ∧ p.toNat < 0x80030000 + configSize := ⟨hC.1, hC.2⟩
    have ho : ¬(0x80040000 ≤ p.toNat ∧ p.toNat < 0x80040000 + 8) := by
      dsimp [configSize] at hC; omega
    simp only [hcf.1, hcf.2, ho, and_self, ↓reduceIte]
  · have hRef : wRefMem p = 0#8 := by
      have hNR : ¬(0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + 28) := by omega
      dsimp only [wRefMem]; simp [hNR]
    rw [hRef]
    have ho : 0x80040000 ≤ p.toNat ∧ p.toNat < 0x80040000 + 8 := ⟨hO.1, hO.2⟩
    simp only [ho.1, ho.2, and_self, ↓reduceIte]

private def wSail : SailMachine := scalarStateInit wCPU.pc wCPU.reg wInitMem

private def wEnv : Env :=
  { sail := wSail
    cpu := wCPU
    base := wBase
    textBytes := 28
    entryOffset := 0
    bound := 0
    calleeName := fun _ => ""
    view := StateAgrees wCanRead wSail wCPU
    board := Board wBase wSail
    placed := Placed wBase wCPU
    imageRead := ∀ p, Within wBase.toNat 28 p → wCanRead p 1 = true
    canRead := wCanRead
    canWrite := wCanWrite
    execRun := SailWalk wCanRead }

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  have hBoardW : Board wBase wSail := scalarStateInit_board wCPU.pc wCPU.reg wInitMem
  have hRegsW : RegistersAgree wSail wCPU := scalarStateInit_regsAgree wCPU wInitMem
  have hRamW : RAMAgrees wCanRead wRefMem wSail := fun p hp => wInitMem_get p hp
  have hViewW : StateAgrees wCanRead wSail wCPU := ⟨hRegsW, hRamW⟩
  have hPlacedW : Placed wBase wCPU := by
    refine ⟨⟨by decide, by decide⟩, by decide, fun i hi => ?_⟩
    have hBaseN : (wBase + BitVec.ofNat 64 i).toNat = 0x80001000 + i := by
      have hb : wBase.toNat = 0x80001000 := by decide
      rw [BitVec.toNat_add, hb, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
    dsimp only [wCPU, wRefMem]
    have hRange : 0x80001000 ≤ 0x80001000 + i ∧ 0x80001000 + i < 0x80001000 + 28 := by omega
    simp only [hBaseN, hRange, and_self, ↓reduceDIte, Nat.add_sub_cancel_left]
  have hImgReadW : ∀ p, Within wBase.toNat 28 p → wCanRead p 1 = true := by
    intro p hp
    unfold Within at hp
    have hwb : wBase.toNat = 0x80001000 := by decide
    rw [hwb] at hp
    simp only [wCanRead, beq_self_eq_true, Bool.true_and, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq]
    exact Or.inl (Or.inl (Or.inl ⟨hp.1, hp.2⟩))
  have hHasImW : HasImage wEnv :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun p hp => by
      simp only [wEnv, wCanRead, beq_self_eq_true, Bool.true_and, Bool.or_eq_true,
        Bool.and_eq_true, decide_eq_true_eq] at hp
      rcases hp with ((h | h) | h) | h <;> exact ⟨by omega, by dsimp [configSize] at *; omega⟩, rfl⟩
  refine ⟨wEnv, wRefMem, wArgs, ?_, ⟨hHasImW, ?_⟩⟩
  · refine ⟨Or.inl rfl, by decide, by unfold Fits; simp [wArgs], by decide,
      by unfold Fits configSize; simp [wArgs], by decide, by unfold Fits; simp [wArgs],
      by unfold Apart; dsimp [wArgs]; omega, by unfold Apart configSize; dsimp [wArgs]; omega⟩
  · refine ⟨hBoardW, hViewW, hPlacedW, hImgReadW, fun _ => rfl, rfl, by decide, ?_, ?_,
      by decide, rfl, ⟨by decide, by decide⟩, by decide, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi
      simp only [argsList, ComputeSubnetForDataColumnSidecar.argsList, List.length_cons, List.length_nil] at hi
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
        simp [wEnv, wCPU, CPU.reg, wRegFn, argsList, ComputeSubnetForDataColumnSidecar.argsList, wArgs]
    · intro x hx
      simp only [argsList, ComputeSubnetForDataColumnSidecar.argsList, wArgs, List.mem_cons,
        List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> decide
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
      rcases hp with hb | hc
      · exact Or.inl (Or.inl (Or.inr hb))
      · exact Or.inl (Or.inr hc)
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

end Lantern.Proofs.RISCV64.lantern_compute_subnet_for_data_column_sidecar

namespace Lantern.RISCV64.lantern_compute_subnet_for_data_column_sidecar

abbrev machine : Lantern.Contract.Machine Lantern.Reference.ComputeSubnetForDataColumnSidecar.Args :=
  Lantern.Proofs.RISCV64.lantern_compute_subnet_for_data_column_sidecar.machine

abbrev stepBound : Lantern.Reference.Memory → Lantern.Reference.ComputeSubnetForDataColumnSidecar.Args → Nat :=
  Lantern.Proofs.RISCV64.lantern_compute_subnet_for_data_column_sidecar.stepBound

theorem equal :
    Lantern.Reference.ComputeSubnetForDataColumnSidecar.spec.Equal .riscv64 stepBound machine :=
  Lantern.Proofs.RISCV64.lantern_compute_subnet_for_data_column_sidecar.equal

theorem publicTrace :
    Lantern.Reference.ComputeSubnetForDataColumnSidecar.spec.PublicTrace machine :=
  Lantern.Proofs.RISCV64.lantern_compute_subnet_for_data_column_sidecar.publicTrace

theorem nonVacuity :
    ∃ e m a, Lantern.Reference.ComputeSubnetForDataColumnSidecar.spec.entry m a ∧
      machine.admissible e m a :=
  Lantern.Proofs.RISCV64.lantern_compute_subnet_for_data_column_sidecar.nonVacuity

end Lantern.RISCV64.lantern_compute_subnet_for_data_column_sidecar

end
