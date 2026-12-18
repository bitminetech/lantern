import LanternProofs.RISCV64.StateCacheInit.Program
noncomputable section
namespace Lantern.Proofs.RISCV64.StateCacheInit

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.StateCacheInit
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 2600000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)

open lantern_zero_deltas (csave crestore cimm cmove caddi wideAdd ret auipcInst jalrInst)
variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n : Nat}
  {m b : Lantern.Reference.Memory} {a : Args}
abbrev tablePC (hi : BitVec 20) : instruction :=
  .Make_instruction_U (.UTYPE (hi,.Regidx 11,.AUIPC))

theorem pack (w : BitVec 32) :
    Eq (α:=BitVec 32) (((w.extractLsb' 24 8 ++ w.extractLsb' 16 8) ++ w.extractLsb' 8 8) ++ w.extractLsb' 0 8) w := by
  bv_normalize

theorem word8 (d : Reloc) : word d 8 = upper d.hi := pack (upper d.hi)
theorem word12 (d : Reloc) : word d 12 = lower d.lo := pack (lower d.lo)
theorem wide8 (d : Reloc) : isRVC (half d 8) = false := by
  change isRVC (((upper d.hi).extractLsb' 8 8) ++ ((upper d.hi).extractLsb' 0 8)) = false
  unfold isRVC
  rw [show Sail.BitVec.extractLsb _ 1 0 = 3#2 by
    unfold Sail.BitVec.extractLsb BitVec.extractLsb upper;bv_normalize]
  rfl
theorem wide12 (d : Reloc) : isRVC (half d 12) = false := by
  change isRVC (((lower d.lo).extractLsb' 8 8) ++ ((lower d.lo).extractLsb' 0 8)) = false
  unfold isRVC
  rw [show Sail.BitVec.extractLsb _ 1 0 = 3#2 by
    unfold Sail.BitVec.extractLsb BitVec.extractLsb lower;bv_normalize]
  rfl

theorem word58 (d : Reloc) : word d 58 = upper d.hi2 := pack (upper d.hi2)
theorem word62 (d : Reloc) : word d 62 = lower d.lo2 := pack (lower d.lo2)
theorem wide58 (d : Reloc) : isRVC (half d 58) = false := by
  change isRVC (((upper d.hi2).extractLsb' 8 8) ++ ((upper d.hi2).extractLsb' 0 8)) = false
  unfold isRVC
  rw [show Sail.BitVec.extractLsb _ 1 0 = 3#2 by
    unfold Sail.BitVec.extractLsb BitVec.extractLsb upper;bv_normalize]
  rfl
theorem wide62 (d : Reloc) : isRVC (half d 62) = false := by
  change isRVC (((lower d.lo2).extractLsb' 8 8) ++ ((lower d.lo2).extractLsb' 0 8)) = false
  unfold isRVC
  rw [show Sail.BitVec.extractLsb _ 1 0 = 3#2 by
    unfold Sail.BitVec.extractLsb BitVec.extractLsb lower;bv_normalize]
  rfl

private theorem upper_extract_31_12 (hi : BitVec 20) :
    Sail.BitVec.extractLsb (upper hi) 31 12 = hi :=
  BitVec.extractLsb'_append_eq_left

private theorem lower_extract_31_20 (lo : BitVec 12) :
    Sail.BitVec.extractLsb (lower lo) 31 20 = lo :=
  BitVec.extractLsb'_append_eq_left

private theorem upperLow (hi : BitVec 20) (top low : Nat) (h : low + (top - low + 1) ≤ 12) :
    Sail.BitVec.extractLsb (upper hi) top low =
      (0x597#12).extractLsb' low (top - low + 1) :=
  BitVec.extractLsb'_append_eq_of_add_le h

private theorem lowerLow (lo : BitVec 12) (top low : Nat) (h : low + (top - low + 1) ≤ 20) :
    Sail.BitVec.extractLsb (lower lo) top low =
      (0x58593#20).extractLsb' low (top - low + 1) :=
  BitVec.extractLsb'_append_eq_of_add_le h

private theorem differentBit {w : Nat} (x y : BitVec w) (i : Nat)
    (h : x.getLsbD i ≠ y.getLsbD i) : (x == y) = false := by
  apply Bool.eq_false_iff.mpr
  intro he
  exact h (congrArg (fun b => b.getLsbD i) (beq_iff_eq.mp he))

theorem upperDecoded (m : SailMachine) (b : BareMachine m) (hi : BitVec 20) :
    (ext_decode (upper hi)).run m = .ok (tablePC hi) m := by
  have h15 : (Sail.BitVec.extractLsb (upper hi) 14 0 == 24595#15) = false := by
    apply differentBit _ _ 2
    simp only [Sail.BitVec.extractLsb, BitVec.extractLsb, BitVec.getLsbD_extractLsb',
      upper, BitVec.getLsbD_append, ite_eq_left (show 0 + 2 < 12 by decide)]
    change true ≠ false
    decide
  have h20 : (Sail.BitVec.extractLsb (upper hi) 19 0 == 0x00033#20) = false := by
    apply differentBit _ _ 2
    simp only [Sail.BitVec.extractLsb, BitVec.extractLsb, BitVec.getLsbD_extractLsb',
      upper, BitVec.getLsbD_append, ite_eq_left (show 0 + 2 < 12 by decide)]
    change true ≠ false
    decide
  have h32 : (upper hi == 0x0100000F#32) = false := by
    apply differentBit _ _ 4
    simp only [upper, BitVec.getLsbD_append, ite_eq_left (show 4 < 12 by decide)]
    change true ≠ false
    decide
  have h12 : (Sail.BitVec.extractLsb (upper hi) 11 0 == 0x017#12) = false := by
    rw [upperLow hi 11 0 (by decide)]
    rfl
  have hreg : Sail.BitVec.extractLsb (upper hi) 11 7 = 11#5 := upperLow hi 11 7 (by decide)
  have hop : Sail.BitVec.extractLsb (upper hi) 6 0 = 23#7 := upperLow hi 6 0 (by decide)
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_pause_ok,
    run_zicfilp_off m b, run_encdec_reg_ok, h15, h20, h32, h12, hreg, hop, upper_extract_31_12,
    Bool.and_false, ite_false, ite_true,
    show ∀ st, (encdec_uop_backwards 23#7).run st = .ok .AUIPC st from fun _ => rfl]
  rfl

theorem lowerDecoded (m : SailMachine) (b : BareMachine m) (lo : BitVec 12) :
    (ext_decode (lower lo)).run m = .ok (wideAdd lo 11 11) m := by
  have h15 : (Sail.BitVec.extractLsb (lower lo) 14 0 == 24595#15) = false := by
    rw [lowerLow lo 14 0 (by decide)]
    rfl
  have h20 : (Sail.BitVec.extractLsb (lower lo) 19 0 == 0x00033#20) = false := by
    rw [lowerLow lo 19 0 (by decide)]
    rfl
  have h32 : (lower lo == 0x0100000F#32) = false := by
    apply differentBit _ _ 3
    simp only [lower, BitVec.getLsbD_append, ite_eq_left (show 3 < 20 by decide)]
    change false ≠ true
    decide
  have h12 : (Sail.BitVec.extractLsb (lower lo) 11 0 == 0x017#12) = false := by
    rw [lowerLow lo 11 0 (by decide)]
    rfl
  have hrs : Sail.BitVec.extractLsb (lower lo) 19 15 = 11#5 := lowerLow lo 19 15 (by decide)
  have hf : Sail.BitVec.extractLsb (lower lo) 14 12 = 0#3 := lowerLow lo 14 12 (by decide)
  have hrd : Sail.BitVec.extractLsb (lower lo) 11 7 = 11#5 := lowerLow lo 11 7 (by decide)
  have hop : Sail.BitVec.extractLsb (lower lo) 6 0 = 19#7 := lowerLow lo 6 0 (by decide)
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_pause_ok,
    run_zicfilp_off m b, run_encdec_reg_ok, h15, h20, h32, h12, hrs, hf, hrd, hop, lower_extract_31_20,
    Bool.and_false, ite_false, ite_true, encdec_reg_backwards_matches,encdec_iop_backwards,
    show (19#7 == 99#7) = false by decide] <;> rfl

theorem decode8 (d : Reloc) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 d m 8 (tablePC d.hi) := by
  rw [Dec32,word8];exact upperDecoded m b.bare _
theorem decode12 (d : Reloc) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 d m 12 (wideAdd d.lo 11 11) := by
  rw [Dec32,word12];exact lowerDecoded m b.bare _
theorem decode58 (d : Reloc) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 d m 58 (tablePC d.hi2) := by
  rw [Dec32,word58];exact upperDecoded m b.bare _
theorem decode62 (d : Reloc) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 d m 62 (wideAdd d.lo2 11 11) := by
  rw [Dec32,word62];exact lowerDecoded m b.bare _
theorem decode20 (d : Reloc) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 d m 20 (auipcInst 0) := by
  have h : word d 20 = lantern_zero_deltas.auipc 0 := by
    simp (config := {decide := true}) [word,wordAt,linkedByte,bodySize] <;> decide
  rw [Dec32,h];exact lantern_zero_deltas.auipcDecoded m b.bare 0
theorem decode24 (d : Reloc) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 d m 24 (jalrInst (-308)) := by
  have h : word d 24 = lantern_zero_deltas.jalr (-308) := by
    simp (config := {decide := true}) [word,wordAt,linkedByte,bodySize] <;> decide
  rw [Dec32,h];exact lantern_zero_deltas.jalrDecoded m b.bare (-308)

theorem decode68 (d : Reloc) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 d m 68 (auipcInst 0) := by
  have h : word d 68 = lantern_zero_deltas.auipc 0 := by
    simp (config := {decide := true}) [word,wordAt,linkedByte,bodySize] <;> decide
  rw [Dec32,h];exact lantern_zero_deltas.auipcDecoded m b.bare 0
theorem decode72 (d : Reloc) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 d m 72 (jalrInst (-356)) := by
  have h : word d 72 = lantern_zero_deltas.jalr (-356) := by
    simp (config := {decide := true}) [word,wordAt,linkedByte,bodySize] <;> decide
  rw [Dec32,h];exact lantern_zero_deltas.jalrDecoded m b.bare (-356)

end Lantern.Proofs.RISCV64.StateCacheInit
