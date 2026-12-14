import LanternProofs.RISCV64.lantern_zero_deltas.Linked

namespace Lantern.Proofs.RISCV64.lantern_zero_deltas

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64
open Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxRecDepth 100000
set_option maxHeartbeats 4500000
set_option linter.unusedSimpArgs false

abbrev half (hi : BitVec 20) (lo : BitVec 12) (i : Nat) : BitVec 16 :=
  BitVec.append (linkedByte hi lo (i+1)).toBitVec (linkedByte hi lo i).toBitVec

abbrev word (hi : BitVec 20) (lo : BitVec 12) (i : Nat) : BitVec 32 :=
  BitVec.append (half hi lo (i+2)) (half hi lo i)

abbrev csave (off : BitVec 6) (reg : BitVec 5) : instruction :=
  .Make_instruction_C (.C_SDSP (off, .Regidx reg))
abbrev crestore (off : BitVec 6) (reg : BitVec 5) : instruction :=
  .Make_instruction_C (.C_LDSP (off, .Regidx reg))
abbrev cload (off : BitVec 5) (rbase dst : BitVec 3) : instruction :=
  .Make_instruction_C (.C_LD (off, .Cregidx rbase, .Cregidx dst))
abbrev cstore (off : BitVec 5) (rbase src : BitVec 3) : instruction :=
  .Make_instruction_C (.C_SD (off, .Cregidx rbase, .Cregidx src))
abbrev cimm (imm : BitVec 6) (dst : BitVec 5) : instruction :=
  .Make_instruction_C (.C_LI (imm, .Regidx dst))
abbrev caddi (imm : BitVec 6) (dst : BitVec 5) : instruction :=
  .Make_instruction_C (.C_ADDI (imm, .Regidx dst))
abbrev cshift (imm : BitVec 6) (dst : BitVec 5) : instruction :=
  .Make_instruction_C (.C_SLLI (imm, .Regidx dst))
abbrev cmove (dst src : BitVec 5) : instruction :=
  .Make_instruction_C (.C_MV (.Regidx dst, .Regidx src))
abbrev cjump (off : BitVec 11) : instruction := .Make_instruction_C (.C_J off)
abbrev compare (off : BitVec 13) (lhs rhs : BitVec 5) : instruction :=
  .Make_instruction_B (.BTYPE (off, .Regidx rhs, .Regidx lhs, .BLTU))
abbrev wideAdd (imm : BitVec 12) (src dst : BitVec 5) : instruction :=
  .Make_instruction_I (.ITYPE (imm, .Regidx src, .Regidx dst, .ADDI))
abbrev ret : instruction := .Make_instruction_C (.C_JR (.Regidx 1#5))

def shortInstructions : List (Nat × BitVec 16 × instruction) :=
  [(0x00, 0x1141, caddi 0x30 2),
    (0x02, 0xe406, csave 1 1),
    (0x04, 0x6110, cload 0 2 4),
    (0x06, 0x4685, cimm 1 13),
    (0x08, 0x16a2, cshift 40 13),
    (0x16, 0x619c, cload 0 3 7),
    (0x1c, 0x4761, cimm 24 14),
    (0x1e, 0xe598, cstore 1 3 6),
    (0x20, 0xe990, cstore 2 3 4),
    (0x22, 0xe036, csave 0 13),
    (0x24, 0x850a, cmove 10 2),
    (0x26, 0x05e1, caddi 24 11),
    (0x30, 0xa029, cjump 5),
    (0x36, 0xa011, cjump 2),
    (0x38, 0x4505, cimm 1 10),
    (0x3a, 0x60a2, crestore 1 1),
    (0x3c, 0x0141, caddi 16 2),
    (0x3e, 0x8082, ret)]

def wideInstructions : List (Nat × BitVec 32 × instruction) :=
  [(0x0a, 0x02c6e463, compare 40 13 12),
   (0x0e, 0x00361693, .Make_instruction_S (.SHIFTIOP (3#6, .Regidx 12#5, .Regidx 13#5, .SLLI))),
   (0x12, 0x01868713, wideAdd 24 13 14),
   (0x18, 0x02e7e063, compare 32 15 14),
   (0x32, 0x04600513, wideAdd 70 0 10)]

theorem shortEncoding (hi : BitVec 20) (lo : BitVec 12) (entry : Nat × BitVec 16 × instruction)
    (h : entry ∈ shortInstructions) : half hi lo entry.1 = entry.2.1 := by
  simp only [shortInstructions, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    subst entry <;> simp (config := {decide := true}) [word, half, linkedByte] <;> rfl

theorem wideEncoding (hi : BitVec 20) (lo : BitVec 12) (entry : Nat × BitVec 32 × instruction)
    (h : entry ∈ wideInstructions) : word hi lo entry.1 = entry.2.1 := by
  simp only [wideInstructions, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h <;> subst entry <;> simp (config := {decide := true}) [word, half, linkedByte] <;> rfl

private theorem wordByte_bits (w : BitVec 32) (i : Nat) :
    (wordByte w i).toBitVec = w.extractLsb' (8 * i) 8 := rfl

private theorem wordByteAppend (w : BitVec 32) :
    BitVec.append (BitVec.append (wordByte w 3).toBitVec (wordByte w 2).toBitVec)
      (BitVec.append (wordByte w 1).toBitVec (wordByte w 0).toBitVec) = w := by
  simp only [wordByte_bits]
  change BitVec.append (BitVec.append (w.extractLsb' 24 8) (w.extractLsb' 16 8))
    (BitVec.append (w.extractLsb' 8 8) (w.extractLsb' 0 8)) = w
  have h0 : BitVec.append (w.extractLsb' 24 8) (w.extractLsb' 16 8) = w.extractLsb' 16 16 :=
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide)
  have h1 : BitVec.append (w.extractLsb' 8 8) (w.extractLsb' 0 8) = w.extractLsb' 0 16 :=
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide)
  have h2 : BitVec.append (w.extractLsb' 16 16) (w.extractLsb' 0 16) = w :=
    (BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide)).trans BitVec.extractLsb'_eq_self
  rw [h0, h1, h2]

theorem auipcEncoding (hi : BitVec 20) (lo : BitVec 12) :
    word hi lo 40 = auipc hi :=
  wordByteAppend _

theorem jalrEncoding (hi : BitVec 20) (lo : BitVec 12) :
    word hi lo 44 = jalr lo :=
  wordByteAppend _

private theorem regidx_bne (a b : BitVec 5) :
    (regidx.Regidx a != regidx.Regidx b) = (a != b) := rfl

theorem compressedDecoded (m : SailMachine) (b : BareMachine m) (entry : Nat × BitVec 16 × instruction)
    (he : entry ∈ shortInstructions) :
    (ext_decode_compressed entry.2.1).run m = .ok entry.2.2 m := by
  simp only [shortInstructions, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst entry
  all_goals
    unfold ext_decode_compressed encdec_compressed_backwards
    simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, zreg, sp, bne_regidx, regidx_bne,
      encdec_creg_backwards, Sail.BitVec.extractLsb, BitVec.extractLsb, Functions.xlen,
      run_zca_ok m b, zero_extend, Sail.BitVec.zeroExtend]

theorem wideDecoded (m : SailMachine) (b : BareMachine m) (entry : Nat × BitVec 32 × instruction)
    (he : entry ∈ wideInstructions) :
    (ext_decode entry.2.1).run m = .ok entry.2.2 m := by
  simp only [wideInstructions, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with h | h | h | h | h <;> subst entry
  all_goals
    unfold ext_decode encdec_backwards
    simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
      run_zicfilp_off m b, encdec_bop_backwards, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
    rfl

abbrev auipcInst (hi : BitVec 20) : instruction :=
  .Make_instruction_U (.UTYPE (hi, .Regidx 1#5, .AUIPC))

abbrev jalrInst (lo : BitVec 12) : instruction :=
  .Make_instruction_J (.JALR (lo, .Regidx 1#5, .Regidx 1#5))

private theorem auipc_extract_31_12 (hi : BitVec 20) :
    Sail.BitVec.extractLsb (auipc hi) 31 12 = hi :=
  BitVec.extractLsb'_append_eq_left

private theorem jalr_extract_31_20 (lo : BitVec 12) :
    Sail.BitVec.extractLsb (jalr lo) 31 20 = lo :=
  BitVec.extractLsb'_append_eq_left

private theorem auipcLow (hi : BitVec 20) (top low : Nat) (h : low + (top - low + 1) ≤ 12) :
    Sail.BitVec.extractLsb (auipc hi) top low =
      (151#12).extractLsb' low (top - low + 1) :=
  BitVec.extractLsb'_append_eq_of_add_le h

private theorem jalrLow (lo : BitVec 12) (top low : Nat) (h : low + (top - low + 1) ≤ 20) :
    Sail.BitVec.extractLsb (jalr lo) top low =
      (32999#20).extractLsb' low (top - low + 1) :=
  BitVec.extractLsb'_append_eq_of_add_le h

private theorem differentBit {w : Nat} (x y : BitVec w) (i : Nat)
    (h : x.getLsbD i ≠ y.getLsbD i) : (x == y) = false := by
  apply Bool.eq_false_iff.mpr
  intro he
  exact h (congrArg (fun b => b.getLsbD i) (beq_iff_eq.mp he))

theorem auipcDecoded (m : SailMachine) (b : BareMachine m) (hi : BitVec 20) :
    (ext_decode (auipc hi)).run m = .ok (auipcInst hi) m := by
  have h15 : (Sail.BitVec.extractLsb (auipc hi) 14 0 == 24595#15) = false := by
    apply differentBit _ _ 2
    simp only [Sail.BitVec.extractLsb, BitVec.extractLsb, BitVec.getLsbD_extractLsb',
      auipc, BitVec.getLsbD_append, ite_eq_left (show 0 + 2 < 12 by decide)]
    change true ≠ false
    decide
  have h20 : (Sail.BitVec.extractLsb (auipc hi) 19 0 == 0x00033#20) = false := by
    apply differentBit _ _ 2
    simp only [Sail.BitVec.extractLsb, BitVec.extractLsb, BitVec.getLsbD_extractLsb',
      auipc, BitVec.getLsbD_append, ite_eq_left (show 0 + 2 < 12 by decide)]
    change true ≠ false
    decide
  have h32 : (auipc hi == 0x0100000F#32) = false := by
    apply differentBit _ _ 4
    simp only [auipc, BitVec.getLsbD_append, ite_eq_left (show 4 < 12 by decide)]
    change true ≠ false
    decide
  have h12 : (Sail.BitVec.extractLsb (auipc hi) 11 0 == 0x017#12) = false := by
    rw [auipcLow hi 11 0 (by decide)]
    rfl
  have hreg : Sail.BitVec.extractLsb (auipc hi) 11 7 = 1#5 := auipcLow hi 11 7 (by decide)
  have hop : Sail.BitVec.extractLsb (auipc hi) 6 0 = 23#7 := auipcLow hi 6 0 (by decide)
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_pause_ok,
    run_zicfilp_off m b, run_encdec_reg_ok, h15, h20, h32, h12, hreg, hop, auipc_extract_31_12,
    Bool.and_false, ite_false, ite_true,
    show ∀ st, (encdec_uop_backwards 23#7).run st = .ok .AUIPC st from fun _ => rfl]

theorem jalrDecoded (m : SailMachine) (b : BareMachine m) (lo : BitVec 12) :
    (ext_decode (jalr lo)).run m = .ok (jalrInst lo) m := by
  have h15 : (Sail.BitVec.extractLsb (jalr lo) 14 0 == 24595#15) = false := by
    rw [jalrLow lo 14 0 (by decide)]
    rfl
  have h20 : (Sail.BitVec.extractLsb (jalr lo) 19 0 == 0x00033#20) = false := by
    rw [jalrLow lo 19 0 (by decide)]
    rfl
  have h32 : (jalr lo == 0x0100000F#32) = false := by
    apply differentBit _ _ 3
    simp only [jalr, BitVec.getLsbD_append, ite_eq_left (show 3 < 20 by decide)]
    change false ≠ true
    decide
  have h12 : (Sail.BitVec.extractLsb (jalr lo) 11 0 == 0x017#12) = false := by
    rw [jalrLow lo 11 0 (by decide)]
    rfl
  have hrs : Sail.BitVec.extractLsb (jalr lo) 19 15 = 1#5 := jalrLow lo 19 15 (by decide)
  have hf : Sail.BitVec.extractLsb (jalr lo) 14 12 = 0#3 := jalrLow lo 14 12 (by decide)
  have hrd : Sail.BitVec.extractLsb (jalr lo) 11 7 = 1#5 := jalrLow lo 11 7 (by decide)
  have hop : Sail.BitVec.extractLsb (jalr lo) 6 0 = 103#7 := jalrLow lo 6 0 (by decide)
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_pause_ok,
    run_zicfilp_off m b, run_encdec_reg_ok, h15, h20, h32, h12, hrs, hf, hrd, hop, jalr_extract_31_20,
    Bool.and_false, ite_false, ite_true]

end Lantern.Proofs.RISCV64.lantern_zero_deltas
