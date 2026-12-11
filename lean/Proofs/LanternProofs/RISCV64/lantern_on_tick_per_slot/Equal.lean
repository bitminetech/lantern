import LanternReference.OnTickPerSlot
import LanternModels.RISCV64
import LanternModels.RISCV64.lantern_on_tick_per_slotImage
import LanternProofs.RISCV64.Contract
import LanternProofs.RISCV64.Helpers
import LanternProofs.RISCV64.SailDataHelpers
import LanternProofs.RISCV64.lantern_update_checkpoints.Equal

/-!
RISC-V (`RV64GC`, LP64D) formal verification (`equal`, `publicTrace`, `nonVacuity`) for
`lantern_on_tick_per_slot` (`fork` object, 82 bytes, presets `mainnet` and `minimal`,
all 8 forks `phase0`..`gloas`, `linux`), composing `Lantern.RISCV64.lantern_update_checkpoints.equal`
across the tail jump `c.j lantern_update_checkpoints` at `+0x4e`.
-/
noncomputable section

namespace Lantern.RISCV64.lantern_on_tick_per_slot

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models
open Lantern.Models.RISCV64
open Lantern.Models.RISCV64.lantern_on_tick_per_slot
open Lantern.Reference
open Lantern.Reference.OnTickPerSlot
open Lantern.Contract
open Lantern.Proofs.RISCV64
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.SailData.Mem

private abbrev Preset := Lantern.Models.Preset
private abbrev ucTextBytes := Lantern.RISCV64.lantern_update_checkpoints.textBytes
private abbrev ucFetchTextBytes := Lantern.RISCV64.lantern_update_checkpoints.fetchTextBytes
private abbrev ucLinkedByte := Lantern.RISCV64.lantern_update_checkpoints.linkedByte
private abbrev ucWalk := Lantern.RISCV64.lantern_update_checkpoints.SailWalk

abbrev spec := Lantern.Reference.OnTickPerSlot.spec

abbrev argsList := Lantern.Reference.OnTickPerSlot.argsList

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 52

def textBytes : Nat := 82

def fetchTextBytes : Nat := 84

def presetBytes : Preset → ByteArray
  | .mainnet => bytes0
  | .minimal => bytes1

private theorem presetBytes_size (p : Preset) : (presetBytes p).size = 82 := by
  cases p <;> decide

private theorem relocations0_eq :
    relocations0 =
      [⟨0x6, ".local+0x50", "R_RISCV_BRANCH"⟩,
       ⟨0x1e, ".local+0x50", "R_RISCV_BRANCH"⟩,
       ⟨0x2e, ".local+0x50", "R_RISCV_BRANCH"⟩,
       ⟨0x44, ".local+0x50", "R_RISCV_RVC_JUMP"⟩,
       ⟨0x4e, "lantern_update_checkpoints", "R_RISCV_RVC_BRANCH"⟩] := by decide

private theorem relocations1_eq :
    relocations1 = relocations0 := by decide

/-! ### Relocation Encoding & Symbolic `C_J` Decode -/

def cjWord (imm11 : BitVec 11) : BitVec 16 :=
  ((((((((((0b101#3 : BitVec 3).append
    (imm11.extractLsb' 10 1)).append
    (imm11.extractLsb' 3 1)).append
    (imm11.extractLsb' 7 2)).append
    (imm11.extractLsb' 9 1)).append
    (imm11.extractLsb' 5 1)).append
    (imm11.extractLsb' 6 1)).append
    (imm11.extractLsb' 0 3)).append
    (imm11.extractLsb' 4 1)).append
    (0b01#2 : BitVec 2))

private theorem getLsbD_bvAppend {n m : Nat} (x : BitVec n) (y : BitVec m) (k : Nat) :
    (x.append y).getLsbD k = if k < m then y.getLsbD k else x.getLsbD (k - m) :=
  BitVec.getLsbD_append

private theorem cjWord_getLsbD (imm11 : BitVec 11) (i : Nat) :
    (cjWord imm11).getLsbD i =
      if i = 0 then true
      else if i = 1 then false
      else if i = 2 then imm11.getLsbD 4
      else if i = 3 then imm11.getLsbD 0
      else if i = 4 then imm11.getLsbD 1
      else if i = 5 then imm11.getLsbD 2
      else if i = 6 then imm11.getLsbD 6
      else if i = 7 then imm11.getLsbD 5
      else if i = 8 then imm11.getLsbD 9
      else if i = 9 then imm11.getLsbD 7
      else if i = 10 then imm11.getLsbD 8
      else if i = 11 then imm11.getLsbD 3
      else if i = 12 then imm11.getLsbD 10
      else if i = 13 then true
      else if i = 14 then false
      else if i = 15 then true
      else false := by
  unfold cjWord
  simp only [getLsbD_bvAppend, BitVec.getLsbD_extractLsb']
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;>
    simp
  omega

private theorem cjWord_extract_15_13 (imm11 : BitVec 11) :
    Sail.BitVec.extractLsb (cjWord imm11) 15 13 = 0b101#3 := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [Sail.BitVec.extractLsb, BitVec.extractLsb, BitVec.getLsbD_extractLsb', cjWord_getLsbD]
  have hk3 : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hk3 with rfl | rfl | rfl <;> simp

private theorem cjWord_extract_1_0 (imm11 : BitVec 11) :
    Sail.BitVec.extractLsb (cjWord imm11) 1 0 = 0b01#2 := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [Sail.BitVec.extractLsb, BitVec.extractLsb, BitVec.getLsbD_extractLsb', cjWord_getLsbD]
  have hk2 : k = 0 ∨ k = 1 := by omega
  rcases hk2 with rfl | rfl <;> simp

private theorem cj_imm_reasm (imm11 : BitVec 11) :
    ((Sail.BitVec.extractLsb (cjWord imm11) 12 12 : BitVec 1) ++
     (Sail.BitVec.extractLsb (cjWord imm11) 8 8 : BitVec 1) ++
     (Sail.BitVec.extractLsb (cjWord imm11) 10 9 : BitVec 2) ++
     (Sail.BitVec.extractLsb (cjWord imm11) 6 6 : BitVec 1) ++
     (Sail.BitVec.extractLsb (cjWord imm11) 7 7 : BitVec 1) ++
     (Sail.BitVec.extractLsb (cjWord imm11) 2 2 : BitVec 1) ++
     (Sail.BitVec.extractLsb (cjWord imm11) 11 11 : BitVec 1) ++
     (Sail.BitVec.extractLsb (cjWord imm11) 5 3 : BitVec 3) : BitVec 11) = imm11 := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [BitVec.getLsbD_append]
  simp only [Sail.BitVec.extractLsb, BitVec.extractLsb, BitVec.getLsbD_extractLsb', cjWord_getLsbD]
  have hkc : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨
      k = 8 ∨ k = 9 ∨ k = 10 := by omega
  rcases hkc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp (config := {decide := true})

private theorem cj_ne_15_7_288 (imm11 : BitVec 11) :
    (Sail.BitVec.extractLsb (cjWord imm11) 15 7 == 288#9) = false := by
  apply Bool.eq_false_iff.mpr; intro h
  have h6 := congrArg (fun x => x.getLsbD 6) (beq_iff_eq.mp h)
  simp only [Sail.BitVec.extractLsb, BitVec.extractLsb, BitVec.getLsbD_extractLsb', cjWord_getLsbD] at h6
  cases h6

private theorem cj_ne_15_10 (imm11 : BitVec 11) (v : BitVec 6) (hv : v.getLsbD 3 = false) :
    (Sail.BitVec.extractLsb (cjWord imm11) 15 10 == v) = false := by
  apply Bool.eq_false_iff.mpr; intro h
  have h3 := congrArg (fun x => x.getLsbD 3) (beq_iff_eq.mp h)
  simp only [Sail.BitVec.extractLsb, BitVec.extractLsb, BitVec.getLsbD_extractLsb', cjWord_getLsbD, hv] at h3
  cases h3

private theorem cj_ne_15_10_35 (imm11 : BitVec 11) :
    (Sail.BitVec.extractLsb (cjWord imm11) 15 10 == 35#6) = false :=
  cj_ne_15_10 imm11 35#6 rfl

private theorem cj_ne_15_10_39 (imm11 : BitVec 11) :
    (Sail.BitVec.extractLsb (cjWord imm11) 15 10 == 39#6) = false :=
  cj_ne_15_10 imm11 39#6 rfl

private theorem cj_ne_15_11_12 (imm11 : BitVec 11) :
    (Sail.BitVec.extractLsb (cjWord imm11) 15 11 == 12#5) = false := by
  apply Bool.eq_false_iff.mpr; intro h
  have h4 := congrArg (fun x => x.getLsbD 4) (beq_iff_eq.mp h)
  simp only [Sail.BitVec.extractLsb, BitVec.extractLsb, BitVec.getLsbD_extractLsb', cjWord_getLsbD] at h4
  cases h4

private theorem cj_ne_25217 (imm11 : BitVec 11) :
    (cjWord imm11 == 25217#16) = false := by
  apply Bool.eq_false_iff.mpr; intro h
  have h15 := congrArg (fun x => x.getLsbD 15) (beq_iff_eq.mp h)
  simp only [cjWord_getLsbD] at h15
  cases h15

private theorem cj_isRVC (imm11 : BitVec 11) : isRVC (cjWord imm11) = true := by
  have h10 : Sail.BitVec.extractLsb (cjWord imm11) 1 0 = 0b01#2 := cjWord_extract_1_0 imm11
  simp only [isRVC, Sail.BitVec.extractLsb, BitVec.extractLsb] at h10 ⊢
  rw [h10]
  decide

private theorem dec_cj (s : SailMachine) (b : ScalarBoard s) (imm11 : BitVec 11) :
    (ext_decode_compressed (cjWord imm11)).run s =
      .ok (.Make_instruction_C (.C_J imm11)) s := by
  have h15 : Sail.BitVec.extractLsb (cjWord imm11) 15 13 = 0b101#3 := cjWord_extract_15_13 imm11
  have h10 : Sail.BitVec.extractLsb (cjWord imm11) 1 0 = 0b01#2 := cjWord_extract_1_0 imm11
  have himm : ((Sail.BitVec.extractLsb (cjWord imm11) 12 12 : BitVec 1) ++
     (Sail.BitVec.extractLsb (cjWord imm11) 8 8 : BitVec 1) ++
     (Sail.BitVec.extractLsb (cjWord imm11) 10 9 : BitVec 2) ++
     (Sail.BitVec.extractLsb (cjWord imm11) 6 6 : BitVec 1) ++
     (Sail.BitVec.extractLsb (cjWord imm11) 7 7 : BitVec 1) ++
     (Sail.BitVec.extractLsb (cjWord imm11) 2 2 : BitVec 1) ++
     (Sail.BitVec.extractLsb (cjWord imm11) 11 11 : BitVec 1) ++
     (Sail.BitVec.extractLsb (cjWord imm11) 5 3 : BitVec 3) : BitVec 11) = imm11 := cj_imm_reasm imm11
  unfold ext_decode_compressed encdec_compressed_backwards
  by_cases hnz : (Sail.BitVec.extractLsb (cjWord imm11) 12 12 +++
      Sail.BitVec.extractLsb (cjWord imm11) 4 3 +++
      Sail.BitVec.extractLsb (cjWord imm11) 5 5 +++
      Sail.BitVec.extractLsb (cjWord imm11) 2 2 +++
      Sail.BitVec.extractLsb (cjWord imm11) 6 6 != 0#6) = true <;>
    simp (config := {decide := true}) [run_andM, Functions.xlen, h15, h10, cj_ne_15_7_288,
      cj_ne_15_10_35, cj_ne_15_10_39, cj_ne_15_11_12, cj_ne_25217,
      run_zca_ok s b.bare, himm, hnz]

def linkedByte (p : Preset) (imm11 : BitVec 11) (i : Nat) : BitVec 8 :=
  if i = 0x7 then 0x65#8
  else if i = 0x9 then 0x05#8
  else if i = 0x1f then 0xe9#8
  else if i = 0x21 then 0x03#8
  else if i = 0x2f then 0x71#8
  else if i = 0x31 then 0x02#8
  else if i = 0x44 then 0x91#8
  else if i = 0x45 then 0xe6#8
  else if i = 0x4e then (cjWord imm11).extractLsb' 0 8
  else if i = 0x4f then (cjWord imm11).extractLsb' 8 8
  else BitVec.ofNat 8 (presetBytes p)[i]!.toNat

private theorem linkedByte_cj_half (p : Preset) (imm11 : BitVec 11) :
    ((linkedByte p imm11 0x4f).append (linkedByte p imm11 0x4e)) = cjWord imm11 := by
  simp only [linkedByte]
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [getLsbD_bvAppend]
  by_cases h8 : k < 8
  · simp [h8]
  · simp [h8, show k - 8 < 8 by omega, show 8 + (k - 8) = k by omega]

private def rawHalf (p : Preset) (imm11 : BitVec 11) (off : Nat) : BitVec 16 :=
  (linkedByte p imm11 (off + 1)).append (linkedByte p imm11 off)

private def rawWord (p : Preset) (imm11 : BitVec 11) (off : Nat) : BitVec 32 :=
  (((linkedByte p imm11 (off + 3)).append (linkedByte p imm11 (off + 2))).append
    (linkedByte p imm11 (off + 1))).append (linkedByte p imm11 off)

section
set_option maxRecDepth 200000
private theorem rw_00 (p : Preset) (imm11 : BitVec 11) : rawHalf p imm11 0x00 = 0x6510#16 := by
  dsimp only [rawWord, rawHalf]; simp (config := {decide := true}) only [linkedByte, ite_false]; cases p <;> decide
private theorem rw_02 (p : Preset) (imm11 : BitVec 11) : rawWord p imm11 0x02 = 0x01053803#32 := by
  dsimp only [rawWord, rawHalf]; simp (config := {decide := true}) only [linkedByte, ite_false]; cases p <;> decide
private theorem rw_06 (p : Preset) (imm11 : BitVec 11) : rawWord p imm11 0x06 = 0x05066563#32 := by
  dsimp only [rawWord, rawHalf]; simp (config := {decide := true}) only [linkedByte, ite_false]; cases p <;> decide
private theorem rw_0a (p : Preset) (imm11 : BitVec 11) : rawWord p imm11 0x0a = 0x41060633#32 := by
  dsimp only [rawWord, rawHalf]; simp (config := {decide := true}) only [linkedByte, ite_false]; cases p <;> decide
private theorem rw_0e (p : Preset) (imm11 : BitVec 11) : rawWord p imm11 0x0e = 0x1a053803#32 := by
  dsimp only [rawWord, rawHalf]; simp (config := {decide := true}) only [linkedByte, ite_false]; cases p <;> decide
private theorem rw_12 (p : Preset) (imm11 : BitVec 11) : rawWord p imm11 0x12 = 0x03065633#32 := by
  dsimp only [rawWord, rawHalf]; simp (config := {decide := true}) only [linkedByte, ite_false]; cases p <;> decide
private theorem rw_16 (p : Preset) (imm11 : BitVec 11) : rawHalf p imm11 0x16 = 0xe50c#16 := by
  dsimp only [rawWord, rawHalf]; simp (config := {decide := true}) only [linkedByte, ite_false]; cases p <;> decide
private theorem rw_18 (p : Preset) (imm11 : BitVec 11) : rawHalf p imm11 0x18 = 0x6514#16 := by
  dsimp only [rawWord, rawHalf]; simp (config := {decide := true}) only [linkedByte, ite_false]; cases p <;> decide
private theorem rw_1a (p : Preset) (imm11 : BitVec 11) : rawWord p imm11 0x1a = 0x01053803#32 := by
  dsimp only [rawWord, rawHalf]; simp (config := {decide := true}) only [linkedByte, ite_false]; cases p <;> decide
private theorem rw_1e (p : Preset) (imm11 : BitVec 11) : rawWord p imm11 0x1e = 0x0306e963#32 := by
  dsimp only [rawWord, rawHalf]; simp (config := {decide := true}) only [linkedByte, ite_false]; cases p <;> decide
private theorem rw_22 (p : Preset) (imm11 : BitVec 11) : rawWord p imm11 0x22 = 0x410686b3#32 := by
  dsimp only [rawWord, rawHalf]; simp (config := {decide := true}) only [linkedByte, ite_false]; cases p <;> decide
private theorem rw_26 (p : Preset) (imm11 : BitVec 11) : rawWord p imm11 0x26 = 0x1a053803#32 := by
  dsimp only [rawWord, rawHalf]; simp (config := {decide := true}) only [linkedByte, ite_false]; cases p <;> decide
private theorem rw_2a (p : Preset) (imm11 : BitVec 11) : rawWord p imm11 0x2a = 0x0306d6b3#32 := by
  dsimp only [rawWord, rawHalf]; simp (config := {decide := true}) only [linkedByte, ite_false]; cases p <;> decide
private theorem rw_2e (p : Preset) (imm11 : BitVec 11) : rawWord p imm11 0x2e = 0x02d67163#32 := by
  dsimp only [rawWord, rawHalf]; simp (config := {decide := true}) only [linkedByte, ite_false]; cases p <;> decide
private theorem rw_32 (p : Preset) (imm11 : BitVec 11) : rawWord p imm11 0x32 = 0x0a053c23#32 := by
  dsimp only [rawWord, rawHalf]; simp (config := {decide := true}) only [linkedByte, ite_false]; cases p <;> decide
private theorem rw_36 (p : Preset) (imm11 : BitVec 11) : rawWord p imm11 0x36 = 0x0c053023#32 := by
  dsimp only [rawWord, rawHalf]; simp (config := {decide := true}) only [linkedByte, ite_false]; cases p <;> decide
private theorem rw_3a (p : Preset) (imm11 : BitVec 11) : rawWord p imm11 0x3a = 0x0c053423#32 := by
  dsimp only [rawWord, rawHalf]; simp (config := {decide := true}) only [linkedByte, ite_false]; cases p <;> decide
private theorem rw_3e (p : Preset) (imm11 : BitVec 11) : rawWord p imm11 0x3e = 0x0c053823#32 := by
  dsimp only [rawWord, rawHalf]; simp (config := {decide := true}) only [linkedByte, ite_false]; cases p <;> decide
private theorem rw_42_mainnet (imm11 : BitVec 11) : rawHalf .mainnet imm11 0x42 = 0x8afd#16 := by
  dsimp only [rawHalf]; simp (config := {decide := true}) only [linkedByte, ite_false]
private theorem rw_42_minimal (imm11 : BitVec 11) : rawHalf .minimal imm11 0x42 = 0x8a9d#16 := by
  dsimp only [rawHalf]; simp (config := {decide := true}) only [linkedByte, ite_false]
private theorem rw_44 (p : Preset) (imm11 : BitVec 11) : rawHalf p imm11 0x44 = 0xe691#16 := by
  dsimp only [rawWord, rawHalf]; simp (config := {decide := true}) only [linkedByte, ite_false]; cases p <;> decide
private theorem rw_46 (p : Preset) (imm11 : BitVec 11) : rawWord p imm11 0x46 = 0x06850593#32 := by
  dsimp only [rawWord, rawHalf]; simp (config := {decide := true}) only [linkedByte, ite_false]; cases p <;> decide
private theorem rw_4a (p : Preset) (imm11 : BitVec 11) : rawWord p imm11 0x4a = 0x09050613#32 := by
  dsimp only [rawWord, rawHalf]; simp (config := {decide := true}) only [linkedByte, ite_false]; cases p <;> decide
private theorem rw_50 (p : Preset) (imm11 : BitVec 11) : rawHalf p imm11 0x50 = 0x8082#16 := by
  dsimp only [rawWord, rawHalf]; simp (config := {decide := true}) only [linkedByte, ite_false]; cases p <;> decide
end

/-! ### Instructions & Concrete Decodes -/

private abbrev iCld (rd : cregidx) : instruction := .Make_instruction_C (.C_LD (1#5, .Cregidx 2#3, rd))
private abbrev iLd (imm : BitVec 12) (rs1 rd : Reg) : instruction :=
  .Make_instruction_L (.LOAD (imm, .Regidx rs1, .Regidx rd, false, 8))
private abbrev iBltu (imm : BitVec 13) (rs2 rs1 : Reg) : instruction :=
  .Make_instruction_B (.BTYPE (imm, .Regidx rs2, .Regidx rs1, .BLTU))
private abbrev iBgeu (imm : BitVec 13) (rs2 rs1 : Reg) : instruction :=
  .Make_instruction_B (.BTYPE (imm, .Regidx rs2, .Regidx rs1, .BGEU))
private abbrev iSub (rs2 rs1 rd : Reg) : instruction :=
  .Make_instruction_R (.RTYPE (.Regidx rs2, .Regidx rs1, .Regidx rd, .SUB))
private abbrev iDivu (rs2 rs1 rd : Reg) : instruction :=
  .Make_instruction_D (.DIV (.Regidx rs2, .Regidx rs1, .Regidx rd, true))
private abbrev iCsd : instruction := .Make_instruction_C (.C_SD (1#5, .Cregidx 2#3, .Cregidx 3#3))
private abbrev iSd (imm : BitVec 12) (rs2 rs1 : Reg) : instruction :=
  .Make_instruction_S (.STORE (imm, .Regidx rs2, .Regidx rs1, 8))
private abbrev iAndi (p : Preset) : instruction :=
  .Make_instruction_C (.C_ANDI (match p with | .mainnet => 31#6 | .minimal => 7#6, .Cregidx 5#3))
private abbrev iBnez : instruction := .Make_instruction_C (.C_BNEZ (6#8, .Cregidx 5#3))
private abbrev iAddi (imm : BitVec 12) (rs1 rd : Reg) : instruction :=
  .Make_instruction_I (.ITYPE (imm, .Regidx rs1, .Regidx rd, .ADDI))
private abbrev iJr : instruction := .Make_instruction_C (.C_JR (.Regidx 1#5))

private theorem run_ext_m_ok (m : SailMachine) (b : ScalarBoard m) :
    (currentlyEnabled .Ext_M).run m = .ok true m := by
  have hm := b.misa
  rw [currentlyEnabled.eq_def]
  simp [hartSupports, run_andM, run_map, run_readRegister m hm]
  rfl

private theorem dec_cld4 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x6510#16).run s = .ok (iCld (.Cregidx 4#3)) s := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec_cld5 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x6514#16).run s = .ok (iCld (.Cregidx 5#3)) s := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec_csd (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0xe50c#16).run s = .ok iCsd s := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec_andi_mainnet (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x8afd#16).run s = .ok (iAndi .mainnet) s := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec_andi_minimal (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x8a9d#16).run s = .ok (iAndi .minimal) s := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec_bnez (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0xe691#16).run s = .ok iBnez s := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec_jr (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x8082#16).run s = .ok iJr s := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg, zero_extend,
    Sail.BitVec.zeroExtend, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb,
    run_zca_ok s b.bare]

section BaseDecodes
set_option maxRecDepth 1000000
set_option maxHeartbeats 40000000

private theorem dec_02 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x01053803#32).run m = .ok (iLd 16#12 10#5 16#5) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_06 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x05066563#32).run m = .ok (iBltu 74#13 16#5 12#5) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_0a (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x41060633#32).run m = .ok (iSub 16#5 12#5 12#5) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_0e (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x1a053803#32).run m = .ok (iLd 416#12 10#5 16#5) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_12 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x03065633#32).run m = .ok (iDivu 16#5 12#5 12#5) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, run_ext_m_ok m b, Sail.BitVec.extractLsb, BitVec.extractLsb,
    ite_false, ite_true]
  rfl

private theorem dec_1e (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0306e963#32).run m = .ok (iBltu 50#13 16#5 13#5) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_22 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x410686b3#32).run m = .ok (iSub 16#5 13#5 13#5) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_2a (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0306d6b3#32).run m = .ok (iDivu 16#5 13#5 13#5) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, run_ext_m_ok m b, Sail.BitVec.extractLsb, BitVec.extractLsb,
    ite_false, ite_true]
  rfl

private theorem dec_2e (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x02d67163#32).run m = .ok (iBgeu 34#13 13#5 12#5) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_32 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0a053c23#32).run m = .ok (iSd 184#12 0#5 10#5) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_36 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0c053023#32).run m = .ok (iSd 192#12 0#5 10#5) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_3a (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0c053423#32).run m = .ok (iSd 200#12 0#5 10#5) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_3e (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0c053823#32).run m = .ok (iSd 208#12 0#5 10#5) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_46 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x06850593#32).run m = .ok (iAddi 104#12 10#5 11#5) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_4a (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x09050613#32).run m = .ok (iAddi 144#12 10#5 12#5) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

end BaseDecodes

/-! ### `DIVU` Execution Helper -/

private theorem exec_DIVU (m : SailMachine) (s : CPU) (hagree : RegistersAgree m s)
    (rs2 rs1 rd : Reg) (hrs2 : s.reg rs2 ≠ 0#64) :
    (executeSupported (iDivu rs2 rs1 rd)).run m =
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

/-! ### Symbolic Transitions, `SailWalk` (Tail-Call Composition), & `HasCalleePreset` -/

def isRet : instruction → Bool
  | .Make_instruction_C (.C_JR (.Regidx 1#5)) => true
  | _ => false

def isTailJump : instruction → Bool
  | .Make_instruction_C (.C_J _) => true
  | _ => false

def dataAccessesAt (s : CPU) : instruction → List DataAccess
  | .Make_instruction_C (.C_LD (1#5, .Cregidx 2#3, _)) =>
      [⟨false, s.reg 10#5 + 8#64, 8⟩]
  | .Make_instruction_C (.C_SD (1#5, .Cregidx 2#3, .Cregidx 3#3)) =>
      [⟨true, s.reg 10#5 + 8#64, 8⟩]
  | .Make_instruction_L (.LOAD (imm, .Regidx base, _, false, 8)) =>
      [⟨false, s.reg base + imm.signExtend 64, 8⟩]
  | .Make_instruction_S (.STORE (imm, _, .Regidx base, 8)) =>
      [⟨true, s.reg base + imm.signExtend 64, 8⟩]
  | _ => []

def cpuStep (s : CPU) : instruction → CPU
  | .Make_instruction_C (.C_LD (1#5, .Cregidx 2#3, .Cregidx 4#3)) =>
      cpuPut (cpuAdvance s 2) 12#5 (read64Mem s.mem (s.reg 10#5 + 8#64))
  | .Make_instruction_C (.C_LD (1#5, .Cregidx 2#3, .Cregidx 5#3)) =>
      cpuPut (cpuAdvance s 2) 13#5 (read64Mem s.mem (s.reg 10#5 + 8#64))
  | .Make_instruction_C (.C_SD (1#5, .Cregidx 2#3, .Cregidx 3#3)) =>
      { cpuAdvance s 2 with mem := store64Mem s.mem (s.reg 10#5 + 8#64) (s.reg 11#5) }
  | .Make_instruction_L (.LOAD (imm, .Regidx rs1, .Regidx rd, false, 8)) =>
      cpuPut (cpuAdvance s 4) rd (read64Mem s.mem (s.reg rs1 + imm.signExtend 64))
  | .Make_instruction_S (.STORE (imm, .Regidx rs2, .Regidx rs1, 8)) =>
      { cpuAdvance s 4 with mem := store64Mem s.mem (s.reg rs1 + imm.signExtend 64) (s.reg rs2) }
  | .Make_instruction_R (.RTYPE (.Regidx rs2, .Regidx rs1, .Regidx rd, .SUB)) =>
      cpuPut (cpuAdvance s 4) rd (s.reg rs1 - s.reg rs2)
  | .Make_instruction_D (.DIV (.Regidx rs2, .Regidx rs1, .Regidx rd, true)) =>
      cpuPut (cpuAdvance s 4) rd (BitVec.ofNat 64 ((s.reg rs1).toNat / (s.reg rs2).toNat))
  | .Make_instruction_B (.BTYPE (imm, .Regidx rs2, .Regidx rs1, .BLTU)) =>
      if (s.reg rs1).toNat < (s.reg rs2).toNat then { s with pc := s.pc + imm.signExtend 64 }
      else cpuAdvance s 4
  | .Make_instruction_B (.BTYPE (imm, .Regidx rs2, .Regidx rs1, .BGEU)) =>
      if (s.reg rs2).toNat ≤ (s.reg rs1).toNat then { s with pc := s.pc + imm.signExtend 64 }
      else cpuAdvance s 4
  | .Make_instruction_C (.C_ANDI (imm, .Cregidx 5#3)) =>
      cpuPut (cpuAdvance s 2) 13#5 (s.reg 13#5 &&& imm.signExtend 64)
  | .Make_instruction_C (.C_BNEZ (imm, .Cregidx 5#3)) =>
      if s.reg 13#5 ≠ 0#64 then { s with pc := s.pc + (imm ++ 0#1).signExtend 64 }
      else cpuAdvance s 2
  | .Make_instruction_I (.ITYPE (imm, .Regidx rs1, .Regidx rd, .ADDI)) =>
      cpuPut (cpuAdvance s 4) rd (s.reg rs1 + imm.signExtend 64)
  | .Make_instruction_C (.C_J imm11) =>
      { s with pc := s.pc + (imm11 ++ 0#1).signExtend 64 }
  | .Make_instruction_C (.C_JR (.Regidx 1#5)) =>
      { s with pc := s.reg 1#5 &&& ~~~(1 : Addr) }
  | _ => s

inductive SailWalk (canRead : Addr → Nat → Bool) :
    SailMachine → CPU → SailMachine → CPU → List Event → Prop
  | done {m m' : SailMachine} {s s' : CPU} {i : instruction} :
      isRet i = true →
      stepScalar.run m = .ok (some i) m' →
      s' = cpuStep s i →
      StateAgrees canRead m' s' →
      SailWalk canRead m s m' s' [⟨s.pc, s.reg 2#5, dataAccessesAt s i, none⟩]
  | tail {m m1 m' : SailMachine} {s s1 s' : CPU} {i : instruction} {evs : List Event} :
      isTailJump i = true →
      stepScalar.run m = .ok (some i) m1 →
      s1 = cpuStep s i →
      StateAgrees canRead m1 s1 →
      ucWalk canRead m1 s1 m' s' evs →
      SailWalk canRead m s m' s' (⟨s.pc, s.reg 2#5, dataAccessesAt s i, none⟩ :: evs)
  | step {m m1 m' : SailMachine} {s s1 s' : CPU} {i : instruction} {evs : List Event} :
      isTailJump i = false →
      isRet i = false →
      stepScalar.run m = .ok (some i) m1 →
      s1 = cpuStep s i →
      StateAgrees canRead m1 s1 →
      SailWalk canRead m1 s1 m' s' evs →
      SailWalk canRead m s m' s' (⟨s.pc, s.reg 2#5, dataAccessesAt s i, none⟩ :: evs)

private theorem isRet_and_isTailJump_false {i : instruction}
    (h1 : isRet i = true) (h2 : isTailJump i = true) : False := by
  cases i <;> simp [isRet] at h1
  rename_i ic
  cases ic <;> simp [isTailJump] at h1 h2

private theorem SailWalk.unique {canRead : Addr → Nat → Bool}
    {m m₁' m₂' : SailMachine} {s s₁' s₂' : CPU} {evs₁ evs₂ : List Event}
    (w₁ : SailWalk canRead m s m₁' s₁' evs₁)
    (w₂ : SailWalk canRead m s m₂' s₂' evs₂) :
    m₁' = m₂' ∧ s₁' = s₂' ∧ evs₁ = evs₂ := by
  induction w₁ generalizing m₂' s₂' evs₂ with
  | done hRet₁ hRun₁ hCpu₁ _ =>
    cases w₂ with
    | done _ hRun₂ hCpu₂ _ =>
      rw [hRun₁] at hRun₂
      obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      obtain rfl := (EStateM.Result.ok.inj hRun₂).2
      subst hCpu₁; subst hCpu₂; exact ⟨rfl, rfl, rfl⟩
    | tail hTail₂ hRun₂ _ _ _ =>
      rw [hRun₁] at hRun₂
      obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      exact absurd hTail₂ (by intro h; exact isRet_and_isTailJump_false hRet₁ h)
    | step _ hRet₂ hRun₂ _ _ _ =>
      rw [hRun₁] at hRun₂
      obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      rw [hRet₁] at hRet₂; cases hRet₂
  | tail hTail₁ hRun₁ hCpu₁ _ wC₁ =>
    cases w₂ with
    | done hRet₂ hRun₂ _ _ =>
      rw [hRun₁] at hRun₂
      obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      exact absurd hTail₁ (fun h => isRet_and_isTailJump_false hRet₂ h)
    | tail _ hRun₂ hCpu₂ _ wC₂ =>
      rw [hRun₁] at hRun₂
      obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      obtain rfl := (EStateM.Result.ok.inj hRun₂).2
      subst hCpu₁; subst hCpu₂
      obtain ⟨rfl, rfl, rfl⟩ := GenericSailWalk.unique wC₁ wC₂
      exact ⟨rfl, rfl, rfl⟩
    | step hNTail₂ _ hRun₂ _ _ _ =>
      rw [hRun₁] at hRun₂
      obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      rw [hTail₁] at hNTail₂; cases hNTail₂
  | step hNTail₁ hRet₁ hRun₁ hCpu₁ _ rest₁ ih =>
    cases w₂ with
    | done hRet₂ hRun₂ _ _ =>
      rw [hRun₁] at hRun₂
      obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      rw [hRet₁] at hRet₂; cases hRet₂
    | tail hTail₂ hRun₂ _ _ _ =>
      rw [hRun₁] at hRun₂
      obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      rw [hNTail₁] at hTail₂; cases hTail₂
    | step _ _ hRun₂ hCpu₂ _ rest₂ =>
      rw [hRun₁] at hRun₂
      obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      obtain rfl := (EStateM.Result.ok.inj hRun₂).2
      subst hCpu₁; subst hCpu₂
      obtain ⟨rfl, rfl, rfl⟩ := ih rest₂
      exact ⟨rfl, rfl, rfl⟩

def HasCalleePreset (e : Env) (p : Preset) : Prop :=
  e.textBytes = bytes0.size ∧
  e.entryOffset = 0 ∧
  e.board = ScalarBoard e.sail ∧
  e.view = StateAgrees e.canRead e.sail e.cpu ∧
  e.imageRead = (∀ q, Within e.base.toNat fetchTextBytes q → e.canRead q 1 = true) ∧
  (∀ q, e.canRead q 1 = true → RAMWindow q 1) ∧
  e.execRun = SailWalk e.canRead ∧
  ∃ calleeBase : Addr, ∃ imm11 : BitVec 11,
    e.calleeName calleeBase = "lantern_update_checkpoints" ∧
    e.base + 0x4e#64 + (imm11 ++ 0#1).signExtend 64 = calleeBase ∧
    e.placed = (RAMWindow e.base fetchTextBytes ∧ e.base.toNat % 4 = 0 ∧
      ∀ i < textBytes, e.cpu.mem (e.base + BitVec.ofNat 64 i) = linkedByte p imm11 i) ∧
    RAMWindow calleeBase ucFetchTextBytes ∧ calleeBase.toNat % 4 = 0 ∧
    (∀ q, Within calleeBase.toNat ucFetchTextBytes q →
      e.canRead q 1 = true ∧ ¬stack e q ∧ ¬image e q ∧ ¬e.canWrite q 1 = true) ∧
    (∀ i < ucTextBytes, e.cpu.mem (calleeBase + BitVec.ofNat 64 i) = ucLinkedByte i)

def fixEnv (e : Env) : Prop :=
  ∃ p : Preset, HasCalleePreset e p

def machine : Lantern.Contract.Machine Args :=
  let base := Lantern.Proofs.RISCV64.Contract.machine spec argsList fixEnv
  { base with admissible := fun e m a => base.admissible e m a ∧ HasCalleePreset e a.preset }

/-! ### Code-Fetch, Memory & Generic Step Wrappers -/

private theorem read64Mem_extractLsb_byte (m : Lantern.Reference.Memory) (s : Nat) (hs : Fits s 8)
    (j : Nat) (hj : j < 8) :
    (read64Mem m (addr s)).extractLsb' (8 * j) 8 = m (addr (s + j)) := by
  have ha : ∀ k < 8, addr s + BitVec.ofNat 64 k = addr (s + k) := fun k hk =>
    addr_add_nat s k (by unfold Fits at hs; omega)
  simp only [read64Mem, ha 1 (by omega), ha 2 (by omega), ha 3 (by omega),
    ha 4 (by omega), ha 5 (by omega), ha 6 (by omega), ha 7 (by omega)]
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  have happ : ∀ {n m} (x : BitVec n) (y : BitVec m), x.append y = x ++ y := fun _ _ => rfl
  simp only [BitVec.getLsbD_extractLsb', happ, BitVec.getLsbD_append]
  have hjc : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  have hkc : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases hjc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hkc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp

private theorem ramWindow_8_of_pointwise {canRead : Addr → Nat → Bool}
    (hram : ∀ q, canRead q 1 = true → RAMWindow q 1)
    (a : Nat) (hfit : Fits a 8)
    (hall : ∀ j < 8, canRead (addr a + BitVec.ofNat 64 j) 1 = true) :
    RAMWindow (addr a) 8 := by
  have hfit8 : a + 8 ≤ 2 ^ 64 := by unfold Fits at hfit; omega
  have ha_nat : (addr a).toNat = a := by
    rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have h1 : ∀ j < 8, 0x80000000 ≤ a + j ∧ a + j < 0x100000000 := by
    intro j hj
    have hw := hram _ (hall j hj)
    have hadd : (addr a + BitVec.ofNat 64 j).toNat = a + j := by
      rw [BitVec.toNat_add, ha_nat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by unfold Fits at hfit; omega)]
    have hlo := hw.1; have hhi := hw.2
    rw [hadd] at hlo hhi
    exact ⟨hlo, by omega⟩
  exact ⟨by rw [ha_nat]; exact (h1 0 (by omega)).1, by rw [ha_nat]; have := (h1 7 (by omega)).2; omega⟩

private theorem u64At_eq_read64Mem_toNat (m : Lantern.Reference.Memory) (a : Nat) (ha : Fits a 8) :
    (read64Mem m (addr a)).toNat = u64At m a :=
  Mem.read64Mem_eq_u64At m a ha

private theorem read64Mem_eq_ofNat_u64At (m : Lantern.Reference.Memory) (a : Nat) (ha : Fits a 8) :
    read64Mem m (addr a) = BitVec.ofNat 64 (u64At m a) := by
  apply BitVec.eq_of_toNat_eq
  rw [Mem.read64Mem_eq_u64At m a ha, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Mem.u64At_lt m a)]

private theorem img_read2 {mem : Lantern.Reference.Memory} {base : Addr} {span : Nat}
    {imgByte : Nat → BitVec 8}
    (himg : ∀ i < span, mem (base + BitVec.ofNat 64 i) = imgByte i)
    (off : Nat) (hoff : off + 2 ≤ span) :
    readValue mem (base + BitVec.ofNat 64 off) 2 =
      (imgByte (off + 1)).append (imgByte off) := by
  have happ : ∀ j, (base + BitVec.ofNat 64 off) + BitVec.ofNat 64 j =
      base + BitVec.ofNat 64 (off + j) := fun j => by
    rw [BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add, BitVec.toNat_ofNat]
  simp only [readValue, happ 1, himg off (by omega), himg (off + 1) (by omega)]

private theorem img_read4 {mem : Lantern.Reference.Memory} {base : Addr} {span : Nat}
    {imgByte : Nat → BitVec 8}
    (himg : ∀ i < span, mem (base + BitVec.ofNat 64 i) = imgByte i)
    (off : Nat) (hoff : off + 4 ≤ span) :
    readValue mem (base + BitVec.ofNat 64 off) 4 =
      (((imgByte (off + 3)).append (imgByte (off + 2))).append
        (imgByte (off + 1))).append (imgByte off) := by
  have happ1 : ∀ k : Nat, (base + BitVec.ofNat 64 k) + 1#64 = base + BitVec.ofNat 64 (k + 1) := fun k => by
    rw [BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add, BitVec.toNat_ofNat]
  simp only [readValue, happ1, himg off (by omega), himg (off + 1) (by omega),
    himg (off + 1 + 1) (by omega), himg (off + 1 + 1 + 1) (by omega)]

private theorem canReadSpan_of {canRead : Addr → Nat → Bool} {a : Addr} {n : Nat}
    (h : ∀ j < n, canRead (a + BitVec.ofNat 64 j) 1 = true) :
    canReadSpan canRead a n = true := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    simp only [canReadSpan, Bool.and_eq_true]
    refine ⟨by simpa [BitVec.add_zero] using h 0 (by omega), ih fun j hj => ?_⟩
    rw [BitVec.add_assoc, show (1#64 : Addr) + BitVec.ofNat 64 j = BitVec.ofNat 64 (j + 1) from by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_comm]]
    exact h (j + 1) (by omega)

private theorem fetch_map {canRead : Addr → Nat → Bool} (base : Addr) {span : Nat}
    (himgRead : ∀ q, Within base.toNat span q → canRead q 1 = true)
    (hwin : RAMWindow base span) (off n : Nat) (hn : off + n ≤ span) :
    canReadSpan canRead (base + BitVec.ofNat 64 off) n = true := by
  apply canReadSpan_of
  intro j hj
  apply himgRead
  unfold Within
  have hnw : base.toNat + span ≤ 2 ^ 64 := hwin.noWrap
  have h1 : (base + BitVec.ofNat 64 off + BitVec.ofNat 64 j).toNat = base.toNat + off + j := by
    have hoff64 : off < 2 ^ 64 := by omega
    have hj64 : j < 2 ^ 64 := by omega
    have hsum64 : base.toNat + (off + j) < 2 ^ 64 := by omega
    rw [BitVec.add_assoc, show BitVec.ofNat 64 off + BitVec.ofNat 64 j = BitVec.ofNat 64 (off + j) from by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]]
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off + j < 2 ^ 64),
      Nat.mod_eq_of_lt hsum64]; omega
  rw [h1]; omega

private theorem pc_mod2 (base : Addr) (hba : base.toNat % 4 = 0) {span : Nat}
    (hwin : RAMWindow base span) (off : Nat) (hoff : off < span) (heven : off % 2 = 0) :
    (base + BitVec.ofNat 64 off).toNat % 2 = 0 := by
  have hnw : base.toNat + span ≤ 2 ^ 64 := hwin.noWrap
  have hoff64 : off < 2 ^ 64 := by omega
  have hsum64 : base.toNat + off < 2 ^ 64 := by omega
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hoff64, Nat.mod_eq_of_lt hsum64]
  omega

private theorem pc_aligned2_of_add (base : Addr) (hba : base.toNat % 4 = 0) {span : Nat}
    (hwin : RAMWindow base span) (off : Nat) (hoff : off < span) (heven : off % 2 = 0) :
    Sail.BitVec.access (base + BitVec.ofNat 64 off) 0 = 0#1 := by
  have hm := pc_mod2 base hba hwin off hoff heven
  have h0 : (base + BitVec.ofNat 64 off)[0] = false := by
    simp only [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero, hm]; rfl
  exact congrArg BitVec.ofBool h0

private theorem pc_adv (base : Addr) (off k : Nat) :
    (base + BitVec.ofNat 64 off) + BitVec.ofNat 64 k = base + BitVec.ofNat 64 (off + k) := by
  rw [BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_ofNat]

private theorem fetch_aligned_maps {canRead : Addr → Nat → Bool} (base : Addr) {span : Nat}
    (hwin : RAMWindow base span) (hba : base.toNat % 4 = 0)
    (himgRead : ∀ q, Within base.toNat span q → canRead q 1 = true)
    (off width : Nat) (heven : off % 2 = 0) (hw : width = 2 ∨ width = 4)
    (hoff : off + 4 ≤ span) :
    (base + BitVec.ofNat 64 off).toNat % 2 = 0 ∧
    RAMWindow (base + BitVec.ofNat 64 off) width ∧
    (is_aligned_vaddr (.Virtaddr (base + BitVec.ofNat 64 off)) 4 = true →
      RAMWindow (base + BitVec.ofNat 64 off) 4) ∧
    (is_aligned_vaddr (.Virtaddr (base + BitVec.ofNat 64 off)) 4 = true →
      canReadSpan canRead (base + BitVec.ofNat 64 off) 4 = true) ∧
    (is_aligned_vaddr (.Virtaddr (base + BitVec.ofNat 64 off)) 4 = false →
      canReadSpan canRead (base + BitVec.ofNat 64 off) 2 = true) ∧
    (is_aligned_vaddr (.Virtaddr (base + BitVec.ofNat 64 off)) 4 = false →
      canReadSpan canRead ((base + BitVec.ofNat 64 off) + 2#64) 2 = true) := by
  refine ⟨pc_mod2 base hba hwin off (by omega) heven,
    hwin.offset (k := off) (size := width) (by rcases hw with rfl | rfl <;> omega),
    fun _ => hwin.offset (k := off) (size := 4) hoff,
    fun _ => fetch_map base himgRead hwin off 4 hoff,
    fun _ => fetch_map base himgRead hwin off 2 (by omega),
    fun _ => by rw [pc_adv]; exact fetch_map base himgRead hwin (off + 2) 2 (by omega)⟩

private theorem store64Mem_write_eq (m : Lantern.Reference.Memory) (a v : Addr)
    (j : Nat) (hj : j < 8) :
    store64Mem m a v (a + BitVec.ofNat 64 j) = v.extractLsb' (8 * j) 8 := by
  have hjc : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases hjc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [store64Mem, BitVec.add_zero]

private theorem store64Mem_write_outside (m : Lantern.Reference.Memory) (a v p : Addr)
    (ha : a.toNat + 8 ≤ 2 ^ 64) (hnot : ¬Within a.toNat 8 p) :
    store64Mem m a v p = m p := by
  have hne : ∀ k < 8, p ≠ a + BitVec.ofNat 64 k := by
    intro k hk heq
    apply hnot
    unfold Within
    rw [heq, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : a.toNat + k < 2 ^ 64)]
    omega
  simp [store64Mem, hne 7 (by omega), hne 6 (by omega), hne 5 (by omega), hne 4 (by omega),
    hne 3 (by omega), hne 2 (by omega), hne 1 (by omega),
    show p ≠ a by simpa [BitVec.add_zero] using hne 0 (by omega)]

/-! ### Generic Caller Step Lemmas -/

private theorem step_base_ld {canRead : Addr → Nat → Bool} {span codeLen : Nat}
    {imgByte : Nat → BitVec 8}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hwin : RAMWindow base span) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < codeLen, s.mem (base + BitVec.ofNat 64 i) = imgByte i)
    (himgRead : ∀ q, Within base.toNat span q → canRead q 1 = true)
    (off : Nat) (heven : off % 2 = 0) (hoffC : off + 4 ≤ codeLen) (hoffS : off + 4 ≤ span)
    (word : BitVec 32) (imm : BitVec 12) (rs1 rd : Reg)
    (hrw : (((imgByte (off + 3)).append (imgByte (off + 2))).append
      (imgByte (off + 1))).append (imgByte off) = word)
    (hnotrvc : isRVC ((imgByte (off + 1)).append (imgByte off)) = false)
    (hdec : (ext_decode word).run m = .ok (iLd imm rs1 rd) m)
    (hpc : s.pc = base + BitVec.ofNat 64 off)
    (hwin_g : RAMWindow (s.reg rs1 + imm.signExtend 64) 8)
    (hal_g : (s.reg rs1 + imm.signExtend 64).toNat % 8 = 0)
    (hspan_g : canReadSpan canRead (s.reg rs1 + imm.signExtend 64) 8 = true) :
    ∃ m', stepScalar.run m = .ok (some (iLd imm rs1 rd)) m' ∧
      ScalarBoard m' ∧
      StateAgrees canRead m' (cpuPut (cpuAdvance s 4) rd (read64Mem s.mem (s.reg rs1 + imm.signExtend 64))) := by
  obtain ⟨hpc_m, hwin4, _, hmap4, hmap2a, hmap2b⟩ :=
    fetch_aligned_maps base hwin hba himgRead off 4 heven (Or.inr rfl) hoffS
  rw [← hpc] at hpc_m hwin4 hmap4 hmap2a hmap2b
  have hread4 : readValue s.mem s.pc 4 = word := by
    rw [hpc, img_read4 himg off hoffC, hrw]
  have hnotrvc' : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, img_read2 himg off (by omega)]; exact hnotrvc
  have hret := retire_gpr m s hagree hboard 4 (iLd imm rs1 rd) rd
    (read64Mem s.mem (s.reg rs1 + imm.signExtend 64)) (by
      have hbd := hboard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 4).pc)
      have hrg := hagree.regs.next (cpuAdvance s 4).pc
      have hrm := hagree.ram.of_mem_eq (after := setNextPC m (cpuAdvance s 4).pc) rfl
      exact execute_LOAD8_RAM (setNextPC m (cpuAdvance s 4).pc) s rs1 rd imm hbd hrg hrm hwin_g hal_g hspan_g)
  obtain ⟨m', hm', hb', hag'⟩ := hret
  exact ⟨m', stepScalar_base m m' s hagree hboard hpc_m hwin4 hmap4 hmap2a hmap2b
    word hread4 hnotrvc' (iLd imm rs1 rd) hdec hm', hb', hag'⟩

private theorem step_base_sd {canRead : Addr → Nat → Bool} {span codeLen : Nat}
    {imgByte : Nat → BitVec 8}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hwin : RAMWindow base span) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < codeLen, s.mem (base + BitVec.ofNat 64 i) = imgByte i)
    (himgRead : ∀ q, Within base.toNat span q → canRead q 1 = true)
    (off : Nat) (heven : off % 2 = 0) (hoffC : off + 4 ≤ codeLen) (hoffS : off + 4 ≤ span)
    (word : BitVec 32) (imm : BitVec 12) (rs2 rs1 : Reg)
    (hrw : (((imgByte (off + 3)).append (imgByte (off + 2))).append
      (imgByte (off + 1))).append (imgByte off) = word)
    (hnotrvc : isRVC ((imgByte (off + 1)).append (imgByte off)) = false)
    (hdec : (ext_decode word).run m = .ok (iSd imm rs2 rs1) m)
    (hpc : s.pc = base + BitVec.ofNat 64 off)
    (hwin_g : RAMWindow (s.reg rs1 + imm.signExtend 64) 8)
    (hal_g : (s.reg rs1 + imm.signExtend 64).toNat % 8 = 0) :
    ∃ m', stepScalar.run m = .ok (some (iSd imm rs2 rs1)) m' ∧
      ScalarBoard m' ∧
      StateAgrees canRead m'
        { cpuAdvance s 4 with mem := store64Mem s.mem (s.reg rs1 + imm.signExtend 64) (s.reg rs2) } := by
  obtain ⟨hpc_m, hwin4, _, hmap4, hmap2a, hmap2b⟩ :=
    fetch_aligned_maps base hwin hba himgRead off 4 heven (Or.inr rfl) hoffS
  rw [← hpc] at hpc_m hwin4 hmap4 hmap2a hmap2b
  have hread4 : readValue s.mem s.pc 4 = word := by
    rw [hpc, img_read4 himg off hoffC, hrw]
  have hnotrvc' : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, img_read2 himg off (by omega)]; exact hnotrvc
  obtain ⟨m', hm', hb', hag'⟩ := retire_store_8 m s hagree hboard rs2 rs1 imm hwin_g hal_g
  exact ⟨m', stepScalar_base m m' s hagree hboard hpc_m hwin4 hmap4 hmap2a hmap2b
    word hread4 hnotrvc' (iSd imm rs2 rs1) hdec hm', hb', hag'⟩

private theorem step_base_addi {canRead : Addr → Nat → Bool} {span codeLen : Nat}
    {imgByte : Nat → BitVec 8}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hwin : RAMWindow base span) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < codeLen, s.mem (base + BitVec.ofNat 64 i) = imgByte i)
    (himgRead : ∀ q, Within base.toNat span q → canRead q 1 = true)
    (off : Nat) (heven : off % 2 = 0) (hoffC : off + 4 ≤ codeLen) (hoffS : off + 4 ≤ span)
    (word : BitVec 32) (imm : BitVec 12) (rs1 rd : Reg)
    (hrw : (((imgByte (off + 3)).append (imgByte (off + 2))).append
      (imgByte (off + 1))).append (imgByte off) = word)
    (hnotrvc : isRVC ((imgByte (off + 1)).append (imgByte off)) = false)
    (hdec : (ext_decode word).run m = .ok (iAddi imm rs1 rd) m)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    ∃ m', stepScalar.run m = .ok (some (iAddi imm rs1 rd)) m' ∧
      ScalarBoard m' ∧
      StateAgrees canRead m' (cpuPut (cpuAdvance s 4) rd (s.reg rs1 + imm.signExtend 64)) := by
  obtain ⟨hpc_m, hwin4, _, hmap4, hmap2a, hmap2b⟩ :=
    fetch_aligned_maps base hwin hba himgRead off 4 heven (Or.inr rfl) hoffS
  rw [← hpc] at hpc_m hwin4 hmap4 hmap2a hmap2b
  have hread4 : readValue s.mem s.pc 4 = word := by
    rw [hpc, img_read4 himg off hoffC, hrw]
  have hnotrvc' : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, img_read2 himg off (by omega)]; exact hnotrvc
  have hret := retire_gpr m s hagree hboard 4 (iAddi imm rs1 rd) rd (s.reg rs1 + imm.signExtend 64) (by
    have hrg := hagree.regs.next (cpuAdvance s 4).pc
    have hexec := exec_ITYPE (setNextPC m (cpuAdvance s 4).pc) s hrg imm rs1 rd .ADDI
    simpa [iAddi, Sail.BitVec.signExtend] using hexec)
  obtain ⟨m', hm', hb', hag'⟩ := hret
  exact ⟨m', stepScalar_base m m' s hagree hboard hpc_m hwin4 hmap4 hmap2a hmap2b
    word hread4 hnotrvc' (iAddi imm rs1 rd) hdec hm', hb', hag'⟩

private theorem step_base_sub {canRead : Addr → Nat → Bool} {span codeLen : Nat}
    {imgByte : Nat → BitVec 8}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hwin : RAMWindow base span) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < codeLen, s.mem (base + BitVec.ofNat 64 i) = imgByte i)
    (himgRead : ∀ q, Within base.toNat span q → canRead q 1 = true)
    (off : Nat) (heven : off % 2 = 0) (hoffC : off + 4 ≤ codeLen) (hoffS : off + 4 ≤ span)
    (word : BitVec 32) (rs2 rs1 rd : Reg)
    (hrw : (((imgByte (off + 3)).append (imgByte (off + 2))).append
      (imgByte (off + 1))).append (imgByte off) = word)
    (hnotrvc : isRVC ((imgByte (off + 1)).append (imgByte off)) = false)
    (hdec : (ext_decode word).run m = .ok (iSub rs2 rs1 rd) m)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    ∃ m', stepScalar.run m = .ok (some (iSub rs2 rs1 rd)) m' ∧
      ScalarBoard m' ∧
      StateAgrees canRead m' (cpuPut (cpuAdvance s 4) rd (s.reg rs1 - s.reg rs2)) := by
  obtain ⟨hpc_m, hwin4, _, hmap4, hmap2a, hmap2b⟩ :=
    fetch_aligned_maps base hwin hba himgRead off 4 heven (Or.inr rfl) hoffS
  rw [← hpc] at hpc_m hwin4 hmap4 hmap2a hmap2b
  have hread4 : readValue s.mem s.pc 4 = word := by
    rw [hpc, img_read4 himg off hoffC, hrw]
  have hnotrvc' : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, img_read2 himg off (by omega)]; exact hnotrvc
  have hret := retire_gpr m s hagree hboard 4 (iSub rs2 rs1 rd) rd (s.reg rs1 - s.reg rs2) (by
    have hrg := hagree.regs.next (cpuAdvance s 4).pc
    have hexec := exec_RTYPE (setNextPC m (cpuAdvance s 4).pc) s hrg rs2 rs1 rd .SUB
    simpa [iSub] using hexec)
  obtain ⟨m', hm', hb', hag'⟩ := hret
  exact ⟨m', stepScalar_base m m' s hagree hboard hpc_m hwin4 hmap4 hmap2a hmap2b
    word hread4 hnotrvc' (iSub rs2 rs1 rd) hdec hm', hb', hag'⟩

private theorem step_base_divu {canRead : Addr → Nat → Bool} {span codeLen : Nat}
    {imgByte : Nat → BitVec 8}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hwin : RAMWindow base span) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < codeLen, s.mem (base + BitVec.ofNat 64 i) = imgByte i)
    (himgRead : ∀ q, Within base.toNat span q → canRead q 1 = true)
    (off : Nat) (heven : off % 2 = 0) (hoffC : off + 4 ≤ codeLen) (hoffS : off + 4 ≤ span)
    (word : BitVec 32) (rs2 rs1 rd : Reg)
    (hrw : (((imgByte (off + 3)).append (imgByte (off + 2))).append
      (imgByte (off + 1))).append (imgByte off) = word)
    (hnotrvc : isRVC ((imgByte (off + 1)).append (imgByte off)) = false)
    (hdec : (ext_decode word).run m = .ok (iDivu rs2 rs1 rd) m)
    (hpc : s.pc = base + BitVec.ofNat 64 off)
    (hrs2 : s.reg rs2 ≠ 0#64) :
    ∃ m', stepScalar.run m = .ok (some (iDivu rs2 rs1 rd)) m' ∧
      ScalarBoard m' ∧
      StateAgrees canRead m' (cpuPut (cpuAdvance s 4) rd (BitVec.ofNat 64 ((s.reg rs1).toNat / (s.reg rs2).toNat))) := by
  obtain ⟨hpc_m, hwin4, _, hmap4, hmap2a, hmap2b⟩ :=
    fetch_aligned_maps base hwin hba himgRead off 4 heven (Or.inr rfl) hoffS
  rw [← hpc] at hpc_m hwin4 hmap4 hmap2a hmap2b
  have hread4 : readValue s.mem s.pc 4 = word := by
    rw [hpc, img_read4 himg off hoffC, hrw]
  have hnotrvc' : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, img_read2 himg off (by omega)]; exact hnotrvc
  have hret := retire_gpr m s hagree hboard 4 (iDivu rs2 rs1 rd) rd
    (BitVec.ofNat 64 ((s.reg rs1).toNat / (s.reg rs2).toNat)) (by
      have hrg := hagree.regs.next (cpuAdvance s 4).pc
      exact exec_DIVU (setNextPC m (cpuAdvance s 4).pc) s hrg rs2 rs1 rd hrs2)
  obtain ⟨m', hm', hb', hag'⟩ := hret
  exact ⟨m', stepScalar_base m m' s hagree hboard hpc_m hwin4 hmap4 hmap2a hmap2b
    word hread4 hnotrvc' (iDivu rs2 rs1 rd) hdec hm', hb', hag'⟩

private theorem step_base_bltu {canRead : Addr → Nat → Bool} {span codeLen : Nat}
    {imgByte : Nat → BitVec 8}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hwin : RAMWindow base span) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < codeLen, s.mem (base + BitVec.ofNat 64 i) = imgByte i)
    (himgRead : ∀ q, Within base.toNat span q → canRead q 1 = true)
    (off : Nat) (heven : off % 2 = 0) (hoffC : off + 4 ≤ codeLen) (hoffS : off + 4 ≤ span)
    (word : BitVec 32) (imm : BitVec 13) (rs2 rs1 : Reg)
    (hrw : (((imgByte (off + 3)).append (imgByte (off + 2))).append
      (imgByte (off + 1))).append (imgByte off) = word)
    (hnotrvc : isRVC ((imgByte (off + 1)).append (imgByte off)) = false)
    (hdec : (ext_decode word).run m = .ok (iBltu imm rs2 rs1) m)
    (hpc : s.pc = base + BitVec.ofNat 64 off)
    (haligned : Sail.BitVec.access (s.pc + imm.signExtend 64) 0 = 0#1) :
    ∃ m', stepScalar.run m = .ok (some (iBltu imm rs2 rs1)) m' ∧
      ScalarBoard m' ∧
      StateAgrees canRead m'
        (if (s.reg rs1).toNat < (s.reg rs2).toNat then { s with pc := s.pc + imm.signExtend 64 }
         else cpuAdvance s 4) := by
  obtain ⟨hpc_m, hwin4, _, hmap4, hmap2a, hmap2b⟩ :=
    fetch_aligned_maps base hwin hba himgRead off 4 heven (Or.inr rfl) hoffS
  rw [← hpc] at hpc_m hwin4 hmap4 hmap2a hmap2b
  have hread4 : readValue s.mem s.pc 4 = word := by
    rw [hpc, img_read4 himg off hoffC, hrw]
  have hnotrvc' : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, img_read2 himg off (by omega)]; exact hnotrvc
  have hret := retire_branch m s hagree hboard 4 (iBltu imm rs2 rs1)
    (decide ((s.reg rs1).toNat < (s.reg rs2).toNat)) (s.pc + imm.signExtend 64) (by
      have hbd := (hboard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 4).pc)).bare
      have hrg := hagree.regs.next (cpuAdvance s 4).pc
      have hexec := exec_BLTU (setNextPC m (cpuAdvance s 4).pc) s hrg hbd imm rs2 rs1 haligned
      simpa [iBltu] using hexec)
  obtain ⟨m', hm', hb', hag'⟩ := hret
  refine ⟨m', stepScalar_base m m' s hagree hboard hpc_m hwin4 hmap4 hmap2a hmap2b
    word hread4 hnotrvc' (iBltu imm rs2 rs1) hdec hm', hb', ?_⟩
  by_cases hlt : (s.reg rs1).toNat < (s.reg rs2).toNat
  · simpa [hlt] using hag'
  · simpa [hlt, cpuAdvance] using hag'

private theorem step_base_bgeu {canRead : Addr → Nat → Bool} {span codeLen : Nat}
    {imgByte : Nat → BitVec 8}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hwin : RAMWindow base span) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < codeLen, s.mem (base + BitVec.ofNat 64 i) = imgByte i)
    (himgRead : ∀ q, Within base.toNat span q → canRead q 1 = true)
    (off : Nat) (heven : off % 2 = 0) (hoffC : off + 4 ≤ codeLen) (hoffS : off + 4 ≤ span)
    (word : BitVec 32) (imm : BitVec 13) (rs2 rs1 : Reg)
    (hrw : (((imgByte (off + 3)).append (imgByte (off + 2))).append
      (imgByte (off + 1))).append (imgByte off) = word)
    (hnotrvc : isRVC ((imgByte (off + 1)).append (imgByte off)) = false)
    (hdec : (ext_decode word).run m = .ok (iBgeu imm rs2 rs1) m)
    (hpc : s.pc = base + BitVec.ofNat 64 off)
    (himm2 : (imm.signExtend 64).toNat % 2 = 0) :
    ∃ m', stepScalar.run m = .ok (some (iBgeu imm rs2 rs1)) m' ∧
      ScalarBoard m' ∧
      StateAgrees canRead m'
        (if (s.reg rs2).toNat ≤ (s.reg rs1).toNat then { s with pc := s.pc + imm.signExtend 64 }
         else cpuAdvance s 4) := by
  obtain ⟨hpc_m, hwin4, _, hmap4, hmap2a, hmap2b⟩ :=
    fetch_aligned_maps base hwin hba himgRead off 4 heven (Or.inr rfl) hoffS
  rw [← hpc] at hpc_m hwin4 hmap4 hmap2a hmap2b
  have hread4 : readValue s.mem s.pc 4 = word := by
    rw [hpc, img_read4 himg off hoffC, hrw]
  have hnotrvc' : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, img_read2 himg off (by omega)]; exact hnotrvc
  have hret := retire_branch m s hagree hboard 4 (iBgeu imm rs2 rs1)
    (decide ((s.reg rs2).toNat ≤ (s.reg rs1).toNat)) (s.pc + imm.signExtend 64) (by
      have hbd := hboard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 4).pc)
      have hrg := hagree.regs.next (cpuAdvance s 4).pc
      have hexec := run_BTYPE_BGEU (setNextPC m (cpuAdvance s 4).pc) s hrg hbd rs1 rs2 imm himm2 hpc_m
      simpa [iBgeu] using hexec)
  obtain ⟨m', hm', hb', hag'⟩ := hret
  refine ⟨m', stepScalar_base m m' s hagree hboard hpc_m hwin4 hmap4 hmap2a hmap2b
    word hread4 hnotrvc' (iBgeu imm rs2 rs1) hdec hm', hb', ?_⟩
  by_cases hle : (s.reg rs2).toNat ≤ (s.reg rs1).toNat
  · simpa [hle] using hag'
  · simpa [hle, cpuAdvance] using hag'

private theorem step_rvc_ld {canRead : Addr → Nat → Bool} {span codeLen : Nat}
    {imgByte : Nat → BitVec 8}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hwin : RAMWindow base span) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < codeLen, s.mem (base + BitVec.ofNat 64 i) = imgByte i)
    (himgRead : ∀ q, Within base.toNat span q → canRead q 1 = true)
    (off : Nat) (heven : off % 2 = 0) (hoffC : off + 2 ≤ codeLen) (hoffS : off + 4 ≤ span)
    (half : BitVec 16) (rdC : cregidx) (rd : Reg)
    (hrw : (imgByte (off + 1)).append (imgByte off) = half)
    (hrvc : isRVC half = true)
    (hdec : (ext_decode_compressed half).run m = .ok (iCld rdC) m)
    (hcreg : creg2reg_idx rdC = .Regidx rd)
    (hpc : s.pc = base + BitVec.ofNat 64 off)
    (hwin_g : RAMWindow (s.reg 10#5 + 8#64) 8)
    (hal_g : (s.reg 10#5 + 8#64).toNat % 8 = 0)
    (hspan_g : canReadSpan canRead (s.reg 10#5 + 8#64) 8 = true) :
    ∃ m', stepScalar.run m = .ok (some (iCld rdC)) m' ∧
      ScalarBoard m' ∧
      StateAgrees canRead m' (cpuPut (cpuAdvance s 2) rd (read64Mem s.mem (s.reg 10#5 + 8#64))) := by
  obtain ⟨hpc_m, hwin2, hwin4, hmap4, hmap2a, _⟩ :=
    fetch_aligned_maps base hwin hba himgRead off 2 heven (Or.inl rfl) hoffS
  rw [← hpc] at hpc_m hwin2 hwin4 hmap4 hmap2a
  have hread2 : readValue s.mem s.pc 2 = half := by
    rw [hpc, img_read2 himg off hoffC, hrw]
  have hret := retire_gpr_expanded m s hagree hboard 2 (iCld rdC)
    (.Make_instruction_L (.LOAD (8#12, .Regidx 10#5, .Regidx rd, false, 8))) rd
    (read64Mem s.mem (s.reg 10#5 + 8#64)) (by
      simp only [executeSupported, executeScalar, Option.getD_some, hcreg]
      have himm8 : (zero_extend (1#5 +++ 0#3) : BitVec 12) = 8#12 := by decide
      have hcr2 : creg2reg_idx (.Cregidx 2#3) = .Regidx 10#5 := by rfl
      rw [himm8, hcr2]; rfl)
    (by
      have hbd := hboard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 2).pc)
      have hrg := hagree.regs.next (cpuAdvance s 2).pc
      have hrm := hagree.ram.of_mem_eq (after := setNextPC m (cpuAdvance s 2).pc) rfl
      simpa using execute_LOAD8_RAM (setNextPC m (cpuAdvance s 2).pc) s 10#5 rd 8#12
        hbd hrg hrm hwin_g hal_g hspan_g)
  obtain ⟨m', hm', hb', hag'⟩ := hret
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hpc_m hwin2 hwin4 hmap2a hmap4
    half hread2 hrvc (iCld rdC) hdec hm', hb', hag'⟩

private theorem step_rvc_sd {canRead : Addr → Nat → Bool} {span codeLen : Nat}
    {imgByte : Nat → BitVec 8}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hwin : RAMWindow base span) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < codeLen, s.mem (base + BitVec.ofNat 64 i) = imgByte i)
    (himgRead : ∀ q, Within base.toNat span q → canRead q 1 = true)
    (off : Nat) (heven : off % 2 = 0) (hoffC : off + 2 ≤ codeLen) (hoffS : off + 4 ≤ span)
    (hrw : (imgByte (off + 1)).append (imgByte off) = 0xe50c#16)
    (hpc : s.pc = base + BitVec.ofNat 64 off)
    (hwin_g : RAMWindow (s.reg 10#5 + 8#64) 8)
    (hal_g : (s.reg 10#5 + 8#64).toNat % 8 = 0) :
    ∃ m', stepScalar.run m = .ok (some iCsd) m' ∧
      ScalarBoard m' ∧
      StateAgrees canRead m'
        { cpuAdvance s 2 with mem := store64Mem s.mem (s.reg 10#5 + 8#64) (s.reg 11#5) } := by
  obtain ⟨hpc_m, hwin2, hwin4, hmap4, hmap2a, _⟩ :=
    fetch_aligned_maps base hwin hba himgRead off 2 heven (Or.inl rfl) hoffS
  rw [← hpc] at hpc_m hwin2 hwin4 hmap4 hmap2a
  have hread2 : readValue s.mem s.pc 2 = 0xe50c#16 := by
    rw [hpc, img_read2 himg off hoffC, hrw]
  let pc := (cpuAdvance s 2).pc
  let next := setNextPC m pc
  have boardNext := hboard.of_system (SystemRegistersAgree.setNextPC m pc)
  have regsNext := hagree.regs.next pc
  have ramNext := hagree.ram.of_mem_eq (after := next) rfl
  obtain ⟨written, hexec, hregs, hram'⟩ :=
    execute_STORE8_RAM next s 11#5 10#5 8#12 boardNext regsNext ramNext hwin_g hal_g
  have hexp : (executeSupported iCsd).run next =
      .ok (.ExecuteAs (.Make_instruction_S (.STORE (8#12, .Regidx 11#5, .Regidx 10#5, 8)))) next := by
    simp only [executeSupported, executeScalar, Option.getD_some]
    have himm8 : (zero_extend (1#5 +++ 0#3) : BitVec 12) = 8#12 := by decide
    have hcr2 : creg2reg_idx (.Cregidx 2#3) = .Regidx 10#5 := by rfl
    have hcr3 : creg2reg_idx (.Cregidx 3#3) = .Regidx 11#5 := by rfl
    rw [himm8, hcr2, hcr3]; rfl
  have hret : (retireScalar 2 iCsd).run m = .ok true (setPC written pc) := by
    dsimp only [next, pc] at hexec hexp
    simp only [retireScalar, run_bind, run_get_arch_pc m s hagree.regs, run_set_next_pc, ← cpuAdvance_pc,
      hexp, run_pure, hexec, run_pure]
    dsimp only [pc]
    rw [run_tick_pc _ (cpuAdvance s 2).pc (by rw [hregs]; exact lookup_setNextPC m _)]
  have hb' := (boardNext.of_regs_eq hregs).of_system (SystemRegistersAgree.setPC written pc)
  have hag' : StateAgrees canRead (setPC written pc)
      { cpuAdvance s 2 with mem := store64Mem s.mem (s.reg 10#5 + 8#64) (s.reg 11#5) } := by
    refine ⟨⟨((SailData.RegistersAgree.of_regs_eq regsNext hregs).setPC pc).pc,
      ((SailData.RegistersAgree.of_regs_eq regsNext hregs).setPC pc).gprs⟩, ?_⟩
    exact hram'.of_mem_eq rfl
  exact ⟨setPC written pc, stepScalar_rvc m (setPC written pc) s hagree hboard hpc_m hwin2 hwin4 hmap2a hmap4
    0xe50c#16 hread2 (by decide) iCsd (dec_csd m hboard) hret, hb', hag'⟩

private theorem step_rvc_andi {canRead : Addr → Nat → Bool} {span codeLen : Nat}
    {imgByte : Nat → BitVec 8}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hwin : RAMWindow base span) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < codeLen, s.mem (base + BitVec.ofNat 64 i) = imgByte i)
    (himgRead : ∀ q, Within base.toNat span q → canRead q 1 = true)
    (off : Nat) (heven : off % 2 = 0) (hoffC : off + 2 ≤ codeLen) (hoffS : off + 4 ≤ span)
    (hrw : (imgByte (off + 1)).append (imgByte off) = match p with | .mainnet => 0x8afd#16 | .minimal => 0x8a9d#16)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    ∃ m', stepScalar.run m = .ok (some (iAndi p)) m' ∧
      ScalarBoard m' ∧
      StateAgrees canRead m'
        (cpuPut (cpuAdvance s 2) 13#5 (s.reg 13#5 &&&
          (match p with | .mainnet => 31#6 | .minimal => 7#6).signExtend 64)) := by
  obtain ⟨hpc_m, hwin2, hwin4, hmap4, hmap2a, _⟩ :=
    fetch_aligned_maps base hwin hba himgRead off 2 heven (Or.inl rfl) hoffS
  rw [← hpc] at hpc_m hwin2 hwin4 hmap4 hmap2a
  cases p
  · have hread2 : readValue s.mem s.pc 2 = 0x8afd#16 := by
      rw [hpc, img_read2 himg off hoffC, hrw]
    have hret := retire_gpr_expanded m s hagree hboard 2 (iAndi .mainnet)
      (.Make_instruction_I (.ITYPE ((31#6 : BitVec 6).signExtend 12, .Regidx 13#5, .Regidx 13#5, .ANDI))) 13#5
      (s.reg 13#5 &&& (31#6 : BitVec 6).signExtend 64) (by
        simp only [executeSupported, executeScalar, Option.getD_some]
        have hcr5 : creg2reg_idx (.Cregidx 5#3) = .Regidx 13#5 := by rfl
        rw [hcr5]; rfl)
      (by
        have hrg := hagree.regs.next (cpuAdvance s 2).pc
        have hexec := exec_ITYPE (setNextPC m (cpuAdvance s 2).pc) s hrg ((31#6 : BitVec 6).signExtend 12) 13#5 13#5 .ANDI
        have hse : ((31#6 : BitVec 6).signExtend 12 : BitVec 12).signExtend 64 = (31#6 : BitVec 6).signExtend 64 := by decide
        simpa [Sail.BitVec.signExtend, hse] using hexec)
    obtain ⟨m', hm', hb', hag'⟩ := hret
    exact ⟨m', stepScalar_rvc m m' s hagree hboard hpc_m hwin2 hwin4 hmap2a hmap4
      0x8afd#16 hread2 (by decide) (iAndi .mainnet) (dec_andi_mainnet m hboard) hm', hb', hag'⟩
  · have hread2 : readValue s.mem s.pc 2 = 0x8a9d#16 := by
      rw [hpc, img_read2 himg off hoffC, hrw]
    have hret := retire_gpr_expanded m s hagree hboard 2 (iAndi .minimal)
      (.Make_instruction_I (.ITYPE ((7#6 : BitVec 6).signExtend 12, .Regidx 13#5, .Regidx 13#5, .ANDI))) 13#5
      (s.reg 13#5 &&& (7#6 : BitVec 6).signExtend 64) (by
        simp only [executeSupported, executeScalar, Option.getD_some]
        have hcr5 : creg2reg_idx (.Cregidx 5#3) = .Regidx 13#5 := by rfl
        rw [hcr5]; rfl)
      (by
        have hrg := hagree.regs.next (cpuAdvance s 2).pc
        have hexec := exec_ITYPE (setNextPC m (cpuAdvance s 2).pc) s hrg ((7#6 : BitVec 6).signExtend 12) 13#5 13#5 .ANDI
        have hse : ((7#6 : BitVec 6).signExtend 12 : BitVec 12).signExtend 64 = (7#6 : BitVec 6).signExtend 64 := by decide
        simpa [Sail.BitVec.signExtend, hse] using hexec)
    obtain ⟨m', hm', hb', hag'⟩ := hret
    exact ⟨m', stepScalar_rvc m m' s hagree hboard hpc_m hwin2 hwin4 hmap2a hmap4
      0x8a9d#16 hread2 (by decide) (iAndi .minimal) (dec_andi_minimal m hboard) hm', hb', hag'⟩

private theorem step_rvc_bnez {canRead : Addr → Nat → Bool} {span codeLen : Nat}
    {imgByte : Nat → BitVec 8}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hwin : RAMWindow base span) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < codeLen, s.mem (base + BitVec.ofNat 64 i) = imgByte i)
    (himgRead : ∀ q, Within base.toNat span q → canRead q 1 = true)
    (off : Nat) (heven : off % 2 = 0) (hoffC : off + 2 ≤ codeLen) (hoffS : off + 4 ≤ span)
    (hrw : (imgByte (off + 1)).append (imgByte off) = 0xe691#16)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    ∃ m', stepScalar.run m = .ok (some iBnez) m' ∧
      ScalarBoard m' ∧
      StateAgrees canRead m'
        (if s.reg 13#5 ≠ 0#64 then { s with pc := s.pc + 12#64 } else cpuAdvance s 2) := by
  obtain ⟨hpc_m, hwin2, hwin4, hmap4, hmap2a, _⟩ :=
    fetch_aligned_maps base hwin hba himgRead off 2 heven (Or.inl rfl) hoffS
  rw [← hpc] at hpc_m hwin2 hwin4 hmap4 hmap2a
  have hread2 : readValue s.mem s.pc 2 = 0xe691#16 := by
    rw [hpc, img_read2 himg off hoffC, hrw]
  have hexp : (executeSupported iBnez).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs (.Make_instruction_B (.BTYPE (12#13, .Regidx 0#5, .Regidx 13#5, .BNE))))
        (setNextPC m (cpuAdvance s 2).pc) := by
    simp only [executeSupported, executeScalar, Option.getD_some]
    have hcr5 : creg2reg_idx (.Cregidx 5#3) = .Regidx 13#5 := by rfl
    have hz : zreg = .Regidx 0#5 := rfl
    have himm : sign_extend (m := 13) (6#8 ++ 0#1) = 12#13 := by decide
    rw [hcr5, hz, himm]; rfl
  have hse12 : (12#13 : BitVec 13).signExtend 64 = 12#64 := by decide
  have himm2 : ((12#13 : BitVec 13).signExtend 64).toNat % 2 = 0 := by decide
  have hret := retire_branch_expanded m s hagree hboard 2 iBnez
    (.Make_instruction_B (.BTYPE (12#13, .Regidx 0#5, .Regidx 13#5, .BNE)))
    (decide (s.reg 13#5 ≠ 0#64)) (s.pc + 12#64) hexp (by
      have hbd := hboard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 2).pc)
      have hrg := hagree.regs.next (cpuAdvance s 2).pc
      have hexec := run_BTYPE_BNE (setNextPC m (cpuAdvance s 2).pc) s hrg hbd 13#5 0#5 12#13 himm2 hpc_m
      simpa [CPU.reg, hse12] using hexec)
  obtain ⟨m', hm', hb', hag'⟩ := hret
  refine ⟨m', stepScalar_rvc m m' s hagree hboard hpc_m hwin2 hwin4 hmap2a hmap4
    0xe691#16 hread2 (by decide) iBnez (dec_bnez m hboard) hm', hb', ?_⟩
  by_cases hnz : s.reg 13#5 ≠ 0#64
  · simpa [hnz] using hag'
  · simpa [hnz, cpuAdvance] using hag'

private theorem signExtend_cj_imm (imm11 : BitVec 11) :
    ((sign_extend (m := 21) (imm11 ++ 0#1) : BitVec 21)).signExtend 64 =
      (imm11 ++ 0#1).signExtend 64 := by
  have hmsb : (BitVec.signExtend 21 (imm11 ++ 0#1)).msb = (imm11 ++ 0#1).msb := by
    simp only [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_signExtend]
    simp
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [sign_extend, Sail.BitVec.signExtend, BitVec.getLsbD_signExtend, hk, decide_true]
  by_cases h21 : k < 21
  · simp only [h21, ↓reduceIte]
    by_cases h12 : k < 12
    · simp [h12]
    · simp [h12, BitVec.msb_eq_getLsbD_last]
  · simp only [h21, ↓reduceIte, show ¬(k < 12) by omega, hmsb]

private theorem cj_imm_even (imm11 : BitVec 11) :
    ((imm11 ++ 0#1).signExtend 64).toNat % 2 = 0 := by
  have h0 : ((imm11 ++ 0#1).signExtend 64)[0] = false := by
    simp only [BitVec.getElem_signExtend, show (0 : Nat) < 12 by omega, ↓reduceDIte]
    rw [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_append]
    simp
  rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero] at h0
  rcases Nat.mod_two_eq_zero_or_one ((imm11 ++ 0#1).signExtend 64).toNat with h | h
  · exact h
  · simp [h] at h0

private theorem step_rvc_cj {canRead : Addr → Nat → Bool} {span codeLen : Nat}
    {imgByte : Nat → BitVec 8}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hwin : RAMWindow base span) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < codeLen, s.mem (base + BitVec.ofNat 64 i) = imgByte i)
    (himgRead : ∀ q, Within base.toNat span q → canRead q 1 = true)
    (off : Nat) (heven : off % 2 = 0) (hoffC : off + 2 ≤ codeLen) (hoffS : off + 4 ≤ span)
    (imm11 : BitVec 11)
    (hrw : (imgByte (off + 1)).append (imgByte off) = cjWord imm11)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    ∃ m', stepScalar.run m = .ok (some (.Make_instruction_C (.C_J imm11))) m' ∧
      ScalarBoard m' ∧
      StateAgrees canRead m' { s with pc := s.pc + (imm11 ++ 0#1).signExtend 64 } := by
  obtain ⟨hpc_m, hwin2, hwin4, hmap4, hmap2a, _⟩ :=
    fetch_aligned_maps base hwin hba himgRead off 2 heven (Or.inl rfl) hoffS
  rw [← hpc] at hpc_m hwin2 hwin4 hmap4 hmap2a
  have hread2 : readValue s.mem s.pc 2 = cjWord imm11 := by
    rw [hpc, img_read2 himg off hoffC, hrw]
  have hexp : (executeSupported (.Make_instruction_C (.C_J imm11))).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs (.Make_instruction_J (.JAL (sign_extend (m := 21) (imm11 ++ 0#1), .Regidx 0#5))))
        (setNextPC m (cpuAdvance s 2).pc) := by
    dsimp only [executeSupported, executeScalar]
    rfl
  have hret := retire_jump_expanded m s hagree hboard 2 (.Make_instruction_C (.C_J imm11))
    (.Make_instruction_J (.JAL (sign_extend (m := 21) (imm11 ++ 0#1), .Regidx 0#5)))
    (s.pc + (imm11 ++ 0#1).signExtend 64) hexp (by
      have hbd := hboard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 2).pc)
      have hrg := hagree.regs.next (cpuAdvance s 2).pc
      have hexec := run_JAL (setNextPC m (cpuAdvance s 2).pc) s hrg hbd 0#5
        (sign_extend (m := 21) (imm11 ++ 0#1)) (cpuAdvance s 2).pc
        (lookup_setNextPC m (cpuAdvance s 2).pc)
        (by rw [signExtend_cj_imm]; exact cj_imm_even imm11) hpc_m
      simpa [signExtend_cj_imm] using hexec)
  obtain ⟨m', hm', hb', hag'⟩ := hret
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hpc_m hwin2 hwin4 hmap2a hmap4
    (cjWord imm11) hread2 (cj_isRVC imm11) (.Make_instruction_C (.C_J imm11)) (dec_cj m hboard imm11) hm',
    hb', hag'⟩

private theorem step_rvc_jr {canRead : Addr → Nat → Bool} {span codeLen : Nat}
    {imgByte : Nat → BitVec 8}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hwin : RAMWindow base span) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < codeLen, s.mem (base + BitVec.ofNat 64 i) = imgByte i)
    (himgRead : ∀ q, Within base.toNat span q → canRead q 1 = true)
    (off : Nat) (heven : off % 2 = 0) (hoffC : off + 2 ≤ codeLen) (hoffS : off + 4 ≤ span)
    (hrw : (imgByte (off + 1)).append (imgByte off) = 0x8082#16)
    (hpc : s.pc = base + BitVec.ofNat 64 off)
    (hra : (s.reg 1#5).toNat % 2 = 0) :
    ∃ m', stepScalar.run m = .ok (some iJr) m' ∧
      ScalarBoard m' ∧
      StateAgrees canRead m' { s with pc := s.reg 1#5 &&& ~~~(1 : Addr) } := by
  obtain ⟨hpc_m, hwin2, hwin4, hmap4, hmap2a, _⟩ :=
    fetch_aligned_maps base hwin hba himgRead off 2 heven (Or.inl rfl) hoffS
  rw [← hpc] at hpc_m hwin2 hwin4 hmap4 hmap2a
  have hread2 : readValue s.mem s.pc 2 = 0x8082#16 := by
    rw [hpc, img_read2 himg off hoffC, hrw]
  have hmask : s.reg 1#5 &&& ~~~(1 : Addr) = s.reg 1#5 := by
    apply BitVec.eq_of_getElem_eq
    intro i hi
    by_cases hi0 : i = 0
    · subst hi0
      have h0 : (s.reg 1#5)[0] = false := by
        simp only [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero, hra]; rfl
      simp [h0]
    · have hm : (18446744073709551614#64 : Addr)[i] = true := by
        revert hi hi0; revert i; decide
      simp only [BitVec.getElem_and, show (~~~(1 : Addr)) = 18446744073709551614#64 from rfl, hm,
        Bool.and_true]
  have hexp : (executeSupported iJr).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs (.Make_instruction_J (.JALR (0#12, .Regidx 1#5, .Regidx 0#5))))
        (setNextPC m (cpuAdvance s 2).pc) := by
    dsimp only [executeSupported, executeScalar]
    rfl
  have hret := retire_jump_expanded m s hagree hboard 2 iJr
    (.Make_instruction_J (.JALR (0#12, .Regidx 1#5, .Regidx 0#5)))
    (s.reg 1#5) hexp (by
      have hbd := hboard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 2).pc)
      have hrg := hagree.regs.next (cpuAdvance s 2).pc
      exact run_JALR_zero (setNextPC m (cpuAdvance s 2).pc) s hrg hbd 1#5 0#5
        (cpuAdvance s 2).pc (lookup_setNextPC m (cpuAdvance s 2).pc) hra)
  obtain ⟨m', hm', hb', hag'⟩ := hret
  refine ⟨m', stepScalar_rvc m m' s hagree hboard hpc_m hwin2 hwin4 hmap2a hmap4
    0x8082#16 hread2 (by decide) iJr (dec_jr m hboard) hm', hb', ?_⟩
  rw [hmask]; exact hag'

/-! ### Callee (`lantern_update_checkpoints`) Trace Shape -/

private def ucRawWord (off : Nat) : BitVec 32 :=
  (((ucLinkedByte (off + 3)).append (ucLinkedByte (off + 2))).append
    (ucLinkedByte (off + 1))).append (ucLinkedByte off)

private def ucRawHalf (off : Nat) : BitVec 16 :=
  (ucLinkedByte (off + 1)).append (ucLinkedByte off)

section UcRawWords
set_option maxRecDepth 200000
private theorem uc_rw_00 : ucRawWord 0x00 = 0x01850693#32 := by decide
private theorem uc_rw_04 : ucRawWord 0x04 = 0x0005b803#32 := by decide
private theorem uc_rw_08 : ucRawWord 0x08 = 0x0006b883#32 := by decide
private theorem uc_rw_0c : ucRawWord 0x0c = 0x0308f663#32 := by decide
private theorem uc_rw_10 : ucRawWord 0x10 = 0x0005b803#32 := by decide
private theorem uc_rw_14 : ucRawWord 0x14 = 0x0085b883#32 := by decide
private theorem uc_rw_18 : ucRawWord 0x18 = 0x0106b023#32 := by decide
private theorem uc_rw_1c : ucRawWord 0x1c = 0x0116b423#32 := by decide
private theorem uc_rw_20 : ucRawWord 0x20 = 0x0105b803#32 := by decide
private theorem uc_rw_24 : ucRawWord 0x24 = 0x0185b883#32 := by decide
private theorem uc_rw_28 : ucRawWord 0x28 = 0x0106b823#32 := by decide
private theorem uc_rw_2c : ucRawWord 0x2c = 0x0116bc23#32 := by decide
private theorem uc_rw_30 : ucRawWord 0x30 = 0x0205b803#32 := by decide
private theorem uc_rw_34 : ucRawWord 0x34 = 0x0306b023#32 := by decide
private theorem uc_rw_38 : ucRawWord 0x38 = 0x04050693#32 := by decide
private theorem uc_rw_3c : ucRawWord 0x3c = 0x00063803#32 := by decide
private theorem uc_rw_40 : ucRawWord 0x40 = 0x0006b883#32 := by decide
private theorem uc_rw_44 : ucRawWord 0x44 = 0x0308f663#32 := by decide
private theorem uc_rw_48 : ucRawWord 0x48 = 0x00063803#32 := by decide
private theorem uc_rw_4c : ucRawWord 0x4c = 0x00863883#32 := by decide
private theorem uc_rw_50 : ucRawWord 0x50 = 0x0106b023#32 := by decide
private theorem uc_rw_54 : ucRawWord 0x54 = 0x0116b423#32 := by decide
private theorem uc_rw_58 : ucRawWord 0x58 = 0x01063803#32 := by decide
private theorem uc_rw_5c : ucRawWord 0x5c = 0x01863883#32 := by decide
private theorem uc_rw_60 : ucRawWord 0x60 = 0x0106b823#32 := by decide
private theorem uc_rw_64 : ucRawWord 0x64 = 0x0116bc23#32 := by decide
private theorem uc_rw_68 : ucRawWord 0x68 = 0x02063803#32 := by decide
private theorem uc_rw_6c : ucRawWord 0x6c = 0x0306b023#32 := by decide
private theorem uc_rw_70 : ucRawHalf 0x70 = 0x8082#16 := by decide
end UcRawWords

section UcDecodes
set_option maxRecDepth 1000000
set_option maxHeartbeats 40000000

private theorem uc_dec_addi24 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x01850693#32).run m = .ok (iAddi 24#12 10#5 13#5) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem uc_dec_addi64 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x04050693#32).run m = .ok (iAddi 64#12 10#5 13#5) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem uc_dec_bgeu (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0308f663#32).run m = .ok (iBgeu 44#13 16#5 17#5) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem uc_dec_ld17_0 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0006b883#32).run m = .ok (iLd 0#12 13#5 17#5) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem uc_dec_ld11_0 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0005b803#32).run m = .ok (iLd 0#12 11#5 16#5) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem uc_dec_ld11_8 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0085b883#32).run m = .ok (iLd 8#12 11#5 17#5) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem uc_dec_ld11_16 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0105b803#32).run m = .ok (iLd 16#12 11#5 16#5) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem uc_dec_ld11_24 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0185b883#32).run m = .ok (iLd 24#12 11#5 17#5) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem uc_dec_ld11_32 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0205b803#32).run m = .ok (iLd 32#12 11#5 16#5) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem uc_dec_ld12_0 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00063803#32).run m = .ok (iLd 0#12 12#5 16#5) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem uc_dec_ld12_8 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00863883#32).run m = .ok (iLd 8#12 12#5 17#5) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem uc_dec_ld12_16 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x01063803#32).run m = .ok (iLd 16#12 12#5 16#5) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem uc_dec_ld12_24 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x01863883#32).run m = .ok (iLd 24#12 12#5 17#5) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem uc_dec_ld12_32 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x02063803#32).run m = .ok (iLd 32#12 12#5 16#5) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem uc_dec_sd0 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0106b023#32).run m = .ok (iSd 0#12 16#5 13#5) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem uc_dec_sd8 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0116b423#32).run m = .ok (iSd 8#12 17#5 13#5) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem uc_dec_sd16 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0106b823#32).run m = .ok (iSd 16#12 16#5 13#5) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem uc_dec_sd24 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0116bc23#32).run m = .ok (iSd 24#12 17#5 13#5) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem uc_dec_sd32 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0306b023#32).run m = .ok (iSd 32#12 16#5 13#5) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

end UcDecodes

private def expectedUCAccesses (m : Lantern.Reference.Memory) (storeAddr : Nat) : List DataAccess :=
  let justPtr := storeAddr + 24
  let jNew := storeAddr + 104
  let finPtr := storeAddr + 64
  let fNew := storeAddr + 144
  (if u64At m justPtr < u64At m jNew then
    [⟨false, addr jNew, 8⟩, ⟨false, addr justPtr, 8⟩,
     ⟨false, addr jNew, 8⟩, ⟨false, addr (jNew + 8), 8⟩,
     ⟨true, addr justPtr, 8⟩, ⟨true, addr (justPtr + 8), 8⟩,
     ⟨false, addr (jNew + 16), 8⟩, ⟨false, addr (jNew + 24), 8⟩,
     ⟨true, addr (justPtr + 16), 8⟩, ⟨true, addr (justPtr + 24), 8⟩,
     ⟨false, addr (jNew + 32), 8⟩, ⟨true, addr (justPtr + 32), 8⟩]
  else
    [⟨false, addr jNew, 8⟩, ⟨false, addr justPtr, 8⟩]) ++
  (if u64At m finPtr < u64At m fNew then
    [⟨false, addr fNew, 8⟩, ⟨false, addr finPtr, 8⟩,
     ⟨false, addr fNew, 8⟩, ⟨false, addr (fNew + 8), 8⟩,
     ⟨true, addr finPtr, 8⟩, ⟨true, addr (finPtr + 8), 8⟩,
     ⟨false, addr (fNew + 16), 8⟩, ⟨false, addr (fNew + 24), 8⟩,
     ⟨true, addr (finPtr + 16), 8⟩, ⟨true, addr (finPtr + 24), 8⟩,
     ⟨false, addr (fNew + 32), 8⟩, ⟨true, addr (finPtr + 32), 8⟩]
  else
    [⟨false, addr fNew, 8⟩, ⟨false, addr finPtr, 8⟩])

private def expectedUCSteps (m : Lantern.Reference.Memory) (storeAddr : Nat) : Nat :=
  (if u64At m (storeAddr + 24) < u64At m (storeAddr + 104) then 14 else 4) +
  (if u64At m (storeAddr + 64) < u64At m (storeAddr + 144) then 14 else 4) + 1

private theorem uc_step_prepend {canRead : Addr → Nat → Bool}
    {m0 m1 mf : SailMachine} {s0 s1 sf : CPU} {ins : instruction} {evs : List Event}
    (hnret : Lantern.RISCV64.lantern_update_checkpoints.instRet ins = false)
    (hstep : stepScalar.run m0 = .ok (some ins) m1)
    (hs1 : s1 = Lantern.RISCV64.lantern_update_checkpoints.cpuStep s0 ins)
    (hag1 : StateAgrees canRead m1 s1)
    (hrest : ucWalk canRead m1 s1 mf sf evs) :
    ucWalk canRead m0 s0 mf sf
      (⟨s0.pc, s0.reg 2#5, Lantern.RISCV64.lantern_update_checkpoints.dataAccessesAt s0 ins, none⟩ :: evs) :=
  GenericSailWalk.step hnret hstep hs1 hag1 hrest

private theorem canReadSpan_of_all {canRead : Addr → Nat → Bool}
    (a : Addr) (n : Nat) (h : ∀ j < n, canRead (a + BitVec.ofNat 64 j) 1 = true) :
    canReadSpan canRead a n = true := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    simp only [canReadSpan, Bool.and_eq_true]
    refine ⟨by simpa using h 0 (by omega), ih (a + 1#64) (fun j hj => ?_)⟩
    have hadd : a + 1#64 + BitVec.ofNat 64 j = a + BitVec.ofNat 64 (j + 1) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm 1 j]
    rw [hadd]
    exact h (j + 1) (by omega)

private theorem cpuPut_reg_ne (s : CPU) {r r' : Reg} (h0 : r' ≠ 0#5) (hne : r' ≠ r) (v : Addr) :
    (cpuPut s r v).reg r' = s.reg r' := by
  rw [cpuPut_reg, ite_eq_right (by simpa using h0), ite_eq_right hne]

private theorem cpuPut_reg_eq (s : CPU) {r : Reg} (h0 : r ≠ 0#5) (v : Addr) :
    (cpuPut s r v).reg r = v := by
  rw [cpuPut_reg, ite_eq_right (by simpa using h0)]; simp only [↓reduceIte]

private theorem lp64dPreserved_ne_0 {r : Nat} (hr : r ∈ lp64dPreservedRegs) :
    BitVec.ofNat 5 r ≠ 0#5 := by
  intro h
  have ht := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat] at ht
  simp only [lp64dPreservedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
  omega

private theorem readLE_congr_mem (m₁ m₂ : Lantern.Reference.Memory) (base : Nat) :
    ∀ w off, (∀ j < w, m₁ (addr (base + off + j)) = m₂ (addr (base + off + j))) →
      readLE m₁ (base + off) w = readLE m₂ (base + off) w
  | 0, _, _ => rfl
  | w + 1, off, hb => by
    have ih := readLE_congr_mem m₁ m₂ base w (off + 1) (fun j hj => by
      have h1 := hb (j + 1) (by omega)
      rwa [show base + off + (j + 1) = base + (off + 1) + j by omega] at h1)
    have h0 := hb 0 (by omega)
    simp only [Nat.add_zero] at h0
    have hbyte : byteAt m₁ (base + off) = byteAt m₂ (base + off) := UInt8.eq_of_toBitVec_eq h0
    simp only [readLE, Nat.add_assoc, hbyte, ih]

private theorem u64At_congr_mem (m₁ m₂ : Lantern.Reference.Memory) (a : Nat)
    (h : ∀ j < 8, m₁ (addr (a + j)) = m₂ (addr (a + j))) :
    u64At m₁ a = u64At m₂ a :=
  readLE_congr_mem m₁ m₂ a 8 0 (by simpa using h)

private theorem cpu_with_mem_reg (s : CPU) (m : Lantern.Reference.Memory) (r : Reg) :
    ({ s with mem := m } : CPU).reg r = s.reg r := rfl

private theorem cpu_with_pc_reg (s : CPU) (pc : Addr) (r : Reg) :
    ({ s with pc := pc } : CPU).reg r = s.reg r := rfl

private theorem cpu_with_pc_mem (s : CPU) (pc : Addr) :
    ({ s with pc := pc } : CPU).mem = s.mem := rfl

private theorem cpu_with_mem_mem (s : CPU) (m : Lantern.Reference.Memory) :
    ({ s with mem := m } : CPU).mem = m := rfl

private theorem mem_dataBytes_exists (e : Env) (w : Bool) (evs : List Event) (p : Address)
    (hp : p ∈ dataBytes e w evs) :
    ∃ da ∈ evs.flatMap Event.accesses, da.write = w ∧ p ∈ da.addresses := by
  dsimp only [dataBytes] at hp
  have hm := (List.mem_filter.mp hp).1
  simp only [List.mem_flatMap, List.mem_filter, beq_iff_eq] at hm
  rcases hm with ⟨da, ⟨hda, hdw⟩, hpin⟩
  exact ⟨da, List.mem_flatMap.mpr hda, hdw, hpin⟩

private theorem cpuStep_sd_mem (s : CPU) (imm : BitVec 12) (rs2 rs1 : Reg) :
    (cpuStep s (iSd imm rs2 rs1)).mem = store64Mem s.mem (s.reg rs1 + imm.signExtend 64) (s.reg rs2) := rfl

private theorem cpuStep_sd_reg (s : CPU) (imm : BitVec 12) (rs2 rs1 r : Reg) :
    (cpuStep s (iSd imm rs2 rs1)).reg r = s.reg r := rfl

private theorem cpuStep_jr_mem (s : CPU) :
    (cpuStep s iJr).mem = s.mem := rfl

private theorem read64Mem_store64Mem_eq (m : Lantern.Reference.Memory) (a : Nat) (v : BitVec 64)
    (hfit : Fits a 8) :
    read64Mem (store64Mem m (addr a) v) (addr a) = v := by
  rw [read64Mem_eq_ofNat_u64At _ a hfit, u64At_store64Mem m a v hfit]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt v.isLt]

private theorem and_not_one_of_even {x : Addr} (hx : x.toNat % 2 = 0) :
    x &&& ~~~(1 : Addr) = x := by
  apply BitVec.eq_of_getElem_eq; intro i hi
  by_cases hi0 : i = 0
  · subst hi0
    have h0 : x[0] = false := by
      rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]
      simp [hx]
    rw [BitVec.getElem_and, h0, Bool.false_and]
  · have hm : (18446744073709551614#64 : Addr)[i] = true := by
      revert hi hi0; revert i; decide
    rw [BitVec.getElem_and, show (~~~(1 : Addr)) = 18446744073709551614#64 from rfl, hm, Bool.and_true]

private theorem isRVC_of_word {b3 b2 b1 b0 : BitVec 8} {w : BitVec 32}
    (hw : (((b3.append b2).append b1).append b0) = w)
    (hnr : isRVC (w.extractLsb' 0 16) = false) :
    isRVC (b1.append b0) = false := by
  have hlow : b1.append b0 = w.extractLsb' 0 16 := by
    rw [← hw]; apply BitVec.eq_of_getLsbD_eq; intro k hk
    have happ : ∀ {n m} (x : BitVec n) (y : BitVec m), x.append y = x ++ y := fun _ _ => rfl
    simp only [BitVec.getLsbD_extractLsb', happ, BitVec.getLsbD_append]
    have hkc : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨
        k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 := by omega
    rcases hkc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  rwa [hlow]

private theorem uc_half_block {canRead : Addr → Nat → Bool}
    (m0 : SailMachine) (s0 : CPU) (calleeBase : Addr)
    (hagree : StateAgrees canRead m0 s0) (hboard : ScalarBoard m0)
    (hwin : RAMWindow calleeBase ucFetchTextBytes) (hba : calleeBase.toNat % 4 = 0)
    (himg : ∀ i < ucTextBytes, s0.mem (calleeBase + BitVec.ofNat 64 i) = ucLinkedByte i)
    (himgRead : ∀ q, Within calleeBase.toNat ucFetchTextBytes q → canRead q 1 = true)
    (hram : ∀ q, canRead q 1 = true → RAMWindow q 1)
    (baseOff : Nat) (hbaseOff : baseOff = 0x00 ∨ baseOff = 0x38)
    (hpc : s0.pc = calleeBase + BitVec.ofNat 64 baseOff)
    (dstOff12 : BitVec 12) (dstOffNat : Nat) (hdstSe : dstOff12.signExtend 64 = BitVec.ofNat 64 dstOffNat)
    (srcReg : Reg) (hsrcNe : srcReg ≠ 0#5 ∧ srcReg ≠ 13#5 ∧ srcReg ≠ 16#5 ∧ srcReg ≠ 17#5)
    (storeAddr srcAddr dstAddr : Nat)
    (hstoreEq : s0.reg 10#5 = addr storeAddr)
    (hsrcEq : s0.reg srcReg = addr srcAddr)
    (hdstNat : dstAddr = storeAddr + dstOffNat)
    (hstoreFit : Fits storeAddr STORE_FIXED) (hdstOffLe : dstOffNat + 40 ≤ STORE_FIXED)
    (hsrcAl : srcAddr % 8 = 0) (hsrcFit : Fits srcAddr 40)
    (hdstAl : dstAddr % 8 = 0)
    (hsrcApart : ∀ j < 40, ¬Within dstAddr 40 (addr (srcAddr + j)))
    (hcodeApart : ∀ i < ucTextBytes, ¬Within dstAddr 40 (calleeBase + BitVec.ofNat 64 i))
    (hsrcRead : ∀ j < 40, canRead (addr srcAddr + BitVec.ofNat 64 j) 1 = true)
    (hdstRead : ∀ j < 8, canRead (addr dstAddr + BitVec.ofNat 64 j) 1 = true)
    (hdstWin : ∀ k < 5, RAMWindow (addr (dstAddr + 8 * k)) 8)
    (w0 w4 w10 w14 w20 w24 w30 : BitVec 32)
    (hrw_0 : (((ucLinkedByte (baseOff + 3)).append (ucLinkedByte (baseOff + 2))).append
      (ucLinkedByte (baseOff + 1))).append (ucLinkedByte baseOff) = w0)
    (hrw_4 : (((ucLinkedByte (baseOff + 7)).append (ucLinkedByte (baseOff + 6))).append
      (ucLinkedByte (baseOff + 5))).append (ucLinkedByte (baseOff + 4)) = w4)
    (hrw_8 : (((ucLinkedByte (baseOff + 11)).append (ucLinkedByte (baseOff + 10))).append
      (ucLinkedByte (baseOff + 9))).append (ucLinkedByte (baseOff + 8)) = 0x0006b883#32)
    (hrw_c : (((ucLinkedByte (baseOff + 15)).append (ucLinkedByte (baseOff + 14))).append
      (ucLinkedByte (baseOff + 13))).append (ucLinkedByte (baseOff + 12)) = 0x0308f663#32)
    (hrw_10 : (((ucLinkedByte (baseOff + 19)).append (ucLinkedByte (baseOff + 18))).append
      (ucLinkedByte (baseOff + 17))).append (ucLinkedByte (baseOff + 16)) = w10)
    (hrw_14 : (((ucLinkedByte (baseOff + 23)).append (ucLinkedByte (baseOff + 22))).append
      (ucLinkedByte (baseOff + 21))).append (ucLinkedByte (baseOff + 20)) = w14)
    (hrw_18 : (((ucLinkedByte (baseOff + 27)).append (ucLinkedByte (baseOff + 26))).append
      (ucLinkedByte (baseOff + 25))).append (ucLinkedByte (baseOff + 24)) = 0x0106b023#32)
    (hrw_1c : (((ucLinkedByte (baseOff + 31)).append (ucLinkedByte (baseOff + 30))).append
      (ucLinkedByte (baseOff + 29))).append (ucLinkedByte (baseOff + 28)) = 0x0116b423#32)
    (hrw_20 : (((ucLinkedByte (baseOff + 35)).append (ucLinkedByte (baseOff + 34))).append
      (ucLinkedByte (baseOff + 33))).append (ucLinkedByte (baseOff + 32)) = w20)
    (hrw_24 : (((ucLinkedByte (baseOff + 39)).append (ucLinkedByte (baseOff + 38))).append
      (ucLinkedByte (baseOff + 37))).append (ucLinkedByte (baseOff + 36)) = w24)
    (hrw_28 : (((ucLinkedByte (baseOff + 43)).append (ucLinkedByte (baseOff + 42))).append
      (ucLinkedByte (baseOff + 41))).append (ucLinkedByte (baseOff + 40)) = 0x0106b823#32)
    (hrw_2c : (((ucLinkedByte (baseOff + 47)).append (ucLinkedByte (baseOff + 46))).append
      (ucLinkedByte (baseOff + 45))).append (ucLinkedByte (baseOff + 44)) = 0x0116bc23#32)
    (hrw_30 : (((ucLinkedByte (baseOff + 51)).append (ucLinkedByte (baseOff + 50))).append
      (ucLinkedByte (baseOff + 49))).append (ucLinkedByte (baseOff + 48)) = w30)
    (hrw_34 : (((ucLinkedByte (baseOff + 55)).append (ucLinkedByte (baseOff + 54))).append
      (ucLinkedByte (baseOff + 53))).append (ucLinkedByte (baseOff + 52)) = 0x0306b023#32)
    (hdec0 : ∀ m, ScalarBoard m → (ext_decode w0).run m = .ok (iAddi dstOff12 10#5 13#5) m)
    (hdec4 : ∀ m, ScalarBoard m → (ext_decode w4).run m = .ok (iLd 0#12 srcReg 16#5) m)
    (hdec10 : ∀ m, ScalarBoard m → (ext_decode w10).run m = .ok (iLd 0#12 srcReg 16#5) m)
    (hdec14 : ∀ m, ScalarBoard m → (ext_decode w14).run m = .ok (iLd 8#12 srcReg 17#5) m)
    (hdec20 : ∀ m, ScalarBoard m → (ext_decode w20).run m = .ok (iLd 16#12 srcReg 16#5) m)
    (hdec24 : ∀ m, ScalarBoard m → (ext_decode w24).run m = .ok (iLd 24#12 srcReg 17#5) m)
    (hdec30 : ∀ m, ScalarBoard m → (ext_decode w30).run m = .ok (iLd 32#12 srcReg 16#5) m)
    (hnr : ∀ k < 14, isRVC ((ucLinkedByte (baseOff + 4 * k + 1)).append (ucLinkedByte (baseOff + 4 * k))) = false) :
    ∃ mEnd sEnd,
      ScalarBoard mEnd ∧ StateAgrees canRead mEnd sEnd ∧
      sEnd.pc = calleeBase + BitVec.ofNat 64 (baseOff + 56) ∧
      sEnd.reg 10#5 = s0.reg 10#5 ∧ sEnd.reg 12#5 = s0.reg 12#5 ∧
      sEnd.reg 1#5 = s0.reg 1#5 ∧ sEnd.reg 2#5 = s0.reg 2#5 ∧
      (∀ p, ¬Within dstAddr 40 p → sEnd.mem p = s0.mem p) ∧
      (∀ {mf sf evsTail}, ucWalk canRead mEnd sEnd mf sf evsTail →
        ∃ evs, ucWalk canRead m0 s0 mf sf evs ∧
          evs.flatMap Event.accesses =
            (if u64At s0.mem dstAddr < u64At s0.mem srcAddr then
              [⟨false, addr srcAddr, 8⟩, ⟨false, addr dstAddr, 8⟩,
               ⟨false, addr srcAddr, 8⟩, ⟨false, addr (srcAddr + 8), 8⟩,
               ⟨true, addr dstAddr, 8⟩, ⟨true, addr (dstAddr + 8), 8⟩,
               ⟨false, addr (srcAddr + 16), 8⟩, ⟨false, addr (srcAddr + 24), 8⟩,
               ⟨true, addr (dstAddr + 16), 8⟩, ⟨true, addr (dstAddr + 24), 8⟩,
               ⟨false, addr (srcAddr + 32), 8⟩, ⟨true, addr (dstAddr + 32), 8⟩]
             else [⟨false, addr srcAddr, 8⟩, ⟨false, addr dstAddr, 8⟩]) ++
              evsTail.flatMap Event.accesses ∧
          evs.length = (if u64At s0.mem dstAddr < u64At s0.mem srcAddr then 14 else 4) + evsTail.length ∧
          (∀ ev ∈ evs, (ev.sp = s0.reg 2#5 ∧ ev.target = none) ∨ ev ∈ evsTail)) := by
  have hcodeFit : baseOff + 56 ≤ ucTextBytes ∧ baseOff + 56 ≤ ucFetchTextBytes := by
    rcases hbaseOff with rfl | rfl <;> decide
  have heven : ∀ k, (baseOff + 4 * k) % 2 = 0 := fun k => by
    rcases hbaseOff with rfl | rfl <;> omega
  have hdstFit : Fits dstAddr 40 := by
    unfold Fits at hstoreFit ⊢; omega
  have hadd_src : ∀ k, k ≤ 32 → addr srcAddr + BitVec.ofNat 64 k = addr (srcAddr + k) := fun k hk =>
    addr_add_nat srcAddr k (by unfold Fits at hsrcFit; omega)
  have hadd_dst : ∀ k, k ≤ 32 → addr dstAddr + BitVec.ofNat 64 k = addr (dstAddr + k) := fun k hk =>
    addr_add_nat dstAddr k (by unfold Fits at hdstFit; omega)
  have hsrc_win : ∀ k, k ∈ ([0, 8, 16, 24, 32] : List Nat) →
      RAMWindow (addr srcAddr + BitVec.ofNat 64 k) 8 ∧
      (addr srcAddr + BitVec.ofNat 64 k).toNat % 8 = 0 ∧
      canReadSpan canRead (addr srcAddr + BitVec.ofNat 64 k) 8 = true := by
    intro k hk
    have hkl : k ≤ 32 := by simp at hk; rcases hk with rfl | rfl | rfl | rfl | rfl <;> omega
    rw [hadd_src k hkl]
    have hfk : Fits (srcAddr + k) 8 := by unfold Fits at hsrcFit ⊢; omega
    have hall : ∀ j < 8, canRead (addr (srcAddr + k) + BitVec.ofNat 64 j) 1 = true := fun j hj => by
      rw [addr_add_nat (srcAddr + k) j (by unfold Fits at hfk; omega),
        show srcAddr + k + j = srcAddr + (k + j) by omega,
        ← addr_add_nat srcAddr (k + j) (by unfold Fits at hsrcFit; omega)]
      exact hsrcRead (k + j) (by omega)
    refine ⟨ramWindow_8_of_pointwise hram (srcAddr + k) hfk hall, ?_, canReadSpan_of_all (addr (srcAddr + k)) 8 hall⟩
    have hmod : (srcAddr + k) % 2 ^ 64 = srcAddr + k := Nat.mod_eq_of_lt (by unfold Fits at hfk; omega)
    rw [addr, BitVec.toNat_ofNat, hmod]
    simp at hk; rcases hk with rfl | rfl | rfl | rfl | rfl <;> omega
  have hdst0_win : RAMWindow (addr dstAddr) 8 ∧ (addr dstAddr).toNat % 8 = 0 ∧
      canReadSpan canRead (addr dstAddr) 8 = true := by
    have hfk : Fits dstAddr 8 := by unfold Fits at hdstFit ⊢; omega
    refine ⟨by simpa using hdstWin 0 (by omega), ?_, canReadSpan_of_all (addr dstAddr) 8 hdstRead⟩
    have hmod : dstAddr % 2 ^ 64 = dstAddr := Nat.mod_eq_of_lt (by unfold Fits at hfk; omega)
    rw [addr, BitVec.toNat_ofNat, hmod]; exact hdstAl
  have hdst_al : ∀ k, k ∈ ([0, 8, 16, 24, 32] : List Nat) →
      RAMWindow (addr dstAddr + BitVec.ofNat 64 k) 8 ∧
      (addr dstAddr + BitVec.ofNat 64 k).toNat % 8 = 0 := by
    intro k hk
    have hkl : k ≤ 32 := by simp at hk; rcases hk with rfl | rfl | rfl | rfl | rfl <;> omega
    rw [hadd_dst k hkl]
    have hfk : Fits (dstAddr + k) 8 := by unfold Fits at hdstFit ⊢; omega
    refine ⟨?_, ?_⟩
    · simp at hk; rcases hk with rfl | rfl | rfl | rfl | rfl
      · simpa using hdstWin 0 (by omega)
      · simpa using hdstWin 1 (by omega)
      · simpa using hdstWin 2 (by omega)
      · simpa using hdstWin 3 (by omega)
      · simpa using hdstWin 4 (by omega)
    · have hmod : (dstAddr + k) % 2 ^ 64 = dstAddr + k := Nat.mod_eq_of_lt (by unfold Fits at hfk; omega)
      rw [addr, BitVec.toNat_ofNat, hmod]
      simp at hk; rcases hk with rfl | rfl | rfl | rfl | rfl <;> omega
  have hnr_k : ∀ k < 14,
      isRVC ((ucLinkedByte (baseOff + 4 * k + 1)).append (ucLinkedByte (baseOff + 4 * k))) = false :=
    hnr
  -- Step 0: addi a3, a0, dstOff12
  obtain ⟨m1, hm1, hb1, hag1⟩ := step_base_addi m0 s0 calleeBase hagree hboard hwin hba himg himgRead
    baseOff (heven 0) (by omega) (by omega) w0 dstOff12 10#5 13#5 hrw_0 (hnr_k 0 (by omega))
    (hdec0 m0 hboard) hpc
  let s1 := Lantern.RISCV64.lantern_update_checkpoints.cpuStep s0 (iAddi dstOff12 10#5 13#5)
  have hs1_def : s1 = cpuPut (cpuAdvance s0 4) 13#5 (s0.reg 10#5 + dstOff12.signExtend 64) := rfl
  have hs1_pc : s1.pc = calleeBase + BitVec.ofNat 64 (baseOff + 4) := by
    rw [hs1_def]; simp [cpuPut, writeRegCpu, cpuAdvance, hpc, pc_adv]
  have hs1_13 : s1.reg 13#5 = addr dstAddr := by
    rw [hs1_def, cpuPut_reg_eq _ (by decide), hstoreEq, hdstSe,
      addr_add_nat storeAddr dstOffNat (by unfold Fits at hstoreFit; omega), hdstNat]
  have hs1_src : s1.reg srcReg = addr srcAddr := by
    rw [hs1_def, cpuPut_reg_ne _ hsrcNe.1 hsrcNe.2.1, cpuAdvance_reg, hsrcEq]
  have hs1_10 : s1.reg 10#5 = s0.reg 10#5 := by
    rw [hs1_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]
  have hs1_12 : s1.reg 12#5 = s0.reg 12#5 := by
    rw [hs1_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]
  have hs1_1 : s1.reg 1#5 = s0.reg 1#5 := by
    rw [hs1_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]
  have hs1_2 : s1.reg 2#5 = s0.reg 2#5 := by
    rw [hs1_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]
  have hs1_mem : s1.mem = s0.mem := by rw [hs1_def, cpuPut_mem, cpuAdvance_mem]
  -- Step 1: ld a6, 0(srcReg)
  have hw0 := hsrc_win 0 (by simp)
  obtain ⟨m2, hm2, hb2, hag2⟩ := step_base_ld m1 s1 calleeBase hag1 hb1 hwin hba
    (fun i hi => by rw [hs1_mem]; exact himg i hi) himgRead
    (baseOff + 4) (heven 1) (by omega) (by omega) w4 0#12 srcReg 16#5 hrw_4 (hnr_k 1 (by omega))
    (hdec4 m1 hb1) hs1_pc
    (by simpa [hs1_src, BitVec.add_zero] using hw0.1)
    (by simpa [hs1_src, BitVec.add_zero] using hw0.2.1)
    (by simpa [hs1_src, BitVec.add_zero] using hw0.2.2)
  let s2 := Lantern.RISCV64.lantern_update_checkpoints.cpuStep s1 (iLd 0#12 srcReg 16#5)
  have hs2_def : s2 = cpuPut (cpuAdvance s1 4) 16#5 (read64Mem s1.mem (s1.reg srcReg + 0#64)) := rfl
  have hs2_pc : s2.pc = calleeBase + BitVec.ofNat 64 (baseOff + 8) := by
    rw [hs2_def]; simp [cpuPut, writeRegCpu, cpuAdvance, hs1_pc, pc_adv]
  have hs2_16 : s2.reg 16#5 = read64Mem s0.mem (addr srcAddr) := by
    rw [hs2_def, cpuPut_reg_eq _ (by decide), hs1_src, BitVec.add_zero, hs1_mem]
  have hs2_13 : s2.reg 13#5 = addr dstAddr := by
    rw [hs2_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs1_13]
  have hs2_src : s2.reg srcReg = addr srcAddr := by
    rw [hs2_def, cpuPut_reg_ne _ hsrcNe.1 hsrcNe.2.2.1, cpuAdvance_reg, hs1_src]
  have hs2_10 : s2.reg 10#5 = s0.reg 10#5 := by
    rw [hs2_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs1_10]
  have hs2_12 : s2.reg 12#5 = s0.reg 12#5 := by
    rw [hs2_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs1_12]
  have hs2_1 : s2.reg 1#5 = s0.reg 1#5 := by
    rw [hs2_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs1_1]
  have hs2_2 : s2.reg 2#5 = s0.reg 2#5 := by
    rw [hs2_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs1_2]
  have hs2_mem : s2.mem = s0.mem := by rw [hs2_def, cpuPut_mem, cpuAdvance_mem, hs1_mem]
  -- Step 2: ld a7, 0(a3)
  obtain ⟨m3, hm3, hb3, hag3⟩ := step_base_ld m2 s2 calleeBase hag2 hb2 hwin hba
    (fun i hi => by rw [hs2_mem]; exact himg i hi) himgRead
    (baseOff + 8) (heven 2) (by omega) (by omega) 0x0006b883#32 0#12 13#5 17#5 hrw_8 (hnr_k 2 (by omega))
    (uc_dec_ld17_0 m2 hb2) hs2_pc
    (by simpa [hs2_13, BitVec.add_zero] using hdst0_win.1)
    (by simpa [hs2_13, BitVec.add_zero] using hdst0_win.2.1)
    (by simpa [hs2_13, BitVec.add_zero] using hdst0_win.2.2)
  let s3 := Lantern.RISCV64.lantern_update_checkpoints.cpuStep s2 (iLd 0#12 13#5 17#5)
  have hs3_def : s3 = cpuPut (cpuAdvance s2 4) 17#5 (read64Mem s2.mem (s2.reg 13#5 + 0#64)) := rfl
  have hs3_pc : s3.pc = calleeBase + BitVec.ofNat 64 (baseOff + 12) := by
    rw [hs3_def]; simp [cpuPut, writeRegCpu, cpuAdvance, hs2_pc, pc_adv]
  have hs3_17 : s3.reg 17#5 = read64Mem s0.mem (addr dstAddr) := by
    rw [hs3_def, cpuPut_reg_eq _ (by decide), hs2_13, BitVec.add_zero, hs2_mem]
  have hs3_16 : s3.reg 16#5 = read64Mem s0.mem (addr srcAddr) := by
    rw [hs3_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs2_16]
  have hs3_13 : s3.reg 13#5 = addr dstAddr := by
    rw [hs3_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs2_13]
  have hs3_src : s3.reg srcReg = addr srcAddr := by
    rw [hs3_def, cpuPut_reg_ne _ hsrcNe.1 hsrcNe.2.2.2, cpuAdvance_reg, hs2_src]
  have hs3_10 : s3.reg 10#5 = s0.reg 10#5 := by
    rw [hs3_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs2_10]
  have hs3_12 : s3.reg 12#5 = s0.reg 12#5 := by
    rw [hs3_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs2_12]
  have hs3_1 : s3.reg 1#5 = s0.reg 1#5 := by
    rw [hs3_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs2_1]
  have hs3_2 : s3.reg 2#5 = s0.reg 2#5 := by
    rw [hs3_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs2_2]
  have hs3_mem : s3.mem = s0.mem := by rw [hs3_def, cpuPut_mem, cpuAdvance_mem, hs2_mem]
  -- Step 3: bgeu a7, a6, +44
  obtain ⟨m4, hm4, hb4, hag4⟩ := step_base_bgeu m3 s3 calleeBase hag3 hb3 hwin hba
    (fun i hi => by rw [hs3_mem]; exact himg i hi) himgRead
    (baseOff + 12) (heven 3) (by omega) (by omega) 0x0308f663#32 44#13 16#5 17#5 hrw_c (hnr_k 3 (by omega))
    (uc_dec_bgeu m3 hb3) hs3_pc (by decide)
  let s4 := Lantern.RISCV64.lantern_update_checkpoints.cpuStep s3 (iBgeu 44#13 16#5 17#5)
  have hs4_def : s4 =
      (if (s3.reg 16#5).toNat ≤ (s3.reg 17#5).toNat then { s3 with pc := s3.pc + 44#64 }
       else cpuAdvance s3 4) := rfl
  have h16_nat : (s3.reg 16#5).toNat = u64At s0.mem srcAddr := by
    rw [hs3_16]; exact Mem.read64Mem_eq_u64At s0.mem srcAddr (by unfold Fits at hsrcFit ⊢; omega)
  have h17_nat : (s3.reg 17#5).toNat = u64At s0.mem dstAddr := by
    rw [hs3_17]; exact Mem.read64Mem_eq_u64At s0.mem dstAddr (by unfold Fits at hdstFit ⊢; omega)
  have hda0 : Lantern.RISCV64.lantern_update_checkpoints.dataAccessesAt s0 (iAddi dstOff12 10#5 13#5) = [] := rfl
  have hda1 : Lantern.RISCV64.lantern_update_checkpoints.dataAccessesAt s1 (iLd 0#12 srcReg 16#5) =
      [⟨false, addr srcAddr, 8⟩] := by
    simp [Lantern.RISCV64.lantern_update_checkpoints.dataAccessesAt, hs1_src]
  have hda2 : Lantern.RISCV64.lantern_update_checkpoints.dataAccessesAt s2 (iLd 0#12 13#5 17#5) =
      [⟨false, addr dstAddr, 8⟩] := by
    simp [Lantern.RISCV64.lantern_update_checkpoints.dataAccessesAt, hs2_13]
  have hda3 : Lantern.RISCV64.lantern_update_checkpoints.dataAccessesAt s3 (iBgeu 44#13 16#5 17#5) = [] := rfl
  by_cases hlt : u64At s0.mem dstAddr < u64At s0.mem srcAddr
  · have hntaken : ¬((s3.reg 16#5).toNat ≤ (s3.reg 17#5).toNat) := by rw [h16_nat, h17_nat]; omega
    have hs4_eq : s4 = cpuAdvance s3 4 := by rw [hs4_def, ite_eq_right (fun h => absurd h hntaken)]
    have hs4_pc : s4.pc = calleeBase + BitVec.ofNat 64 (baseOff + 16) := by
      rw [hs4_eq, cpuAdvance, hs3_pc, pc_adv]
    have hs4_13 : s4.reg 13#5 = addr dstAddr := by rw [hs4_eq, cpuAdvance_reg, hs3_13]
    have hs4_src : s4.reg srcReg = addr srcAddr := by rw [hs4_eq, cpuAdvance_reg, hs3_src]
    have hs4_10 : s4.reg 10#5 = s0.reg 10#5 := by rw [hs4_eq, cpuAdvance_reg, hs3_10]
    have hs4_12 : s4.reg 12#5 = s0.reg 12#5 := by rw [hs4_eq, cpuAdvance_reg, hs3_12]
    have hs4_1 : s4.reg 1#5 = s0.reg 1#5 := by rw [hs4_eq, cpuAdvance_reg, hs3_1]
    have hs4_2 : s4.reg 2#5 = s0.reg 2#5 := by rw [hs4_eq, cpuAdvance_reg, hs3_2]
    have hs4_mem : s4.mem = s0.mem := by rw [hs4_eq, cpuAdvance_mem, hs3_mem]
    -- Helper for memory preservation across stores in dstAddr..dstAddr+40
    have hmem_check : ∀ mem : Lantern.Reference.Memory, (∀ p, ¬Within dstAddr 40 p → mem p = s0.mem p) →
        (∀ i < ucTextBytes, mem (calleeBase + BitVec.ofNat 64 i) = ucLinkedByte i) ∧
        (∀ k, k ∈ ([0, 8, 16, 24, 32] : List Nat) →
          read64Mem mem (addr (srcAddr + k)) = read64Mem s0.mem (addr (srcAddr + k))) := by
      intro mem hpres
      refine ⟨fun i hi => by rw [hpres _ (hcodeApart i hi)]; exact himg i hi, fun k hk => ?_⟩
      have hkl : k ≤ 32 := by simp at hk; rcases hk with rfl | rfl | rfl | rfl | rfl <;> omega
      have h8 : ∀ j < 8, mem (addr (srcAddr + k) + BitVec.ofNat 64 j) =
          s0.mem (addr (srcAddr + k) + BitVec.ofNat 64 j) := fun j hj => by
        rw [addr_add_nat (srcAddr + k) j (by unfold Fits at hsrcFit; omega),
          show srcAddr + k + j = srcAddr + (k + j) by omega]
        exact hpres _ (hsrcApart (k + j) (by omega))
      simp only [read64Mem, h8 7 (by omega), h8 6 (by omega), h8 5 (by omega), h8 4 (by omega),
        h8 3 (by omega), h8 2 (by omega), h8 1 (by omega),
        by simpa [BitVec.add_zero] using h8 0 (by omega)]
    -- Step 4: ld a6, 0(srcReg)
    obtain ⟨m5, hm5, hb5, hag5⟩ := step_base_ld m4 s4 calleeBase hag4 hb4 hwin hba
      (fun i hi => by rw [hs4_mem]; exact himg i hi) himgRead
      (baseOff + 16) (heven 4) (by omega) (by omega) w10 0#12 srcReg 16#5 hrw_10 (hnr_k 4 (by omega))
      (hdec10 m4 hb4) hs4_pc
      (by simpa [hs4_src, BitVec.add_zero] using hw0.1)
      (by simpa [hs4_src, BitVec.add_zero] using hw0.2.1)
      (by simpa [hs4_src, BitVec.add_zero] using hw0.2.2)
    let s5 := Lantern.RISCV64.lantern_update_checkpoints.cpuStep s4 (iLd 0#12 srcReg 16#5)
    have hs5_def : s5 = cpuPut (cpuAdvance s4 4) 16#5 (read64Mem s4.mem (s4.reg srcReg + 0#64)) := rfl
    have hs5_pc : s5.pc = calleeBase + BitVec.ofNat 64 (baseOff + 20) := by
      rw [hs5_def]; simp [cpuPut, writeRegCpu, cpuAdvance, hs4_pc, pc_adv]
    have hs5_13 : s5.reg 13#5 = addr dstAddr := by rw [hs5_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs4_13]
    have hs5_src : s5.reg srcReg = addr srcAddr := by rw [hs5_def, cpuPut_reg_ne _ hsrcNe.1 hsrcNe.2.2.1, cpuAdvance_reg, hs4_src]
    have hs5_10 : s5.reg 10#5 = s0.reg 10#5 := by rw [hs5_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs4_10]
    have hs5_12 : s5.reg 12#5 = s0.reg 12#5 := by rw [hs5_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs4_12]
    have hs5_1 : s5.reg 1#5 = s0.reg 1#5 := by rw [hs5_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs4_1]
    have hs5_2 : s5.reg 2#5 = s0.reg 2#5 := by rw [hs5_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs4_2]
    have hs5_mem : s5.mem = s0.mem := by rw [hs5_def, cpuPut_mem, cpuAdvance_mem, hs4_mem]
    -- Step 5: ld a7, 8(srcReg)
    have hw8 := hsrc_win 8 (by simp)
    obtain ⟨m6, hm6, hb6, hag6⟩ := step_base_ld m5 s5 calleeBase hag5 hb5 hwin hba
      (fun i hi => by rw [hs5_mem]; exact himg i hi) himgRead
      (baseOff + 20) (heven 5) (by omega) (by omega) w14 8#12 srcReg 17#5 hrw_14 (hnr_k 5 (by omega))
      (hdec14 m5 hb5) hs5_pc
      (by simpa [hs5_src] using hw8.1)
      (by simpa [hs5_src] using hw8.2.1)
      (by simpa [hs5_src] using hw8.2.2)
    let s6 := Lantern.RISCV64.lantern_update_checkpoints.cpuStep s5 (iLd 8#12 srcReg 17#5)
    have hs6_def : s6 = cpuPut (cpuAdvance s5 4) 17#5 (read64Mem s5.mem (s5.reg srcReg + 8#64)) := rfl
    have hs6_pc : s6.pc = calleeBase + BitVec.ofNat 64 (baseOff + 24) := by
      rw [hs6_def]; simp [cpuPut, writeRegCpu, cpuAdvance, hs5_pc, pc_adv]
    have hs6_13 : s6.reg 13#5 = addr dstAddr := by rw [hs6_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs5_13]
    have hs6_src : s6.reg srcReg = addr srcAddr := by rw [hs6_def, cpuPut_reg_ne _ hsrcNe.1 hsrcNe.2.2.2, cpuAdvance_reg, hs5_src]
    have hs6_10 : s6.reg 10#5 = s0.reg 10#5 := by rw [hs6_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs5_10]
    have hs6_12 : s6.reg 12#5 = s0.reg 12#5 := by rw [hs6_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs5_12]
    have hs6_1 : s6.reg 1#5 = s0.reg 1#5 := by rw [hs6_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs5_1]
    have hs6_2 : s6.reg 2#5 = s0.reg 2#5 := by rw [hs6_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs5_2]
    have hs6_mem : s6.mem = s0.mem := by rw [hs6_def, cpuPut_mem, cpuAdvance_mem, hs5_mem]
    -- Step 6: sd a6, 0(a3)
    have hda0_w := hdst_al 0 (by simp)
    obtain ⟨m7, hm7, hb7, hag7⟩ := step_base_sd m6 s6 calleeBase hag6 hb6 hwin hba
      (fun i hi => by rw [hs6_mem]; exact himg i hi) himgRead
      (baseOff + 24) (heven 6) (by omega) (by omega) 0x0106b023#32 0#12 16#5 13#5 hrw_18 (hnr_k 6 (by omega))
      (uc_dec_sd0 m6 hb6) hs6_pc
      (by simpa [hs6_13, BitVec.add_zero] using hda0_w.1)
      (by simpa [hs6_13, BitVec.add_zero] using hda0_w.2)
    let s7 := Lantern.RISCV64.lantern_update_checkpoints.cpuStep s6 (iSd 0#12 16#5 13#5)
    have hs7_def : s7 = { cpuAdvance s6 4 with mem := store64Mem s6.mem (s6.reg 13#5 + 0#64) (s6.reg 16#5) } := rfl
    have hs7_pc : s7.pc = calleeBase + BitVec.ofNat 64 (baseOff + 28) := by
      rw [hs7_def]; simp [cpuAdvance, hs6_pc, pc_adv]
    have hs7_13 : s7.reg 13#5 = addr dstAddr := by rw [hs7_def, cpu_with_mem_reg, cpuAdvance_reg, hs6_13]
    have hs7_src : s7.reg srcReg = addr srcAddr := by rw [hs7_def, cpu_with_mem_reg, cpuAdvance_reg, hs6_src]
    have hs7_10 : s7.reg 10#5 = s0.reg 10#5 := by rw [hs7_def, cpu_with_mem_reg, cpuAdvance_reg, hs6_10]
    have hs7_12 : s7.reg 12#5 = s0.reg 12#5 := by rw [hs7_def, cpu_with_mem_reg, cpuAdvance_reg, hs6_12]
    have hs7_1 : s7.reg 1#5 = s0.reg 1#5 := by rw [hs7_def, cpu_with_mem_reg, cpuAdvance_reg, hs6_1]
    have hs7_2 : s7.reg 2#5 = s0.reg 2#5 := by rw [hs7_def, cpu_with_mem_reg, cpuAdvance_reg, hs6_2]
    have hs7_pres : ∀ p, ¬Within dstAddr 40 p → s7.mem p = s0.mem p := fun p hnp => by
      rw [hs7_def, cpu_with_mem_mem, hs6_13, BitVec.add_zero, hs6_mem]
      exact store64Mem_write_outside s0.mem (addr dstAddr) (s6.reg 16#5) p
        (by rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hdstFit; omega)]; unfold Fits at hdstFit; omega)
        (fun hw => hnp (by
          unfold Within at hw ⊢
          rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hdstFit; omega)] at hw
          omega))
    -- Step 7: sd a7, 8(a3)
    have hda8_w := hdst_al 8 (by simp)
    obtain ⟨m8, hm8, hb8, hag8⟩ := step_base_sd m7 s7 calleeBase hag7 hb7 hwin hba
      (hmem_check s7.mem hs7_pres).1 himgRead
      (baseOff + 28) (heven 7) (by omega) (by omega) 0x0116b423#32 8#12 17#5 13#5 hrw_1c (hnr_k 7 (by omega))
      (uc_dec_sd8 m7 hb7) hs7_pc
      (by simpa [hs7_13] using hda8_w.1)
      (by simpa [hs7_13] using hda8_w.2)
    let s8 := Lantern.RISCV64.lantern_update_checkpoints.cpuStep s7 (iSd 8#12 17#5 13#5)
    have hs8_def : s8 = { cpuAdvance s7 4 with mem := store64Mem s7.mem (s7.reg 13#5 + 8#64) (s7.reg 17#5) } := rfl
    have hs8_pc : s8.pc = calleeBase + BitVec.ofNat 64 (baseOff + 32) := by
      rw [hs8_def]; simp [cpuAdvance, hs7_pc, pc_adv]
    have hs8_13 : s8.reg 13#5 = addr dstAddr := by rw [hs8_def, cpu_with_mem_reg, cpuAdvance_reg, hs7_13]
    have hs8_src : s8.reg srcReg = addr srcAddr := by rw [hs8_def, cpu_with_mem_reg, cpuAdvance_reg, hs7_src]
    have hs8_10 : s8.reg 10#5 = s0.reg 10#5 := by rw [hs8_def, cpu_with_mem_reg, cpuAdvance_reg, hs7_10]
    have hs8_12 : s8.reg 12#5 = s0.reg 12#5 := by rw [hs8_def, cpu_with_mem_reg, cpuAdvance_reg, hs7_12]
    have hs8_1 : s8.reg 1#5 = s0.reg 1#5 := by rw [hs8_def, cpu_with_mem_reg, cpuAdvance_reg, hs7_1]
    have hs8_2 : s8.reg 2#5 = s0.reg 2#5 := by rw [hs8_def, cpu_with_mem_reg, cpuAdvance_reg, hs7_2]
    have hs8_pres : ∀ p, ¬Within dstAddr 40 p → s8.mem p = s0.mem p := fun p hnp => by
      rw [hs8_def, cpu_with_mem_mem, hs7_13, hadd_dst 8 (by omega)]
      rw [store64Mem_write_outside s7.mem (addr (dstAddr + 8)) (s7.reg 17#5) p
        (by rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hdstFit; omega)]; unfold Fits at hdstFit; omega)
        (fun hw => hnp (by
          unfold Within at hw ⊢
          rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hdstFit; omega)] at hw
          omega))]
      exact hs7_pres p hnp
    -- Step 8: ld a6, 16(srcReg)
    have hw16 := hsrc_win 16 (by simp)
    obtain ⟨m9, hm9, hb9, hag9⟩ := step_base_ld m8 s8 calleeBase hag8 hb8 hwin hba
      (hmem_check s8.mem hs8_pres).1 himgRead
      (baseOff + 32) (heven 8) (by omega) (by omega) w20 16#12 srcReg 16#5 hrw_20 (hnr_k 8 (by omega))
      (hdec20 m8 hb8) hs8_pc
      (by simpa [hs8_src] using hw16.1)
      (by simpa [hs8_src] using hw16.2.1)
      (by simpa [hs8_src] using hw16.2.2)
    let s9 := Lantern.RISCV64.lantern_update_checkpoints.cpuStep s8 (iLd 16#12 srcReg 16#5)
    have hs9_def : s9 = cpuPut (cpuAdvance s8 4) 16#5 (read64Mem s8.mem (s8.reg srcReg + 16#64)) := rfl
    have hs9_pc : s9.pc = calleeBase + BitVec.ofNat 64 (baseOff + 36) := by
      rw [hs9_def]; simp [cpuPut, writeRegCpu, cpuAdvance, hs8_pc, pc_adv]
    have hs9_13 : s9.reg 13#5 = addr dstAddr := by rw [hs9_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs8_13]
    have hs9_src : s9.reg srcReg = addr srcAddr := by rw [hs9_def, cpuPut_reg_ne _ hsrcNe.1 hsrcNe.2.2.1, cpuAdvance_reg, hs8_src]
    have hs9_10 : s9.reg 10#5 = s0.reg 10#5 := by rw [hs9_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs8_10]
    have hs9_12 : s9.reg 12#5 = s0.reg 12#5 := by rw [hs9_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs8_12]
    have hs9_1 : s9.reg 1#5 = s0.reg 1#5 := by rw [hs9_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs8_1]
    have hs9_2 : s9.reg 2#5 = s0.reg 2#5 := by rw [hs9_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs8_2]
    have hs9_pres : ∀ p, ¬Within dstAddr 40 p → s9.mem p = s0.mem p := fun p hnp => by
      rw [hs9_def, cpuPut_mem, cpuAdvance_mem]; exact hs8_pres p hnp
    -- Step 9: ld a7, 24(srcReg)
    have hw24 := hsrc_win 24 (by simp)
    obtain ⟨m10, hm10, hb10, hag10⟩ := step_base_ld m9 s9 calleeBase hag9 hb9 hwin hba
      (hmem_check s9.mem hs9_pres).1 himgRead
      (baseOff + 36) (heven 9) (by omega) (by omega) w24 24#12 srcReg 17#5 hrw_24 (hnr_k 9 (by omega))
      (hdec24 m9 hb9) hs9_pc
      (by simpa [hs9_src] using hw24.1)
      (by simpa [hs9_src] using hw24.2.1)
      (by simpa [hs9_src] using hw24.2.2)
    let s10 := Lantern.RISCV64.lantern_update_checkpoints.cpuStep s9 (iLd 24#12 srcReg 17#5)
    have hs10_def : s10 = cpuPut (cpuAdvance s9 4) 17#5 (read64Mem s9.mem (s9.reg srcReg + 24#64)) := rfl
    have hs10_pc : s10.pc = calleeBase + BitVec.ofNat 64 (baseOff + 40) := by
      rw [hs10_def]; simp [cpuPut, writeRegCpu, cpuAdvance, hs9_pc, pc_adv]
    have hs10_13 : s10.reg 13#5 = addr dstAddr := by rw [hs10_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs9_13]
    have hs10_src : s10.reg srcReg = addr srcAddr := by rw [hs10_def, cpuPut_reg_ne _ hsrcNe.1 hsrcNe.2.2.2, cpuAdvance_reg, hs9_src]
    have hs10_10 : s10.reg 10#5 = s0.reg 10#5 := by rw [hs10_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs9_10]
    have hs10_12 : s10.reg 12#5 = s0.reg 12#5 := by rw [hs10_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs9_12]
    have hs10_1 : s10.reg 1#5 = s0.reg 1#5 := by rw [hs10_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs9_1]
    have hs10_2 : s10.reg 2#5 = s0.reg 2#5 := by rw [hs10_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs9_2]
    have hs10_pres : ∀ p, ¬Within dstAddr 40 p → s10.mem p = s0.mem p := fun p hnp => by
      rw [hs10_def, cpuPut_mem, cpuAdvance_mem]; exact hs9_pres p hnp
    -- Step 10: sd a6, 16(a3)
    have hda16_w := hdst_al 16 (by simp)
    obtain ⟨m11, hm11, hb11, hag11⟩ := step_base_sd m10 s10 calleeBase hag10 hb10 hwin hba
      (hmem_check s10.mem hs10_pres).1 himgRead
      (baseOff + 40) (heven 10) (by omega) (by omega) 0x0106b823#32 16#12 16#5 13#5 hrw_28 (hnr_k 10 (by omega))
      (uc_dec_sd16 m10 hb10) hs10_pc
      (by simpa [hs10_13] using hda16_w.1)
      (by simpa [hs10_13] using hda16_w.2)
    let s11 := Lantern.RISCV64.lantern_update_checkpoints.cpuStep s10 (iSd 16#12 16#5 13#5)
    have hs11_def : s11 = { cpuAdvance s10 4 with mem := store64Mem s10.mem (s10.reg 13#5 + 16#64) (s10.reg 16#5) } := rfl
    have hs11_pc : s11.pc = calleeBase + BitVec.ofNat 64 (baseOff + 44) := by
      rw [hs11_def]; simp [cpuAdvance, hs10_pc, pc_adv]
    have hs11_13 : s11.reg 13#5 = addr dstAddr := by rw [hs11_def, cpu_with_mem_reg, cpuAdvance_reg, hs10_13]
    have hs11_src : s11.reg srcReg = addr srcAddr := by rw [hs11_def, cpu_with_mem_reg, cpuAdvance_reg, hs10_src]
    have hs11_10 : s11.reg 10#5 = s0.reg 10#5 := by rw [hs11_def, cpu_with_mem_reg, cpuAdvance_reg, hs10_10]
    have hs11_12 : s11.reg 12#5 = s0.reg 12#5 := by rw [hs11_def, cpu_with_mem_reg, cpuAdvance_reg, hs10_12]
    have hs11_1 : s11.reg 1#5 = s0.reg 1#5 := by rw [hs11_def, cpu_with_mem_reg, cpuAdvance_reg, hs10_1]
    have hs11_2 : s11.reg 2#5 = s0.reg 2#5 := by rw [hs11_def, cpu_with_mem_reg, cpuAdvance_reg, hs10_2]
    have hs11_pres : ∀ p, ¬Within dstAddr 40 p → s11.mem p = s0.mem p := fun p hnp => by
      rw [hs11_def, cpu_with_mem_mem, hs10_13, hadd_dst 16 (by omega)]
      rw [store64Mem_write_outside s10.mem (addr (dstAddr + 16)) (s10.reg 16#5) p
        (by rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hdstFit; omega)]; unfold Fits at hdstFit; omega)
        (fun hw => hnp (by
          unfold Within at hw ⊢
          rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hdstFit; omega)] at hw
          omega))]
      exact hs10_pres p hnp
    -- Step 11: sd a7, 24(a3)
    have hda24_w := hdst_al 24 (by simp)
    obtain ⟨m12, hm12, hb12, hag12⟩ := step_base_sd m11 s11 calleeBase hag11 hb11 hwin hba
      (hmem_check s11.mem hs11_pres).1 himgRead
      (baseOff + 44) (heven 11) (by omega) (by omega) 0x0116bc23#32 24#12 17#5 13#5 hrw_2c (hnr_k 11 (by omega))
      (uc_dec_sd24 m11 hb11) hs11_pc
      (by simpa [hs11_13] using hda24_w.1)
      (by simpa [hs11_13] using hda24_w.2)
    let s12 := Lantern.RISCV64.lantern_update_checkpoints.cpuStep s11 (iSd 24#12 17#5 13#5)
    have hs12_def : s12 = { cpuAdvance s11 4 with mem := store64Mem s11.mem (s11.reg 13#5 + 24#64) (s11.reg 17#5) } := rfl
    have hs12_pc : s12.pc = calleeBase + BitVec.ofNat 64 (baseOff + 48) := by
      rw [hs12_def]; simp [cpuAdvance, hs11_pc, pc_adv]
    have hs12_13 : s12.reg 13#5 = addr dstAddr := by rw [hs12_def, cpu_with_mem_reg, cpuAdvance_reg, hs11_13]
    have hs12_src : s12.reg srcReg = addr srcAddr := by rw [hs12_def, cpu_with_mem_reg, cpuAdvance_reg, hs11_src]
    have hs12_10 : s12.reg 10#5 = s0.reg 10#5 := by rw [hs12_def, cpu_with_mem_reg, cpuAdvance_reg, hs11_10]
    have hs12_12 : s12.reg 12#5 = s0.reg 12#5 := by rw [hs12_def, cpu_with_mem_reg, cpuAdvance_reg, hs11_12]
    have hs12_1 : s12.reg 1#5 = s0.reg 1#5 := by rw [hs12_def, cpu_with_mem_reg, cpuAdvance_reg, hs11_1]
    have hs12_2 : s12.reg 2#5 = s0.reg 2#5 := by rw [hs12_def, cpu_with_mem_reg, cpuAdvance_reg, hs11_2]
    have hs12_pres : ∀ p, ¬Within dstAddr 40 p → s12.mem p = s0.mem p := fun p hnp => by
      rw [hs12_def, cpu_with_mem_mem, hs11_13, hadd_dst 24 (by omega)]
      rw [store64Mem_write_outside s11.mem (addr (dstAddr + 24)) (s11.reg 17#5) p
        (by rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hdstFit; omega)]; unfold Fits at hdstFit; omega)
        (fun hw => hnp (by
          unfold Within at hw ⊢
          rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hdstFit; omega)] at hw
          omega))]
      exact hs11_pres p hnp
    -- Step 12: ld a6, 32(srcReg)
    have hw32 := hsrc_win 32 (by simp)
    obtain ⟨m13, hm13, hb13, hag13⟩ := step_base_ld m12 s12 calleeBase hag12 hb12 hwin hba
      (hmem_check s12.mem hs12_pres).1 himgRead
      (baseOff + 48) (heven 12) (by omega) (by omega) w30 32#12 srcReg 16#5 hrw_30 (hnr_k 12 (by omega))
      (hdec30 m12 hb12) hs12_pc
      (by simpa [hs12_src] using hw32.1)
      (by simpa [hs12_src] using hw32.2.1)
      (by simpa [hs12_src] using hw32.2.2)
    let s13 := Lantern.RISCV64.lantern_update_checkpoints.cpuStep s12 (iLd 32#12 srcReg 16#5)
    have hs13_def : s13 = cpuPut (cpuAdvance s12 4) 16#5 (read64Mem s12.mem (s12.reg srcReg + 32#64)) := rfl
    have hs13_pc : s13.pc = calleeBase + BitVec.ofNat 64 (baseOff + 52) := by
      rw [hs13_def]; simp [cpuPut, writeRegCpu, cpuAdvance, hs12_pc, pc_adv]
    have hs13_13 : s13.reg 13#5 = addr dstAddr := by rw [hs13_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs12_13]
    have hs13_10 : s13.reg 10#5 = s0.reg 10#5 := by rw [hs13_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs12_10]
    have hs13_12 : s13.reg 12#5 = s0.reg 12#5 := by rw [hs13_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs12_12]
    have hs13_1 : s13.reg 1#5 = s0.reg 1#5 := by rw [hs13_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs12_1]
    have hs13_2 : s13.reg 2#5 = s0.reg 2#5 := by rw [hs13_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs12_2]
    have hs13_pres : ∀ p, ¬Within dstAddr 40 p → s13.mem p = s0.mem p := fun p hnp => by
      rw [hs13_def, cpuPut_mem, cpuAdvance_mem]; exact hs12_pres p hnp
    -- Step 13: sd a6, 32(a3)
    have hda32_w := hdst_al 32 (by simp)
    obtain ⟨m14, hm14, hb14, hag14⟩ := step_base_sd m13 s13 calleeBase hag13 hb13 hwin hba
      (hmem_check s13.mem hs13_pres).1 himgRead
      (baseOff + 52) (heven 13) (by omega) (by omega) 0x0306b023#32 32#12 16#5 13#5 hrw_34 (hnr_k 13 (by omega))
      (uc_dec_sd32 m13 hb13) hs13_pc
      (by simpa [hs13_13] using hda32_w.1)
      (by simpa [hs13_13] using hda32_w.2)
    let s14 := Lantern.RISCV64.lantern_update_checkpoints.cpuStep s13 (iSd 32#12 16#5 13#5)
    have hs14_def : s14 = { cpuAdvance s13 4 with mem := store64Mem s13.mem (s13.reg 13#5 + 32#64) (s13.reg 16#5) } := rfl
    have hs14_pc : s14.pc = calleeBase + BitVec.ofNat 64 (baseOff + 56) := by
      rw [hs14_def]; simp [cpuAdvance, hs13_pc, pc_adv]
    have hs14_10 : s14.reg 10#5 = s0.reg 10#5 := by rw [hs14_def, cpu_with_mem_reg, cpuAdvance_reg, hs13_10]
    have hs14_12 : s14.reg 12#5 = s0.reg 12#5 := by rw [hs14_def, cpu_with_mem_reg, cpuAdvance_reg, hs13_12]
    have hs14_1 : s14.reg 1#5 = s0.reg 1#5 := by rw [hs14_def, cpu_with_mem_reg, cpuAdvance_reg, hs13_1]
    have hs14_2 : s14.reg 2#5 = s0.reg 2#5 := by rw [hs14_def, cpu_with_mem_reg, cpuAdvance_reg, hs13_2]
    have hs14_pres : ∀ p, ¬Within dstAddr 40 p → s14.mem p = s0.mem p := fun p hnp => by
      rw [hs14_def, cpu_with_mem_mem, hs13_13, hadd_dst 32 (by omega)]
      rw [store64Mem_write_outside s13.mem (addr (dstAddr + 32)) (s13.reg 16#5) p
        (by rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hdstFit; omega)]; unfold Fits at hdstFit; omega)
        (fun hw => hnp (by
          unfold Within at hw ⊢
          rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hdstFit; omega)] at hw
          omega))]
      exact hs13_pres p hnp
    refine ⟨m14, s14, hb14, hag14, hs14_pc, hs14_10, hs14_12, hs14_1, hs14_2, hs14_pres, ?_⟩
    intro mf sf evsTail htail
    have h4 : ucWalk canRead m4 s4 mf sf _ :=
      uc_step_prepend rfl hm5 (rfl : s5 = _) hag5
        (uc_step_prepend rfl hm6 (rfl : s6 = _) hag6
          (uc_step_prepend rfl hm7 (rfl : s7 = _) hag7
            (uc_step_prepend rfl hm8 (rfl : s8 = _) hag8
              (uc_step_prepend rfl hm9 (rfl : s9 = _) hag9
                (uc_step_prepend rfl hm10 (rfl : s10 = _) hag10
                  (uc_step_prepend rfl hm11 (rfl : s11 = _) hag11
                    (uc_step_prepend rfl hm12 (rfl : s12 = _) hag12
                      (uc_step_prepend rfl hm13 (rfl : s13 = _) hag13
                        (uc_step_prepend rfl hm14 (rfl : s14 = _) hag14 htail)))))))))
    refine ⟨_, uc_step_prepend rfl hm1 (rfl : s1 = _) hag1
      (uc_step_prepend rfl hm2 (rfl : s2 = _) hag2
        (uc_step_prepend rfl hm3 (rfl : s3 = _) hag3
          (uc_step_prepend rfl hm4 (rfl : s4 = _) hag4 h4))), ?_, ?_, ?_⟩
    · simp only [hlt, ↓reduceIte, List.flatMap_cons, List.nil_append, List.cons_append,
        Lantern.RISCV64.lantern_update_checkpoints.dataAccessesAt,
        show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl,
        show (8#12 : BitVec 12).signExtend 64 = 8#64 from rfl,
        show (16#12 : BitVec 12).signExtend 64 = 16#64 from rfl,
        show (24#12 : BitVec 12).signExtend 64 = 24#64 from rfl,
        show (32#12 : BitVec 12).signExtend 64 = 32#64 from rfl,
        hs1_src, hs2_13, hs4_src, hs5_src, hs6_13, hs7_13, hs8_src, hs9_src, hs10_13, hs11_13, hs12_src, hs13_13,
        BitVec.add_zero, hadd_src 8 (by omega), hadd_src 16 (by omega), hadd_src 24 (by omega), hadd_src 32 (by omega),
        hadd_dst 8 (by omega), hadd_dst 16 (by omega), hadd_dst 24 (by omega), hadd_dst 32 (by omega)]
    · simp only [hlt, ↓reduceIte, List.length_cons]; omega
    · intro ev hev
      simp only [List.mem_cons] at hev
      rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hev
      all_goals first
      | exact Or.inl ⟨rfl, rfl⟩
      | exact Or.inl ⟨hs1_2, rfl⟩ | exact Or.inl ⟨hs2_2, rfl⟩ | exact Or.inl ⟨hs3_2, rfl⟩
      | exact Or.inl ⟨hs4_2, rfl⟩ | exact Or.inl ⟨hs5_2, rfl⟩ | exact Or.inl ⟨hs6_2, rfl⟩
      | exact Or.inl ⟨hs7_2, rfl⟩ | exact Or.inl ⟨hs8_2, rfl⟩ | exact Or.inl ⟨hs9_2, rfl⟩
      | exact Or.inl ⟨hs10_2, rfl⟩ | exact Or.inl ⟨hs11_2, rfl⟩ | exact Or.inl ⟨hs12_2, rfl⟩
      | exact Or.inl ⟨hs13_2, rfl⟩ | exact Or.inr hev
  · have htaken : (s3.reg 16#5).toNat ≤ (s3.reg 17#5).toNat := by rw [h16_nat, h17_nat]; omega
    have hs4_eq : s4 = { s3 with pc := s3.pc + 44#64 } := by rw [hs4_def]; simp only [htaken, ↓reduceIte]
    have hs4_pc : s4.pc = calleeBase + BitVec.ofNat 64 (baseOff + 56) := by
      rw [hs4_eq]; simp only [hs3_pc, pc_adv]
    have hs4_10 : s4.reg 10#5 = s0.reg 10#5 := by rw [hs4_eq, cpu_with_pc_reg, hs3_10]
    have hs4_12 : s4.reg 12#5 = s0.reg 12#5 := by rw [hs4_eq, cpu_with_pc_reg, hs3_12]
    have hs4_1 : s4.reg 1#5 = s0.reg 1#5 := by rw [hs4_eq, cpu_with_pc_reg, hs3_1]
    have hs4_2 : s4.reg 2#5 = s0.reg 2#5 := by rw [hs4_eq, cpu_with_pc_reg, hs3_2]
    have hs4_pres : ∀ p, ¬Within dstAddr 40 p → s4.mem p = s0.mem p := fun p _ => by
      rw [hs4_eq, cpu_with_pc_mem, hs3_mem]
    refine ⟨m4, s4, hb4, hag4, hs4_pc, hs4_10, hs4_12, hs4_1, hs4_2, hs4_pres, ?_⟩
    intro mf sf evsTail htail
    refine ⟨_, uc_step_prepend rfl hm1 (rfl : s1 = _) hag1
      (uc_step_prepend rfl hm2 (rfl : s2 = _) hag2
        (uc_step_prepend rfl hm3 (rfl : s3 = _) hag3
          (uc_step_prepend rfl hm4 (rfl : s4 = _) hag4 htail))), ?_, ?_, ?_⟩
    · simp only [hlt, ↓reduceIte, List.flatMap_cons, List.nil_append, List.cons_append,
        hda0, hda1, hda2, hda3]
    · simp only [hlt, ↓reduceIte, List.length_cons]; omega
    · intro ev hev
      simp only [List.mem_cons] at hev
      rcases hev with rfl | rfl | rfl | rfl | hev
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inl ⟨hs1_2, rfl⟩
      · exact Or.inl ⟨hs2_2, rfl⟩
      · exact Or.inl ⟨hs3_2, rfl⟩
      · exact Or.inr hev

private theorem uc_trace_shape {canRead : Addr → Nat → Bool}
    (m0 : SailMachine) (s0 : CPU) (calleeBase : Addr) (storeAddr : Nat)
    (hagree : StateAgrees canRead m0 s0) (hboard : ScalarBoard m0)
    (hwin : RAMWindow calleeBase ucFetchTextBytes) (hba : calleeBase.toNat % 4 = 0)
    (himg : ∀ i < ucTextBytes, s0.mem (calleeBase + BitVec.ofNat 64 i) = ucLinkedByte i)
    (himgRead : ∀ q, Within calleeBase.toNat ucFetchTextBytes q → canRead q 1 = true)
    (hram : ∀ q, canRead q 1 = true → RAMWindow q 1)
    (hpc : s0.pc = calleeBase)
    (h10 : s0.reg 10#5 = addr storeAddr)
    (h11 : s0.reg 11#5 = addr (storeAddr + 104))
    (h12 : s0.reg 12#5 = addr (storeAddr + 144))
    (hra : (s0.reg 1#5).toNat % 2 = 0)
    (hfit : Fits storeAddr STORE_FIXED) (hal : storeAddr % 8 = 0)
    (hreadStore : ∀ off j, (off = 24 ∨ off = 64 ∨ off = 104 ∨ off = 144) → j < 40 →
      canRead (addr (storeAddr + off) + BitVec.ofNat 64 j) 1 = true)
    (hwinDst : ∀ off, (off = 24 ∨ off = 64) → ∀ k < 5, RAMWindow (addr (storeAddr + off + 8 * k)) 8)
    (hcodeApart : ∀ i < ucTextBytes, ¬Within (storeAddr + 24) 80 (calleeBase + BitVec.ofNat 64 i)) :
    ∃ mf sf evs,
      ucWalk canRead m0 s0 mf sf evs ∧
      evs.flatMap Event.accesses = expectedUCAccesses s0.mem storeAddr ∧
      evs.length = expectedUCSteps s0.mem storeAddr ∧
      (∀ ev ∈ evs, ev.sp = s0.reg 2#5 ∧ ev.target = none) := by
  have hsf : STORE_FIXED = 2224 := by decide
  have hpc0 : s0.pc = calleeBase + BitVec.ofNat 64 0x00 := by simpa [BitVec.add_zero] using hpc
  have hnrJ : ∀ k < 14,
      isRVC ((ucLinkedByte (0x00 + 4 * k + 1)).append (ucLinkedByte (0x00 + 4 * k))) = false := by
    intro k hk
    have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨
        k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 := by omega
    rcases hk' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact isRVC_of_word uc_rw_00 (by decide)
    · exact isRVC_of_word uc_rw_04 (by decide)
    · exact isRVC_of_word uc_rw_08 (by decide)
    · exact isRVC_of_word uc_rw_0c (by decide)
    · exact isRVC_of_word uc_rw_10 (by decide)
    · exact isRVC_of_word uc_rw_14 (by decide)
    · exact isRVC_of_word uc_rw_18 (by decide)
    · exact isRVC_of_word uc_rw_1c (by decide)
    · exact isRVC_of_word uc_rw_20 (by decide)
    · exact isRVC_of_word uc_rw_24 (by decide)
    · exact isRVC_of_word uc_rw_28 (by decide)
    · exact isRVC_of_word uc_rw_2c (by decide)
    · exact isRVC_of_word uc_rw_30 (by decide)
    · exact isRVC_of_word uc_rw_34 (by decide)
  have hnrF : ∀ k < 14,
      isRVC ((ucLinkedByte (0x38 + 4 * k + 1)).append (ucLinkedByte (0x38 + 4 * k))) = false := by
    intro k hk
    have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨
        k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 := by omega
    rcases hk' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact isRVC_of_word uc_rw_38 (by decide)
    · exact isRVC_of_word uc_rw_3c (by decide)
    · exact isRVC_of_word uc_rw_40 (by decide)
    · exact isRVC_of_word uc_rw_44 (by decide)
    · exact isRVC_of_word uc_rw_48 (by decide)
    · exact isRVC_of_word uc_rw_4c (by decide)
    · exact isRVC_of_word uc_rw_50 (by decide)
    · exact isRVC_of_word uc_rw_54 (by decide)
    · exact isRVC_of_word uc_rw_58 (by decide)
    · exact isRVC_of_word uc_rw_5c (by decide)
    · exact isRVC_of_word uc_rw_60 (by decide)
    · exact isRVC_of_word uc_rw_64 (by decide)
    · exact isRVC_of_word uc_rw_68 (by decide)
    · exact isRVC_of_word uc_rw_6c (by decide)
  have hjust_read : ∀ j < 8, canRead (addr (storeAddr + 24) + BitVec.ofNat 64 j) 1 = true :=
    fun j hj => hreadStore 24 j (Or.inl rfl) (by omega)
  have hfin_read : ∀ j < 8, canRead (addr (storeAddr + 64) + BitVec.ofNat 64 j) 1 = true :=
    fun j hj => hreadStore 64 j (Or.inr (Or.inl rfl)) (by omega)
  obtain ⟨mJ, sJ, hbJ, hagJ, hsJ_pc, hsJ_10, hsJ_12, hsJ_1, hsJ_2, hsJ_pres, hwrapJ⟩ :=
    uc_half_block m0 s0 calleeBase hagree hboard hwin hba himg himgRead hram
      0x00 (Or.inl rfl) hpc0 24#12 24 (by decide) 11#5 ⟨by decide, by decide, by decide, by decide⟩
      storeAddr (storeAddr + 104) (storeAddr + 24) h10 h11 rfl hfit (by rw [hsf]; omega)
      (by omega) (by unfold Fits at hfit ⊢; rw [hsf] at hfit; omega) (by omega)
      (fun j hj => by
        unfold Within
        rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit; rw [hsf] at hfit; omega)]
        omega)
      (fun i hi hw => hcodeApart i hi (by unfold Within at hw ⊢; omega))
      (fun j hj => hreadStore 104 j (Or.inr (Or.inr (Or.inl rfl))) hj)
      hjust_read
      (fun k hk => by simpa [Nat.add_assoc] using hwinDst 24 (Or.inl rfl) k hk)
      0x01850693#32 0x0005b803#32 0x0005b803#32 0x0085b883#32 0x0105b803#32 0x0185b883#32 0x0205b803#32
      uc_rw_00 uc_rw_04 uc_rw_08 uc_rw_0c uc_rw_10 uc_rw_14 uc_rw_18 uc_rw_1c
      uc_rw_20 uc_rw_24 uc_rw_28 uc_rw_2c uc_rw_30 uc_rw_34
      uc_dec_addi24 uc_dec_ld11_0 uc_dec_ld11_0 uc_dec_ld11_8 uc_dec_ld11_16 uc_dec_ld11_24 uc_dec_ld11_32
      hnrJ
  have hsJ_img : ∀ i < ucTextBytes, sJ.mem (calleeBase + BitVec.ofNat 64 i) = ucLinkedByte i :=
    fun i hi => by
      rw [hsJ_pres _ (fun hw => hcodeApart i hi (by unfold Within at hw ⊢; omega))]
      exact himg i hi
  obtain ⟨mF, sF, hbF, hagF, hsF_pc, _, _, hsF_1, hsF_2, hsF_pres, hwrapF⟩ :=
    uc_half_block mJ sJ calleeBase hagJ hbJ hwin hba hsJ_img himgRead hram
      0x38 (Or.inr rfl) hsJ_pc 64#12 64 (by decide) 12#5 ⟨by decide, by decide, by decide, by decide⟩
      storeAddr (storeAddr + 144) (storeAddr + 64) (hsJ_10.trans h10) (hsJ_12.trans h12) rfl
      hfit (by rw [hsf]; omega)
      (by omega) (by unfold Fits at hfit ⊢; rw [hsf] at hfit; omega) (by omega)
      (fun j hj => by
        unfold Within
        rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit; rw [hsf] at hfit; omega)]
        omega)
      (fun i hi hw => hcodeApart i hi (by unfold Within at hw ⊢; omega))
      (fun j hj => hreadStore 144 j (Or.inr (Or.inr (Or.inr rfl))) hj)
      hfin_read
      (fun k hk => by simpa [Nat.add_assoc] using hwinDst 64 (Or.inr rfl) k hk)
      0x04050693#32 0x00063803#32 0x00063803#32 0x00863883#32 0x01063803#32 0x01863883#32 0x02063803#32
      uc_rw_38 uc_rw_3c uc_rw_40 uc_rw_44 uc_rw_48 uc_rw_4c uc_rw_50 uc_rw_54
      uc_rw_58 uc_rw_5c uc_rw_60 uc_rw_64 uc_rw_68 uc_rw_6c
      uc_dec_addi64 uc_dec_ld12_0 uc_dec_ld12_0 uc_dec_ld12_8 uc_dec_ld12_16 uc_dec_ld12_24 uc_dec_ld12_32
      hnrF
  have hsF_img : ∀ i < ucTextBytes, sF.mem (calleeBase + BitVec.ofNat 64 i) = ucLinkedByte i :=
    fun i hi => by
      rw [hsF_pres _ (fun hw => hcodeApart i hi (by unfold Within at hw ⊢; omega))]
      exact hsJ_img i hi
  obtain ⟨mRet, hmRet, _, hagRet⟩ := step_rvc_jr mF sF calleeBase hagF hbF hwin hba
    hsF_img himgRead 0x70 (by decide) (by decide) (by decide) uc_rw_70
    hsF_pc (by rw [hsF_1, hsJ_1]; exact hra)
  have hwalkRet : ucWalk canRead mF sF mRet
      (Lantern.RISCV64.lantern_update_checkpoints.cpuStep sF iJr)
      [⟨sF.pc, sF.reg 2#5, [], none⟩] :=
    GenericSailWalk.last rfl hmRet rfl hagRet
  obtain ⟨evsF, hwalkF, hflatF, hlenF, hpropF⟩ := hwrapF hwalkRet
  obtain ⟨evsAll, hwalkAll, hflatAll, hlenAll, hpropAll⟩ := hwrapJ hwalkF
  have hfin_mem_eq : u64At sJ.mem (storeAddr + 64) = u64At s0.mem (storeAddr + 64) ∧
      u64At sJ.mem (storeAddr + 144) = u64At s0.mem (storeAddr + 144) := by
    have heq64 : ∀ off, (off = 64 ∨ off = 144) → u64At sJ.mem (storeAddr + off) = u64At s0.mem (storeAddr + off) := by
      intro off hoff
      apply u64At_congr_mem
      intro j hj
      apply hsJ_pres
      unfold Within
      rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit; rw [hsf] at hfit; rcases hoff with rfl | rfl <;> omega)]
      rcases hoff with rfl | rfl <;> omega
    exact ⟨heq64 64 (Or.inl rfl), heq64 144 (Or.inr rfl)⟩
  refine ⟨mRet, _, evsAll, hwalkAll, ?_, ?_, ?_⟩
  · rw [hflatAll, hflatF, hfin_mem_eq.1, hfin_mem_eq.2]
    simp [expectedUCAccesses]
  · rw [hlenAll, hlenF, hfin_mem_eq.1, hfin_mem_eq.2]
    simp [expectedUCSteps]; omega
  · intro ev hev
    rcases hpropAll ev hev with h | hF
    · exact h
    · rcases hpropF ev hF with ⟨hspF, htF⟩ | hTail
      · exact ⟨hspF.trans hsJ_2, htF⟩
      · simp at hTail; subst hTail; exact ⟨hsF_2.trans hsJ_2, rfl⟩

/-! ### Caller & Main Equality Theorem -/

private def pubFilter (e : Env) (p : Address) : Bool :=
  !decide (stack e p) && !decide (image e p)

private theorem pubFilter_eq {e₁ e₂ : Env} (hpub : SamePublic e₁ e₂) :
    pubFilter e₁ = pubFilter e₂ := by
  funext p
  rcases hpub with ⟨hb, ht, _, hbd, _, _, hsp, _⟩
  dsimp only [pubFilter, stack, image]; simp only [hb, ht, hbd, hsp]

private theorem dataBytes_eq_filter (e : Env) (w : Bool) (evs : List Event) :
    dataBytes e w evs =
      (((evs.flatMap Event.accesses).filter fun a => a.write == w).flatMap
        DataAccess.addresses).filter (pubFilter e) := rfl

private theorem stackUse_zero_of_all (e : Env) (evs : List Event)
    (hall : ∀ ev ∈ evs, ev.sp = e.cpu.reg 2#5) :
    stackUse e evs = 0 := by
  have hmap : evs.map (fun ev => (e.cpu.reg 2 - ev.sp).toNat) = List.replicate evs.length 0 := by
    induction evs with
    | nil => rfl
    | cons ev rest ih =>
      simp only [List.map_cons]
      congr 1
      · rw [hall ev (by simp)]; simp
      · exact ih (fun x hx => hall x (by simp [hx]))
  dsimp only [stackUse]
  rw [hmap]
  clear hall hmap
  induction evs.length with
  | zero => rfl
  | succ n ih => simpa [List.replicate_succ, List.foldl_cons] using ih

private theorem calls_eq_nil_of_all (e : Env) (evs : List Event)
    (hall : ∀ ev ∈ evs, ev.target = none) :
    calls e evs = [] := by
  dsimp only [calls]
  induction evs with
  | nil => rfl
  | cons ev rest ih =>
    simp only [List.filterMap_cons, hall ev (by simp), Option.map_none]
    exact ih (fun x hx => hall x (by simp [hx]))

private theorem andi_mask_eq_zero_iff (p : Preset) (x : Nat) (hx : x < 2 ^ 64) :
    (BitVec.ofNat 64 x &&& (match p with | .mainnet => 31#6 | .minimal => 7#6).signExtend 64 = 0#64) ↔
      x % slotsPerEpoch p = 0 := by
  cases p
  · have hmask : ((31#6 : BitVec 6).signExtend 64 : BitVec 64) = 31#64 := by decide
    rw [hmask]
    change (BitVec.ofNat 64 x &&& 31#64 = 0#64) ↔ x % 32 = 0
    constructor
    · intro h
      have ht := congrArg BitVec.toNat h
      simp only [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx,
        show (31 : Nat) % 2 ^ 64 = 31 from rfl, show (0 : Nat) % 2 ^ 64 = 0 from rfl,
        Nat.and_two_pow_sub_one_eq_mod x 5] at ht
      simpa using ht
    · intro h
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx,
        show (31 : Nat) % 2 ^ 64 = 31 from rfl, show (0 : Nat) % 2 ^ 64 = 0 from rfl,
        Nat.and_two_pow_sub_one_eq_mod x 5]
      simpa using h
  · have hmask : ((7#6 : BitVec 6).signExtend 64 : BitVec 64) = 7#64 := by decide
    rw [hmask]
    change (BitVec.ofNat 64 x &&& 7#64 = 0#64) ↔ x % 8 = 0
    constructor
    · intro h
      have ht := congrArg BitVec.toNat h
      simp only [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx,
        show (7 : Nat) % 2 ^ 64 = 7 from rfl, show (0 : Nat) % 2 ^ 64 = 0 from rfl,
        Nat.and_two_pow_sub_one_eq_mod x 3] at ht
      simpa using ht
    · intro h
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx,
        show (7 : Nat) % 2 ^ 64 = 7 from rfl, show (0 : Nat) % 2 ^ 64 = 0 from rfl,
        Nat.and_two_pow_sub_one_eq_mod x 3]
      simpa using h

private theorem bv_sub_ofNat {x y : Nat} (hyx : y ≤ x) (hx : x < 2 ^ 64) :
    BitVec.ofNat 64 x - BitVec.ofNat 64 y = BitVec.ofNat 64 (x - y) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx,
    Nat.mod_eq_of_lt (by omega : y < 2 ^ 64), Nat.mod_eq_of_lt (by omega : x - y < 2 ^ 64)]
  omega

private def expectedAccesses (m : Lantern.Reference.Memory) (a : Args) : List DataAccess :=
  let pre := [⟨false, addr (a.store + 8), 8⟩, ⟨false, addr (a.store + 16), 8⟩]
  if storeTimeMs m a < genesisTimeMs m a then pre
  else
    let mid := pre ++
      [⟨false, addr (a.store + 416), 8⟩, ⟨true, addr (a.store + 8), 8⟩,
       ⟨false, addr (a.store + 8), 8⟩, ⟨false, addr (a.store + 16), 8⟩,
       ⟨false, addr (a.store + 416), 8⟩]
    if prevSlot m a < currSlot m a then
      let post := mid ++
        [⟨true, addr (a.store + 184), 8⟩, ⟨true, addr (a.store + 192), 8⟩,
         ⟨true, addr (a.store + 200), 8⟩, ⟨true, addr (a.store + 208), 8⟩]
      if currSlot m a % slotsPerEpoch a.preset = 0 then
        post ++ expectedUCAccesses m a.store
      else post
    else mid

private def expectedSteps (m : Lantern.Reference.Memory) (a : Args) : Nat :=
  if storeTimeMs m a < genesisTimeMs m a then 4
  else if prevSlot m a < currSlot m a then
    if currSlot m a % slotsPerEpoch a.preset = 0 then
      23 + expectedUCSteps m a.store
    else 21
  else 15

private theorem sailWalk_prepend {canRead : Addr → Nat → Bool}
    {m0 m1 mf : SailMachine} {s0 s1 sf : CPU} {ins : instruction} {evs : List Event}
    (hnt : isTailJump ins = false) (hnr : isRet ins = false)
    (hstep : stepScalar.run m0 = .ok (some ins) m1)
    (hs1 : s1 = cpuStep s0 ins) (hag1 : StateAgrees canRead m1 s1)
    (hrest : SailWalk canRead m1 s1 mf sf evs) :
    SailWalk canRead m0 s0 mf sf (⟨s0.pc, s0.reg 2#5, dataAccessesAt s0 ins, none⟩ :: evs) :=
  SailWalk.step hnt hnr hstep hs1 hag1 hrest

private theorem step14_17_pbr {canRead : Addr → Nat → Bool}
    (base : Addr) (preset : Preset) (imm11 : BitVec 11)
    (storeAddr timeMs currVal : Nat) (ra0 sp0 : Addr)
    (pres0 : Nat → Addr) (m : Lantern.Reference.Memory)
    (m14 : SailMachine) (s14 s7 : CPU)
    (hb14 : ScalarBoard m14) (hag14 : StateAgrees canRead m14 s14)
    (hWin0 : RAMWindow base fetchTextBytes) (hBa0 : base.toNat % 4 = 0)
    (hImgRead0 : ∀ q, Within base.toNat fetchTextBytes q → canRead q 1 = true)
    (hCode7 : ∀ i < textBytes, s7.mem (base + BitVec.ofNat 64 i) = linkedByte preset imm11 i)
    (hStoreFit' : Fits storeAddr 2224) (_hTimeLt : timeMs < 2 ^ 64)
    (hadd_store : ∀ off, off + 8 ≤ 2224 → addr storeAddr + BitVec.ofNat 64 off = addr (storeAddr + off))
    (hStore184 : RAMWindow (addr (storeAddr + 184)) 8 ∧ (addr (storeAddr + 184)).toNat % 8 = 0)
    (hStore192 : RAMWindow (addr (storeAddr + 192)) 8 ∧ (addr (storeAddr + 192)).toNat % 8 = 0)
    (hStore200 : RAMWindow (addr (storeAddr + 200)) 8 ∧ (addr (storeAddr + 200)).toNat % 8 = 0)
    (hStore208 : RAMWindow (addr (storeAddr + 208)) 8 ∧ (addr (storeAddr + 208)).toNat % 8 = 0)
    (hs_code_pbr : ∀ mem : Lantern.Reference.Memory,
      (∀ p, ¬Within (storeAddr + 8) 8 p → ¬Within (storeAddr + 184) 32 p → mem p = m p) →
      ∀ i < textBytes, mem (base + BitVec.ofNat 64 i) = linkedByte preset imm11 i)
    (hs7_mem_def : s7.mem = store64Mem m (addr (storeAddr + 8)) (addr timeMs))
    (hs7_mem_out : ∀ p, ¬Within (storeAddr + 8) 8 p → s7.mem p = m p)
    (hnr : ∀ off, (off = 0x32 ∨ off = 0x36 ∨ off = 0x3a ∨ off = 0x3e) →
      isRVC ((linkedByte preset imm11 (off + 1)).append (linkedByte preset imm11 off)) = false)
    (hs14_pc : s14.pc = base + BitVec.ofNat 64 0x32)
    (hs14_13 : s14.reg 13#5 = BitVec.ofNat 64 currVal)
    (hs14_10 : s14.reg 10#5 = addr storeAddr)
    (hs14_mem : s14.mem = s7.mem)
    (hs14_pres : ∀ r ∈ lp64dPreservedRegs, s14.reg (BitVec.ofNat 5 r) = pres0 r)
    (hs14_ra : s14.reg 1#5 = ra0)
    (hs14_sp : s14.reg 2#5 = sp0) :
    ∃ m18 s18,
      ScalarBoard m18 ∧ StateAgrees canRead m18 s18 ∧
      s18.pc = base + BitVec.ofNat 64 0x42 ∧
      s18.reg 13#5 = BitVec.ofNat 64 currVal ∧
      s18.reg 10#5 = addr storeAddr ∧
      (∀ r ∈ lp64dPreservedRegs, s18.reg (BitVec.ofNat 5 r) = pres0 r) ∧
      s18.reg 1#5 = ra0 ∧ s18.reg 2#5 = sp0 ∧
      (∀ p, ¬Within (storeAddr + 8) 8 p → ¬Within (storeAddr + 184) 32 p → s18.mem p = m p) ∧
      (∀ i < 32, s18.mem (addr (storeAddr + 184 + i)) = 0#8) ∧
      read64Mem s18.mem (addr (storeAddr + 8)) = addr timeMs ∧
      (∀ {mf sf evsTail}, SailWalk canRead m18 s18 mf sf evsTail →
        SailWalk canRead m14 s14 mf sf
          ([⟨s14.pc, s14.reg 2#5, [⟨true, addr (storeAddr + 184), 8⟩], none⟩,
            ⟨base + BitVec.ofNat 64 0x36, sp0, [⟨true, addr (storeAddr + 192), 8⟩], none⟩,
            ⟨base + BitVec.ofNat 64 0x3a, sp0, [⟨true, addr (storeAddr + 200), 8⟩], none⟩,
            ⟨base + BitVec.ofNat 64 0x3e, sp0, [⟨true, addr (storeAddr + 208), 8⟩], none⟩] ++ evsTail)) := by
  -- Step 14: +0x32 sd x0, 184(a0)
  obtain ⟨m15, hm15, hb15, hag15⟩ := step_base_sd m14 s14 base hag14 hb14 hWin0 hBa0
    (fun i hi => by rw [hs14_mem]; exact hCode7 i hi) hImgRead0
    0x32 (by decide) (by decide) (by decide) 0x0a053c23#32 184#12 0#5 10#5
    (rw_32 preset imm11) (hnr 0x32 (Or.inl rfl)) (dec_32 m14 hb14) hs14_pc
    (by simpa [hs14_10, hadd_store 184 (by omega)] using hStore184.1)
    (by simpa [hs14_10, hadd_store 184 (by omega)] using hStore184.2)
  let s15 := cpuStep s14 (iSd 184#12 0#5 10#5)
  have hs15_pc : s15.pc = base + BitVec.ofNat 64 0x36 := by
    change (cpuAdvance s14 4).pc = _; simp [cpuAdvance, hs14_pc, pc_adv]
  have hs15_13 : s15.reg 13#5 = BitVec.ofNat 64 currVal := by dsimp only [s15]; rw [cpuStep_sd_reg, hs14_13]
  have hs15_10 : s15.reg 10#5 = addr storeAddr := by dsimp only [s15]; rw [cpuStep_sd_reg, hs14_10]
  have hs15_pres : ∀ r ∈ lp64dPreservedRegs, s15.reg (BitVec.ofNat 5 r) = pres0 r := fun r hr => by
    dsimp only [s15]; rw [cpuStep_sd_reg]; exact hs14_pres r hr
  have hs15_ra : s15.reg 1#5 = ra0 := by dsimp only [s15]; rw [cpuStep_sd_reg, hs14_ra]
  have hs15_sp : s15.reg 2#5 = sp0 := by dsimp only [s15]; rw [cpuStep_sd_reg, hs14_sp]
  have hs15_out : ∀ p, ¬Within (storeAddr + 8) 8 p → ¬Within (storeAddr + 184) 32 p → s15.mem p = m p := fun p hn8 hn32 => by
    have hfit15 : (addr (storeAddr + 184)).toNat + 8 ≤ 2 ^ 64 := by
      have h1 : (storeAddr + 184) % 2 ^ 64 = storeAddr + 184 := Nat.mod_eq_of_lt (by unfold Fits at hStoreFit'; omega)
      rw [addr, BitVec.toNat_ofNat, h1]; unfold Fits at hStoreFit'; omega
    have hnw15 : ¬Within (addr (storeAddr + 184)).toNat 8 p := fun hw => hn32 (by
      unfold Within at hw ⊢
      have h1 : (storeAddr + 184) % 2 ^ 64 = storeAddr + 184 := Nat.mod_eq_of_lt (by unfold Fits at hStoreFit'; omega)
      rw [addr, BitVec.toNat_ofNat, h1] at hw; omega)
    dsimp only [s15]; rw [cpuStep_sd_mem, show (184#12 : BitVec 12).signExtend 64 = 184#64 from rfl, hs14_10, hadd_store 184 (by omega),
      show s14.reg 0#5 = 0#64 from rfl, hs14_mem, store64Mem_write_outside s7.mem (addr (storeAddr + 184)) 0#64 p hfit15 hnw15]
    exact hs7_mem_out p hn8
  -- Step 15: +0x36 sd x0, 192(a0)
  obtain ⟨m16, hm16, hb16, hag16⟩ := step_base_sd m15 s15 base hag15 hb15 hWin0 hBa0
    (hs_code_pbr s15.mem hs15_out) hImgRead0
    0x36 (by decide) (by decide) (by decide) 0x0c053023#32 192#12 0#5 10#5
    (rw_36 preset imm11) (hnr 0x36 (Or.inr (Or.inl rfl))) (dec_36 m15 hb15) hs15_pc
    (by simpa [hs15_10, hadd_store 192 (by omega)] using hStore192.1)
    (by simpa [hs15_10, hadd_store 192 (by omega)] using hStore192.2)
  let s16 := cpuStep s15 (iSd 192#12 0#5 10#5)
  have hs16_pc : s16.pc = base + BitVec.ofNat 64 0x3a := by
    change (cpuAdvance s15 4).pc = _; simp [cpuAdvance, hs15_pc, pc_adv]
  have hs16_13 : s16.reg 13#5 = BitVec.ofNat 64 currVal := by dsimp only [s16]; rw [cpuStep_sd_reg, hs15_13]
  have hs16_10 : s16.reg 10#5 = addr storeAddr := by dsimp only [s16]; rw [cpuStep_sd_reg, hs15_10]
  have hs16_pres : ∀ r ∈ lp64dPreservedRegs, s16.reg (BitVec.ofNat 5 r) = pres0 r := fun r hr => by
    dsimp only [s16]; rw [cpuStep_sd_reg]; exact hs15_pres r hr
  have hs16_ra : s16.reg 1#5 = ra0 := by dsimp only [s16]; rw [cpuStep_sd_reg, hs15_ra]
  have hs16_sp : s16.reg 2#5 = sp0 := by dsimp only [s16]; rw [cpuStep_sd_reg, hs15_sp]
  have hs16_out : ∀ p, ¬Within (storeAddr + 8) 8 p → ¬Within (storeAddr + 184) 32 p → s16.mem p = m p := fun p hn8 hn32 => by
    have hfit16 : (addr (storeAddr + 192)).toNat + 8 ≤ 2 ^ 64 := by
      have h1 : (storeAddr + 192) % 2 ^ 64 = storeAddr + 192 := Nat.mod_eq_of_lt (by unfold Fits at hStoreFit'; omega)
      rw [addr, BitVec.toNat_ofNat, h1]; unfold Fits at hStoreFit'; omega
    have hnw16 : ¬Within (addr (storeAddr + 192)).toNat 8 p := fun hw => hn32 (by
      unfold Within at hw ⊢
      have h1 : (storeAddr + 192) % 2 ^ 64 = storeAddr + 192 := Nat.mod_eq_of_lt (by unfold Fits at hStoreFit'; omega)
      rw [addr, BitVec.toNat_ofNat, h1] at hw; omega)
    dsimp only [s16]; rw [cpuStep_sd_mem, show (192#12 : BitVec 12).signExtend 64 = 192#64 from rfl, hs15_10, hadd_store 192 (by omega),
      show s15.reg 0#5 = 0#64 from rfl, store64Mem_write_outside s15.mem (addr (storeAddr + 192)) 0#64 p hfit16 hnw16]
    exact hs15_out p hn8 hn32
  -- Step 16: +0x3a sd x0, 200(a0)
  obtain ⟨m17, hm17, hb17, hag17⟩ := step_base_sd m16 s16 base hag16 hb16 hWin0 hBa0
    (hs_code_pbr s16.mem hs16_out) hImgRead0
    0x3a (by decide) (by decide) (by decide) 0x0c053423#32 200#12 0#5 10#5
    (rw_3a preset imm11) (hnr 0x3a (Or.inr (Or.inr (Or.inl rfl)))) (dec_3a m16 hb16) hs16_pc
    (by simpa [hs16_10, hadd_store 200 (by omega)] using hStore200.1)
    (by simpa [hs16_10, hadd_store 200 (by omega)] using hStore200.2)
  let s17 := cpuStep s16 (iSd 200#12 0#5 10#5)
  have hs17_pc : s17.pc = base + BitVec.ofNat 64 0x3e := by
    change (cpuAdvance s16 4).pc = _; simp [cpuAdvance, hs16_pc, pc_adv]
  have hs17_13 : s17.reg 13#5 = BitVec.ofNat 64 currVal := by dsimp only [s17]; rw [cpuStep_sd_reg, hs16_13]
  have hs17_10 : s17.reg 10#5 = addr storeAddr := by dsimp only [s17]; rw [cpuStep_sd_reg, hs16_10]
  have hs17_pres : ∀ r ∈ lp64dPreservedRegs, s17.reg (BitVec.ofNat 5 r) = pres0 r := fun r hr => by
    dsimp only [s17]; rw [cpuStep_sd_reg]; exact hs16_pres r hr
  have hs17_ra : s17.reg 1#5 = ra0 := by dsimp only [s17]; rw [cpuStep_sd_reg, hs16_ra]
  have hs17_sp : s17.reg 2#5 = sp0 := by dsimp only [s17]; rw [cpuStep_sd_reg, hs16_sp]
  have hs17_out : ∀ p, ¬Within (storeAddr + 8) 8 p → ¬Within (storeAddr + 184) 32 p → s17.mem p = m p := fun p hn8 hn32 => by
    have hfit17 : (addr (storeAddr + 200)).toNat + 8 ≤ 2 ^ 64 := by
      have h1 : (storeAddr + 200) % 2 ^ 64 = storeAddr + 200 := Nat.mod_eq_of_lt (by unfold Fits at hStoreFit'; omega)
      rw [addr, BitVec.toNat_ofNat, h1]; unfold Fits at hStoreFit'; omega
    have hnw17 : ¬Within (addr (storeAddr + 200)).toNat 8 p := fun hw => hn32 (by
      unfold Within at hw ⊢
      have h1 : (storeAddr + 200) % 2 ^ 64 = storeAddr + 200 := Nat.mod_eq_of_lt (by unfold Fits at hStoreFit'; omega)
      rw [addr, BitVec.toNat_ofNat, h1] at hw; omega)
    dsimp only [s17]; rw [cpuStep_sd_mem, show (200#12 : BitVec 12).signExtend 64 = 200#64 from rfl, hs16_10, hadd_store 200 (by omega),
      show s16.reg 0#5 = 0#64 from rfl, store64Mem_write_outside s16.mem (addr (storeAddr + 200)) 0#64 p hfit17 hnw17]
    exact hs16_out p hn8 hn32
  -- Step 17: +0x3e sd x0, 208(a0)
  obtain ⟨m18, hm18, hb18, hag18⟩ := step_base_sd m17 s17 base hag17 hb17 hWin0 hBa0
    (hs_code_pbr s17.mem hs17_out) hImgRead0
    0x3e (by decide) (by decide) (by decide) 0x0c053823#32 208#12 0#5 10#5
    (rw_3e preset imm11) (hnr 0x3e (Or.inr (Or.inr (Or.inr rfl)))) (dec_3e m17 hb17) hs17_pc
    (by simpa [hs17_10, hadd_store 208 (by omega)] using hStore208.1)
    (by simpa [hs17_10, hadd_store 208 (by omega)] using hStore208.2)
  let s18 := cpuStep s17 (iSd 208#12 0#5 10#5)
  have hs18_pc : s18.pc = base + BitVec.ofNat 64 0x42 := by
    change (cpuAdvance s17 4).pc = _; simp [cpuAdvance, hs17_pc, pc_adv]
  have hs18_13 : s18.reg 13#5 = BitVec.ofNat 64 currVal := by dsimp only [s18]; rw [cpuStep_sd_reg, hs17_13]
  have hs18_10 : s18.reg 10#5 = addr storeAddr := by dsimp only [s18]; rw [cpuStep_sd_reg, hs17_10]
  have hs18_pres : ∀ r ∈ lp64dPreservedRegs, s18.reg (BitVec.ofNat 5 r) = pres0 r := fun r hr => by
    dsimp only [s18]; rw [cpuStep_sd_reg]; exact hs17_pres r hr
  have hs18_ra : s18.reg 1#5 = ra0 := by dsimp only [s18]; rw [cpuStep_sd_reg, hs17_ra]
  have hs18_sp : s18.reg 2#5 = sp0 := by dsimp only [s18]; rw [cpuStep_sd_reg, hs17_sp]
  have hs18_out : ∀ p, ¬Within (storeAddr + 8) 8 p → ¬Within (storeAddr + 184) 32 p → s18.mem p = m p := fun p hn8 hn32 => by
    have hfit18 : (addr (storeAddr + 208)).toNat + 8 ≤ 2 ^ 64 := by
      have h1 : (storeAddr + 208) % 2 ^ 64 = storeAddr + 208 := Nat.mod_eq_of_lt (by unfold Fits at hStoreFit'; omega)
      rw [addr, BitVec.toNat_ofNat, h1]; unfold Fits at hStoreFit'; omega
    have hnw18 : ¬Within (addr (storeAddr + 208)).toNat 8 p := fun hw => hn32 (by
      unfold Within at hw ⊢
      have h1 : (storeAddr + 208) % 2 ^ 64 = storeAddr + 208 := Nat.mod_eq_of_lt (by unfold Fits at hStoreFit'; omega)
      rw [addr, BitVec.toNat_ofNat, h1] at hw; omega)
    dsimp only [s18]; rw [cpuStep_sd_mem, show (208#12 : BitVec 12).signExtend 64 = 208#64 from rfl, hs17_10, hadd_store 208 (by omega),
      show s17.reg 0#5 = 0#64 from rfl, store64Mem_write_outside s17.mem (addr (storeAddr + 208)) 0#64 p hfit18 hnw18]
    exact hs17_out p hn8 hn32
  have hs18_zero32 : ∀ i < 32, s18.mem (addr (storeAddr + 184 + i)) = 0#8 := fun i hi => by
    have hq : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ (24 ≤ i ∧ i < 32) := by omega
    have hnw_off : ∀ off, (off = 192 ∨ off = 200 ∨ off = 208) →
        ((off = 192 → ¬(8 ≤ i ∧ i < 16)) ∧ (off = 200 → ¬(16 ≤ i ∧ i < 24)) ∧ (off = 208 → ¬(24 ≤ i ∧ i < 32))) →
        ¬Within (addr (storeAddr + off)).toNat 8 (addr (storeAddr + 184 + i)) := fun off hoff hni hw => by
      unfold Within at hw
      have h1 : (storeAddr + off) % 2 ^ 64 = storeAddr + off := Nat.mod_eq_of_lt (by unfold Fits at hStoreFit'; rcases hoff with rfl | rfl | rfl <;> omega)
      have h2 : (storeAddr + 184 + i) % 2 ^ 64 = storeAddr + 184 + i := Nat.mod_eq_of_lt (by unfold Fits at hStoreFit'; omega)
      rw [addr, BitVec.toNat_ofNat, h1, addr, BitVec.toNat_ofNat, h2] at hw
      rcases hoff with rfl | rfl | rfl <;> omega
    have hfit_off : ∀ off, (off = 192 ∨ off = 200 ∨ off = 208) → (addr (storeAddr + off)).toNat + 8 ≤ 2 ^ 64 := fun off hoff => by
      have h1 : (storeAddr + off) % 2 ^ 64 = storeAddr + off := Nat.mod_eq_of_lt (by unfold Fits at hStoreFit'; rcases hoff with rfl | rfl | rfl <;> omega)
      rw [addr, BitVec.toNat_ofNat, h1]; unfold Fits at hStoreFit'; rcases hoff with rfl | rfl | rfl <;> omega
    rcases hq with h | h | h | h
    · dsimp only [s18]; rw [cpuStep_sd_mem, show (208#12 : BitVec 12).signExtend 64 = 208#64 from rfl, hs17_10, hadd_store 208 (by omega), show s17.reg 0#5 = 0#64 from rfl,
        store64Mem_write_outside _ _ _ _ (hfit_off 208 (Or.inr (Or.inr rfl))) (hnw_off 208 (Or.inr (Or.inr rfl)) ⟨fun _ => by omega, fun _ => by omega, fun _ => by omega⟩)]
      dsimp only [s17]; rw [cpuStep_sd_mem, show (200#12 : BitVec 12).signExtend 64 = 200#64 from rfl, hs16_10, hadd_store 200 (by omega), show s16.reg 0#5 = 0#64 from rfl,
        store64Mem_write_outside _ _ _ _ (hfit_off 200 (Or.inr (Or.inl rfl))) (hnw_off 200 (Or.inr (Or.inl rfl)) ⟨fun _ => by omega, fun _ => by omega, fun _ => by omega⟩)]
      dsimp only [s16]; rw [cpuStep_sd_mem, show (192#12 : BitVec 12).signExtend 64 = 192#64 from rfl, hs15_10, hadd_store 192 (by omega), show s15.reg 0#5 = 0#64 from rfl,
        store64Mem_write_outside _ _ _ _ (hfit_off 192 (Or.inl rfl)) (hnw_off 192 (Or.inl rfl) ⟨fun _ => by omega, fun _ => by omega, fun _ => by omega⟩)]
      dsimp only [s15]; rw [cpuStep_sd_mem, show (184#12 : BitVec 12).signExtend 64 = 184#64 from rfl, hs14_10, hadd_store 184 (by omega), show s14.reg 0#5 = 0#64 from rfl, hs14_mem, ← addr_add_nat (storeAddr + 184) i (by unfold Fits at hStoreFit'; omega)]
      rw [store64Mem_write_eq _ _ _ i h]; simp
    · dsimp only [s18]; rw [cpuStep_sd_mem, show (208#12 : BitVec 12).signExtend 64 = 208#64 from rfl, hs17_10, hadd_store 208 (by omega), show s17.reg 0#5 = 0#64 from rfl,
        store64Mem_write_outside _ _ _ _ (hfit_off 208 (Or.inr (Or.inr rfl))) (hnw_off 208 (Or.inr (Or.inr rfl)) ⟨fun _ => by omega, fun _ => by omega, fun _ => by omega⟩)]
      dsimp only [s17]; rw [cpuStep_sd_mem, show (200#12 : BitVec 12).signExtend 64 = 200#64 from rfl, hs16_10, hadd_store 200 (by omega), show s16.reg 0#5 = 0#64 from rfl,
        store64Mem_write_outside _ _ _ _ (hfit_off 200 (Or.inr (Or.inl rfl))) (hnw_off 200 (Or.inr (Or.inl rfl)) ⟨fun _ => by omega, fun _ => by omega, fun _ => by omega⟩)]
      dsimp only [s16]; rw [cpuStep_sd_mem, show (192#12 : BitVec 12).signExtend 64 = 192#64 from rfl, hs15_10, hadd_store 192 (by omega), show s15.reg 0#5 = 0#64 from rfl, show storeAddr + 184 + i = storeAddr + 192 + (i - 8) by omega,
        ← addr_add_nat (storeAddr + 192) (i - 8) (by unfold Fits at hStoreFit'; omega)]
      rw [store64Mem_write_eq _ _ _ (i - 8) (by omega)]; simp
    · dsimp only [s18]; rw [cpuStep_sd_mem, show (208#12 : BitVec 12).signExtend 64 = 208#64 from rfl, hs17_10, hadd_store 208 (by omega), show s17.reg 0#5 = 0#64 from rfl,
        store64Mem_write_outside _ _ _ _ (hfit_off 208 (Or.inr (Or.inr rfl))) (hnw_off 208 (Or.inr (Or.inr rfl)) ⟨fun _ => by omega, fun _ => by omega, fun _ => by omega⟩)]
      dsimp only [s17]; rw [cpuStep_sd_mem, show (200#12 : BitVec 12).signExtend 64 = 200#64 from rfl, hs16_10, hadd_store 200 (by omega), show s16.reg 0#5 = 0#64 from rfl, show storeAddr + 184 + i = storeAddr + 200 + (i - 16) by omega,
        ← addr_add_nat (storeAddr + 200) (i - 16) (by unfold Fits at hStoreFit'; omega)]
      rw [store64Mem_write_eq _ _ _ (i - 16) (by omega)]; simp
    · dsimp only [s18]; rw [cpuStep_sd_mem, show (208#12 : BitVec 12).signExtend 64 = 208#64 from rfl, hs17_10, hadd_store 208 (by omega), show s17.reg 0#5 = 0#64 from rfl, show storeAddr + 184 + i = storeAddr + 208 + (i - 24) by omega,
        ← addr_add_nat (storeAddr + 208) (i - 24) (by unfold Fits at hStoreFit'; omega)]
      rw [store64Mem_write_eq _ _ _ (i - 24) (by omega)]; simp
  have hs18_t : read64Mem s18.mem (addr (storeAddr + 8)) = addr timeMs := by
    have heq8 : ∀ j < 8, s18.mem (addr (storeAddr + 8) + BitVec.ofNat 64 j) =
        s7.mem (addr (storeAddr + 8) + BitVec.ofNat 64 j) := fun j hj => by
      have hdisj : ∀ off, (off = 184 ∨ off = 192 ∨ off = 200 ∨ off = 208) →
          ¬Within (storeAddr + off) 8 (addr (storeAddr + 8) + BitVec.ofNat 64 j) := fun off hoff hw => by
        unfold Within at hw
        rw [addr_add_nat (storeAddr + 8) j (by unfold Fits at hStoreFit'; omega),
          addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hStoreFit'; omega)] at hw
        rcases hoff with rfl | rfl | rfl | rfl <;> omega
      dsimp only [s18]; rw [cpuStep_sd_mem, show (208#12 : BitVec 12).signExtend 64 = 208#64 from rfl, hs17_10, hadd_store 208 (by omega), show s17.reg 0#5 = 0#64 from rfl, store64Mem_write_outside _ _ _ _ (by rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hStoreFit'; omega)]; unfold Fits at hStoreFit'; omega) (by rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hStoreFit'; omega)]; exact hdisj 208 (Or.inr (Or.inr (Or.inr rfl))))]
      dsimp only [s17]; rw [cpuStep_sd_mem, show (200#12 : BitVec 12).signExtend 64 = 200#64 from rfl, hs16_10, hadd_store 200 (by omega), show s16.reg 0#5 = 0#64 from rfl, store64Mem_write_outside _ _ _ _ (by rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hStoreFit'; omega)]; unfold Fits at hStoreFit'; omega) (by rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hStoreFit'; omega)]; exact hdisj 200 (Or.inr (Or.inr (Or.inl rfl))))]
      dsimp only [s16]; rw [cpuStep_sd_mem, show (192#12 : BitVec 12).signExtend 64 = 192#64 from rfl, hs15_10, hadd_store 192 (by omega), show s15.reg 0#5 = 0#64 from rfl, store64Mem_write_outside _ _ _ _ (by rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hStoreFit'; omega)]; unfold Fits at hStoreFit'; omega) (by rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hStoreFit'; omega)]; exact hdisj 192 (Or.inr (Or.inl rfl)))]
      dsimp only [s15]; rw [cpuStep_sd_mem, show (184#12 : BitVec 12).signExtend 64 = 184#64 from rfl, hs14_10, hadd_store 184 (by omega), show s14.reg 0#5 = 0#64 from rfl, store64Mem_write_outside _ _ _ _ (by rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hStoreFit'; omega)]; unfold Fits at hStoreFit'; omega) (by rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hStoreFit'; omega)]; exact hdisj 184 (Or.inl rfl))]
      exact hs14_mem ▸ rfl
    have hread7 : read64Mem s18.mem (addr (storeAddr + 8)) = read64Mem s7.mem (addr (storeAddr + 8)) := by
      simp only [read64Mem, heq8 7 (by omega), heq8 6 (by omega), heq8 5 (by omega), heq8 4 (by omega),
        heq8 3 (by omega), heq8 2 (by omega), heq8 1 (by omega), by simpa [BitVec.add_zero] using heq8 0 (by omega)]
    rw [hread7, hs7_mem_def]
    exact read64Mem_store64Mem_eq m (storeAddr + 8) (addr timeMs) (by unfold Fits at hStoreFit' ⊢; omega)
  have hda14 : dataAccessesAt s14 (iSd 184#12 0#5 10#5) = [⟨true, addr (storeAddr + 184), 8⟩] := by
    simp [dataAccessesAt, hs14_10, hadd_store 184 (by omega)]
  have hda15 : dataAccessesAt s15 (iSd 192#12 0#5 10#5) = [⟨true, addr (storeAddr + 192), 8⟩] := by
    simp [dataAccessesAt, hs15_10, hadd_store 192 (by omega)]
  have hda16 : dataAccessesAt s16 (iSd 200#12 0#5 10#5) = [⟨true, addr (storeAddr + 200), 8⟩] := by
    simp [dataAccessesAt, hs16_10, hadd_store 200 (by omega)]
  have hda17 : dataAccessesAt s17 (iSd 208#12 0#5 10#5) = [⟨true, addr (storeAddr + 208), 8⟩] := by
    simp [dataAccessesAt, hs17_10, hadd_store 208 (by omega)]
  refine ⟨m18, s18, hb18, hag18, hs18_pc, hs18_13, hs18_10, hs18_pres, hs18_ra, hs18_sp,
    hs18_out, hs18_zero32, hs18_t, fun htail => ?_⟩
  have w14 := sailWalk_prepend rfl rfl hm15 (rfl : s15 = _) hag15
    (sailWalk_prepend rfl rfl hm16 (rfl : s16 = _) hag16
      (sailWalk_prepend rfl rfl hm17 (rfl : s17 = _) hag17
        (sailWalk_prepend rfl rfl hm18 (rfl : s18 = _) hag18 htail)))
  simpa only [List.cons_append, List.nil_append, hs15_pc, hs16_pc, hs17_pc,
    hs15_sp, hs16_sp, hs17_sp, hda14, hda15, hda16, hda17] using w14

private theorem eval_branch2b_no_epoch (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (imm11 : BitVec 11)
    (hadm : Admissible (argsList a) (spec.stackBound .riscv64 m a)
      (spec.readable m a) (spec.writable m a) e m)
    (hTimeLt : a.timeMs < 2 ^ 64) (hStoreFit' : Fits a.store 2224)
    (hWin0 : RAMWindow e.base fetchTextBytes) (hBa0 : e.base.toNat % 4 = 0)
    (hImgRead0 : ∀ q, Within e.base.toNat fetchTextBytes q → e.canRead q 1 = true)
    (hprev_lt : ¬(storeTimeMs m a < genesisTimeMs m a))
    (hnew : prevSlot m a < currSlot m a)
    (hmod0 : ¬(currSlot m a % slotsPerEpoch a.preset = 0))
    (refS : EthLib.Consensus.Store (toEthLibPreset a.preset) EthLib.Base.Fork.phase0)
    (hRefOk : OnTickPerSlot.ref m a = Except.ok refS)
    (hRefT : refS.timeMs = UInt64.ofNat a.timeMs)
    (hRefP : refS.proposerBoostRoot =
      if prevSlot m a < currSlot m a then Vector.replicate 32 0
      else rootAt m (a.store + STORE_PROPOSER_BOOST_ROOT_OFFSET))
    (hRefJ : refS.justifiedCheckpoint =
      if prevSlot m a < currSlot m a ∧ currSlot m a % slotsPerEpoch a.preset = 0 then
        if u64At m (a.store + STORE_JUSTIFIED_CHECKPOINT_OFFSET) <
            u64At m (a.store + STORE_UNREALIZED_JUSTIFIED_CHECKPOINT_OFFSET) then
          UpdateCheckpoints.checkpointAt m (a.store + STORE_UNREALIZED_JUSTIFIED_CHECKPOINT_OFFSET)
        else UpdateCheckpoints.checkpointAt m (a.store + STORE_JUSTIFIED_CHECKPOINT_OFFSET)
      else UpdateCheckpoints.checkpointAt m (a.store + STORE_JUSTIFIED_CHECKPOINT_OFFSET))
    (hRefF : refS.finalizedCheckpoint =
      if prevSlot m a < currSlot m a ∧ currSlot m a % slotsPerEpoch a.preset = 0 then
        if u64At m (a.store + STORE_FINALIZED_CHECKPOINT_OFFSET) <
            u64At m (a.store + STORE_UNREALIZED_FINALIZED_CHECKPOINT_OFFSET) then
          UpdateCheckpoints.checkpointAt m (a.store + STORE_UNREALIZED_FINALIZED_CHECKPOINT_OFFSET)
        else UpdateCheckpoints.checkpointAt m (a.store + STORE_FINALIZED_CHECKPOINT_OFFSET)
      else UpdateCheckpoints.checkpointAt m (a.store + STORE_FINALIZED_CHECKPOINT_OFFSET))
    (m20 : SailMachine) (s18 s19 s20 : CPU)
    (hb20 : ScalarBoard m20) (hag20 : StateAgrees e.canRead m20 s20)
    (hs18_out : ∀ p, ¬Within (a.store + 8) 8 p → ¬Within (a.store + 184) 32 p → s18.mem p = m p)
    (hs18_zero32 : ∀ i < 32, s18.mem (addr (a.store + 184 + i)) = 0#8)
    (hs18_t : read64Mem s18.mem (addr (a.store + 8)) = addr a.timeMs)
    (hs_code_pbr : ∀ mem : Lantern.Reference.Memory,
      (∀ p, ¬Within (a.store + 8) 8 p → ¬Within (a.store + 184) 32 p → mem p = m p) →
      ∀ i < textBytes, mem (e.base + BitVec.ofNat 64 i) = linkedByte a.preset imm11 i)
    (hs19_mem : s19.mem = s18.mem) (hs19_pc : s19.pc = e.base + BitVec.ofNat 64 0x44)
    (hs19_ra : s19.reg 1#5 = e.cpu.reg 1#5) (hs19_sp : s19.reg 2#5 = e.cpu.reg 2#5)
    (hs19_pres : ∀ r ∈ lp64dPreservedRegs, s19.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r))
    (hs20_def : s20 = (if s19.reg 13#5 ≠ 0#64 then { s19 with pc := s19.pc + 12#64 } else cpuAdvance s19 2))
    (hnz : s19.reg 13#5 ≠ 0#64)
    (pre20 : List Event) (hpre20_len : pre20.length = 20)
    (hpre20_acc : pre20.flatMap Event.accesses =
      [⟨false, addr (a.store + 8), 8⟩, ⟨false, addr (a.store + 16), 8⟩,
       ⟨false, addr (a.store + 416), 8⟩, ⟨true, addr (a.store + 8), 8⟩,
       ⟨false, addr (a.store + 8), 8⟩, ⟨false, addr (a.store + 16), 8⟩,
       ⟨false, addr (a.store + 416), 8⟩, ⟨true, addr (a.store + 184), 8⟩,
       ⟨true, addr (a.store + 192), 8⟩, ⟨true, addr (a.store + 200), 8⟩,
       ⟨true, addr (a.store + 208), 8⟩])
    (hpre20_sp : ∀ ev ∈ pre20, ev.sp = e.cpu.reg 2#5 ∧ ev.target = none)
    (hpost_wrap : ∀ {mf sf evsTail}, SailWalk e.canRead m20 s20 mf sf evsTail →
      SailWalk e.canRead e.sail e.cpu mf sf (pre20 ++ evsTail)) :
    ∃ mf sf evs,
      SailWalk e.canRead e.sail e.cpu mf sf evs ∧
      spec.Guarantees .riscv64 stepBound (Contract.stack e) m a (project e sf evs) ∧
      Returned e ⟨mf, sf⟩ ∧
      evs.flatMap Event.accesses = expectedAccesses m a ∧
      evs.length = expectedSteps m a ∧
      (∀ ev ∈ evs, ev.sp = e.cpu.reg 2#5 ∧ ev.target = none) := by
  have hsf : STORE_FIXED = 2224 := by decide
  have hStoreFit'' : a.store + 2224 ≤ 2 ^ 64 := hStoreFit'
  have hs20_eq : s20 = { s19 with pc := s19.pc + 12#64 } := by rw [hs20_def]; split <;> first | rfl | contradiction
  have hs20_pc : s20.pc = e.base + BitVec.ofNat 64 0x50 := by
    rw [hs20_eq, hs19_pc, pc_adv]
  have hs20_mem : s20.mem = s18.mem := by rw [hs20_eq, cpu_with_pc_mem, hs19_mem]
  have hs20_ra : s20.reg 1#5 = e.cpu.reg 1#5 := by rw [hs20_eq, cpu_with_pc_reg, hs19_ra]
  have hs20_sp : s20.reg 2#5 = e.cpu.reg 2#5 := by rw [hs20_eq, cpu_with_pc_reg, hs19_sp]
  obtain ⟨m21, hm21, _, hag21⟩ := step_rvc_jr m20 s20 e.base hag20 hb20 hWin0 hBa0
    (fun i hi => by rw [hs20_mem]; exact hs_code_pbr s18.mem hs18_out i hi) hImgRead0
    0x50 (by decide) (by decide) (by decide) (rw_50 a.preset imm11) hs20_pc
    (by rw [hs20_ra]; exact hadm.raEven)
  let s21 := cpuStep s20 iJr
  have hs21_mem : s21.mem = s18.mem := hs20_mem
  have hwalk := hpost_wrap (SailWalk.done rfl hm21 rfl hag21)
  have hevs_acc : (pre20 ++ [({ pc := s20.pc, sp := s20.reg 2#5, accesses := dataAccessesAt s20 iJr, target := none } : Event)]).flatMap Event.accesses =
      [⟨false, addr (a.store + 8), 8⟩, ⟨false, addr (a.store + 16), 8⟩,
       ⟨false, addr (a.store + 416), 8⟩, ⟨true, addr (a.store + 8), 8⟩,
       ⟨false, addr (a.store + 8), 8⟩, ⟨false, addr (a.store + 16), 8⟩,
       ⟨false, addr (a.store + 416), 8⟩, ⟨true, addr (a.store + 184), 8⟩,
       ⟨true, addr (a.store + 192), 8⟩, ⟨true, addr (a.store + 200), 8⟩,
       ⟨true, addr (a.store + 208), 8⟩] := by
    rw [List.flatMap_append, hpre20_acc]
    simp only [List.flatMap_cons, List.flatMap_nil]
    rw [show dataAccessesAt s20 iJr = [] from rfl]; rfl
  refine ⟨m21, s21, _, hwalk, ?_, ?_, ?_, ?_, ?_⟩
  · refine
      { result := by
          dsimp only [spec, OnTickPerSlot.spec, OnTickPerSlot.result, project]; rw [hRefOk]
          have htu : HoldsU64 s21.mem (a.store + STORE_TIME_MS_OFFSET) refS.timeMs.toNat := by
            rw [hRefT, UInt64.toNat_ofNat_of_lt' hTimeLt]
            refine ⟨hTimeLt, ?_⟩
            rw [← Mem.read64Mem_eq_u64At s21.mem (a.store + STORE_TIME_MS_OFFSET)
              (by unfold Fits STORE_TIME_MS_OFFSET; unfold Fits at hStoreFit'; omega),
              hs21_mem, show a.store + STORE_TIME_MS_OFFSET = a.store + 8 from rfl,
              hs18_t, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hTimeLt]
          have hpr : HoldsRoot s21.mem (a.store + STORE_PROPOSER_BOOST_ROOT_OFFSET) refS.proposerBoostRoot := by
            rw [hRefP]; simp only [hnew, holdsRoot_zero_iff, ↓reduceIte]
            intro i hi; rw [hs21_mem]; exact hs18_zero32 i hi
          have hunch_cp : ∀ off, (off = 24 ∨ off = 64) → ∀ i < 40, s21.mem (addr (a.store + off + i)) = m (addr (a.store + off + i)) :=
            fun off hoff i hi => by
              rw [hs21_mem]; apply hs18_out <;> unfold Within <;>
                rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hStoreFit'; rcases hoff with rfl | rfl <;> omega)] <;>
                rcases hoff with rfl | rfl <;> omega
          refine ⟨htu, hpr, ?_, ?_⟩
          · rw [hRefJ, ite_eq_right (fun h => absurd h.2 hmod0), UpdateCheckpoints.holdsCheckpoint_checkpointAt_iff]
            exact hunch_cp 24 (Or.inl rfl)
          · rw [hRefF, ite_eq_right (fun h => absurd h.2 hmod0), UpdateCheckpoints.holdsCheckpoint_checkpointAt_iff]
            exact hunch_cp 64 (Or.inr rfl)
        writes := fun p hp => by
          dsimp only [project] at hp
          obtain ⟨da, hda, hdw, hpin⟩ := mem_dataBytes_exists _ _ _ _ hp
          rw [hevs_acc] at hda
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hda
          rcases hda with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            (dsimp only at hdw; try exact absurd hdw (by decide)) <;>
            simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hpin <;>
            rcases hpin with ⟨j, hj, rfl⟩ <;>
            left <;>
            first
            | (left; unfold Within;
                rw [addr_add_nat (a.store + 8) j (by unfold Fits at hStoreFit'; omega),
                  addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hStoreFit'; omega)];
                exact ⟨by unfold STORE_TIME_MS_OFFSET; omega, by unfold STORE_TIME_MS_OFFSET; omega⟩)
            | (right; right; unfold Within;
                rw [addr_add_nat (a.store + 184) j (by unfold Fits at hStoreFit'; omega),
                  addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hStoreFit'; omega)];
                unfold STORE_PROPOSER_BOOST_ROOT_OFFSET PROPOSER_BOOST_ROOT_BYTES; omega)
            | (right; right; unfold Within;
                rw [addr_add_nat (a.store + 192) j (by unfold Fits at hStoreFit'; omega),
                  addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hStoreFit'; omega)];
                unfold STORE_PROPOSER_BOOST_ROOT_OFFSET PROPOSER_BOOST_ROOT_BYTES; omega)
            | (right; right; unfold Within;
                rw [addr_add_nat (a.store + 200) j (by unfold Fits at hStoreFit'; omega),
                  addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hStoreFit'; omega)];
                unfold STORE_PROPOSER_BOOST_ROOT_OFFSET PROPOSER_BOOST_ROOT_BYTES; omega)
            | (right; right; unfold Within;
                rw [addr_add_nat (a.store + 208) j (by unfold Fits at hStoreFit'; omega),
                  addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hStoreFit'; omega)];
                unfold STORE_PROPOSER_BOOST_ROOT_OFFSET PROPOSER_BOOST_ROOT_BYTES; omega)
        reads := fun p hp => by
          dsimp only [project] at hp
          obtain ⟨da, hda, hdw, hpin⟩ := mem_dataBytes_exists _ _ _ _ hp
          rw [hevs_acc] at hda
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hda
          rcases hda with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            (dsimp only at hdw; try exact absurd hdw (by decide)) <;>
            simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hpin <;>
            rcases hpin with ⟨j, hj, rfl⟩ <;>
            left <;> change Within a.store STORE_FIXED _ <;> unfold Within <;>
            first
            | (rw [addr_add_nat (a.store + 8) j (by omega),
                addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hsf]; omega)
            | (rw [addr_add_nat (a.store + 16) j (by omega),
                addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hsf]; omega)
            | (rw [addr_add_nat (a.store + 416) j (by omega),
                addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hsf]; omega)
        unchanged := fun p hnw _ _ => by
          dsimp only [project]; rw [hs21_mem]; apply hs18_out
          · intro hw; exact hnw (Or.inl hw)
          · intro hw; exact hnw (Or.inr (Or.inr hw))
        rollback := fun _ p hp => False.elim hp
        noFailedEffects := fun _ => rfl
        calls := by
          dsimp only [project]
          rw [calls_eq_nil_of_all _ _ (fun ev hev => by
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
            rcases hev with hev | rfl
            · exact (hpre20_sp ev hev).2
            · rfl)]
          intro c hc; cases hc
        stack := by
          dsimp only [project]
          rw [stackUse_zero_of_all _ _ (fun ev hev => by
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
            rcases hev with hev | rfl
            · exact (hpre20_sp ev hev).1
            · exact hs20_sp)]
          simp [spec]
        steps := by
          dsimp only [project]
          simp only [List.length_append, List.length_cons, List.length_nil, hpre20_len]
          simp [stepBound]
        effects := rfl }
  · refine ⟨?_, fun r hr => ?_⟩
    · change (s20.reg 1#5 &&& ~~~(1 : Addr)) = e.cpu.reg 1#5
      rw [hs20_ra]; exact and_not_one_of_even hadm.raEven
    · change s20.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)
      rw [hs20_eq, cpu_with_pc_reg]; exact hs19_pres r hr
  · rw [hevs_acc]
    simp [expectedAccesses, hprev_lt, hnew, hmod0]
  · simp [expectedSteps, hprev_lt, hnew, hmod0, hpre20_len]
  · intro ev hev
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with hev | rfl
    · exact hpre20_sp ev hev
    · exact ⟨hs20_sp, rfl⟩

private theorem step20_22_uc {canRead : Addr → Nat → Bool}
    (baseAddr : Addr) (preset : Preset) (imm11 : BitVec 11)
    (storeAddr : Nat) (calleeBase ra0 sp0 : Addr) (regs0 : Nat → Addr)
    (m0 : Lantern.Reference.Memory) (m20 : SailMachine) (s18 s20 : CPU)
    (hb20 : ScalarBoard m20) (hag20 : StateAgrees canRead m20 s20)
    (hWin0 : RAMWindow baseAddr fetchTextBytes) (hBa0 : baseAddr.toNat % 4 = 0)
    (hImgRead0 : ∀ q, Within baseAddr.toNat fetchTextBytes q → canRead q 1 = true)
    (hRelocTarget : baseAddr + BitVec.ofNat 64 0x4e + (imm11 ++ 0#1).signExtend 64 = calleeBase)
    (hadd_store : ∀ off, off + 8 ≤ 2224 → addr storeAddr + BitVec.ofNat 64 off = addr (storeAddr + off))
    (hnr : ∀ off, (off = 0x02 ∨ off = 0x06 ∨ off = 0x0a ∨ off = 0x0e ∨ off = 0x12 ∨
      off = 0x1a ∨ off = 0x1e ∨ off = 0x22 ∨ off = 0x26 ∨ off = 0x2a ∨ off = 0x2e ∨
      off = 0x32 ∨ off = 0x36 ∨ off = 0x3a ∨ off = 0x3e ∨ off = 0x46 ∨ off = 0x4a) →
      isRVC ((linkedByte preset imm11 (off + 1)).append (linkedByte preset imm11 off)) = false)
    (hs18_out : ∀ p, ¬Within (storeAddr + 8) 8 p → ¬Within (storeAddr + 184) 32 p → s18.mem p = m0 p)
    (hs_code_pbr : ∀ mem : Lantern.Reference.Memory,
      (∀ p, ¬Within (storeAddr + 8) 8 p → ¬Within (storeAddr + 184) 32 p → mem p = m0 p) →
      ∀ i < textBytes, mem (baseAddr + BitVec.ofNat 64 i) = linkedByte preset imm11 i)
    (hs20_pc : s20.pc = baseAddr + BitVec.ofNat 64 0x46)
    (hs20_10 : s20.reg 10#5 = addr storeAddr)
    (hs20_mem : s20.mem = s18.mem)
    (hs20_pres : ∀ r ∈ lp64dPreservedRegs, s20.reg (BitVec.ofNat 5 r) = regs0 r)
    (hs20_ra : s20.reg 1#5 = ra0)
    (hs20_sp : s20.reg 2#5 = sp0) :
    ∃ m23 s23,
      ScalarBoard m23 ∧
      StateAgrees canRead m23 s23 ∧
      s23.pc = calleeBase ∧
      s23.reg 10#5 = addr storeAddr ∧
      s23.reg 11#5 = addr (storeAddr + 104) ∧
      s23.reg 12#5 = addr (storeAddr + 144) ∧
      s23.mem = s18.mem ∧
      (∀ r ∈ lp64dPreservedRegs, s23.reg (BitVec.ofNat 5 r) = regs0 r) ∧
      s23.reg 1#5 = ra0 ∧
      s23.reg 2#5 = sp0 ∧
      (∀ {mf sf evsC},
        ucWalk canRead m23 s23 mf sf evsC →
        SailWalk canRead m20 s20 mf sf
          ([⟨s20.pc, s20.reg 2#5, [], none⟩,
            ⟨baseAddr + BitVec.ofNat 64 0x4a, sp0, [], none⟩,
            ⟨baseAddr + BitVec.ofNat 64 0x4e, sp0, [], none⟩] ++ evsC)) := by
  -- Step 20: +0x46 addi a1, a0, 104
  obtain ⟨m21, hm21, hb21, hag21⟩ := step_base_addi m20 s20 baseAddr hag20 hb20 hWin0 hBa0
    (fun i hi => by rw [hs20_mem]; exact hs_code_pbr s18.mem hs18_out i hi) hImgRead0
    0x46 (by decide) (by decide) (by decide) 0x06850593#32 104#12 10#5 11#5
    (rw_46 preset imm11) (hnr 0x46 (by simp)) (dec_46 m20 hb20) hs20_pc
  let s21 := cpuStep s20 (iAddi 104#12 10#5 11#5)
  have hs21_def : s21 = cpuPut (cpuAdvance s20 4) 11#5 (s20.reg 10#5 + 104#64) := rfl
  have hs21_pc : s21.pc = baseAddr + BitVec.ofNat 64 0x4a := by rw [hs21_def]; simp [cpuPut, writeRegCpu, cpuAdvance, hs20_pc, pc_adv]
  have hs21_11 : s21.reg 11#5 = addr (storeAddr + 104) := by
    rw [hs21_def, cpuPut_reg_eq _ (by decide), hs20_10, hadd_store 104 (by omega)]
  have hs21_10 : s21.reg 10#5 = addr storeAddr := by rw [hs21_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs20_10]
  have hs21_mem : s21.mem = s18.mem := by rw [hs21_def, cpuPut_mem, cpuAdvance_mem, hs20_mem]
  have hs21_pres : ∀ r ∈ lp64dPreservedRegs, s21.reg (BitVec.ofNat 5 r) = regs0 r := fun r hr => by
    rw [hs21_def, cpuPut_reg_ne _ (lp64dPreserved_ne_0 hr) (by intro h; have ht := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at ht; simp only [lp64dPreservedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr; omega), cpuAdvance_reg]; exact hs20_pres r hr
  have hs21_ra : s21.reg 1#5 = ra0 := by rw [hs21_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs20_ra]
  have hs21_sp : s21.reg 2#5 = sp0 := by rw [hs21_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs20_sp]
  -- Step 21: +0x4a addi a2, a0, 144
  obtain ⟨m22, hm22, hb22, hag22⟩ := step_base_addi m21 s21 baseAddr hag21 hb21 hWin0 hBa0
    (fun i hi => by rw [hs21_mem]; exact hs_code_pbr s18.mem hs18_out i hi) hImgRead0
    0x4a (by decide) (by decide) (by decide) 0x09050613#32 144#12 10#5 12#5
    (rw_4a preset imm11) (hnr 0x4a (by simp)) (dec_4a m21 hb21) hs21_pc
  let s22 := cpuStep s21 (iAddi 144#12 10#5 12#5)
  have hs22_def : s22 = cpuPut (cpuAdvance s21 4) 12#5 (s21.reg 10#5 + 144#64) := rfl
  have hs22_pc : s22.pc = baseAddr + BitVec.ofNat 64 0x4e := by rw [hs22_def]; simp [cpuPut, writeRegCpu, cpuAdvance, hs21_pc, pc_adv]
  have hs22_12 : s22.reg 12#5 = addr (storeAddr + 144) := by
    rw [hs22_def, cpuPut_reg_eq _ (by decide), hs21_10, hadd_store 144 (by omega)]
  have hs22_11 : s22.reg 11#5 = addr (storeAddr + 104) := by rw [hs22_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs21_11]
  have hs22_10 : s22.reg 10#5 = addr storeAddr := by rw [hs22_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs21_10]
  have hs22_mem : s22.mem = s18.mem := by rw [hs22_def, cpuPut_mem, cpuAdvance_mem, hs21_mem]
  have hs22_pres : ∀ r ∈ lp64dPreservedRegs, s22.reg (BitVec.ofNat 5 r) = regs0 r := fun r hr => by
    rw [hs22_def, cpuPut_reg_ne _ (lp64dPreserved_ne_0 hr) (by intro h; have ht := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at ht; simp only [lp64dPreservedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr; omega), cpuAdvance_reg]; exact hs21_pres r hr
  have hs22_ra : s22.reg 1#5 = ra0 := by rw [hs22_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs21_ra]
  have hs22_sp : s22.reg 2#5 = sp0 := by rw [hs22_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs21_sp]
  -- Step 22: +0x4e c.j imm11 (-> calleeBase)
  obtain ⟨m23, hm23, hb23, hag23⟩ := step_rvc_cj m22 s22 baseAddr hag22 hb22 hWin0 hBa0
    (fun i hi => by rw [hs22_mem]; exact hs_code_pbr s18.mem hs18_out i hi) hImgRead0
    0x4e (by decide) (by decide) (by decide) imm11 (linkedByte_cj_half preset imm11) hs22_pc
  let s23 := cpuStep s22 (.Make_instruction_C (.C_J imm11))
  have hs23_def : s23 = { s22 with pc := s22.pc + (imm11 ++ 0#1).signExtend 64 } := rfl
  have hs23_pc : s23.pc = calleeBase := by rw [hs23_def, hs22_pc]; exact hRelocTarget
  have hs23_10 : s23.reg 10#5 = addr storeAddr := by rw [hs23_def, cpu_with_pc_reg, hs22_10]
  have hs23_11 : s23.reg 11#5 = addr (storeAddr + 104) := by rw [hs23_def, cpu_with_pc_reg, hs22_11]
  have hs23_12 : s23.reg 12#5 = addr (storeAddr + 144) := by rw [hs23_def, cpu_with_pc_reg, hs22_12]
  have hs23_mem : s23.mem = s18.mem := by rw [hs23_def, cpu_with_pc_mem, hs22_mem]
  have hs23_pres : ∀ r ∈ lp64dPreservedRegs, s23.reg (BitVec.ofNat 5 r) = regs0 r := fun r hr => by
    rw [hs23_def, cpu_with_pc_reg]; exact hs22_pres r hr
  have hs23_ra : s23.reg 1#5 = ra0 := by rw [hs23_def, cpu_with_pc_reg, hs22_ra]
  have hs23_sp : s23.reg 2#5 = sp0 := by rw [hs23_def, cpu_with_pc_reg, hs22_sp]
  have hda20 : dataAccessesAt s20 (iAddi 104#12 10#5 11#5) = [] := rfl
  have hda21 : dataAccessesAt s21 (iAddi 144#12 10#5 12#5) = [] := rfl
  have hda22 : dataAccessesAt s22 (.Make_instruction_C (.C_J imm11)) = [] := rfl
  refine ⟨m23, s23, hb23, hag23, hs23_pc, hs23_10, hs23_11, hs23_12, hs23_mem, hs23_pres, hs23_ra, hs23_sp, fun htail => ?_⟩
  have w20 := sailWalk_prepend rfl rfl hm21 (rfl : s21 = _) hag21
    (sailWalk_prepend rfl rfl hm22 (rfl : s22 = _) hag22
      (SailWalk.tail rfl hm23 (rfl : s23 = _) hag23 htail))
  simpa only [List.cons_append, List.nil_append, hs21_pc, hs22_pc, hs21_sp, hs22_sp, hda20, hda21, hda22] using w20

private theorem epoch_writes_ok (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hStoreFit' : Fits a.store 2224)
    (evs : List Event) (mem23 : Lantern.Reference.Memory)
    (hevs : evs.flatMap Event.accesses =
      [⟨false, addr (a.store + 8), 8⟩, ⟨false, addr (a.store + 16), 8⟩,
       ⟨false, addr (a.store + 416), 8⟩, ⟨true, addr (a.store + 8), 8⟩,
       ⟨false, addr (a.store + 8), 8⟩, ⟨false, addr (a.store + 16), 8⟩,
       ⟨false, addr (a.store + 416), 8⟩, ⟨true, addr (a.store + 184), 8⟩,
       ⟨true, addr (a.store + 192), 8⟩, ⟨true, addr (a.store + 200), 8⟩,
       ⟨true, addr (a.store + 208), 8⟩] ++ expectedUCAccesses mem23 a.store)
    (sf : CPU) :
    ∀ p ∈ (project e sf evs).writes, spec.writable m a p ∨ spec.resourceFootprint m a p := fun p hp => Or.inl (by
  dsimp only [project, dataBytes] at hp
  rw [hevs] at hp
  have hmem_p := (List.mem_filter.mp hp).1
  simp only [List.mem_flatMap, List.mem_filter, beq_iff_eq] at hmem_p
  rcases hmem_p with ⟨da, ⟨hda_mem, hdw⟩, hpin⟩
  have hda_sub : da ∈ [⟨false, addr (a.store + 8), 8⟩, ⟨false, addr (a.store + 16), 8⟩,
      ⟨false, addr (a.store + 416), 8⟩, ⟨true, addr (a.store + 8), 8⟩,
      ⟨false, addr (a.store + 8), 8⟩, ⟨false, addr (a.store + 16), 8⟩,
      ⟨false, addr (a.store + 416), 8⟩, ⟨true, addr (a.store + 184), 8⟩,
      ⟨true, addr (a.store + 192), 8⟩, ⟨true, addr (a.store + 200), 8⟩,
      ⟨true, addr (a.store + 208), 8⟩] ∨
      da ∈ expectedUCAccesses mem23 a.store :=
    List.mem_append.mp hda_mem
  rcases hda_sub with hda_pre | hda_uc
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hda_pre
    rcases hda_pre with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (dsimp only at hdw; try exact absurd hdw (by decide)) <;>
      simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hpin <;>
      rcases hpin with ⟨j, hj, rfl⟩ <;>
      first
      | (left; unfold Within;
          rw [addr_add_nat _ j (by unfold Fits at hStoreFit'; omega),
            addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hStoreFit'; omega)];
          unfold STORE_TIME_MS_OFFSET; omega)
      | (right; right; unfold Within;
          rw [addr_add_nat _ j (by unfold Fits at hStoreFit'; omega),
            addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hStoreFit'; omega)];
          unfold STORE_PROPOSER_BOOST_ROOT_OFFSET PROPOSER_BOOST_ROOT_BYTES; omega)
  · dsimp only [expectedUCAccesses] at hda_uc
    rw [List.mem_append] at hda_uc
    rcases hda_uc with hda_j | hda_f
    · split at hda_j <;>
        (simp only [List.mem_cons, List.not_mem_nil, or_false] at hda_j;
         rcases hda_j with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
           (dsimp only at hdw; try exact absurd hdw (by decide)) <;>
           simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hpin <;>
           rcases hpin with ⟨j, hj, rfl⟩ <;>
           right <;> left <;>
           (unfold Within; rw [addr_add_nat _ j (by unfold Fits at hStoreFit'; omega),
             addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hStoreFit'; omega)];
            unfold STORE_JUSTIFIED_CHECKPOINT_OFFSET UpdateCheckpoints.STORE_JUSTIFIED_CHECKPOINT_OFFSET CHECKPOINT_BYTES UpdateCheckpoints.CHECKPOINT_BYTES; omega))
    · split at hda_f <;>
        (simp only [List.mem_cons, List.not_mem_nil, or_false] at hda_f;
         rcases hda_f with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
           (dsimp only at hdw; try exact absurd hdw (by decide)) <;>
           simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hpin <;>
           rcases hpin with ⟨j, hj, rfl⟩ <;>
           right <;> left <;>
           (unfold Within; rw [addr_add_nat _ j (by unfold Fits at hStoreFit'; omega),
             addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hStoreFit'; omega)];
            unfold STORE_JUSTIFIED_CHECKPOINT_OFFSET UpdateCheckpoints.STORE_JUSTIFIED_CHECKPOINT_OFFSET CHECKPOINT_BYTES UpdateCheckpoints.CHECKPOINT_BYTES; omega)))

private theorem epoch_reads_ok (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hStoreFit' : Fits a.store 2224)
    (evs : List Event) (mem23 : Lantern.Reference.Memory)
    (hevs : evs.flatMap Event.accesses =
      [⟨false, addr (a.store + 8), 8⟩, ⟨false, addr (a.store + 16), 8⟩,
       ⟨false, addr (a.store + 416), 8⟩, ⟨true, addr (a.store + 8), 8⟩,
       ⟨false, addr (a.store + 8), 8⟩, ⟨false, addr (a.store + 16), 8⟩,
       ⟨false, addr (a.store + 416), 8⟩, ⟨true, addr (a.store + 184), 8⟩,
       ⟨true, addr (a.store + 192), 8⟩, ⟨true, addr (a.store + 200), 8⟩,
       ⟨true, addr (a.store + 208), 8⟩] ++ expectedUCAccesses mem23 a.store)
    (sf : CPU) :
    ∀ p ∈ (project e sf evs).reads, spec.readable m a p ∨ spec.writable m a p ∨ spec.resourceFootprint m a p := fun p hp => Or.inl (by
  dsimp only [project, dataBytes] at hp
  rw [hevs] at hp
  have hmem_p := (List.mem_filter.mp hp).1
  simp only [List.mem_flatMap, List.mem_filter, beq_iff_eq] at hmem_p
  rcases hmem_p with ⟨da, ⟨hda_mem, hdw⟩, hpin⟩
  have hda_sub : da ∈ [⟨false, addr (a.store + 8), 8⟩, ⟨false, addr (a.store + 16), 8⟩,
      ⟨false, addr (a.store + 416), 8⟩, ⟨true, addr (a.store + 8), 8⟩,
      ⟨false, addr (a.store + 8), 8⟩, ⟨false, addr (a.store + 16), 8⟩,
      ⟨false, addr (a.store + 416), 8⟩, ⟨true, addr (a.store + 184), 8⟩,
      ⟨true, addr (a.store + 192), 8⟩, ⟨true, addr (a.store + 200), 8⟩,
      ⟨true, addr (a.store + 208), 8⟩] ∨
      da ∈ expectedUCAccesses mem23 a.store :=
    List.mem_append.mp hda_mem
  rcases hda_sub with hda_pre | hda_uc
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hda_pre
    rcases hda_pre with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hpin <;>
      rcases hpin with ⟨j, hj, rfl⟩ <;>
      change Within a.store STORE_FIXED _ <;> unfold Within <;> rw [show STORE_FIXED = 2224 from by decide] <;>
      rw [addr_add_nat _ j (by unfold Fits at hStoreFit'; omega),
        addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hStoreFit'; omega)] <;>
      omega
  · dsimp only [expectedUCAccesses] at hda_uc
    rw [List.mem_append] at hda_uc
    rcases hda_uc with hda_j | hda_f
    · split at hda_j <;>
        (simp only [List.mem_cons, List.not_mem_nil, or_false] at hda_j;
         rcases hda_j with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
           simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hpin <;>
           rcases hpin with ⟨j, hj, rfl⟩ <;>
           change Within a.store STORE_FIXED _ <;> unfold Within <;> rw [show STORE_FIXED = 2224 from by decide] <;>
           rw [addr_add_nat _ j (by unfold Fits at hStoreFit'; omega),
             addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hStoreFit'; omega)] <;>
           omega)
    · split at hda_f <;>
        (simp only [List.mem_cons, List.not_mem_nil, or_false] at hda_f;
         rcases hda_f with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
           simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hpin <;>
           rcases hpin with ⟨j, hj, rfl⟩ <;>
           change Within a.store STORE_FIXED _ <;> unfold Within <;> rw [show STORE_FIXED = 2224 from by decide] <;>
           rw [addr_add_nat _ j (by unfold Fits at hStoreFit'; omega),
             addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hStoreFit'; omega)] <;>
           omega))

private theorem checkpointAt_congr_mem (m1 m2 : Lantern.Reference.Memory) (p : Nat)
    (h : ∀ j < 40, m1 (addr (p + j)) = m2 (addr (p + j))) :
    UpdateCheckpoints.checkpointAt m1 p = UpdateCheckpoints.checkpointAt m2 p := by
  have he : u64At m1 p = u64At m2 p := u64At_congr_mem m1 m2 p (fun j hj => h j (by omega))
  have hr : (Vector.ofFn fun i : Fin 32 => byteAt m1 (p + UpdateCheckpoints.CHECKPOINT_ROOT_OFFSET + i.val)) =
      (Vector.ofFn fun i : Fin 32 => byteAt m2 (p + UpdateCheckpoints.CHECKPOINT_ROOT_OFFSET + i.val)) := by
    refine congrArg Vector.ofFn (funext fun i => ?_)
    dsimp only [byteAt, UpdateCheckpoints.CHECKPOINT_ROOT_OFFSET]
    exact UInt8.eq_of_toBitVec_eq (by rw [Nat.add_assoc]; exact h (8 + i.val) (by omega))
  dsimp only [UpdateCheckpoints.checkpointAt, UpdateCheckpoints.CHECKPOINT_EPOCH_OFFSET]
  rw [Nat.add_zero, he, hr]

private theorem eval_branch2b_epoch_uc (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (calleeBase : Addr) (hCWin : RAMWindow calleeBase ucFetchTextBytes) (hCAlign : calleeBase.toNat % 4 = 0)
    (hCProps : ∀ q, Within calleeBase.toNat ucFetchTextBytes q →
      e.canRead q 1 = true ∧ ¬stack e q ∧ ¬image e q ∧ ¬e.canWrite q 1 = true)
    (hCBytes : ∀ i < ucTextBytes, e.cpu.mem (calleeBase + BitVec.ofNat 64 i) = ucLinkedByte i)
    (hCR : ∀ q, e.canRead q 1 = true → RAMWindow q 1)
    (hadm : Admissible (argsList a) (spec.stackBound .riscv64 m a)
      (spec.readable m a) (spec.writable m a) e m)
    (hStoreAl : a.store % 8 = 0) (hStoreFit : Fits a.store STORE_FIXED) (hStoreFit' : Fits a.store 2224)
    (hMem0 : ∀ p, e.cpu.mem p = m p)
    (m23 : SailMachine) (s18 s23 : CPU)
    (hb23 : ScalarBoard m23) (hag23 : StateAgrees e.canRead m23 s23)
    (hs18_out : ∀ p, ¬Within (a.store + 8) 8 p → ¬Within (a.store + 184) 32 p → s18.mem p = m p)
    (hs23_pc : s23.pc = calleeBase) (hs23_10 : s23.reg 10#5 = addr a.store)
    (hs23_11 : s23.reg 11#5 = addr (a.store + 104)) (hs23_12 : s23.reg 12#5 = addr (a.store + 144))
    (hs23_mem : s23.mem = s18.mem)
    (hs23_ra : s23.reg 1#5 = e.cpu.reg 1#5) (hs23_sp : s23.reg 2#5 = e.cpu.reg 2#5) :
    ∃ (fc : Lantern.RISCV64.lantern_update_checkpoints.machine.Final) (evsC : List Event),
      ucWalk e.canRead m23 s23 fc.sail fc.cpu evsC ∧
      (UpdateCheckpoints.HoldsCheckpoint fc.cpu.mem (a.store + 24)
        (if u64At s23.mem (a.store + 24) < u64At s23.mem (a.store + 104) then
          UpdateCheckpoints.checkpointAt s23.mem (a.store + 104)
         else UpdateCheckpoints.checkpointAt s23.mem (a.store + 24)) ∧
       UpdateCheckpoints.HoldsCheckpoint fc.cpu.mem (a.store + 64)
        (if u64At s23.mem (a.store + 64) < u64At s23.mem (a.store + 144) then
          UpdateCheckpoints.checkpointAt s23.mem (a.store + 144)
         else UpdateCheckpoints.checkpointAt s23.mem (a.store + 64))) ∧
      (∀ p, ¬Within (a.store + 24) 80 p → fc.cpu.mem p = s23.mem p) ∧
      (fc.cpu.pc = s23.reg 1 ∧
        ∀ r ∈ lp64dPreservedRegs, fc.cpu.reg (BitVec.ofNat 5 r) = s23.reg (BitVec.ofNat 5 r)) ∧
      evsC.flatMap Event.accesses = expectedUCAccesses s23.mem a.store ∧
      evsC.length = expectedUCSteps s23.mem a.store ∧
      (∀ ev ∈ evsC, ev.sp = s23.reg 2#5 ∧ ev.target = none) := by
  have hsf : STORE_FIXED = 2224 := by decide
  have hStoreFit'' : a.store + 2224 ≤ 2 ^ 64 := hStoreFit'
  have huc_tb_le : ucTextBytes ≤ ucFetchTextBytes := by decide
  have huc_ftb_lt : ucFetchTextBytes < 2 ^ 64 := by decide
  have hCallee_not_w : ∀ q, Within calleeBase.toNat ucFetchTextBytes q → ¬spec.writable m a q := by
    intro q hq hw
    exact (hCProps q hq).2.2.2 (hadm.writePerm q hw).2
  have hCallee_mem : ∀ i < ucTextBytes, s23.mem (calleeBase + BitVec.ofNat 64 i) = ucLinkedByte i := fun i hi => by
    have hq : Within calleeBase.toNat ucFetchTextBytes (calleeBase + BitVec.ofNat 64 i) := by
      unfold Within
      have hnw : calleeBase.toNat + ucFetchTextBytes ≤ 2 ^ 64 := hCWin.noWrap
      have hlt : i < ucFetchTextBytes := by omega
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : calleeBase.toNat + i < 2 ^ 64)]; omega
    have hnw' := hCallee_not_w _ hq
    rw [hs23_mem, hs18_out _ (fun hw => hnw' (Or.inl hw)) (fun hw => hnw' (Or.inr (Or.inr hw))), ← hMem0]
    exact hCBytes i hi
  have hCallee_not24 : ∀ i < ucTextBytes, ¬Within (a.store + 24) 80 (calleeBase + BitVec.ofNat 64 i) := by
    intro i hi hw
    have hq : Within calleeBase.toNat ucFetchTextBytes (calleeBase + BitVec.ofNat 64 i) := by
      unfold Within
      have hnw : calleeBase.toNat + ucFetchTextBytes ≤ 2 ^ 64 := hCWin.noWrap
      have hlt : i < ucFetchTextBytes := by omega
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : calleeBase.toNat + i < 2 ^ 64)]; omega
    exact hCallee_not_w _ hq (Or.inr (Or.inl hw))
  let cArgs : UpdateCheckpoints.Args := ⟨a.store, a.store + 104, a.store + 144⟩
  let eC : Env :=
    { sail := m23
      cpu := s23
      base := calleeBase
      textBytes := ucTextBytes
      entryOffset := 0
      bound := 0
      calleeName := e.calleeName
      view := StateAgrees e.canRead m23 s23
      board := ScalarBoard m23 ∧ ∀ q, e.canRead q 1 = true → RAMWindow q 1
      placed := Lantern.RISCV64.lantern_update_checkpoints.CodePlaced calleeBase s23.mem
      imageRead := ∀ q, Within calleeBase.toNat ucFetchTextBytes q → e.canRead q 1 = true
      canRead := e.canRead
      canWrite := e.canRead
      execRun := ucWalk e.canRead }
  let eC' : Env := { eC with canWrite := e.canWrite }
  have hcEnt : UpdateCheckpoints.spec.entry s23.mem cArgs := by
    dsimp only [UpdateCheckpoints.spec, UpdateCheckpoints.entry, cArgs]
    unfold Fits Apart UpdateCheckpoints.STORE_FIXED UpdateCheckpoints.STORE_CONFIG_OFFSET UpdateCheckpoints.CONFIG_SIZE
      UpdateCheckpoints.STORE_JUSTIFIED_CHECKPOINT_OFFSET UpdateCheckpoints.CHECKPOINT_BYTES
    refine ⟨hStoreAl, by omega, by omega, by omega, by omega, by omega, Or.inl (by omega), Or.inl (by omega)⟩
  have hCImg : Lantern.RISCV64.lantern_update_checkpoints.HasImage eC' :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hCAdm : Lantern.RISCV64.lantern_update_checkpoints.machine.admissible eC' s23.mem cArgs := by
    refine ⟨hCImg, ?_⟩
    refine
      { board := ⟨hb23, hCR⟩
        view := hag23
        placed := ⟨hCWin, hCAlign, hCallee_mem⟩
        imageRead := fun q hq => (hCProps q hq).1
        memory := fun _ => rfl
        pc := by simpa [eC', eC, BitVec.add_zero] using hs23_pc
        argCount := by simp [UpdateCheckpoints.argsList]
        argRegs := fun i hi => by
          match i with
          | 0 => simpa [UpdateCheckpoints.argsList, cArgs] using hs23_10
          | 1 => simpa [UpdateCheckpoints.argsList, cArgs] using hs23_11
          | 2 => simpa [UpdateCheckpoints.argsList, cArgs] using hs23_12
          | n + 3 => simp [UpdateCheckpoints.argsList] at hi; omega
        argFit := fun x hx => by
          simp [UpdateCheckpoints.argsList, cArgs] at hx
          rcases hx with rfl | rfl | rfl <;> omega
        spAligned := by simpa [eC', eC, hs23_sp] using hadm.spAligned
        stackBound := rfl
        stackRAM := by
          have hstk0 : spec.stackBound .riscv64 m a = 0 := rfl
          have hram := hadm.stackRAM
          rw [hstk0, Nat.add_zero] at hram
          simpa [eC', eC, hs23_sp, UpdateCheckpoints.spec, UpdateCheckpoints.stackBytes] using hram
        raEven := by simpa [eC', eC, hs23_ra] using hadm.raEven
        stackApart := fun p hp => by
          unfold stack at hp
          dsimp only [eC', eC] at hp
          omega
        dataApart := fun p hw him => by
          have hw' : spec.writable m a p := Or.inr (Or.inl (by
            rcases hw with hw | hw <;>
              (simp only [cArgs, Within, UpdateCheckpoints.STORE_JUSTIFIED_CHECKPOINT_OFFSET,
                UpdateCheckpoints.STORE_FINALIZED_CHECKPOINT_OFFSET, UpdateCheckpoints.CHECKPOINT_BYTES,
                STORE_JUSTIFIED_CHECKPOINT_OFFSET, CHECKPOINT_BYTES] at hw ⊢; omega)))
          have hq : Within calleeBase.toNat ucFetchTextBytes p := by
            change Within calleeBase.toNat ucTextBytes p at him
            unfold Within at him ⊢; omega
          exact hCallee_not_w p hq hw'
        stackPerm := fun p hp => by
          unfold stack at hp
          dsimp only [eC', eC] at hp
          omega
        readPerm := fun p hr => by
          apply hadm.readPerm
          change Within a.store STORE_FIXED p
          rcases hr with hr | hr | hr | hr <;>
            (simp only [cArgs, Within, UpdateCheckpoints.STORE_JUSTIFIED_CHECKPOINT_OFFSET,
              UpdateCheckpoints.STORE_FINALIZED_CHECKPOINT_OFFSET, UpdateCheckpoints.CHECKPOINT_BYTES] at hr ⊢;
             rw [hsf]; omega)
        writePerm := fun p hw => by
          apply hadm.writePerm
          exact Or.inr (Or.inl (by
            rcases hw with hw | hw <;>
              (simp only [cArgs, Within, UpdateCheckpoints.STORE_JUSTIFIED_CHECKPOINT_OFFSET,
                UpdateCheckpoints.STORE_FINALIZED_CHECKPOINT_OFFSET, UpdateCheckpoints.CHECKPOINT_BYTES,
                STORE_JUSTIFIED_CHECKPOINT_OFFSET, CHECKPOINT_BYTES] at hw ⊢; omega))) }
  obtain ⟨⟨fc, runC, evsC, hwalkC, hrunC_eq⟩, hForallC⟩ :=
    Lantern.RISCV64.lantern_update_checkpoints.equal eC' s23.mem cArgs hcEnt hCAdm
  obtain ⟨hGC, hRetC⟩ := hForallC fc runC ⟨evsC, hwalkC, hrunC_eq⟩
  rw [hrunC_eq] at hGC
  have hwalkC_w : ucWalk e.canRead m23 s23 fc.sail fc.cpu evsC := hwalkC
  obtain ⟨mf_sh, sf_sh, evsC_sh, hwalkC_sh, hflatC_sh, hlenC_sh, hpropC_sh⟩ :=
    uc_trace_shape m23 s23 calleeBase a.store hag23 hb23 hCWin hCAlign hCallee_mem
      (fun q hq => (hCProps q hq).1) hCR hs23_pc hs23_10 hs23_11 hs23_12
      (by rw [hs23_ra]; exact hadm.raEven) hStoreFit hStoreAl
      (fun off j hoff hj => by
        rw [addr_add_nat (a.store + off) j (by unfold Fits at hStoreFit'; rcases hoff with rfl | rfl | rfl | rfl <;> omega)]
        apply hadm.readPerm
        change Within a.store STORE_FIXED _
        unfold Within
        rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hStoreFit'; rcases hoff with rfl | rfl | rfl | rfl <;> omega), hsf]
        rcases hoff with rfl | rfl | rfl | rfl <;> omega)
      (fun off hoff k hk => by
        have hfo : Fits (a.store + off + 8 * k) 8 := by unfold Fits at hStoreFit' ⊢; rcases hoff with rfl | rfl <;> omega
        have hall : ∀ j < 8, e.canRead (addr (a.store + off + 8 * k) + BitVec.ofNat 64 j) 1 = true := fun j hj => by
          rw [addr_add_nat (a.store + off + 8 * k) j (by unfold Fits at hfo; omega)]
          apply hadm.readPerm
          change Within a.store STORE_FIXED _
          unfold Within
          rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfo; omega), hsf]
          rcases hoff with rfl | rfl <;> omega
        exact ramWindow_8_of_pointwise hCR _ hfo hall)
      hCallee_not24
  obtain ⟨hmf_eq, hsf_eq, hevsC_eq⟩ := GenericSailWalk.unique hwalkC_w hwalkC_sh
  have hC_res := hGC.result
  dsimp only [Lantern.RISCV64.lantern_update_checkpoints.spec, UpdateCheckpoints.spec,
    Spec.result, UpdateCheckpoints.result, project, cArgs] at hC_res
  rw [UpdateCheckpoints.expectedStore_justifiedCheckpoint,
    UpdateCheckpoints.expectedStore_finalizedCheckpoint] at hC_res
  dsimp only [UpdateCheckpoints.STORE_JUSTIFIED_CHECKPOINT_OFFSET,
    UpdateCheckpoints.STORE_FINALIZED_CHECKPOINT_OFFSET] at hC_res
  have hfc_unch : ∀ p, ¬Within (a.store + 24) 80 p → fc.cpu.mem p = s23.mem p := fun p hnw => by
    have hnwC : ¬UpdateCheckpoints.spec.writable s23.mem cArgs p := fun hw => by
      apply hnw
      rcases hw with hw | hw <;>
        (simp only [cArgs, Within, UpdateCheckpoints.STORE_JUSTIFIED_CHECKPOINT_OFFSET,
          UpdateCheckpoints.STORE_FINALIZED_CHECKPOINT_OFFSET, UpdateCheckpoints.CHECKPOINT_BYTES] at hw ⊢; omega)
    exact hGC.unchanged p hnwC (fun h => h) (fun h => by
      dsimp only [Lantern.RISCV64.lantern_update_checkpoints.machine, Lantern.Proofs.RISCV64.Contract.machine,
        Contract.stack, eC', eC] at h; omega)
  refine ⟨fc, evsC, hwalkC_w, hC_res, hfc_unch, ⟨hRetC.1, hRetC.2⟩, hevsC_eq ▸ hflatC_sh, hevsC_eq ▸ hlenC_sh,
    fun ev hev => hpropC_sh ev (hevsC_eq ▸ hev)⟩

private theorem eval_branch2b_epoch_result (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hTimeLt : a.timeMs < 2 ^ 64) (hStoreFit' : Fits a.store 2224)
    (hnew : prevSlot m a < currSlot m a) (hmod0 : currSlot m a % slotsPerEpoch a.preset = 0)
    (refS : EthLib.Consensus.Store (toEthLibPreset a.preset) EthLib.Base.Fork.phase0)
    (hRefOk : OnTickPerSlot.ref m a = Except.ok refS)
    (hRefT : refS.timeMs = UInt64.ofNat a.timeMs)
    (hRefP : refS.proposerBoostRoot =
      if prevSlot m a < currSlot m a then Vector.replicate 32 0
      else rootAt m (a.store + STORE_PROPOSER_BOOST_ROOT_OFFSET))
    (hRefJ : refS.justifiedCheckpoint =
      if prevSlot m a < currSlot m a ∧ currSlot m a % slotsPerEpoch a.preset = 0 then
        if u64At m (a.store + STORE_JUSTIFIED_CHECKPOINT_OFFSET) <
            u64At m (a.store + STORE_UNREALIZED_JUSTIFIED_CHECKPOINT_OFFSET) then
          UpdateCheckpoints.checkpointAt m (a.store + STORE_UNREALIZED_JUSTIFIED_CHECKPOINT_OFFSET)
        else UpdateCheckpoints.checkpointAt m (a.store + STORE_JUSTIFIED_CHECKPOINT_OFFSET)
      else UpdateCheckpoints.checkpointAt m (a.store + STORE_JUSTIFIED_CHECKPOINT_OFFSET))
    (hRefF : refS.finalizedCheckpoint =
      if prevSlot m a < currSlot m a ∧ currSlot m a % slotsPerEpoch a.preset = 0 then
        if u64At m (a.store + STORE_FINALIZED_CHECKPOINT_OFFSET) <
            u64At m (a.store + STORE_UNREALIZED_FINALIZED_CHECKPOINT_OFFSET) then
          UpdateCheckpoints.checkpointAt m (a.store + STORE_UNREALIZED_FINALIZED_CHECKPOINT_OFFSET)
        else UpdateCheckpoints.checkpointAt m (a.store + STORE_FINALIZED_CHECKPOINT_OFFSET)
      else UpdateCheckpoints.checkpointAt m (a.store + STORE_FINALIZED_CHECKPOINT_OFFSET))
    (s18 s23 : CPU) (fcCpu : CPU)
    (hs18_zero32 : ∀ i < 32, s18.mem (addr (a.store + 184 + i)) = 0#8)
    (hs18_t : read64Mem s18.mem (addr (a.store + 8)) = addr a.timeMs)
    (hs23_mem : s23.mem = s18.mem)
    (hfc_unch : ∀ p, ¬Within (a.store + 24) 80 p → fcCpu.mem p = s23.mem p)
    (hC_res :
      UpdateCheckpoints.HoldsCheckpoint fcCpu.mem (a.store + 24)
        (if u64At s23.mem (a.store + 24) < u64At s23.mem (a.store + 104) then
          UpdateCheckpoints.checkpointAt s23.mem (a.store + 104)
         else UpdateCheckpoints.checkpointAt s23.mem (a.store + 24)) ∧
      UpdateCheckpoints.HoldsCheckpoint fcCpu.mem (a.store + 64)
        (if u64At s23.mem (a.store + 64) < u64At s23.mem (a.store + 144) then
          UpdateCheckpoints.checkpointAt s23.mem (a.store + 144)
         else UpdateCheckpoints.checkpointAt s23.mem (a.store + 64)))
    (hm23_chk : ∀ off, (off = 24 ∨ off = 64 ∨ off = 104 ∨ off = 144) →
      ∀ j < 40, s23.mem (addr (a.store + off + j)) = m (addr (a.store + off + j)))
    (hu64_23 : ∀ off, (off = 24 ∨ off = 64 ∨ off = 104 ∨ off = 144) →
      u64At s23.mem (a.store + off) = u64At m (a.store + off))
    (evs : List Event) :
    spec.result m a (project e fcCpu evs).status (project e fcCpu evs).after := by
  dsimp only [spec, OnTickPerSlot.spec, OnTickPerSlot.result, project]; rw [hRefOk]
  have htu : HoldsU64 fcCpu.mem (a.store + STORE_TIME_MS_OFFSET) refS.timeMs.toNat := by
    rw [hRefT, UInt64.toNat_ofNat_of_lt' hTimeLt]
    refine ⟨hTimeLt, ?_⟩
    rw [← Mem.read64Mem_eq_u64At fcCpu.mem (a.store + STORE_TIME_MS_OFFSET)
      (by unfold Fits STORE_TIME_MS_OFFSET; unfold Fits at hStoreFit'; omega)]
    have heq8 : ∀ j < 8, fcCpu.mem (addr (a.store + 8) + BitVec.ofNat 64 j) =
        s23.mem (addr (a.store + 8) + BitVec.ofNat 64 j) := fun j hj => by
      apply hfc_unch
      unfold Within; rw [addr_add_nat (a.store + 8) j (by unfold Fits at hStoreFit'; omega),
        addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hStoreFit'; omega)]; omega
    have hr8 : read64Mem fcCpu.mem (addr (a.store + 8)) = read64Mem s23.mem (addr (a.store + 8)) := by
      simp only [read64Mem, heq8 7 (by omega), heq8 6 (by omega), heq8 5 (by omega), heq8 4 (by omega),
        heq8 3 (by omega), heq8 2 (by omega), heq8 1 (by omega), by simpa [BitVec.add_zero] using heq8 0 (by omega)]
    change (read64Mem fcCpu.mem (addr (a.store + 8))).toNat = a.timeMs
    rw [hr8, hs23_mem, hs18_t, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hTimeLt]
  have hpr : HoldsRoot fcCpu.mem (a.store + STORE_PROPOSER_BOOST_ROOT_OFFSET) refS.proposerBoostRoot := by
    rw [hRefP]; simp only [hnew, holdsRoot_zero_iff, ↓reduceIte]
    intro i hi
    have hnw24 : ¬Within (a.store + 24) 80 (addr (a.store + 184 + i)) := by
      unfold Within; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hStoreFit'; omega)]; omega
    rw [show a.store + STORE_PROPOSER_BOOST_ROOT_OFFSET + i = a.store + 184 + i by rfl]
    rw [hfc_unch _ hnw24, hs23_mem]
    exact hs18_zero32 i hi
  rcases hC_res with ⟨hCj, hCf⟩
  have hCj' : UpdateCheckpoints.HoldsCheckpoint fcCpu.mem (a.store + STORE_JUSTIFIED_CHECKPOINT_OFFSET)
      refS.justifiedCheckpoint := by
    rw [hRefJ]
    split
    · dsimp only [STORE_JUSTIFIED_CHECKPOINT_OFFSET, STORE_UNREALIZED_JUSTIFIED_CHECKPOINT_OFFSET, UpdateCheckpoints.STORE_JUSTIFIED_CHECKPOINT_OFFSET]
      by_cases hlt : u64At m (a.store + 24) < u64At m (a.store + 104)
      · have hlt23 : u64At s23.mem (a.store + 24) < u64At s23.mem (a.store + 104) := by
          rwa [hu64_23 24 (Or.inl rfl), hu64_23 104 (Or.inr (Or.inr (Or.inl rfl)))]
        simp only [hlt, hlt23, ↓reduceIte] at hCj ⊢
        rw [← checkpointAt_congr_mem s23.mem m (a.store + 104) (fun i hi => hm23_chk 104 (Or.inr (Or.inr (Or.inl rfl))) i hi)]
        exact hCj
      · have hnlt23 : ¬(u64At s23.mem (a.store + 24) < u64At s23.mem (a.store + 104)) := by
          rwa [hu64_23 24 (Or.inl rfl), hu64_23 104 (Or.inr (Or.inr (Or.inl rfl)))]
        simp only [hlt, hnlt23, ↓reduceIte] at hCj ⊢
        rw [← checkpointAt_congr_mem s23.mem m (a.store + 24) (fun i hi => hm23_chk 24 (Or.inl rfl) i hi)]
        exact hCj
    · next h => exact absurd ⟨hnew, hmod0⟩ h
  have hCf' : UpdateCheckpoints.HoldsCheckpoint fcCpu.mem (a.store + STORE_FINALIZED_CHECKPOINT_OFFSET)
      refS.finalizedCheckpoint := by
    rw [hRefF]
    split
    · dsimp only [STORE_FINALIZED_CHECKPOINT_OFFSET, STORE_UNREALIZED_FINALIZED_CHECKPOINT_OFFSET, UpdateCheckpoints.STORE_FINALIZED_CHECKPOINT_OFFSET]
      by_cases hlt : u64At m (a.store + 64) < u64At m (a.store + 144)
      · have hlt23 : u64At s23.mem (a.store + 64) < u64At s23.mem (a.store + 144) := by
          rwa [hu64_23 64 (Or.inr (Or.inl rfl)), hu64_23 144 (Or.inr (Or.inr (Or.inr rfl)))]
        simp only [hlt, hlt23, ↓reduceIte] at hCf ⊢
        rw [← checkpointAt_congr_mem s23.mem m (a.store + 144) (fun i hi => hm23_chk 144 (Or.inr (Or.inr (Or.inr rfl))) i hi)]
        exact hCf
      · have hnlt23 : ¬(u64At s23.mem (a.store + 64) < u64At s23.mem (a.store + 144)) := by
          rwa [hu64_23 64 (Or.inr (Or.inl rfl)), hu64_23 144 (Or.inr (Or.inr (Or.inr rfl)))]
        simp only [hlt, hnlt23, ↓reduceIte] at hCf ⊢
        rw [← checkpointAt_congr_mem s23.mem m (a.store + 64) (fun i hi => hm23_chk 64 (Or.inr (Or.inl rfl)) i hi)]
        exact hCf
    · next h => exact absurd ⟨hnew, hmod0⟩ h
  exact ⟨htu, hpr, hCj', hCf'⟩

private theorem eval_branch2b_epoch (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (calleeBase : Addr) (imm11 : BitVec 11)
    (hRelocTarget : e.base + BitVec.ofNat 64 0x4e + (imm11 ++ 0#1).signExtend 64 = calleeBase)
    (hCWin : RAMWindow calleeBase ucFetchTextBytes) (hCAlign : calleeBase.toNat % 4 = 0)
    (hCProps : ∀ q, Within calleeBase.toNat ucFetchTextBytes q →
      e.canRead q 1 = true ∧ ¬stack e q ∧ ¬image e q ∧ ¬e.canWrite q 1 = true)
    (hCBytes : ∀ i < ucTextBytes, e.cpu.mem (calleeBase + BitVec.ofNat 64 i) = ucLinkedByte i)
    (hCR : ∀ q, e.canRead q 1 = true → RAMWindow q 1)
    (hadm : Admissible (argsList a) (spec.stackBound .riscv64 m a)
      (spec.readable m a) (spec.writable m a) e m)
    (hStoreAl : a.store % 8 = 0) (hStoreFit : Fits a.store STORE_FIXED)
    (hTimeLt : a.timeMs < 2 ^ 64) (hStoreFit' : Fits a.store 2224)
    (hadd_store : ∀ off, off + 8 ≤ 2224 → addr a.store + BitVec.ofNat 64 off = addr (a.store + off))
    (hWin0 : RAMWindow e.base fetchTextBytes) (hBa0 : e.base.toNat % 4 = 0)
    (hImgRead0 : ∀ q, Within e.base.toNat fetchTextBytes q → e.canRead q 1 = true)
    (hMem0 : ∀ p, e.cpu.mem p = m p)
    (hnr : ∀ off, (off = 0x02 ∨ off = 0x06 ∨ off = 0x0a ∨ off = 0x0e ∨ off = 0x12 ∨
      off = 0x1a ∨ off = 0x1e ∨ off = 0x22 ∨ off = 0x26 ∨ off = 0x2a ∨ off = 0x2e ∨
      off = 0x32 ∨ off = 0x36 ∨ off = 0x3a ∨ off = 0x3e ∨ off = 0x46 ∨ off = 0x4a) →
      isRVC ((linkedByte a.preset imm11 (off + 1)).append (linkedByte a.preset imm11 off)) = false)
    (hprev_lt : ¬(storeTimeMs m a < genesisTimeMs m a))
    (hnew : prevSlot m a < currSlot m a)
    (hmod0 : currSlot m a % slotsPerEpoch a.preset = 0)
    (refS : EthLib.Consensus.Store (toEthLibPreset a.preset) EthLib.Base.Fork.phase0)
    (hRefOk : OnTickPerSlot.ref m a = Except.ok refS)
    (hRefT : refS.timeMs = UInt64.ofNat a.timeMs)
    (hRefP : refS.proposerBoostRoot =
      if prevSlot m a < currSlot m a then Vector.replicate 32 0
      else rootAt m (a.store + STORE_PROPOSER_BOOST_ROOT_OFFSET))
    (hRefJ : refS.justifiedCheckpoint =
      if prevSlot m a < currSlot m a ∧ currSlot m a % slotsPerEpoch a.preset = 0 then
        if u64At m (a.store + STORE_JUSTIFIED_CHECKPOINT_OFFSET) <
            u64At m (a.store + STORE_UNREALIZED_JUSTIFIED_CHECKPOINT_OFFSET) then
          UpdateCheckpoints.checkpointAt m (a.store + STORE_UNREALIZED_JUSTIFIED_CHECKPOINT_OFFSET)
        else UpdateCheckpoints.checkpointAt m (a.store + STORE_JUSTIFIED_CHECKPOINT_OFFSET)
      else UpdateCheckpoints.checkpointAt m (a.store + STORE_JUSTIFIED_CHECKPOINT_OFFSET))
    (hRefF : refS.finalizedCheckpoint =
      if prevSlot m a < currSlot m a ∧ currSlot m a % slotsPerEpoch a.preset = 0 then
        if u64At m (a.store + STORE_FINALIZED_CHECKPOINT_OFFSET) <
            u64At m (a.store + STORE_UNREALIZED_FINALIZED_CHECKPOINT_OFFSET) then
          UpdateCheckpoints.checkpointAt m (a.store + STORE_UNREALIZED_FINALIZED_CHECKPOINT_OFFSET)
        else UpdateCheckpoints.checkpointAt m (a.store + STORE_FINALIZED_CHECKPOINT_OFFSET)
      else UpdateCheckpoints.checkpointAt m (a.store + STORE_FINALIZED_CHECKPOINT_OFFSET))
    (m20 : SailMachine) (s18 s19 s20 : CPU)
    (hb20 : ScalarBoard m20) (hag20 : StateAgrees e.canRead m20 s20)
    (hs18_out : ∀ p, ¬Within (a.store + 8) 8 p → ¬Within (a.store + 184) 32 p → s18.mem p = m p)
    (hs18_zero32 : ∀ i < 32, s18.mem (addr (a.store + 184 + i)) = 0#8)
    (hs18_t : read64Mem s18.mem (addr (a.store + 8)) = addr a.timeMs)
    (hs_code_pbr : ∀ mem : Lantern.Reference.Memory,
      (∀ p, ¬Within (a.store + 8) 8 p → ¬Within (a.store + 184) 32 p → mem p = m p) →
      ∀ i < textBytes, mem (e.base + BitVec.ofNat 64 i) = linkedByte a.preset imm11 i)
    (hs19_10 : s19.reg 10#5 = addr a.store)
    (hs19_mem : s19.mem = s18.mem) (hs19_pc : s19.pc = e.base + BitVec.ofNat 64 0x44)
    (hs19_ra : s19.reg 1#5 = e.cpu.reg 1#5) (hs19_sp : s19.reg 2#5 = e.cpu.reg 2#5)
    (hs19_pres : ∀ r ∈ lp64dPreservedRegs, s19.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r))
    (hs20_def : s20 = (if s19.reg 13#5 ≠ 0#64 then { s19 with pc := s19.pc + 12#64 } else cpuAdvance s19 2))
    (hz : ¬(s19.reg 13#5 ≠ 0#64))
    (pre20 : List Event) (hpre20_len : pre20.length = 20)
    (hpre20_acc : pre20.flatMap Event.accesses =
      [⟨false, addr (a.store + 8), 8⟩, ⟨false, addr (a.store + 16), 8⟩,
       ⟨false, addr (a.store + 416), 8⟩, ⟨true, addr (a.store + 8), 8⟩,
       ⟨false, addr (a.store + 8), 8⟩, ⟨false, addr (a.store + 16), 8⟩,
       ⟨false, addr (a.store + 416), 8⟩, ⟨true, addr (a.store + 184), 8⟩,
       ⟨true, addr (a.store + 192), 8⟩, ⟨true, addr (a.store + 200), 8⟩,
       ⟨true, addr (a.store + 208), 8⟩])
    (hpre20_sp : ∀ ev ∈ pre20, ev.sp = e.cpu.reg 2#5 ∧ ev.target = none)
    (hpost_wrap : ∀ {mf sf evsTail}, SailWalk e.canRead m20 s20 mf sf evsTail →
      SailWalk e.canRead e.sail e.cpu mf sf (pre20 ++ evsTail)) :
    ∃ mf sf evs,
      SailWalk e.canRead e.sail e.cpu mf sf evs ∧
      spec.Guarantees .riscv64 stepBound (Contract.stack e) m a (project e sf evs) ∧
      Returned e ⟨mf, sf⟩ ∧
      evs.flatMap Event.accesses = expectedAccesses m a ∧
      evs.length = expectedSteps m a ∧
      (∀ ev ∈ evs, ev.sp = e.cpu.reg 2#5 ∧ ev.target = none) := by
  have hsf : STORE_FIXED = 2224 := by decide
  have hStoreFit'' : a.store + 2224 ≤ 2 ^ 64 := hStoreFit'
  have huc_tb_le : ucTextBytes ≤ ucFetchTextBytes := by decide
  have huc_ftb_lt : ucFetchTextBytes < 2 ^ 64 := by decide
  have hs20_eq : s20 = cpuAdvance s19 2 := by rw [hs20_def, ite_eq_right (fun h_abs => absurd h_abs hz)]
  have hs20_pc : s20.pc = e.base + BitVec.ofNat 64 0x46 := by rw [hs20_eq, cpuAdvance, hs19_pc, pc_adv]
  have hs20_10 : s20.reg 10#5 = addr a.store := by rw [hs20_eq, cpuAdvance_reg, hs19_10]
  have hs20_mem : s20.mem = s18.mem := by rw [hs20_eq, cpuAdvance_mem, hs19_mem]
  have hs20_pres : ∀ r ∈ lp64dPreservedRegs, s20.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := fun r hr => by
    rw [hs20_eq, cpuAdvance_reg]; exact hs19_pres r hr
  have hs20_ra : s20.reg 1#5 = e.cpu.reg 1#5 := by rw [hs20_eq, cpuAdvance_reg, hs19_ra]
  have hs20_sp : s20.reg 2#5 = e.cpu.reg 2#5 := by rw [hs20_eq, cpuAdvance_reg, hs19_sp]
  obtain ⟨m23, s23, hb23, hag23, hs23_pc, hs23_10, hs23_11, hs23_12, hs23_mem, hs23_pres,
      hs23_ra, hs23_sp, hwalk20_wrap⟩ :=
    step20_22_uc e.base a.preset imm11 a.store calleeBase (e.cpu.reg 1#5) (e.cpu.reg 2#5)
      (fun r => e.cpu.reg (BitVec.ofNat 5 r)) m m20 s18 s20 hb20 hag20 hWin0 hBa0 hImgRead0
      hRelocTarget hadd_store hnr hs18_out hs_code_pbr hs20_pc hs20_10 hs20_mem hs20_pres hs20_ra hs20_sp
  obtain ⟨fc, evsC, hwalkC_w, hC_res, hfc_unch, hRetC, hflatC_uc, hlenC_uc, hpropC_uc⟩ :=
    eval_branch2b_epoch_uc e m a calleeBase hCWin hCAlign hCProps hCBytes hCR hadm
      hStoreAl hStoreFit hStoreFit' hMem0 m23 s18 s23 hb23 hag23 hs18_out
      hs23_pc hs23_10 hs23_11 hs23_12 hs23_mem hs23_ra hs23_sp
  have hm23_chk : ∀ off, (off = 24 ∨ off = 64 ∨ off = 104 ∨ off = 144) →
      ∀ j < 40, s23.mem (addr (a.store + off + j)) = m (addr (a.store + off + j)) := fun off hoff j hj => by
    rw [hs23_mem]; apply hs18_out <;> unfold Within <;>
      rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hStoreFit'; rcases hoff with rfl | rfl | rfl | rfl <;> omega)] <;>
      rcases hoff with rfl | rfl | rfl | rfl <;> omega
  have hu64_23 : ∀ off, (off = 24 ∨ off = 64 ∨ off = 104 ∨ off = 144) →
      u64At s23.mem (a.store + off) = u64At m (a.store + off) := fun off hoff => by
    apply u64At_congr_mem
    intro j hj; exact hm23_chk off hoff j (by omega)
  have hevs_acc : (pre20 ++
      (([⟨s20.pc, s20.reg 2#5, [], none⟩,
         ⟨e.base + BitVec.ofNat 64 0x4a, e.cpu.reg 2#5, [], none⟩,
         ⟨e.base + BitVec.ofNat 64 0x4e, e.cpu.reg 2#5, [], none⟩] : List Event) ++ evsC)).flatMap Event.accesses =
      [⟨false, addr (a.store + 8), 8⟩, ⟨false, addr (a.store + 16), 8⟩,
       ⟨false, addr (a.store + 416), 8⟩, ⟨true, addr (a.store + 8), 8⟩,
       ⟨false, addr (a.store + 8), 8⟩, ⟨false, addr (a.store + 16), 8⟩,
       ⟨false, addr (a.store + 416), 8⟩, ⟨true, addr (a.store + 184), 8⟩,
       ⟨true, addr (a.store + 192), 8⟩, ⟨true, addr (a.store + 200), 8⟩,
       ⟨true, addr (a.store + 208), 8⟩] ++ expectedUCAccesses s23.mem a.store := by
    rw [List.flatMap_append, List.flatMap_append, hpre20_acc]
    simp only [List.flatMap_cons, List.flatMap_nil]
    rw [hflatC_uc]; simp only [List.nil_append]
  have hwalk : SailWalk e.canRead e.sail e.cpu fc.sail fc.cpu
      (pre20 ++
        (([⟨s20.pc, s20.reg 2#5, [], none⟩,
           ⟨e.base + BitVec.ofNat 64 0x4a, e.cpu.reg 2#5, [], none⟩,
           ⟨e.base + BitVec.ofNat 64 0x4e, e.cpu.reg 2#5, [], none⟩] : List Event) ++ evsC)) :=
    hpost_wrap (hwalk20_wrap hwalkC_w)
  have huc_evs_prop : ∀ ev ∈ evsC, ev.sp = e.cpu.reg 2#5 ∧ ev.target = none := by
    intro ev hev
    have h := hpropC_uc ev hev
    exact ⟨h.1.trans hs23_sp, h.2⟩
  refine ⟨fc.sail, fc.cpu, _, hwalk, ?_, ?_, ?_, ?_, ?_⟩
  · refine
      { result := eval_branch2b_epoch_result e m a hTimeLt hStoreFit' hnew hmod0 refS hRefOk hRefT hRefP hRefJ hRefF s18 s23 fc.cpu hs18_zero32 hs18_t hs23_mem hfc_unch hC_res hm23_chk hu64_23 _
        writes := epoch_writes_ok e m a hStoreFit' _ s23.mem hevs_acc fc.cpu
        reads := epoch_reads_ok e m a hStoreFit' _ s23.mem hevs_acc fc.cpu
        unchanged := fun p hnw _ _ => by
          dsimp only [project]
          have hnw24 : ¬Within (a.store + 24) 80 p := fun hw => hnw (Or.inr (Or.inl hw))
          have hnw8 : ¬Within (a.store + 8) 8 p := fun hw => hnw (Or.inl hw)
          have hnw32 : ¬Within (a.store + 184) 32 p := fun hw => hnw (Or.inr (Or.inr hw))
          rw [hfc_unch p hnw24, hs23_mem, hs18_out p hnw8 hnw32]
        rollback := fun _ p hp => False.elim hp
        noFailedEffects := fun _ => rfl
        calls := by
          dsimp only [project]
          rw [calls_eq_nil_of_all _ _ (fun ev hev => by
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
            rcases hev with hev | (rfl | rfl | rfl) | hev
            · exact (hpre20_sp ev hev).2
            · rfl
            · rfl
            · rfl
            · exact (huc_evs_prop ev hev).2)]
          intro c hc; cases hc
        stack := by
          dsimp only [project]
          rw [stackUse_zero_of_all _ _ (fun ev hev => by
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
            rcases hev with hev | (rfl | rfl | rfl) | hev
            · exact (hpre20_sp ev hev).1
            · exact hs20_sp
            · rfl
            · rfl
            · exact (huc_evs_prop ev hev).1)]
          simp [spec]
        steps := by
          dsimp only [project]
          simp only [List.length_append, List.length_cons, List.length_nil, hpre20_len, hlenC_uc]
          dsimp only [expectedUCSteps, stepBound]
          split <;> split <;> omega
        effects := rfl }
  · refine ⟨?_, fun r hr => ?_⟩
    · rw [hRetC.1]; exact hs23_ra
    · rw [hRetC.2 r hr]; exact hs23_pres r hr
  · rw [hevs_acc]
    simp only [expectedAccesses, hprev_lt, ↓reduceIte, hnew, hmod0, List.append_assoc]
    simp only [expectedUCAccesses, hu64_23 24 (Or.inl rfl),
      hu64_23 64 (Or.inr (Or.inl rfl)),
      hu64_23 104 (Or.inr (Or.inr (Or.inl rfl))),
      hu64_23 144 (Or.inr (Or.inr (Or.inr rfl)))]
    simp
  · simp only [expectedSteps, hprev_lt, ↓reduceIte, hnew, hmod0,
      List.length_append, List.length_cons, List.length_nil, hpre20_len, hlenC_uc,
      expectedUCSteps, hu64_23 24 (Or.inl rfl), hu64_23 64 (Or.inr (Or.inl rfl)),
      hu64_23 104 (Or.inr (Or.inr (Or.inl rfl))), hu64_23 144 (Or.inr (Or.inr (Or.inr rfl)))]
    omega
  · intro ev hev
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with hev | (rfl | rfl | rfl) | hev
    · exact hpre20_sp ev hev
    · exact ⟨hs20_sp, rfl⟩
    · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
    · exact huc_evs_prop ev hev

private theorem eval_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hCP : HasCalleePreset e a.preset)
    (hadm : Admissible (argsList a) (spec.stackBound .riscv64 m a)
      (spec.readable m a) (spec.writable m a) e m)
    (hEnt : spec.entry m a) :
    ∃ mf sf evs,
      SailWalk e.canRead e.sail e.cpu mf sf evs ∧
      spec.Guarantees .riscv64 stepBound (Contract.stack e) m a (project e sf evs) ∧
      Returned e ⟨mf, sf⟩ ∧
      evs.flatMap Event.accesses = expectedAccesses m a ∧
      evs.length = expectedSteps m a ∧
      (∀ ev ∈ evs, ev.sp = e.cpu.reg 2#5 ∧ ev.target = none) := by
  rcases hEnt with ⟨hStoreAl, hStoreFit, hTimeLt, hCurrGe, hDurNz⟩
  rcases hCP with
    ⟨hTextEq, hEntryOff, hBoardEq, hViewEq, hImgReadEq, hCR, hExecEq,
     calleeBase, imm11, hCalleeName, hRelocTarget, hPlacedEq,
     hCWin, hCAlign, hCProps, hCBytes⟩
  have hBoard0 : ScalarBoard e.sail := hBoardEq ▸ hadm.board
  have hAgree0 : StateAgrees e.canRead e.sail e.cpu := hViewEq ▸ hadm.view
  have hWin0 : RAMWindow e.base fetchTextBytes := (hPlacedEq ▸ hadm.placed).1
  have hBa0 : e.base.toNat % 4 = 0 := (hPlacedEq ▸ hadm.placed).2.1
  have hCode0 : ∀ i < textBytes, e.cpu.mem (e.base + BitVec.ofNat 64 i) = linkedByte a.preset imm11 i :=
    (hPlacedEq ▸ hadm.placed).2.2
  have hImgRead0 : ∀ q, Within e.base.toNat fetchTextBytes q → e.canRead q 1 = true :=
    hImgReadEq ▸ hadm.imageRead
  have hPc0 : e.cpu.pc = e.base + BitVec.ofNat 64 0 := by simpa [hEntryOff] using hadm.pc
  have hMem0 : ∀ p, e.cpu.mem p = m p := hadm.memory
  have hA0 : e.cpu.reg 10#5 = addr a.store := hadm.argRegs 0 (by simp [argsList, OnTickPerSlot.argsList])
  have hA1 : e.cpu.reg 11#5 = addr a.timeMs := hadm.argRegs 1 (by simp [argsList, OnTickPerSlot.argsList])
  have hsf : STORE_FIXED = 2224 := by decide
  have hStoreFit' : Fits a.store 2224 := by rwa [← hsf]
  have hStoreMem_win : ∀ off, off + 8 ≤ 2224 → off % 8 = 0 →
      RAMWindow (addr (a.store + off)) 8 ∧ (addr (a.store + off)).toNat % 8 = 0 ∧
      canReadSpan e.canRead (addr (a.store + off)) 8 = true := fun off hoff hoff8 => by
    have hfo : Fits (a.store + off) 8 := by unfold Fits at hStoreFit' ⊢; omega
    have hall : ∀ j < 8, e.canRead (addr (a.store + off) + BitVec.ofNat 64 j) 1 = true := fun j hj => by
      rw [addr_add_nat (a.store + off) j (by unfold Fits at hfo; omega)]
      apply hadm.readPerm
      change Within a.store STORE_FIXED (addr (a.store + off + j))
      unfold Within
      rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfo; omega), hsf]
      omega
    refine ⟨ramWindow_8_of_pointwise hCR (a.store + off) hfo hall, ?_, canReadSpan_of_all (addr (a.store + off)) 8 hall⟩
    have hmod : (a.store + off) % 2 ^ 64 = a.store + off := Nat.mod_eq_of_lt (by unfold Fits at hfo; omega)
    rw [addr, BitVec.toNat_ofNat, hmod]; omega
  have hStore8 := hStoreMem_win 8 (by omega) (by decide)
  have hStore16 := hStoreMem_win 16 (by omega) (by decide)
  have hStore416 := hStoreMem_win 416 (by omega) (by decide)
  have hStore184 := hStoreMem_win 184 (by omega) (by decide)
  have hStore192 := hStoreMem_win 192 (by omega) (by decide)
  have hStore200 := hStoreMem_win 200 (by omega) (by decide)
  have hStore208 := hStoreMem_win 208 (by omega) (by decide)
  have hadd_store : ∀ off, off + 8 ≤ 2224 → addr a.store + BitVec.ofNat 64 off = addr (a.store + off) :=
    fun off hoff => addr_add_nat a.store off (by unfold Fits at hStoreFit'; omega)
  have hnr : ∀ off, (off = 0x02 ∨ off = 0x06 ∨ off = 0x0a ∨ off = 0x0e ∨ off = 0x12 ∨
      off = 0x1a ∨ off = 0x1e ∨ off = 0x22 ∨ off = 0x26 ∨ off = 0x2a ∨ off = 0x2e ∨
      off = 0x32 ∨ off = 0x36 ∨ off = 0x3a ∨ off = 0x3e ∨ off = 0x46 ∨ off = 0x4a) →
      isRVC ((linkedByte a.preset imm11 (off + 1)).append (linkedByte a.preset imm11 off)) = false := by
    intro off hoff
    rcases hoff with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl <;>
      · simp (config := {decide := true}) only [linkedByte, ite_false, ite_true]
        cases a.preset <;> decide
  -- Step 0: +0x00 c.ld a2, 8(a0)
  obtain ⟨m1, hm1, hb1, hag1⟩ := step_rvc_ld e.sail e.cpu e.base hAgree0 hBoard0 hWin0 hBa0 hCode0 hImgRead0
    0x00 (by decide) (by decide) (by decide) 0x6510#16 (.Cregidx 4#3) 12#5
    (rw_00 a.preset imm11) (by decide) (dec_cld4 e.sail hBoard0) rfl hPc0
    (by simpa [hA0, hadd_store 8 (by omega)] using hStore8.1)
    (by simpa [hA0, hadd_store 8 (by omega)] using hStore8.2.1)
    (by simpa [hA0, hadd_store 8 (by omega)] using hStore8.2.2)
  let s1 := cpuStep e.cpu (iCld (.Cregidx 4#3))
  have hs1_def : s1 = cpuPut (cpuAdvance e.cpu 2) 12#5 (read64Mem e.cpu.mem (e.cpu.reg 10#5 + 8#64)) := rfl
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 0x02 := by rw [hs1_def]; simp [cpuPut, writeRegCpu, cpuAdvance, hPc0]
  have hs1_12 : s1.reg 12#5 = BitVec.ofNat 64 (storeTimeMs m a) := by
    rw [hs1_def, cpuPut_reg_eq _ (by decide), hA0, hadd_store 8 (by omega)]
    rw [show e.cpu.mem = m from funext hMem0]
    exact read64Mem_eq_ofNat_u64At m (a.store + 8) (by unfold Fits at hStoreFit' ⊢; omega)
  have hs1_10 : s1.reg 10#5 = addr a.store := by rw [hs1_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hA0]
  have hs1_11 : s1.reg 11#5 = addr a.timeMs := by rw [hs1_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hA1]
  have hs1_mem : s1.mem = e.cpu.mem := by rw [hs1_def, cpuPut_mem, cpuAdvance_mem]
  have hs1_pres : ∀ r ∈ lp64dPreservedRegs, s1.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := fun r hr => by
    rw [hs1_def, cpuPut_reg_ne _ (lp64dPreserved_ne_0 hr) (by intro h; have ht := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at ht; simp only [lp64dPreservedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr; omega), cpuAdvance_reg]
  have hs1_ra : s1.reg 1#5 = e.cpu.reg 1#5 := by rw [hs1_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]
  have hs1_sp : s1.reg 2#5 = e.cpu.reg 2#5 := by rw [hs1_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]
  -- Step 1: +0x02 ld a6, 16(a0)
  obtain ⟨m2, hm2, hb2, hag2⟩ := step_base_ld m1 s1 e.base hag1 hb1 hWin0 hBa0
    (fun i hi => by rw [hs1_mem]; exact hCode0 i hi) hImgRead0
    0x02 (by decide) (by decide) (by decide) 0x01053803#32 16#12 10#5 16#5
    (rw_02 a.preset imm11) (hnr 0x02 (by simp)) (dec_02 m1 hb1) hs1_pc
    (by simpa [hs1_10, hadd_store 16 (by omega)] using hStore16.1)
    (by simpa [hs1_10, hadd_store 16 (by omega)] using hStore16.2.1)
    (by simpa [hs1_10, hadd_store 16 (by omega)] using hStore16.2.2)
  let s2 := cpuStep s1 (iLd 16#12 10#5 16#5)
  have hs2_def : s2 = cpuPut (cpuAdvance s1 4) 16#5 (read64Mem s1.mem (s1.reg 10#5 + 16#64)) := rfl
  have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 0x06 := by rw [hs2_def]; simp [cpuPut, writeRegCpu, cpuAdvance, hs1_pc, pc_adv]
  have hs2_16 : s2.reg 16#5 = BitVec.ofNat 64 (genesisTimeMs m a) := by
    rw [hs2_def, cpuPut_reg_eq _ (by decide), hs1_10, hadd_store 16 (by omega), hs1_mem]
    rw [show e.cpu.mem = m from funext hMem0]
    exact read64Mem_eq_ofNat_u64At m (a.store + 16) (by unfold Fits at hStoreFit' ⊢; omega)
  have hs2_12 : s2.reg 12#5 = BitVec.ofNat 64 (storeTimeMs m a) := by rw [hs2_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs1_12]
  have hs2_10 : s2.reg 10#5 = addr a.store := by rw [hs2_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs1_10]
  have hs2_11 : s2.reg 11#5 = addr a.timeMs := by rw [hs2_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs1_11]
  have hs2_mem : s2.mem = e.cpu.mem := by rw [hs2_def, cpuPut_mem, cpuAdvance_mem, hs1_mem]
  have hs2_pres : ∀ r ∈ lp64dPreservedRegs, s2.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := fun r hr => by
    rw [hs2_def, cpuPut_reg_ne _ (lp64dPreserved_ne_0 hr) (by intro h; have ht := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at ht; simp only [lp64dPreservedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr; omega), cpuAdvance_reg]; exact hs1_pres r hr
  have hs2_ra : s2.reg 1#5 = e.cpu.reg 1#5 := by rw [hs2_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs1_ra]
  have hs2_sp : s2.reg 2#5 = e.cpu.reg 2#5 := by rw [hs2_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs1_sp]
  -- Step 2: +0x06 bltu a2, a6, +74 (-> +0x50)
  have hal_06 : Sail.BitVec.access (s2.pc + (74#13 : BitVec 13).signExtend 64) 0 = 0#1 := by
    rw [hs2_pc, BitVec.add_assoc, show BitVec.ofNat 64 0x06 + (74#13 : BitVec 13).signExtend 64 = BitVec.ofNat 64 0x50 from by decide]
    exact pc_aligned2_of_add e.base hBa0 hWin0 0x50 (by decide) (by decide)
  obtain ⟨m3, hm3, hb3, hag3⟩ := step_base_bltu m2 s2 e.base hag2 hb2 hWin0 hBa0
    (fun i hi => by rw [hs2_mem]; exact hCode0 i hi) hImgRead0
    0x06 (by decide) (by decide) (by decide) 0x05066563#32 74#13 16#5 12#5
    (rw_06 a.preset imm11) (hnr 0x06 (by simp)) (dec_06 m2 hb2) hs2_pc hal_06
  let s3 := cpuStep s2 (iBltu 74#13 16#5 12#5)
  have hs3_def : s3 = (if (s2.reg 12#5).toNat < (s2.reg 16#5).toNat then { s2 with pc := s2.pc + (74#13 : BitVec 13).signExtend 64 }
      else cpuAdvance s2 4) := rfl
  have h12_nat : (s2.reg 12#5).toNat = storeTimeMs m a := by
    rw [hs2_12, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (OnTickPerSlot.u64At_lt m _)
  have h16_nat : (s2.reg 16#5).toNat = genesisTimeMs m a := by
    rw [hs2_16, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (OnTickPerSlot.u64At_lt m _)
  have hda0 : dataAccessesAt e.cpu (iCld (.Cregidx 4#3)) = [⟨false, addr (a.store + 8), 8⟩] := by
    simp [dataAccessesAt, hA0, hadd_store 8 (by omega)]
  have hda1 : dataAccessesAt s1 (iLd 16#12 10#5 16#5) = [⟨false, addr (a.store + 16), 8⟩] := by
    simp [dataAccessesAt, hs1_10, hadd_store 16 (by omega)]
  have hda2 : dataAccessesAt s2 (iBltu 74#13 16#5 12#5) = [] := rfl
  -- Branch 1: storeTimeMs < genesisTimeMs (early return at +0x50)
  by_cases hprev_lt : storeTimeMs m a < genesisTimeMs m a
  · have hlt2 : (s2.reg 12#5).toNat < (s2.reg 16#5).toNat := by rw [h12_nat, h16_nat]; exact hprev_lt
    have hs3_eq : s3 = { s2 with pc := s2.pc + (74#13 : BitVec 13).signExtend 64 } := by rw [hs3_def]; simp only [hlt2, ↓reduceIte]
    have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 0x50 := by
      rw [hs3_eq, hs2_pc, BitVec.add_assoc, show BitVec.ofNat 64 0x06 + (74#13 : BitVec 13).signExtend 64 = BitVec.ofNat 64 0x50 from by decide]
    have hs3_mem : s3.mem = e.cpu.mem := by rw [hs3_eq, cpu_with_pc_mem, hs2_mem]
    have hs3_ra : s3.reg 1#5 = e.cpu.reg 1#5 := by rw [hs3_eq, cpu_with_pc_reg, hs2_ra]
    have hs3_sp : s3.reg 2#5 = e.cpu.reg 2#5 := by rw [hs3_eq, cpu_with_pc_reg, hs2_sp]
    obtain ⟨m4, hm4, _, hag4⟩ := step_rvc_jr m3 s3 e.base hag3 hb3 hWin0 hBa0
      (fun i hi => by rw [hs3_mem]; exact hCode0 i hi) hImgRead0
      0x50 (by decide) (by decide) (by decide) (rw_50 a.preset imm11) hs3_pc
      (by rw [hs3_ra]; exact hadm.raEven)
    let s4 := cpuStep s3 iJr
    have hwalk : SailWalk e.canRead e.sail e.cpu m4 s4
        [⟨e.cpu.pc, e.cpu.reg 2#5, dataAccessesAt e.cpu (iCld (.Cregidx 4#3)), none⟩,
         ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 (iLd 16#12 10#5 16#5), none⟩,
         ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 (iBltu 74#13 16#5 12#5), none⟩,
         ⟨s3.pc, s3.reg 2#5, dataAccessesAt s3 iJr, none⟩] :=
      sailWalk_prepend rfl rfl hm1 rfl hag1
        (sailWalk_prepend rfl rfl hm2 rfl hag2
          (sailWalk_prepend rfl rfl hm3 rfl hag3
            (SailWalk.done rfl hm4 rfl hag4)))
    have hs4_mem : ∀ p, s4.mem p = m p := fun p => by
      dsimp only [s4]; rw [cpuStep_jr_mem, hs3_mem]; exact hMem0 p
    refine ⟨m4, s4, _, hwalk, ?_, ?_, ?_, ?_, ?_⟩
    · refine
        { result := by dsimp only [spec, OnTickPerSlot.spec, OnTickPerSlot.result, project]; rw [ref_underflow hprev_lt]; exact hs4_mem
          writes := fun p hp => by
            dsimp only [project, dataBytes] at hp
            simp [hda0, hda1, hda2, show dataAccessesAt s3 iJr = [] from rfl] at hp
          reads := fun p hp => by
            dsimp only [project] at hp
            obtain ⟨da, hda, _, hpin⟩ := mem_dataBytes_exists _ _ _ _ hp
            simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hda0, hda1, hda2,
              show dataAccessesAt s3 iJr = [] from rfl, List.mem_append, List.mem_cons,
              List.not_mem_nil, or_false] at hda
            rcases hda with rfl | rfl <;>
              simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hpin <;>
              rcases hpin with ⟨j, hj, rfl⟩ <;>
              left <;> change Within a.store STORE_FIXED _ <;> unfold Within <;>
              first
              | (rw [addr_add_nat (a.store + 8) j (by unfold Fits at hStoreFit'; omega),
                  addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hStoreFit'; omega)]; omega)
              | (rw [addr_add_nat (a.store + 16) j (by unfold Fits at hStoreFit'; omega),
                  addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hStoreFit'; omega)]; omega)
          unchanged := fun p _ _ _ => hs4_mem p
          rollback := fun _ p hp => False.elim hp
          noFailedEffects := fun _ => rfl
          calls := by dsimp only [project]; rw [calls_eq_nil_of_all _ _ (by simp)]; intro c hc; cases hc
          stack := by dsimp only [project]; rw [stackUse_zero_of_all _ _ (by simp [hs1_sp, hs2_sp, hs3_sp])]; simp [spec]
          steps := by dsimp only [project]; simp [stepBound]
          effects := rfl }
    · refine ⟨?_, fun r hr => ?_⟩
      · change (s3.reg 1#5 &&& ~~~(1 : Addr)) = e.cpu.reg 1#5
        rw [hs3_ra]; exact and_not_one_of_even hadm.raEven
      · change s3.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)
        rw [hs3_eq, cpu_with_pc_reg]; exact hs2_pres r hr
    · simp [expectedAccesses, hprev_lt, hda0, hda1, hda2, show dataAccessesAt s3 iJr = [] from rfl]
    · simp [expectedSteps, hprev_lt]
    · simp [hs1_sp, hs2_sp, hs3_sp]
  -- Non-underflow path: genesisTimeMs ≤ storeTimeMs
  · have hprev_le : genesisTimeMs m a ≤ storeTimeMs m a := by omega
    have hnlt2 : ¬((s2.reg 12#5).toNat < (s2.reg 16#5).toNat) := by rw [h12_nat, h16_nat]; omega
    have hs3_eq : s3 = cpuAdvance s2 4 := by rw [hs3_def, ite_eq_right (fun h_abs => absurd h_abs hnlt2)]
    have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 0x0a := by rw [hs3_eq, cpuAdvance, hs2_pc, pc_adv]
    have hs3_12 : s3.reg 12#5 = BitVec.ofNat 64 (storeTimeMs m a) := by rw [hs3_eq, cpuAdvance_reg, hs2_12]
    have hs3_16 : s3.reg 16#5 = BitVec.ofNat 64 (genesisTimeMs m a) := by rw [hs3_eq, cpuAdvance_reg, hs2_16]
    have hs3_10 : s3.reg 10#5 = addr a.store := by rw [hs3_eq, cpuAdvance_reg, hs2_10]
    have hs3_11 : s3.reg 11#5 = addr a.timeMs := by rw [hs3_eq, cpuAdvance_reg, hs2_11]
    have hs3_mem : s3.mem = e.cpu.mem := by rw [hs3_eq, cpuAdvance_mem, hs2_mem]
    have hs3_pres : ∀ r ∈ lp64dPreservedRegs, s3.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := fun r hr => by
      rw [hs3_eq, cpuAdvance_reg]; exact hs2_pres r hr
    have hs3_ra : s3.reg 1#5 = e.cpu.reg 1#5 := by rw [hs3_eq, cpuAdvance_reg, hs2_ra]
    have hs3_sp : s3.reg 2#5 = e.cpu.reg 2#5 := by rw [hs3_eq, cpuAdvance_reg, hs2_sp]
    -- Step 3: +0x0a sub a2, a2, a6
    obtain ⟨m4, hm4, hb4, hag4⟩ := step_base_sub m3 s3 e.base hag3 hb3 hWin0 hBa0
      (fun i hi => by rw [hs3_mem]; exact hCode0 i hi) hImgRead0
      0x0a (by decide) (by decide) (by decide) 0x41060633#32 16#5 12#5 12#5
      (rw_0a a.preset imm11) (hnr 0x0a (by simp)) (dec_0a m3 hb3) hs3_pc
    let s4 := cpuStep s3 (iSub 16#5 12#5 12#5)
    have hs4_def : s4 = cpuPut (cpuAdvance s3 4) 12#5 (s3.reg 12#5 - s3.reg 16#5) := rfl
    have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 0x0e := by rw [hs4_def]; simp [cpuPut, writeRegCpu, cpuAdvance, hs3_pc, pc_adv]
    have hs4_12 : s4.reg 12#5 = BitVec.ofNat 64 (storeTimeMs m a - genesisTimeMs m a) := by
      rw [hs4_def, cpuPut_reg_eq _ (by decide), hs3_12, hs3_16]
      exact bv_sub_ofNat hprev_le (OnTickPerSlot.u64At_lt m _)
    have hs4_10 : s4.reg 10#5 = addr a.store := by rw [hs4_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs3_10]
    have hs4_11 : s4.reg 11#5 = addr a.timeMs := by rw [hs4_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs3_11]
    have hs4_mem : s4.mem = e.cpu.mem := by rw [hs4_def, cpuPut_mem, cpuAdvance_mem, hs3_mem]
    have hs4_pres : ∀ r ∈ lp64dPreservedRegs, s4.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := fun r hr => by
      rw [hs4_def, cpuPut_reg_ne _ (lp64dPreserved_ne_0 hr) (by intro h; have ht := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at ht; simp only [lp64dPreservedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr; omega), cpuAdvance_reg]; exact hs3_pres r hr
    have hs4_ra : s4.reg 1#5 = e.cpu.reg 1#5 := by rw [hs4_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs3_ra]
    have hs4_sp : s4.reg 2#5 = e.cpu.reg 2#5 := by rw [hs4_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs3_sp]
    -- Step 4: +0x0e ld a6, 416(a0)
    obtain ⟨m5, hm5, hb5, hag5⟩ := step_base_ld m4 s4 e.base hag4 hb4 hWin0 hBa0
      (fun i hi => by rw [hs4_mem]; exact hCode0 i hi) hImgRead0
      0x0e (by decide) (by decide) (by decide) 0x1a053803#32 416#12 10#5 16#5
      (rw_0e a.preset imm11) (hnr 0x0e (by simp)) (dec_0e m4 hb4) hs4_pc
      (by simpa [hs4_10, hadd_store 416 (by omega)] using hStore416.1)
      (by simpa [hs4_10, hadd_store 416 (by omega)] using hStore416.2.1)
      (by simpa [hs4_10, hadd_store 416 (by omega)] using hStore416.2.2)
    let s5 := cpuStep s4 (iLd 416#12 10#5 16#5)
    have hs5_def : s5 = cpuPut (cpuAdvance s4 4) 16#5 (read64Mem s4.mem (s4.reg 10#5 + 416#64)) := rfl
    have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 0x12 := by rw [hs5_def]; simp [cpuPut, writeRegCpu, cpuAdvance, hs4_pc, pc_adv]
    have hs5_16 : s5.reg 16#5 = BitVec.ofNat 64 (slotDurationMs m a) := by
      rw [hs5_def, cpuPut_reg_eq _ (by decide), hs4_10, hadd_store 416 (by omega), hs4_mem]
      rw [show e.cpu.mem = m from funext hMem0]
      exact read64Mem_eq_ofNat_u64At m (a.store + 416) (by unfold Fits at hStoreFit' ⊢; omega)
    have hs5_12 : s5.reg 12#5 = BitVec.ofNat 64 (storeTimeMs m a - genesisTimeMs m a) := by rw [hs5_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs4_12]
    have hs5_10 : s5.reg 10#5 = addr a.store := by rw [hs5_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs4_10]
    have hs5_11 : s5.reg 11#5 = addr a.timeMs := by rw [hs5_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs4_11]
    have hs5_mem : s5.mem = e.cpu.mem := by rw [hs5_def, cpuPut_mem, cpuAdvance_mem, hs4_mem]
    have hs5_pres : ∀ r ∈ lp64dPreservedRegs, s5.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := fun r hr => by
      rw [hs5_def, cpuPut_reg_ne _ (lp64dPreserved_ne_0 hr) (by intro h; have ht := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at ht; simp only [lp64dPreservedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr; omega), cpuAdvance_reg]; exact hs4_pres r hr
    have hs5_ra : s5.reg 1#5 = e.cpu.reg 1#5 := by rw [hs5_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs4_ra]
    have hs5_sp : s5.reg 2#5 = e.cpu.reg 2#5 := by rw [hs5_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs4_sp]
    have hdur_nz64 : s5.reg 16#5 ≠ 0#64 := by
      rw [hs5_16]; intro heq
      have ht := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_ofNat, slotDurationMs, Nat.mod_eq_of_lt (OnTickPerSlot.u64At_lt m _),
        show (0#64 : Addr).toNat = 0 from rfl] at ht
      exact hDurNz ht
    -- Step 5: +0x12 divu a2, a2, a6
    obtain ⟨m6, hm6, hb6, hag6⟩ := step_base_divu m5 s5 e.base hag5 hb5 hWin0 hBa0
      (fun i hi => by rw [hs5_mem]; exact hCode0 i hi) hImgRead0
      0x12 (by decide) (by decide) (by decide) 0x03065633#32 16#5 12#5 12#5
      (rw_12 a.preset imm11) (hnr 0x12 (by simp)) (dec_12 m5 hb5) hs5_pc hdur_nz64
    let s6 := cpuStep s5 (iDivu 16#5 12#5 12#5)
    have hs6_def : s6 = cpuPut (cpuAdvance s5 4) 12#5 (BitVec.ofNat 64 ((s5.reg 12#5).toNat / (s5.reg 16#5).toNat)) := rfl
    have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 0x16 := by rw [hs6_def]; simp [cpuPut, writeRegCpu, cpuAdvance, hs5_pc, pc_adv]
    have hs6_12 : s6.reg 12#5 = BitVec.ofNat 64 (prevSlot m a) := by
      rw [hs6_def, cpuPut_reg_eq _ (by decide), hs5_12, hs5_16]
      have hlt_sub : storeTimeMs m a - genesisTimeMs m a < 2 ^ 64 := by have := OnTickPerSlot.u64At_lt m (a.store + 8); omega
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt_sub, BitVec.toNat_ofNat]; simp only [slotDurationMs, Nat.mod_eq_of_lt (OnTickPerSlot.u64At_lt m _)]
      rfl
    have hs6_10 : s6.reg 10#5 = addr a.store := by rw [hs6_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs5_10]
    have hs6_11 : s6.reg 11#5 = addr a.timeMs := by rw [hs6_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs5_11]
    have hs6_mem : s6.mem = e.cpu.mem := by rw [hs6_def, cpuPut_mem, cpuAdvance_mem, hs5_mem]
    have hs6_pres : ∀ r ∈ lp64dPreservedRegs, s6.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := fun r hr => by
      rw [hs6_def, cpuPut_reg_ne _ (lp64dPreserved_ne_0 hr) (by intro h; have ht := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at ht; simp only [lp64dPreservedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr; omega), cpuAdvance_reg]; exact hs5_pres r hr
    have hs6_ra : s6.reg 1#5 = e.cpu.reg 1#5 := by rw [hs6_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs5_ra]
    have hs6_sp : s6.reg 2#5 = e.cpu.reg 2#5 := by rw [hs6_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs5_sp]
    -- Step 6: +0x16 c.sd a1, 8(a0)
    obtain ⟨m7, hm7, hb7, hag7⟩ := step_rvc_sd m6 s6 e.base hag6 hb6 hWin0 hBa0
      (fun i hi => by rw [hs6_mem]; exact hCode0 i hi) hImgRead0
      0x16 (by decide) (by decide) (by decide) (rw_16 a.preset imm11) hs6_pc
      (by simpa [hs6_10, hadd_store 8 (by omega)] using hStore8.1)
      (by simpa [hs6_10, hadd_store 8 (by omega)] using hStore8.2.1)
    let s7 := cpuStep s6 iCsd
    have hs7_def : s7 = { cpuAdvance s6 2 with mem := store64Mem s6.mem (s6.reg 10#5 + 8#64) (s6.reg 11#5) } := rfl
    have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 0x18 := by rw [hs7_def]; simp [cpuAdvance, hs6_pc, pc_adv]
    have hs7_12 : s7.reg 12#5 = BitVec.ofNat 64 (prevSlot m a) := by rw [hs7_def, cpu_with_mem_reg, cpuAdvance_reg, hs6_12]
    have hs7_10 : s7.reg 10#5 = addr a.store := by rw [hs7_def, cpu_with_mem_reg, cpuAdvance_reg, hs6_10]
    have hs7_11 : s7.reg 11#5 = addr a.timeMs := by rw [hs7_def, cpu_with_mem_reg, cpuAdvance_reg, hs6_11]
    have hs7_pres : ∀ r ∈ lp64dPreservedRegs, s7.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := fun r hr => by
      rw [hs7_def, cpu_with_mem_reg, cpuAdvance_reg]; exact hs6_pres r hr
    have hs7_ra : s7.reg 1#5 = e.cpu.reg 1#5 := by rw [hs7_def, cpu_with_mem_reg, cpuAdvance_reg, hs6_ra]
    have hs7_sp : s7.reg 2#5 = e.cpu.reg 2#5 := by rw [hs7_def, cpu_with_mem_reg, cpuAdvance_reg, hs6_sp]
    have hs7_mem_def : s7.mem = store64Mem m (addr (a.store + 8)) (addr a.timeMs) := by
      rw [hs7_def, hs6_10, hadd_store 8 (by omega), hs6_11, hs6_mem, show e.cpu.mem = m from funext hMem0]
    have hs7_mem_out : ∀ p, ¬Within (a.store + 8) 8 p → s7.mem p = m p := fun p hnp => by
      rw [hs7_mem_def]
      exact store64Mem_write_outside m (addr (a.store + 8)) (addr a.timeMs) p
        (by rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hStoreFit'; omega)]; unfold Fits at hStoreFit'; omega)
        (fun hw => hnp (by unfold Within at hw ⊢; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hStoreFit'; omega)] at hw; omega))
    have hs7_code : ∀ i < textBytes, s7.mem (e.base + BitVec.ofNat 64 i) = linkedByte a.preset imm11 i := fun i hi => by
      have hnot : ¬Within (a.store + 8) 8 (e.base + BitVec.ofNat 64 i) := fun hw => by
        have hw0 : spec.writable m a (e.base + BitVec.ofNat 64 i) := Or.inl hw
        have hda := hadm.dataApart _ hw0
        apply hda
        have htb_eq : bytes0.size = textBytes := rfl
        unfold image Within; rw [hTextEq, htb_eq]
        have hnw : e.base.toNat + textBytes ≤ 2 ^ 64 := by have := hWin0.noWrap; unfold fetchTextBytes textBytes at *; omega
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : e.base.toNat + i < 2 ^ 64)]
        omega
      rw [hs7_mem_out _ hnot, ← hMem0]; exact hCode0 i hi
    -- Step 7: +0x18 c.ld a3, 8(a0)
    obtain ⟨m8, hm8, hb8, hag8⟩ := step_rvc_ld m7 s7 e.base hag7 hb7 hWin0 hBa0 hs7_code hImgRead0
      0x18 (by decide) (by decide) (by decide) 0x6514#16 (.Cregidx 5#3) 13#5
      (rw_18 a.preset imm11) (by decide) (dec_cld5 m7 hb7) rfl hs7_pc
      (by simpa [hs7_10, hadd_store 8 (by omega)] using hStore8.1)
      (by simpa [hs7_10, hadd_store 8 (by omega)] using hStore8.2.1)
      (by simpa [hs7_10, hadd_store 8 (by omega)] using hStore8.2.2)
    let s8 := cpuStep s7 (iCld (.Cregidx 5#3))
    have hs8_def : s8 = cpuPut (cpuAdvance s7 2) 13#5 (read64Mem s7.mem (s7.reg 10#5 + 8#64)) := rfl
    have hs8_pc : s8.pc = e.base + BitVec.ofNat 64 0x1a := by rw [hs8_def]; simp [cpuPut, writeRegCpu, cpuAdvance, hs7_pc, pc_adv]
    have hs8_13 : s8.reg 13#5 = addr a.timeMs := by
      rw [hs8_def, cpuPut_reg_eq _ (by decide), hs7_10, hadd_store 8 (by omega), hs7_mem_def]
      exact read64Mem_store64Mem_eq m (a.store + 8) (addr a.timeMs)
        (by unfold Fits at hStoreFit' ⊢; omega)
    have hs8_12 : s8.reg 12#5 = BitVec.ofNat 64 (prevSlot m a) := by rw [hs8_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs7_12]
    have hs8_10 : s8.reg 10#5 = addr a.store := by rw [hs8_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs7_10]
    have hs8_11 : s8.reg 11#5 = addr a.timeMs := by rw [hs8_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs7_11]
    have hs8_mem : s8.mem = s7.mem := by rw [hs8_def, cpuPut_mem, cpuAdvance_mem]
    have hs8_pres : ∀ r ∈ lp64dPreservedRegs, s8.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := fun r hr => by
      rw [hs8_def, cpuPut_reg_ne _ (lp64dPreserved_ne_0 hr) (by intro h; have ht := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at ht; simp only [lp64dPreservedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr; omega), cpuAdvance_reg]; exact hs7_pres r hr
    have hs8_ra : s8.reg 1#5 = e.cpu.reg 1#5 := by rw [hs8_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs7_ra]
    have hs8_sp : s8.reg 2#5 = e.cpu.reg 2#5 := by rw [hs8_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs7_sp]
    -- Step 8: +0x1a ld a6, 16(a0)
    obtain ⟨m9, hm9, hb9, hag9⟩ := step_base_ld m8 s8 e.base hag8 hb8 hWin0 hBa0
      (fun i hi => by rw [hs8_mem]; exact hs7_code i hi) hImgRead0
      0x1a (by decide) (by decide) (by decide) 0x01053803#32 16#12 10#5 16#5
      (rw_1a a.preset imm11) (hnr 0x1a (by simp)) (dec_02 m8 hb8) hs8_pc
      (by simpa [hs8_10, hadd_store 16 (by omega)] using hStore16.1)
      (by simpa [hs8_10, hadd_store 16 (by omega)] using hStore16.2.1)
      (by simpa [hs8_10, hadd_store 16 (by omega)] using hStore16.2.2)
    let s9 := cpuStep s8 (iLd 16#12 10#5 16#5)
    have hs9_def : s9 = cpuPut (cpuAdvance s8 4) 16#5 (read64Mem s8.mem (s8.reg 10#5 + 16#64)) := rfl
    have hs9_pc : s9.pc = e.base + BitVec.ofNat 64 0x1e := by rw [hs9_def]; simp [cpuPut, writeRegCpu, cpuAdvance, hs8_pc, pc_adv]
    have hs9_16 : s9.reg 16#5 = BitVec.ofNat 64 (genesisTimeMs m a) := by
      rw [hs9_def, cpuPut_reg_eq _ (by decide), hs8_10, hadd_store 16 (by omega), hs8_mem]
      have heq16 : read64Mem s7.mem (addr (a.store + 16)) = read64Mem m (addr (a.store + 16)) := by
        have h8 : ∀ j < 8, s7.mem (addr (a.store + 16) + BitVec.ofNat 64 j) =
            m (addr (a.store + 16) + BitVec.ofNat 64 j) := fun j hj => by
          rw [addr_add_nat (a.store + 16) j (by unfold Fits at hStoreFit'; omega)]
          apply hs7_mem_out
          unfold Within; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hStoreFit'; omega)]; omega
        simp only [read64Mem, h8 7 (by omega), h8 6 (by omega), h8 5 (by omega), h8 4 (by omega),
          h8 3 (by omega), h8 2 (by omega), h8 1 (by omega), by simpa [BitVec.add_zero] using h8 0 (by omega)]
      rw [heq16]; exact read64Mem_eq_ofNat_u64At m (a.store + 16) (by unfold Fits at hStoreFit' ⊢; omega)
    have hs9_13 : s9.reg 13#5 = addr a.timeMs := by rw [hs9_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs8_13]
    have hs9_12 : s9.reg 12#5 = BitVec.ofNat 64 (prevSlot m a) := by rw [hs9_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs8_12]
    have hs9_10 : s9.reg 10#5 = addr a.store := by rw [hs9_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs8_10]
    have hs9_mem : s9.mem = s7.mem := by rw [hs9_def, cpuPut_mem, cpuAdvance_mem, hs8_mem]
    have hs9_pres : ∀ r ∈ lp64dPreservedRegs, s9.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := fun r hr => by
      rw [hs9_def, cpuPut_reg_ne _ (lp64dPreserved_ne_0 hr) (by intro h; have ht := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at ht; simp only [lp64dPreservedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr; omega), cpuAdvance_reg]; exact hs8_pres r hr
    have hs9_ra : s9.reg 1#5 = e.cpu.reg 1#5 := by rw [hs9_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs8_ra]
    have hs9_sp : s9.reg 2#5 = e.cpu.reg 2#5 := by rw [hs9_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs8_sp]
    -- Step 9: +0x1e bltu a3, a6, +50 (never taken under entry hCurrGe)
    have hal_1e : Sail.BitVec.access (s9.pc + (50#13 : BitVec 13).signExtend 64) 0 = 0#1 := by
      rw [hs9_pc, BitVec.add_assoc, show BitVec.ofNat 64 0x1e + (50#13 : BitVec 13).signExtend 64 = BitVec.ofNat 64 0x50 from by decide]
      exact pc_aligned2_of_add e.base hBa0 hWin0 0x50 (by decide) (by decide)
    obtain ⟨m10, hm10, hb10, hag10⟩ := step_base_bltu m9 s9 e.base hag9 hb9 hWin0 hBa0
      (fun i hi => by rw [hs9_mem]; exact hs7_code i hi) hImgRead0
      0x1e (by decide) (by decide) (by decide) 0x0306e963#32 50#13 16#5 13#5
      (rw_1e a.preset imm11) (hnr 0x1e (by simp)) (dec_1e m9 hb9) hs9_pc hal_1e
    let s10 := cpuStep s9 (iBltu 50#13 16#5 13#5)
    have hnlt13 : ¬((s9.reg 13#5).toNat < (s9.reg 16#5).toNat) := by
      rw [hs9_13, hs9_16, addr, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hTimeLt]
      have hglt : genesisTimeMs m a < 2 ^ 64 := OnTickPerSlot.u64At_lt m _
      rw [Nat.mod_eq_of_lt hglt]; omega
    have hs10_eq : s10 = cpuAdvance s9 4 := by dsimp only [s10, cpuStep]; rw [ite_eq_right (fun h_abs => absurd h_abs hnlt13)]
    have hs10_pc : s10.pc = e.base + BitVec.ofNat 64 0x22 := by rw [hs10_eq, cpuAdvance, hs9_pc, pc_adv]
    have hs10_13 : s10.reg 13#5 = addr a.timeMs := by rw [hs10_eq, cpuAdvance_reg, hs9_13]
    have hs10_16 : s10.reg 16#5 = BitVec.ofNat 64 (genesisTimeMs m a) := by rw [hs10_eq, cpuAdvance_reg, hs9_16]
    have hs10_12 : s10.reg 12#5 = BitVec.ofNat 64 (prevSlot m a) := by rw [hs10_eq, cpuAdvance_reg, hs9_12]
    have hs10_10 : s10.reg 10#5 = addr a.store := by rw [hs10_eq, cpuAdvance_reg, hs9_10]
    have hs10_mem : s10.mem = s7.mem := by rw [hs10_eq, cpuAdvance_mem, hs9_mem]
    have hs10_pres : ∀ r ∈ lp64dPreservedRegs, s10.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := fun r hr => by
      rw [hs10_eq, cpuAdvance_reg]; exact hs9_pres r hr
    have hs10_ra : s10.reg 1#5 = e.cpu.reg 1#5 := by rw [hs10_eq, cpuAdvance_reg, hs9_ra]
    have hs10_sp : s10.reg 2#5 = e.cpu.reg 2#5 := by rw [hs10_eq, cpuAdvance_reg, hs9_sp]
    -- Step 10: +0x22 sub a3, a3, a6
    obtain ⟨m11, hm11, hb11, hag11⟩ := step_base_sub m10 s10 e.base hag10 hb10 hWin0 hBa0
      (fun i hi => by rw [hs10_mem]; exact hs7_code i hi) hImgRead0
      0x22 (by decide) (by decide) (by decide) 0x410686b3#32 16#5 13#5 13#5
      (rw_22 a.preset imm11) (hnr 0x22 (by simp)) (dec_22 m10 hb10) hs10_pc
    let s11 := cpuStep s10 (iSub 16#5 13#5 13#5)
    have hs11_def : s11 = cpuPut (cpuAdvance s10 4) 13#5 (s10.reg 13#5 - s10.reg 16#5) := rfl
    have hs11_pc : s11.pc = e.base + BitVec.ofNat 64 0x26 := by rw [hs11_def]; simp [cpuPut, writeRegCpu, cpuAdvance, hs10_pc, pc_adv]
    have hs11_13 : s11.reg 13#5 = BitVec.ofNat 64 (a.timeMs - genesisTimeMs m a) := by
      rw [hs11_def, cpuPut_reg_eq _ (by decide), hs10_13, hs10_16]
      exact bv_sub_ofNat hCurrGe hTimeLt
    have hs11_12 : s11.reg 12#5 = BitVec.ofNat 64 (prevSlot m a) := by rw [hs11_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs10_12]
    have hs11_10 : s11.reg 10#5 = addr a.store := by rw [hs11_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs10_10]
    have hs11_mem : s11.mem = s7.mem := by rw [hs11_def, cpuPut_mem, cpuAdvance_mem, hs10_mem]
    have hs11_pres : ∀ r ∈ lp64dPreservedRegs, s11.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := fun r hr => by
      rw [hs11_def, cpuPut_reg_ne _ (lp64dPreserved_ne_0 hr) (by intro h; have ht := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at ht; simp only [lp64dPreservedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr; omega), cpuAdvance_reg]; exact hs10_pres r hr
    have hs11_ra : s11.reg 1#5 = e.cpu.reg 1#5 := by rw [hs11_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs10_ra]
    have hs11_sp : s11.reg 2#5 = e.cpu.reg 2#5 := by rw [hs11_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs10_sp]
    -- Step 11: +0x26 ld a6, 416(a0)
    obtain ⟨m12, hm12, hb12, hag12⟩ := step_base_ld m11 s11 e.base hag11 hb11 hWin0 hBa0
      (fun i hi => by rw [hs11_mem]; exact hs7_code i hi) hImgRead0
      0x26 (by decide) (by decide) (by decide) 0x1a053803#32 416#12 10#5 16#5
      (rw_26 a.preset imm11) (hnr 0x26 (by simp)) (dec_0e m11 hb11) hs11_pc
      (by simpa [hs11_10, hadd_store 416 (by omega)] using hStore416.1)
      (by simpa [hs11_10, hadd_store 416 (by omega)] using hStore416.2.1)
      (by simpa [hs11_10, hadd_store 416 (by omega)] using hStore416.2.2)
    let s12 := cpuStep s11 (iLd 416#12 10#5 16#5)
    have hs12_def : s12 = cpuPut (cpuAdvance s11 4) 16#5 (read64Mem s11.mem (s11.reg 10#5 + 416#64)) := rfl
    have hs12_pc : s12.pc = e.base + BitVec.ofNat 64 0x2a := by rw [hs12_def]; simp [cpuPut, writeRegCpu, cpuAdvance, hs11_pc, pc_adv]
    have hs12_16 : s12.reg 16#5 = BitVec.ofNat 64 (slotDurationMs m a) := by
      rw [hs12_def, cpuPut_reg_eq _ (by decide), hs11_10, hadd_store 416 (by omega), hs11_mem]
      have heq416 : read64Mem s7.mem (addr (a.store + 416)) = read64Mem m (addr (a.store + 416)) := by
        have h8 : ∀ j < 8, s7.mem (addr (a.store + 416) + BitVec.ofNat 64 j) =
            m (addr (a.store + 416) + BitVec.ofNat 64 j) := fun j hj => by
          rw [addr_add_nat (a.store + 416) j (by unfold Fits at hStoreFit'; omega)]
          apply hs7_mem_out
          unfold Within; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hStoreFit'; omega)]; omega
        simp only [read64Mem, h8 7 (by omega), h8 6 (by omega), h8 5 (by omega), h8 4 (by omega),
          h8 3 (by omega), h8 2 (by omega), h8 1 (by omega), by simpa [BitVec.add_zero] using h8 0 (by omega)]
      rw [heq416]; exact read64Mem_eq_ofNat_u64At m (a.store + 416) (by unfold Fits at hStoreFit' ⊢; omega)
    have hs12_13 : s12.reg 13#5 = BitVec.ofNat 64 (a.timeMs - genesisTimeMs m a) := by rw [hs12_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs11_13]
    have hs12_12 : s12.reg 12#5 = BitVec.ofNat 64 (prevSlot m a) := by rw [hs12_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs11_12]
    have hs12_10 : s12.reg 10#5 = addr a.store := by rw [hs12_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs11_10]
    have hs12_mem : s12.mem = s7.mem := by rw [hs12_def, cpuPut_mem, cpuAdvance_mem, hs11_mem]
    have hs12_pres : ∀ r ∈ lp64dPreservedRegs, s12.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := fun r hr => by
      rw [hs12_def, cpuPut_reg_ne _ (lp64dPreserved_ne_0 hr) (by intro h; have ht := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at ht; simp only [lp64dPreservedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr; omega), cpuAdvance_reg]; exact hs11_pres r hr
    have hs12_ra : s12.reg 1#5 = e.cpu.reg 1#5 := by rw [hs12_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs11_ra]
    have hs12_sp : s12.reg 2#5 = e.cpu.reg 2#5 := by rw [hs12_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs11_sp]
    have hdur_nz64' : s12.reg 16#5 ≠ 0#64 := by
      rw [hs12_16]; intro heq
      have ht := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_ofNat, slotDurationMs, Nat.mod_eq_of_lt (OnTickPerSlot.u64At_lt m _),
        show (0#64 : Addr).toNat = 0 from rfl] at ht
      exact hDurNz ht
    -- Step 12: +0x2a divu a3, a3, a6
    obtain ⟨m13, hm13, hb13, hag13⟩ := step_base_divu m12 s12 e.base hag12 hb12 hWin0 hBa0
      (fun i hi => by rw [hs12_mem]; exact hs7_code i hi) hImgRead0
      0x2a (by decide) (by decide) (by decide) 0x0306d6b3#32 16#5 13#5 13#5
      (rw_2a a.preset imm11) (hnr 0x2a (by simp)) (dec_2a m12 hb12) hs12_pc hdur_nz64'
    let s13 := cpuStep s12 (iDivu 16#5 13#5 13#5)
    have hs13_def : s13 = cpuPut (cpuAdvance s12 4) 13#5 (BitVec.ofNat 64 ((s12.reg 13#5).toNat / (s12.reg 16#5).toNat)) := rfl
    have hs13_pc : s13.pc = e.base + BitVec.ofNat 64 0x2e := by rw [hs13_def]; simp [cpuPut, writeRegCpu, cpuAdvance, hs12_pc, pc_adv]
    have hs13_13 : s13.reg 13#5 = BitVec.ofNat 64 (currSlot m a) := by
      rw [hs13_def, cpuPut_reg_eq _ (by decide), hs12_13, hs12_16]
      have hlt_sub : a.timeMs - genesisTimeMs m a < 2 ^ 64 := by omega
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt_sub, BitVec.toNat_ofNat]; simp only [slotDurationMs, Nat.mod_eq_of_lt (OnTickPerSlot.u64At_lt m _)]
      rfl
    have hs13_12 : s13.reg 12#5 = BitVec.ofNat 64 (prevSlot m a) := by rw [hs13_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs12_12]
    have hs13_10 : s13.reg 10#5 = addr a.store := by rw [hs13_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs12_10]
    have hs13_mem : s13.mem = s7.mem := by rw [hs13_def, cpuPut_mem, cpuAdvance_mem, hs12_mem]
    have hs13_pres : ∀ r ∈ lp64dPreservedRegs, s13.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := fun r hr => by
      rw [hs13_def, cpuPut_reg_ne _ (lp64dPreserved_ne_0 hr) (by intro h; have ht := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at ht; simp only [lp64dPreservedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr; omega), cpuAdvance_reg]; exact hs12_pres r hr
    have hs13_ra : s13.reg 1#5 = e.cpu.reg 1#5 := by rw [hs13_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs12_ra]
    have hs13_sp : s13.reg 2#5 = e.cpu.reg 2#5 := by rw [hs13_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs12_sp]
    -- Step 13: +0x2e bgeu a2, a3, +34 (-> +0x50)
    obtain ⟨m14, hm14, hb14, hag14⟩ := step_base_bgeu m13 s13 e.base hag13 hb13 hWin0 hBa0
      (fun i hi => by rw [hs13_mem]; exact hs7_code i hi) hImgRead0
      0x2e (by decide) (by decide) (by decide) 0x02d67163#32 34#13 13#5 12#5
      (rw_2e a.preset imm11) (hnr 0x2e (by simp)) (dec_2e m13 hb13) hs13_pc (by decide)
    let s14 := cpuStep s13 (iBgeu 34#13 13#5 12#5)
    have hprev_lt64 : prevSlot m a < 2 ^ 64 := prevSlot_lt m a
    have hcurr_lt64 : currSlot m a < 2 ^ 64 := currSlot_lt m a hTimeLt
    have h12_prev : (s13.reg 12#5).toNat = prevSlot m a := by
      rw [hs13_12, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hprev_lt64]
    have h13_curr : (s13.reg 13#5).toNat = currSlot m a := by
      rw [hs13_13, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcurr_lt64]
    have hda3 : dataAccessesAt s3 (iSub 16#5 12#5 12#5) = [] := rfl
    have hda4 : dataAccessesAt s4 (iLd 416#12 10#5 16#5) = [⟨false, addr (a.store + 416), 8⟩] := by
      simp [dataAccessesAt, hs4_10, hadd_store 416 (by omega)]
    have hda5 : dataAccessesAt s5 (iDivu 16#5 12#5 12#5) = [] := rfl
    have hda6 : dataAccessesAt s6 iCsd = [⟨true, addr (a.store + 8), 8⟩] := by
      simp [dataAccessesAt, hs6_10, hadd_store 8 (by omega)]
    have hda7 : dataAccessesAt s7 (iCld (.Cregidx 5#3)) = [⟨false, addr (a.store + 8), 8⟩] := by
      simp [dataAccessesAt, hs7_10, hadd_store 8 (by omega)]
    have hda8 : dataAccessesAt s8 (iLd 16#12 10#5 16#5) = [⟨false, addr (a.store + 16), 8⟩] := by
      simp [dataAccessesAt, hs8_10, hadd_store 16 (by omega)]
    have hda9 : dataAccessesAt s9 (iBltu 50#13 16#5 13#5) = [] := rfl
    have hda10 : dataAccessesAt s10 (iSub 16#5 13#5 13#5) = [] := rfl
    have hda11 : dataAccessesAt s11 (iLd 416#12 10#5 16#5) = [⟨false, addr (a.store + 416), 8⟩] := by
      simp [dataAccessesAt, hs11_10, hadd_store 416 (by omega)]
    have hda12 : dataAccessesAt s12 (iDivu 16#5 13#5 13#5) = [] := rfl
    have hda13 : dataAccessesAt s13 (iBgeu 34#13 13#5 12#5) = [] := rfl
    have hmid_wrap : ∀ {mf sf evsTail}, SailWalk e.canRead m14 s14 mf sf evsTail →
        SailWalk e.canRead e.sail e.cpu mf sf
          ([⟨e.cpu.pc, e.cpu.reg 2#5, dataAccessesAt e.cpu (iCld (.Cregidx 4#3)), none⟩,
            ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 (iLd 16#12 10#5 16#5), none⟩,
            ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 (iBltu 74#13 16#5 12#5), none⟩,
            ⟨s3.pc, s3.reg 2#5, dataAccessesAt s3 (iSub 16#5 12#5 12#5), none⟩,
            ⟨s4.pc, s4.reg 2#5, dataAccessesAt s4 (iLd 416#12 10#5 16#5), none⟩,
            ⟨s5.pc, s5.reg 2#5, dataAccessesAt s5 (iDivu 16#5 12#5 12#5), none⟩,
            ⟨s6.pc, s6.reg 2#5, dataAccessesAt s6 iCsd, none⟩,
            ⟨s7.pc, s7.reg 2#5, dataAccessesAt s7 (iCld (.Cregidx 5#3)), none⟩,
            ⟨s8.pc, s8.reg 2#5, dataAccessesAt s8 (iLd 16#12 10#5 16#5), none⟩,
            ⟨s9.pc, s9.reg 2#5, dataAccessesAt s9 (iBltu 50#13 16#5 13#5), none⟩,
            ⟨s10.pc, s10.reg 2#5, dataAccessesAt s10 (iSub 16#5 13#5 13#5), none⟩,
            ⟨s11.pc, s11.reg 2#5, dataAccessesAt s11 (iLd 416#12 10#5 16#5), none⟩,
            ⟨s12.pc, s12.reg 2#5, dataAccessesAt s12 (iDivu 16#5 13#5 13#5), none⟩,
            ⟨s13.pc, s13.reg 2#5, dataAccessesAt s13 (iBgeu 34#13 13#5 12#5), none⟩] ++ evsTail) :=
      fun htail =>
        sailWalk_prepend rfl rfl hm1 rfl hag1
          (sailWalk_prepend rfl rfl hm2 rfl hag2
            (sailWalk_prepend rfl rfl hm3 rfl hag3
              (sailWalk_prepend rfl rfl hm4 rfl hag4
                (sailWalk_prepend rfl rfl hm5 rfl hag5
                  (sailWalk_prepend rfl rfl hm6 rfl hag6
                    (sailWalk_prepend rfl rfl hm7 rfl hag7
                      (sailWalk_prepend rfl rfl hm8 rfl hag8
                        (sailWalk_prepend rfl rfl hm9 rfl hag9
                          (sailWalk_prepend rfl rfl hm10 rfl hag10
                            (sailWalk_prepend rfl rfl hm11 rfl hag11
                              (sailWalk_prepend rfl rfl hm12 rfl hag12
                                (sailWalk_prepend rfl rfl hm13 rfl hag13
                                  (sailWalk_prepend rfl rfl hm14 rfl hag14 htail)))))))))))))
    obtain ⟨refS, hRefOk, hRefT, hRefP, hRefJ, hRefF⟩ :=
      ref_ok_fields hTimeLt hprev_le hCurrGe hDurNz
    -- Branch 2a: currSlot ≤ prevSlot (only time_ms updated, return at +0x50)
    by_cases hnew : prevSlot m a < currSlot m a
    rotate_left
    · have hle_slot : (s13.reg 13#5).toNat ≤ (s13.reg 12#5).toNat := by rw [h12_prev, h13_curr]; omega
      have hs14_eq : s14 = { s13 with pc := s13.pc + (34#13 : BitVec 13).signExtend 64 } := by dsimp only [s14, cpuStep]; simp only [hle_slot, ↓reduceIte]
      have hs14_pc : s14.pc = e.base + BitVec.ofNat 64 0x50 := by
        rw [hs14_eq, hs13_pc, BitVec.add_assoc, show BitVec.ofNat 64 0x2e + (34#13 : BitVec 13).signExtend 64 = BitVec.ofNat 64 0x50 from by decide]
      have hs14_mem : s14.mem = s7.mem := by rw [hs14_eq, cpu_with_pc_mem, hs13_mem]
      have hs14_ra : s14.reg 1#5 = e.cpu.reg 1#5 := by rw [hs14_eq, cpu_with_pc_reg, hs13_ra]
      have hs14_sp : s14.reg 2#5 = e.cpu.reg 2#5 := by rw [hs14_eq, cpu_with_pc_reg, hs13_sp]
      obtain ⟨m15, hm15, _, hag15⟩ := step_rvc_jr m14 s14 e.base hag14 hb14 hWin0 hBa0
        (fun i hi => by rw [hs14_mem]; exact hs7_code i hi) hImgRead0
        0x50 (by decide) (by decide) (by decide) (rw_50 a.preset imm11) hs14_pc
        (by rw [hs14_ra]; exact hadm.raEven)
      let s15 := cpuStep s14 iJr
      have hs15_mem : s15.mem = s7.mem := by dsimp only [s15]; rw [cpuStep_jr_mem, hs14_mem]
      have hwalk := hmid_wrap (SailWalk.done rfl hm15 rfl hag15)
      refine ⟨m15, s15, _, hwalk, ?_, ?_, ?_, ?_, ?_⟩
      · refine
          { result := by
              dsimp only [spec, OnTickPerSlot.spec, OnTickPerSlot.result, project]; rw [hRefOk]
              have htu : HoldsU64 s15.mem (a.store + STORE_TIME_MS_OFFSET) refS.timeMs.toNat := by
                rw [hRefT, UInt64.toNat_ofNat_of_lt' hTimeLt]
                refine ⟨hTimeLt, ?_⟩
                rw [hs15_mem, hs7_mem_def, show a.store + STORE_TIME_MS_OFFSET = a.store + 8 from rfl,
                  u64At_store64Mem m (a.store + 8) (addr a.timeMs) (by unfold Fits at hStoreFit' ⊢; omega),
                  addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hTimeLt]
              have hunch_other : ∀ off, (off = 24 ∨ off = 64 ∨ off = 184) → ∀ i < 40, s15.mem (addr (a.store + off + i)) = m (addr (a.store + off + i)) :=
                fun off hoff i hi => by
                  rw [hs15_mem]
                  apply hs7_mem_out
                  unfold Within
                  rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hStoreFit'; rcases hoff with rfl | rfl | rfl <;> omega)]
                  rcases hoff with rfl | rfl | rfl <;> omega
              refine ⟨htu, ?_, ?_, ?_⟩
              · rw [hRefP, ite_eq_right (fun h => absurd h hnew), holdsRoot_rootAt_iff]
                exact fun i hi => hunch_other 184 (Or.inr (Or.inr rfl)) i (by omega)
              · rw [hRefJ, ite_eq_right (fun h => absurd h.1 hnew), UpdateCheckpoints.holdsCheckpoint_checkpointAt_iff]
                exact fun i hi => hunch_other 24 (Or.inl rfl) i hi
              · rw [hRefF, ite_eq_right (fun h => absurd h.1 hnew), UpdateCheckpoints.holdsCheckpoint_checkpointAt_iff]
                exact fun i hi => hunch_other 64 (Or.inr (Or.inl rfl)) i hi
            writes := fun p hp => by
              dsimp only [project] at hp
              obtain ⟨da, hda, hdw, hpin⟩ := mem_dataBytes_exists _ _ _ _ hp
              simp only [List.flatMap_cons, List.flatMap_append, List.flatMap_nil, List.append_nil,
                List.nil_append, hda0, hda1, hda2, hda3, hda4, hda5, hda6, hda7, hda8, hda9, hda10, hda11, hda12, hda13,
                show dataAccessesAt s14 iJr = [] from rfl, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hda
              rcases hda with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                (dsimp only at hdw; try exact absurd hdw (by decide))
              simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hpin
              rcases hpin with ⟨j, hj, rfl⟩
              left; left; unfold Within
              rw [addr_add_nat (a.store + 8) j (by unfold Fits at hStoreFit'; omega),
                addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hStoreFit'; omega)]
              exact ⟨by unfold STORE_TIME_MS_OFFSET; omega, by unfold STORE_TIME_MS_OFFSET; omega⟩
            reads := fun p hp => by
              dsimp only [project] at hp
              obtain ⟨da, hda, hdw, hpin⟩ := mem_dataBytes_exists _ _ _ _ hp
              simp only [List.flatMap_cons, List.flatMap_append, List.flatMap_nil, List.append_nil,
                List.nil_append, hda0, hda1, hda2, hda3, hda4, hda5, hda6, hda7, hda8, hda9, hda10, hda11, hda12, hda13,
                show dataAccessesAt s14 iJr = [] from rfl, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hda
              rcases hda with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                (dsimp only at hdw; try exact absurd hdw (by decide)) <;>
                simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hpin <;>
                rcases hpin with ⟨j, hj, rfl⟩ <;>
                left <;> change Within a.store STORE_FIXED _ <;> unfold Within <;>
                first
                | (rw [addr_add_nat (a.store + 8) j (by unfold Fits at hStoreFit'; omega),
                    addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hStoreFit'; omega)]; omega)
                | (rw [addr_add_nat (a.store + 16) j (by unfold Fits at hStoreFit'; omega),
                    addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hStoreFit'; omega)]; omega)
                | (rw [addr_add_nat (a.store + 416) j (by unfold Fits at hStoreFit'; omega),
                    addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hStoreFit'; omega)]; omega)
            unchanged := fun p hnw _ _ => by
              dsimp only [project]; rw [hs15_mem]; apply hs7_mem_out; intro hw; exact hnw (Or.inl hw)
            rollback := fun _ p hp => False.elim hp
            noFailedEffects := fun _ => rfl
            calls := by dsimp only [project]; rw [calls_eq_nil_of_all _ _ (by simp)]; intro c hc; cases hc
            stack := by
              dsimp only [project]
              rw [stackUse_zero_of_all _ _ (by simp [hs1_sp, hs2_sp, hs3_sp, hs4_sp, hs5_sp, hs6_sp, hs7_sp, hs8_sp, hs9_sp, hs10_sp, hs11_sp, hs12_sp, hs13_sp, hs14_sp])]
              simp [spec]
            steps := by dsimp only [project]; simp [stepBound]
            effects := rfl }
      · refine ⟨?_, fun r hr => ?_⟩
        · change (s14.reg 1#5 &&& ~~~(1 : Addr)) = e.cpu.reg 1#5
          rw [hs14_ra]; exact and_not_one_of_even hadm.raEven
        · change s14.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)
          rw [hs14_eq, cpu_with_pc_reg]; exact hs13_pres r hr
      · simp [expectedAccesses, hprev_lt, hnew, hda0, hda1, hda2, hda3, hda4, hda5, hda6, hda7,
          hda8, hda9, hda10, hda11, hda12, hda13, show dataAccessesAt s14 iJr = [] from rfl]
      · simp [expectedSteps, hprev_lt, hnew]
      · simp [hs1_sp, hs2_sp, hs3_sp, hs4_sp, hs5_sp, hs6_sp, hs7_sp, hs8_sp, hs9_sp, hs10_sp, hs11_sp, hs12_sp, hs13_sp, hs14_sp]
    -- Branch 2b: prevSlot < currSlot -> clear proposer_boost_root (4 stores) and check epoch start
    · have hnle_slot : ¬((s13.reg 13#5).toNat ≤ (s13.reg 12#5).toNat) := by rw [h12_prev, h13_curr]; omega
      have hs14_eq : s14 = cpuAdvance s13 4 := by dsimp only [s14, cpuStep]; rw [ite_eq_right (fun h_abs => absurd h_abs hnle_slot)]
      have hs14_pc : s14.pc = e.base + BitVec.ofNat 64 0x32 := by rw [hs14_eq, cpuAdvance, hs13_pc, pc_adv]
      have hs14_13 : s14.reg 13#5 = BitVec.ofNat 64 (currSlot m a) := by rw [hs14_eq, cpuAdvance_reg, hs13_13]
      have hs14_10 : s14.reg 10#5 = addr a.store := by rw [hs14_eq, cpuAdvance_reg, hs13_10]
      have hs14_mem : s14.mem = s7.mem := by rw [hs14_eq, cpuAdvance_mem, hs13_mem]
      have hs14_pres : ∀ r ∈ lp64dPreservedRegs, s14.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := fun r hr => by
        rw [hs14_eq, cpuAdvance_reg]; exact hs13_pres r hr
      have hs14_ra : s14.reg 1#5 = e.cpu.reg 1#5 := by rw [hs14_eq, cpuAdvance_reg, hs13_ra]
      have hs14_sp : s14.reg 2#5 = e.cpu.reg 2#5 := by rw [hs14_eq, cpuAdvance_reg, hs13_sp]
      have hs_code_pbr : ∀ mem : Lantern.Reference.Memory,
          (∀ p, ¬Within (a.store + 8) 8 p → ¬Within (a.store + 184) 32 p → mem p = m p) →
          ∀ i < textBytes, mem (e.base + BitVec.ofNat 64 i) = linkedByte a.preset imm11 i := by
        intro mem hpres i hi
        have htb_eq : bytes0.size = textBytes := rfl
        have hnot8 : ¬Within (a.store + 8) 8 (e.base + BitVec.ofNat 64 i) := fun hw => by
          apply hadm.dataApart _ (Or.inl hw)
          unfold image Within; rw [hTextEq, htb_eq]
          have hnw : e.base.toNat + textBytes ≤ 2 ^ 64 := by have := hWin0.noWrap; unfold fetchTextBytes textBytes at *; omega
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : e.base.toNat + i < 2 ^ 64)]; omega
        have hnot32 : ¬Within (a.store + 184) 32 (e.base + BitVec.ofNat 64 i) := fun hw => by
          apply hadm.dataApart _ (Or.inr (Or.inr hw))
          unfold image Within; rw [hTextEq, htb_eq]
          have hnw : e.base.toNat + textBytes ≤ 2 ^ 64 := by have := hWin0.noWrap; unfold fetchTextBytes textBytes at *; omega
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : e.base.toNat + i < 2 ^ 64)]; omega
        rw [hpres _ hnot8 hnot32, ← hMem0]; exact hCode0 i hi
      obtain ⟨m18, s18, hb18, hag18, hs18_pc, hs18_13, hs18_10, hs18_pres, hs18_ra, hs18_sp,
          hs18_out, hs18_zero32, hs18_t, hpbr_wrap⟩ :=
        step14_17_pbr e.base a.preset imm11 a.store a.timeMs (currSlot m a)
          (e.cpu.reg 1#5) (e.cpu.reg 2#5) (fun r => e.cpu.reg (BitVec.ofNat 5 r)) m
          m14 s14 s7 hb14 hag14 hWin0 hBa0 hImgRead0 hs7_code hStoreFit' hTimeLt hadd_store
          ⟨hStore184.1, hStore184.2.1⟩ ⟨hStore192.1, hStore192.2.1⟩
          ⟨hStore200.1, hStore200.2.1⟩ ⟨hStore208.1, hStore208.2.1⟩
          hs_code_pbr hs7_mem_def hs7_mem_out
          (fun off hoff => by rcases hoff with rfl | rfl | rfl | rfl <;> exact hnr _ (by simp))
          hs14_pc hs14_13 hs14_10 hs14_mem hs14_pres hs14_ra hs14_sp
      -- Step 18: +0x42 c.andi a3, mask
      have hrw42 : (linkedByte a.preset imm11 (0x42 + 1)).append (linkedByte a.preset imm11 0x42) =
          match a.preset with | .mainnet => 0x8afd#16 | .minimal => 0x8a9d#16 := by
        cases a.preset
        · exact rw_42_mainnet imm11
        · exact rw_42_minimal imm11
      obtain ⟨m19, hm19, hb19, hag19⟩ := step_rvc_andi a.preset m18 s18 e.base hag18 hb18 hWin0 hBa0
        (hs_code_pbr s18.mem hs18_out) hImgRead0
        0x42 (by decide) (by decide) (by decide) hrw42 hs18_pc
      let s19 := cpuStep s18 (iAndi a.preset)
      have hs19_def : s19 = cpuPut (cpuAdvance s18 2) 13#5
          (s18.reg 13#5 &&& (match a.preset with | .mainnet => 31#6 | .minimal => 7#6).signExtend 64) := by
        dsimp only [s19]; cases a.preset <;> rfl
      have hs19_pc : s19.pc = e.base + BitVec.ofNat 64 0x44 := by rw [hs19_def]; simp [cpuPut, writeRegCpu, cpuAdvance, hs18_pc, pc_adv]
      have hs19_13 : s19.reg 13#5 = BitVec.ofNat 64 (currSlot m a) &&&
          (match a.preset with | .mainnet => 31#6 | .minimal => 7#6).signExtend 64 := by
        rw [hs19_def, cpuPut_reg_eq _ (by decide), hs18_13]
      have hs19_10 : s19.reg 10#5 = addr a.store := by rw [hs19_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs18_10]
      have hs19_mem : s19.mem = s18.mem := by rw [hs19_def, cpuPut_mem, cpuAdvance_mem]
      have hs19_pres : ∀ r ∈ lp64dPreservedRegs, s19.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := fun r hr => by
        rw [hs19_def, cpuPut_reg_ne _ (lp64dPreserved_ne_0 hr) (by intro h; have ht := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at ht; simp only [lp64dPreservedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr; omega), cpuAdvance_reg]; exact hs18_pres r hr
      have hs19_ra : s19.reg 1#5 = e.cpu.reg 1#5 := by rw [hs19_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs18_ra]
      have hs19_sp : s19.reg 2#5 = e.cpu.reg 2#5 := by rw [hs19_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs18_sp]
      -- Step 19: +0x44 c.bnez a3, +12 (-> +0x50)
      obtain ⟨m20, hm20, hb20, hag20⟩ := step_rvc_bnez m19 s19 e.base hag19 hb19 hWin0 hBa0
        (fun i hi => by rw [hs19_mem]; exact hs_code_pbr s18.mem hs18_out i hi) hImgRead0
        0x44 (by decide) (by decide) (by decide) (rw_44 a.preset imm11) hs19_pc
      let s20 := cpuStep s19 iBnez
      have hs20_def : s20 = (if s19.reg 13#5 ≠ 0#64 then { s19 with pc := s19.pc + 12#64 } else cpuAdvance s19 2) := rfl

      have hda18 : dataAccessesAt s18 (iAndi a.preset) = [] := by cases a.preset <;> rfl
      have hda19 : dataAccessesAt s19 iBnez = [] := rfl
      have hpost_wrap : ∀ {mf sf evsTail}, SailWalk e.canRead m20 s20 mf sf evsTail →
          SailWalk e.canRead e.sail e.cpu mf sf
            ([⟨e.cpu.pc, e.cpu.reg 2#5, dataAccessesAt e.cpu (iCld (.Cregidx 4#3)), none⟩,
              ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 (iLd 16#12 10#5 16#5), none⟩,
              ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 (iBltu 74#13 16#5 12#5), none⟩,
              ⟨s3.pc, s3.reg 2#5, dataAccessesAt s3 (iSub 16#5 12#5 12#5), none⟩,
              ⟨s4.pc, s4.reg 2#5, dataAccessesAt s4 (iLd 416#12 10#5 16#5), none⟩,
              ⟨s5.pc, s5.reg 2#5, dataAccessesAt s5 (iDivu 16#5 12#5 12#5), none⟩,
              ⟨s6.pc, s6.reg 2#5, dataAccessesAt s6 iCsd, none⟩,
              ⟨s7.pc, s7.reg 2#5, dataAccessesAt s7 (iCld (.Cregidx 5#3)), none⟩,
              ⟨s8.pc, s8.reg 2#5, dataAccessesAt s8 (iLd 16#12 10#5 16#5), none⟩,
              ⟨s9.pc, s9.reg 2#5, dataAccessesAt s9 (iBltu 50#13 16#5 13#5), none⟩,
              ⟨s10.pc, s10.reg 2#5, dataAccessesAt s10 (iSub 16#5 13#5 13#5), none⟩,
              ⟨s11.pc, s11.reg 2#5, dataAccessesAt s11 (iLd 416#12 10#5 16#5), none⟩,
              ⟨s12.pc, s12.reg 2#5, dataAccessesAt s12 (iDivu 16#5 13#5 13#5), none⟩,
              ⟨s13.pc, s13.reg 2#5, dataAccessesAt s13 (iBgeu 34#13 13#5 12#5), none⟩,
              ⟨s14.pc, s14.reg 2#5, [⟨true, addr (a.store + 184), 8⟩], none⟩,
              ⟨e.base + BitVec.ofNat 64 0x36, e.cpu.reg 2#5, [⟨true, addr (a.store + 192), 8⟩], none⟩,
              ⟨e.base + BitVec.ofNat 64 0x3a, e.cpu.reg 2#5, [⟨true, addr (a.store + 200), 8⟩], none⟩,
              ⟨e.base + BitVec.ofNat 64 0x3e, e.cpu.reg 2#5, [⟨true, addr (a.store + 208), 8⟩], none⟩,
              ⟨s18.pc, s18.reg 2#5, dataAccessesAt s18 (iAndi a.preset), none⟩,
              ⟨s19.pc, s19.reg 2#5, dataAccessesAt s19 iBnez, none⟩] ++ evsTail) :=
        fun htail =>
          hmid_wrap
            (hpbr_wrap
              (sailWalk_prepend rfl (by cases a.preset <;> rfl) hm19 rfl hag19
                (sailWalk_prepend rfl rfl hm20 rfl hag20 htail)))
      have hmod0_iff : s19.reg 13#5 = 0#64 ↔ currSlot m a % slotsPerEpoch a.preset = 0 := by
        rw [hs19_13]; exact andi_mask_eq_zero_iff a.preset (currSlot m a) hcurr_lt64
      let pre20 : List Event :=
        [⟨e.cpu.pc, e.cpu.reg 2#5, dataAccessesAt e.cpu (iCld (.Cregidx 4#3)), none⟩,
         ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 (iLd 16#12 10#5 16#5), none⟩,
         ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 (iBltu 74#13 16#5 12#5), none⟩,
         ⟨s3.pc, s3.reg 2#5, dataAccessesAt s3 (iSub 16#5 12#5 12#5), none⟩,
         ⟨s4.pc, s4.reg 2#5, dataAccessesAt s4 (iLd 416#12 10#5 16#5), none⟩,
         ⟨s5.pc, s5.reg 2#5, dataAccessesAt s5 (iDivu 16#5 12#5 12#5), none⟩,
         ⟨s6.pc, s6.reg 2#5, dataAccessesAt s6 iCsd, none⟩,
         ⟨s7.pc, s7.reg 2#5, dataAccessesAt s7 (iCld (.Cregidx 5#3)), none⟩,
         ⟨s8.pc, s8.reg 2#5, dataAccessesAt s8 (iLd 16#12 10#5 16#5), none⟩,
         ⟨s9.pc, s9.reg 2#5, dataAccessesAt s9 (iBltu 50#13 16#5 13#5), none⟩,
         ⟨s10.pc, s10.reg 2#5, dataAccessesAt s10 (iSub 16#5 13#5 13#5), none⟩,
         ⟨s11.pc, s11.reg 2#5, dataAccessesAt s11 (iLd 416#12 10#5 16#5), none⟩,
         ⟨s12.pc, s12.reg 2#5, dataAccessesAt s12 (iDivu 16#5 13#5 13#5), none⟩,
         ⟨s13.pc, s13.reg 2#5, dataAccessesAt s13 (iBgeu 34#13 13#5 12#5), none⟩,
         ⟨s14.pc, s14.reg 2#5, [⟨true, addr (a.store + 184), 8⟩], none⟩,
         ⟨e.base + BitVec.ofNat 64 0x36, e.cpu.reg 2#5, [⟨true, addr (a.store + 192), 8⟩], none⟩,
         ⟨e.base + BitVec.ofNat 64 0x3a, e.cpu.reg 2#5, [⟨true, addr (a.store + 200), 8⟩], none⟩,
         ⟨e.base + BitVec.ofNat 64 0x3e, e.cpu.reg 2#5, [⟨true, addr (a.store + 208), 8⟩], none⟩,
         ⟨s18.pc, s18.reg 2#5, dataAccessesAt s18 (iAndi a.preset), none⟩,
         ⟨s19.pc, s19.reg 2#5, dataAccessesAt s19 iBnez, none⟩]
      have hpre20_len : pre20.length = 20 := rfl
      have hpre20_acc : pre20.flatMap Event.accesses =
          [⟨false, addr (a.store + 8), 8⟩, ⟨false, addr (a.store + 16), 8⟩,
           ⟨false, addr (a.store + 416), 8⟩, ⟨true, addr (a.store + 8), 8⟩,
           ⟨false, addr (a.store + 8), 8⟩, ⟨false, addr (a.store + 16), 8⟩,
           ⟨false, addr (a.store + 416), 8⟩, ⟨true, addr (a.store + 184), 8⟩,
           ⟨true, addr (a.store + 192), 8⟩, ⟨true, addr (a.store + 200), 8⟩,
           ⟨true, addr (a.store + 208), 8⟩] := by
        simp [pre20, hda0, hda1, hda2, hda3, hda4, hda5, hda6, hda7, hda8, hda9, hda10, hda11, hda12, hda13, hda18, hda19]
      have hpre20_sp : ∀ ev ∈ pre20, ev.sp = e.cpu.reg 2#5 ∧ ev.target = none := by
        intro ev hev
        simp [pre20, hs1_sp, hs2_sp, hs3_sp, hs4_sp, hs5_sp, hs6_sp, hs7_sp, hs8_sp, hs9_sp,
          hs10_sp, hs11_sp, hs12_sp, hs13_sp, hs14_sp, hs18_sp, hs19_sp] at hev
        rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
      -- Branch 2b-i: currSlot % slotsPerEpoch ≠ 0 (jump to +0x50 and return)
      by_cases hmod0 : currSlot m a % slotsPerEpoch a.preset = 0
      rotate_left
      · exact eval_branch2b_no_epoch e m a imm11 hadm hTimeLt hStoreFit' hWin0 hBa0 hImgRead0
          hprev_lt hnew hmod0 refS hRefOk hRefT hRefP hRefJ hRefF m20 s18 s19 s20 hb20 hag20
          hs18_out hs18_zero32 hs18_t hs_code_pbr hs19_mem hs19_pc hs19_ra hs19_sp hs19_pres
          hs20_def (mt hmod0_iff.mp hmod0) pre20 hpre20_len hpre20_acc hpre20_sp hpost_wrap
      · exact eval_branch2b_epoch e m a calleeBase imm11 hRelocTarget hCWin hCAlign hCProps hCBytes
          hCR hadm hStoreAl hStoreFit hTimeLt hStoreFit' hadd_store hWin0 hBa0 hImgRead0 hMem0 hnr
          hprev_lt hnew hmod0 refS hRefOk hRefT hRefP hRefJ hRefF m20 s18 s19 s20 hb20 hag20
          hs18_out hs18_zero32 hs18_t hs_code_pbr hs19_10 hs19_mem hs19_pc hs19_ra hs19_sp hs19_pres
          hs20_def (fun h => h (hmod0_iff.mpr hmod0)) pre20 hpre20_len hpre20_acc hpre20_sp hpost_wrap
theorem equal : spec.Equal .riscv64 stepBound machine := by
  intro e m a hEnt ⟨⟨_, hadm⟩, hCP⟩
  obtain ⟨mf, sf, evs, hwalk, hguar, hret, _⟩ := eval_fn e m a hCP hadm hEnt
  have hExecEq : e.execRun = SailWalk e.canRead := hCP.2.2.2.2.2.2.1
  refine ⟨⟨⟨mf, sf⟩, project e sf evs, evs, by rw [hExecEq]; exact hwalk, rfl⟩, ?_⟩
  rintro ⟨mf', sf'⟩ run' ⟨evs', hw', rfl⟩
  rw [hExecEq] at hw'
  obtain ⟨rfl, rfl, rfl⟩ := SailWalk.unique hwalk hw'
  exact ⟨hguar, hret⟩

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ he₁ he₂ ⟨⟨_, hadm₁⟩, hCP₁⟩ ⟨⟨_, hadm₂⟩, hCP₂⟩
    hpub hnonsec hex₁ hex₂
  change Env at e₁ e₂
  change Final at f₁ f₂
  obtain ⟨mf₁, sf₁, evs₁, hw₁, _, _, hflat₁, hlen₁, hall₁⟩ := eval_fn e₁ m₁ a hCP₁ hadm₁ he₁
  obtain ⟨mf₂, sf₂, evs₂, hw₂, _, _, hflat₂, hlen₂, hall₂⟩ := eval_fn e₂ m₂ a hCP₂ hadm₂ he₂
  rcases hex₁ with ⟨evs₁', hw₁', hr₁⟩
  rcases hex₂ with ⟨evs₂', hw₂', hr₂⟩
  have hExecEq₁ : e₁.execRun = SailWalk e₁.canRead := hCP₁.2.2.2.2.2.2.1
  have hExecEq₂ : e₂.execRun = SailWalk e₂.canRead := hCP₂.2.2.2.2.2.2.1
  rw [hExecEq₁] at hw₁'
  rw [hExecEq₂] at hw₂'
  obtain ⟨rfl, hsf₁, rfl⟩ := SailWalk.unique hw₁ hw₁'
  obtain ⟨rfl, hsf₂, rfl⟩ := SailWalk.unique hw₂ hw₂'
  have hfit : Fits a.store STORE_FIXED := he₁.2.1
  have hsf : STORE_FIXED = 2224 := by decide
  have hm_eq : ∀ off, off + 8 ≤ STORE_FIXED →
      u64At m₁ (a.store + off) = u64At m₂ (a.store + off) := fun off hoff => by
    apply u64At_congr_mem
    intro j hj
    have hlt64 : a.store + off + j < 2 ^ 64 := by unfold Fits at hfit; omega
    have hread : spec.readable m₁ a (addr (a.store + off + j)) :=
      ⟨by rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]; omega,
       by rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]; omega⟩
    exact hnonsec _ hread (fun h => h)
  have hst : storeTimeMs m₁ a = storeTimeMs m₂ a := hm_eq 8 (by rw [hsf]; omega)
  have hgn : genesisTimeMs m₁ a = genesisTimeMs m₂ a := hm_eq 16 (by rw [hsf]; omega)
  have hdu : slotDurationMs m₁ a = slotDurationMs m₂ a := hm_eq 416 (by rw [hsf]; omega)
  have hprev : prevSlot m₁ a = prevSlot m₂ a := by simp [prevSlot, hst, hgn, hdu]
  have hcurr : currSlot m₁ a = currSlot m₂ a := by simp [currSlot, hgn, hdu]
  have h24 : u64At m₁ (a.store + 24) = u64At m₂ (a.store + 24) := hm_eq 24 (by rw [hsf]; omega)
  have h64 : u64At m₁ (a.store + 64) = u64At m₂ (a.store + 64) := hm_eq 64 (by rw [hsf]; omega)
  have h104 : u64At m₁ (a.store + 104) = u64At m₂ (a.store + 104) := hm_eq 104 (by rw [hsf]; omega)
  have h144 : u64At m₁ (a.store + 144) = u64At m₂ (a.store + 144) := hm_eq 144 (by rw [hsf]; omega)
  have hflat_eq : evs₁.flatMap Event.accesses = evs₂.flatMap Event.accesses := by
    rw [hflat₁, hflat₂]
    simp [expectedAccesses, expectedUCAccesses, hst, hgn, hprev, hcurr, h24, h64, h104, h144]
  have hlen_eq : evs₁.length = evs₂.length := by
    rw [hlen₁, hlen₂]
    simp [expectedSteps, expectedUCSteps, hst, hgn, hprev, hcurr, h24, h64, h104, h144]
  have hcalls₁ : calls e₁ evs₁ = [] := calls_eq_nil_of_all _ _ (fun ev hev => (hall₁ ev hev).2)
  have hcalls₂ : calls e₂ evs₂ = [] := calls_eq_nil_of_all _ _ (fun ev hev => (hall₂ ev hev).2)
  rw [hr₁, hr₂]
  refine ⟨?_, ?_, ?_, rfl, ?_⟩
  · simp only [project, dataBytes_eq_filter, hflat_eq, pubFilter_eq hpub]
  · simp only [project, dataBytes_eq_filter, hflat_eq, pubFilter_eq hpub]
  · simp only [project, hcalls₁, hcalls₂]
  · simp only [project, hlen_eq]

/-! ### Non-Vacuity Witness -/

private theorem nv_pairwise_map_range (base len : Nat) (f : Nat → BitVec 8) :
    ((List.range len).map fun i => (base + i, f i)).Pairwise (fun x y => (x.1 == y.1) = false) := by
  rw [List.pairwise_map]
  have hnodup : (List.range len).Pairwise (fun i j => i < j) := by
    induction len with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.pairwise_append]
      exact ⟨ih, by simp, fun a ha b hb => by simp at ha hb; omega⟩
  exact hnodup.imp fun h => beq_false_of_ne (by omega)

private def nvBase : Addr := 0x80000000#64
private def nvCalleeBase : Addr := 0x80000200#64
private def nvImm11 : BitVec 11 := 217#11
private def nvSp : Addr := 0x80040000#64
private def nvRa : Addr := 0x80002000#64
private def nvArgs : Args := ⟨.mainnet, 0x80020000, 12000⟩

private def nvCanRead : Addr → Nat → Bool := fun p n =>
  decide ((0x80000000 ≤ p.toNat ∧ p.toNat + n ≤ 0x80000054) ∨
    (0x80000200 ≤ p.toNat ∧ p.toNat + n ≤ 0x80000274) ∨
    (0x80020000 ≤ p.toNat ∧ p.toNat + n ≤ 0x80020000 + STORE_FIXED))

private def nvCanWrite : Addr → Nat → Bool := fun p _ =>
  decide (Within (nvArgs.store + STORE_TIME_MS_OFFSET) 8 p ∨
    Within (nvArgs.store + STORE_JUSTIFIED_CHECKPOINT_OFFSET) (2 * CHECKPOINT_BYTES) p ∨
    Within (nvArgs.store + STORE_PROPOSER_BOOST_ROOT_OFFSET) PROPOSER_BOOST_ROOT_BYTES p)

private def nvMem : Lantern.Reference.Memory := fun p =>
  if 0x80000000 ≤ p.toNat ∧ p.toNat < 0x80000000 + textBytes then
    linkedByte .mainnet nvImm11 (p.toNat - 0x80000000)
  else if 0x80000200 ≤ p.toNat ∧ p.toNat < 0x80000200 + ucTextBytes then
    ucLinkedByte (p.toNat - 0x80000200)
  else if p = addr (nvArgs.store + STORE_SLOT_DURATION_MS_OFFSET) then 1#8
  else 0#8

private def nvEntries : List (Nat × BitVec 8) :=
  ((List.range textBytes).map fun i => (0x80000000 + i, linkedByte .mainnet nvImm11 i)) ++
    ((List.range 2).map fun i => (0x80000000 + textBytes + i, 0#8)) ++
    ((List.range ucTextBytes).map fun i => (0x80000200 + i, ucLinkedByte i)) ++
    ((List.range 2).map fun i => (0x80000200 + ucTextBytes + i, 0#8)) ++
    ((List.range STORE_FIXED).map fun i =>
      (0x80020000 + i, if i = STORE_SLOT_DURATION_MS_OFFSET then 1#8 else 0#8))

private theorem nvEntries_nodup : nvEntries.Pairwise (fun x y => (x.1 == y.1) = false) := by
  have htb : textBytes = 82 := rfl
  have htb0 : bytes0.size = 82 := rfl
  have huctb : ucTextBytes = 114 := rfl
  have hsf : STORE_FIXED = 2224 := rfl
  have hdurOff : STORE_SLOT_DURATION_MS_OFFSET = 416 := rfl
  dsimp only [nvEntries]
  refine List.pairwise_append.mpr ⟨List.pairwise_append.mpr ⟨List.pairwise_append.mpr ⟨List.pairwise_append.mpr ⟨?_, ?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩
  · exact nv_pairwise_map_range 0x80000000 textBytes (linkedByte .mainnet nvImm11)
  · exact nv_pairwise_map_range (0x80000000 + textBytes) 2 (fun _ => 0#8)
  · intro a ha b hb
    simp only [List.mem_map, List.mem_range] at ha hb
    rcases ha with ⟨i, hi, rfl⟩; rcases hb with ⟨j, hj, rfl⟩
    exact beq_false_of_ne (by omega)
  · exact nv_pairwise_map_range 0x80000200 ucTextBytes ucLinkedByte
  · intro a ha b hb
    simp only [List.mem_append, List.mem_map, List.mem_range] at ha hb
    rcases hb with ⟨j, hj, rfl⟩
    rcases ha with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ <;> exact beq_false_of_ne (by omega)
  · exact nv_pairwise_map_range (0x80000200 + ucTextBytes) 2 (fun _ => 0#8)
  · intro a ha b hb
    simp only [List.mem_append, List.mem_map, List.mem_range] at ha hb
    rcases hb with ⟨j, hj, rfl⟩
    rcases ha with (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩ <;>
      exact beq_false_of_ne (by omega)
  · exact nv_pairwise_map_range 0x80020000 STORE_FIXED (fun i => if i = STORE_SLOT_DURATION_MS_OFFSET then 1#8 else 0#8)
  · intro a ha b hb
    simp only [List.mem_append, List.mem_map, List.mem_range] at ha hb
    rcases hb with ⟨j, hj, rfl⟩
    rcases ha with ((⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩ <;>
      exact beq_false_of_ne (by omega)

private def nvInitMem : Std.ExtHashMap Nat (BitVec 8) :=
  Std.ExtHashMap.ofList nvEntries

private def nvRegs : Reg → Addr := fun r =>
  if r = 1#5 then nvRa
  else if r = 2#5 then nvSp
  else if r = 10#5 then addr nvArgs.store
  else if r = 11#5 then addr nvArgs.timeMs
  else 0#64

private theorem nvMem_get : RAMAgrees nvCanRead nvMem (scalarStateInit nvBase nvRegs nvInitMem) := by
  intro p hp
  have hget : (scalarStateInit nvBase nvRegs nvInitMem).mem.get? p.toNat = nvInitMem[p.toNat]? := rfl
  rw [hget]
  simp only [nvCanRead, decide_eq_true_eq] at hp
  have htb : textBytes = 82 := rfl
  have htb0 : bytes0.size = 82 := rfl
  have huctb : ucTextBytes = 114 := rfl
  have hsf : STORE_FIXED = 2224 := rfl
  have hdurOff : STORE_SLOT_DURATION_MS_OFFSET = 416 := rfl
  rcases hp with hCaller | hCallee | hStore
  · by_cases hlt : p.toNat < 0x80000000 + textBytes
    · have hmem : (p.toNat, nvMem p) ∈ nvEntries := by
        refine List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl ?_)))))))
        refine List.mem_map.mpr ⟨p.toNat - 0x80000000, List.mem_range.mpr (by omega), ?_⟩
        refine Prod.ext (by omega) ?_
        dsimp only [nvMem]
        simp only [hCaller.1, hlt, and_self, ↓reduceIte]
      exact Std.ExtHashMap.getElem?_ofList_of_mem (beq_self_eq_true p.toNat) nvEntries_nodup hmem
    · have hmem : (p.toNat, nvMem p) ∈ nvEntries := by
        refine List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr ?_)))))))
        refine List.mem_map.mpr ⟨p.toNat - (0x80000000 + textBytes), List.mem_range.mpr (by omega), ?_⟩
        refine Prod.ext (by omega) ?_
        dsimp only [nvMem]
        have h1 : ¬(0x80000000 ≤ p.toNat ∧ p.toNat < 0x80000000 + textBytes) := by omega
        have h2 : ¬(0x80000200 ≤ p.toNat ∧ p.toNat < 0x80000200 + ucTextBytes) := by omega
        have h3 : p ≠ addr (nvArgs.store + STORE_SLOT_DURATION_MS_OFFSET) := fun h => by
          have := congrArg BitVec.toNat h
          dsimp only [addr, nvArgs] at this; rw [hdurOff, BitVec.toNat_ofNat] at this; omega
        simp only [h1, h2, h3, ↓reduceIte]
      exact Std.ExtHashMap.getElem?_ofList_of_mem (beq_self_eq_true p.toNat) nvEntries_nodup hmem
  · by_cases hlt : p.toNat < 0x80000200 + ucTextBytes
    · have hmem : (p.toNat, nvMem p) ∈ nvEntries := by
        refine List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr ?_)))))
        refine List.mem_map.mpr ⟨p.toNat - 0x80000200, List.mem_range.mpr (by omega), ?_⟩
        refine Prod.ext (by omega) ?_
        dsimp only [nvMem]
        have h1 : ¬(0x80000000 ≤ p.toNat ∧ p.toNat < 0x80000000 + textBytes) := by omega
        simp only [h1, hCallee.1, hlt, and_self, ↓reduceIte]
      exact Std.ExtHashMap.getElem?_ofList_of_mem (beq_self_eq_true p.toNat) nvEntries_nodup hmem
    · have hmem : (p.toNat, nvMem p) ∈ nvEntries := by
        refine List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr ?_)))
        refine List.mem_map.mpr ⟨p.toNat - (0x80000200 + ucTextBytes), List.mem_range.mpr (by omega), ?_⟩
        refine Prod.ext (by omega) ?_
        dsimp only [nvMem]
        have h1 : ¬(0x80000000 ≤ p.toNat ∧ p.toNat < 0x80000000 + textBytes) := by omega
        have h2 : ¬(0x80000200 ≤ p.toNat ∧ p.toNat < 0x80000200 + ucTextBytes) := by omega
        have h3 : p ≠ addr (nvArgs.store + STORE_SLOT_DURATION_MS_OFFSET) := fun h => by
          have := congrArg BitVec.toNat h
          dsimp only [addr, nvArgs] at this; rw [hdurOff, BitVec.toNat_ofNat] at this; omega
        simp only [h1, h2, h3, ↓reduceIte]
      exact Std.ExtHashMap.getElem?_ofList_of_mem (beq_self_eq_true p.toNat) nvEntries_nodup hmem
  · have hmem : (p.toNat, nvMem p) ∈ nvEntries := by
      refine List.mem_append.mpr (Or.inr ?_)
      refine List.mem_map.mpr ⟨p.toNat - 0x80020000, List.mem_range.mpr (by omega), ?_⟩
      refine Prod.ext (by omega) ?_
      dsimp only [nvMem]
      have h1 : ¬(0x80000000 ≤ p.toNat ∧ p.toNat < 0x80000000 + textBytes) := by omega
      have h2 : ¬(0x80000200 ≤ p.toNat ∧ p.toNat < 0x80000200 + ucTextBytes) := by omega
      simp only [h1, h2, ↓reduceIte]
      by_cases hi : p.toNat - 0x80020000 = STORE_SLOT_DURATION_MS_OFFSET
      · have hp_eq : p = addr (nvArgs.store + STORE_SLOT_DURATION_MS_OFFSET) := by
          apply BitVec.eq_of_toNat_eq
          dsimp only [addr, nvArgs] at hi ⊢; rw [hdurOff] at hi ⊢
          rw [BitVec.toNat_ofNat]; omega
        simp only [hi, ↓reduceIte]; rw [hp_eq]; simp only [↓reduceIte]
      · have hp_ne : p ≠ addr (nvArgs.store + STORE_SLOT_DURATION_MS_OFFSET) := fun h => hi (by
          have := congrArg BitVec.toNat h
          dsimp only [addr, nvArgs] at this ⊢; rw [hdurOff] at this ⊢
          rw [BitVec.toNat_ofNat] at this; omega)
        simp only [hi, hp_ne, ↓reduceIte]
    exact Std.ExtHashMap.getElem?_ofList_of_mem (beq_self_eq_true p.toNat) nvEntries_nodup hmem

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  let nvCpu : CPU := ⟨nvBase, nvRegs, nvMem⟩
  let nvSail : SailMachine := scalarStateInit nvBase nvRegs nvInitMem
  let e : Env :=
    { sail := nvSail
      cpu := nvCpu
      base := nvBase
      textBytes := bytes0.size
      entryOffset := 0
      bound := 0
      calleeName := fun q => if q = nvCalleeBase then "lantern_update_checkpoints" else ""
      view := StateAgrees nvCanRead nvSail nvCpu
      board := ScalarBoard nvSail
      placed := RAMWindow nvBase fetchTextBytes ∧ nvBase.toNat % 4 = 0 ∧
        ∀ i < textBytes, nvCpu.mem (nvBase + BitVec.ofNat 64 i) = linkedByte .mainnet nvImm11 i
      imageRead := ∀ q, Within nvBase.toNat fetchTextBytes q → nvCanRead q 1 = true
      canRead := nvCanRead
      canWrite := nvCanWrite
      execRun := SailWalk nvCanRead }
  have htb : textBytes = 82 := rfl
  have htb0 : bytes0.size = 82 := rfl
  have hftb : fetchTextBytes = 84 := rfl
  have huctb : ucTextBytes = 114 := rfl
  have hucftb : ucFetchTextBytes = 116 := rfl
  have hsf : STORE_FIXED = 2224 := rfl
  have hBaseVal : nvBase.toNat = 0x80000000 := rfl
  have hCalleeVal : nvCalleeBase.toNat = 0x80000200 := rfl
  have hDur : slotDurationMs nvMem nvArgs = 1 := by
    have hpt : ∀ j < 8, nvMem (addr (nvArgs.store + STORE_SLOT_DURATION_MS_OFFSET + j)) = if j = 0 then 1#8 else 0#8 := by
      intro j hj
      dsimp only [nvMem, nvArgs, STORE_SLOT_DURATION_MS_OFFSET]
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have h0 : nvMem (addr (nvArgs.store + STORE_SLOT_DURATION_MS_OFFSET)) = 1#8 := by simpa using hpt 0 (by omega)
    simp only [slotDurationMs, u64At, readLE, byteAt, h0,
      hpt 1 (by omega), hpt 2 (by omega), hpt 3 (by omega),
      hpt 4 (by omega), hpt 5 (by omega), hpt 6 (by omega), hpt 7 (by omega)]
    decide
  have hGen : genesisTimeMs nvMem nvArgs = 0 := by
    have hpt : ∀ j < 8, nvMem (addr (nvArgs.store + STORE_GENESIS_TIME_MS_OFFSET + j)) = 0#8 := by
      intro j hj
      dsimp only [nvMem, nvArgs, STORE_GENESIS_TIME_MS_OFFSET]
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have h0 : nvMem (addr (nvArgs.store + STORE_GENESIS_TIME_MS_OFFSET)) = 0#8 := by simpa using hpt 0 (by omega)
    simp only [genesisTimeMs, u64At, readLE, byteAt, h0,
      hpt 1 (by omega), hpt 2 (by omega), hpt 3 (by omega),
      hpt 4 (by omega), hpt 5 (by omega), hpt 6 (by omega), hpt 7 (by omega)]
    decide
  have hCP : HasCalleePreset e .mainnet := by
    refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, rfl,
      nvCalleeBase, nvImm11, by dsimp only [e]; simp only [↓reduceIte], by decide, rfl, by decide, by decide, ?_, ?_⟩
    · intro q hq
      dsimp only [e] at hq; simp only [nvCanRead, decide_eq_true_eq] at hq
      unfold RAMWindow; rcases hq with h | h | h <;> omega
    · intro q hq
      unfold Within at hq; rw [hCalleeVal, hucftb] at hq
      refine ⟨by dsimp only [e]; simp only [nvCanRead, decide_eq_true_eq]; omega,
        fun hs => by unfold stack at hs; dsimp only [e, nvCpu, CPU.reg, nvRegs, nvSp] at hs; omega,
        fun hi => by unfold Contract.image Within at hi; dsimp only [e] at hi; rw [hBaseVal, htb0] at hi; omega,
        fun hw => by
          simp only [e, nvCanWrite, decide_eq_true_eq] at hw
          unfold Within STORE_TIME_MS_OFFSET STORE_JUSTIFIED_CHECKPOINT_OFFSET CHECKPOINT_BYTES
            STORE_PROPOSER_BOOST_ROOT_OFFSET PROPOSER_BOOST_ROOT_BYTES at hw
          dsimp only [nvArgs] at hw
          omega⟩
    · intro i hi
      dsimp only [e, nvCpu, nvMem]
      have hnw : nvCalleeBase.toNat + ucTextBytes ≤ 2 ^ 64 := by omega
      have hi64 : i < 2 ^ 64 := by omega
      have hsum : (nvCalleeBase + BitVec.ofNat 64 i).toNat = 0x80000200 + i := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi64, hCalleeVal, Nat.mod_eq_of_lt (by omega)]
      have hnotBase : ¬(0x80000000 ≤ 0x80000200 + i ∧ 0x80000200 + i < 0x80000000 + textBytes) := by omega
      have hIn : 0x80000200 ≤ 0x80000200 + i ∧ 0x80000200 + i < 0x80000200 + ucTextBytes := by omega
      rw [hsum]; simp only [hnotBase, hIn, and_self, ↓reduceIte]
      have hsub : 0x80000200 + i - 0x80000200 = i := by omega
      rw [hsub]
  refine ⟨e, nvMem, nvArgs, ⟨by decide, by unfold Fits nvArgs STORE_FIXED; decide, by decide, by rw [hGen]; decide, by rw [hDur]; decide⟩,
    ⟨⟨⟨.mainnet, hCP⟩, ?_⟩, hCP⟩⟩
  refine
    { board := scalarStateInit_board nvBase nvRegs nvInitMem
      view := ⟨scalarStateInit_regsAgree nvCpu nvInitMem, nvMem_get⟩
      placed := ⟨by decide, by decide, fun i hi => by
        dsimp only [e, nvCpu, nvMem]
        have hnw : nvBase.toNat + textBytes ≤ 2 ^ 64 := by omega
        have hi64 : i < 2 ^ 64 := by omega
        have hsum : (nvBase + BitVec.ofNat 64 i).toNat = 0x80000000 + i := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi64, hBaseVal, Nat.mod_eq_of_lt (by omega)]
        have hIn : 0x80000000 ≤ 0x80000000 + i ∧ 0x80000000 + i < 0x80000000 + textBytes := by omega
        rw [hsum]; simp only [hIn, and_self, ↓reduceIte]
        have hsub : 0x80000000 + i - 0x80000000 = i := by omega
        rw [hsub]⟩
      imageRead := fun q hq => by
        unfold Within at hq; rw [hBaseVal, hftb] at hq
        simp only [nvCanRead, decide_eq_true_eq]
        omega
      memory := fun _ => rfl
      pc := by decide
      argCount := by decide
      argRegs := fun i hi => by
        dsimp only [argsList, OnTickPerSlot.argsList, List.length] at hi
        rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
          simp [e, nvCpu, CPU.reg, nvRegs, argsList, OnTickPerSlot.argsList, nvArgs]
      argFit := fun x hx => by
        simp [argsList, OnTickPerSlot.argsList, nvArgs] at hx
        rcases hx with rfl | rfl <;> decide
      spAligned := by decide
      stackBound := rfl
      stackRAM := by decide
      raEven := by decide
      stackApart := fun p hp => by unfold stack at hp; dsimp only [e, nvCpu, CPU.reg, nvRegs, nvSp] at hp; omega
      dataApart := fun p hw him => by
        change Within (nvArgs.store + STORE_TIME_MS_OFFSET) 8 p ∨
          Within (nvArgs.store + STORE_JUSTIFIED_CHECKPOINT_OFFSET) (2 * CHECKPOINT_BYTES) p ∨
          Within (nvArgs.store + STORE_PROPOSER_BOOST_ROOT_OFFSET) PROPOSER_BOOST_ROOT_BYTES p at hw
        unfold Contract.image Within at him
        unfold Within STORE_TIME_MS_OFFSET STORE_JUSTIFIED_CHECKPOINT_OFFSET CHECKPOINT_BYTES
          UpdateCheckpoints.STORE_JUSTIFIED_CHECKPOINT_OFFSET UpdateCheckpoints.CHECKPOINT_BYTES
          STORE_PROPOSER_BOOST_ROOT_OFFSET PROPOSER_BOOST_ROOT_BYTES at hw
        dsimp only [e, nvArgs] at hw him; rw [hBaseVal, htb0] at him
        rcases hw with hw | hw | hw <;> omega
      stackPerm := fun p hp => by unfold stack at hp; dsimp only [e, nvCpu, CPU.reg, nvRegs, nvSp] at hp; omega
      readPerm := fun p hr => by
        change Within nvArgs.store STORE_FIXED p at hr
        unfold Within at hr; rw [hsf] at hr
        dsimp only [e]; simp only [nvCanRead, decide_eq_true_eq]
        dsimp only [nvArgs] at hr; omega
      writePerm := fun p hw => ⟨by
        change Within (nvArgs.store + STORE_TIME_MS_OFFSET) 8 p ∨
          Within (nvArgs.store + STORE_JUSTIFIED_CHECKPOINT_OFFSET) (2 * CHECKPOINT_BYTES) p ∨
          Within (nvArgs.store + STORE_PROPOSER_BOOST_ROOT_OFFSET) PROPOSER_BOOST_ROOT_BYTES p at hw
        unfold Within STORE_TIME_MS_OFFSET STORE_JUSTIFIED_CHECKPOINT_OFFSET CHECKPOINT_BYTES
          UpdateCheckpoints.STORE_JUSTIFIED_CHECKPOINT_OFFSET UpdateCheckpoints.CHECKPOINT_BYTES
          STORE_PROPOSER_BOOST_ROOT_OFFSET PROPOSER_BOOST_ROOT_BYTES at hw
        dsimp only [e]; simp only [nvCanRead, decide_eq_true_eq]
        dsimp only [nvArgs] at hw; rcases hw with hw | hw | hw <;> omega,
        by
          change Within (nvArgs.store + STORE_TIME_MS_OFFSET) 8 p ∨
            Within (nvArgs.store + STORE_JUSTIFIED_CHECKPOINT_OFFSET) (2 * CHECKPOINT_BYTES) p ∨
            Within (nvArgs.store + STORE_PROPOSER_BOOST_ROOT_OFFSET) PROPOSER_BOOST_ROOT_BYTES p at hw
          dsimp only [e]; simp only [nvCanWrite, decide_eq_true_eq]
          exact hw⟩ }

end Lantern.RISCV64.lantern_on_tick_per_slot
