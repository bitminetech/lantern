import LanternProofs.ARM64.ValidatorReward.Program

namespace Lantern.Proofs.ARM64.ValidatorReward

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.GetBaseReward Lantern.Contract
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000


def start (k : Bool) := if k then 11 else 8
def tail (k : Bool) (p : Preset) := count k p - 13

abbrev popArgs : Instr := .ldp .W64 false (.gpr 0#5) (.gpr 1#5) (.Offset .sp 16#64)
abbrev readIndex : Instr := .ldr .W64 .X64 false (.gpr 1#5) (.Offset (.gpr 1#5) 0#64)
abbrev offsetLo : Instr := .moveWide .W64 .MOVZ (.gpr 16#5) 0x128#16 0
abbrev countLo : Instr := .moveWide .W64 .MOVZ (.gpr 16#5) 0x130#16 0
abbrev offsetHi : Instr := .moveWide .W64 .MOVK (.gpr 16#5) 8#16 16
abbrev offsetReg : Instr := .ldr .W64 .X64 false (.gpr 9#5) (.RegOffset (.gpr 0#5) (.gpr 16#5) .UXTX 0)
abbrev countReg : Instr := .ldr .W64 .X64 false (.gpr 10#5) (.RegOffset (.gpr 0#5) (.gpr 16#5) .UXTX 0)
abbrev offsetImm : Instr := .ldr .W64 .X64 false (.gpr 9#5) (.Offset (.gpr 0#5) 0x1128#64)
abbrev countImm : Instr := .ldr .W64 .X64 false (.gpr 10#5) (.Offset (.gpr 0#5) 0x1130#64)
abbrev addOffset : Instr := .addSubShift .W64 .ADD (.gpr 9#5) (.gpr 0#5) (.gpr 9#5) .LSL 0
abbrev addIndex : Instr := .addSubShift .W64 .ADD (.gpr 9#5) (.gpr 9#5) (.gpr 1#5) .LSL 7
abbrev balance : Instr := .ldr .W64 .X64 false (.gpr 9#5) (.Offset (.gpr 9#5) 80#64)
abbrev factor : Instr := .moveWide .W64 .MOVZ (.gpr 10#5) 64#16 0
abbrev scale : Instr := .dataProc3 .W64 .MADD (.gpr 9#5) (.gpr 9#5) (.gpr 10#5) .xzr
abbrev rootValue : Instr := .ldr .W64 .X64 false (.gpr 10#5) (.Offset .sp 48#64)
abbrev divide : Instr := .dataProc2 .W64 .UDIV (.gpr 9#5) (.gpr 9#5) (.gpr 10#5)
abbrev quarter : Instr := .bitfield .W64 .UBFM (.gpr 9#5) (.gpr 9#5) 2 63
abbrev incLo : Instr := .moveWide .W64 .MOVZ (.gpr 10#5) 0xca00#16 0
abbrev incHi : Instr := .moveWide .W64 .MOVK (.gpr 10#5) 0x3b9a#16 16
abbrev perInc : Instr := .ldr .W64 .X64 false (.gpr 11#5) (.Offset .sp 40#64)
abbrev product : Instr := .dataProc3 .W64 .MADD (.gpr 9#5) (.gpr 9#5) (.gpr 11#5) .xzr
abbrev destination : Instr := .ldr .W64 .X64 false (.gpr 12#5) (.Offset .sp 32#64)
abbrev store : Instr := .str .X64 (.gpr 9#5) (.Offset (.gpr 12#5) 0#64)
abbrev success := BaseReward.i16
abbrev pop (k : Bool) : Instr := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp (depth k))
abbrev retLR := BaseReward.i18

theorem decpopArgs (k : Bool) (p : Preset) (b c r : BitVec 64) :
    decode ((linkedArr k p b c r)[start k + 0]'(by rw [callerLinkedArr_size];cases k <;> cases p <;> decide)) =
      some (popArgs) := by
  cases k <;> cases p
  · exact (show decode lantern_get_base_reward.words1[8] = some (popArgs) from by decide)
  · exact (show decode lantern_get_base_reward.words3[8] = some (popArgs) from by decide)
  · exact (show decode lantern_get_base_reward.words0[11] = some (popArgs) from by decide)
  · exact (show decode lantern_get_base_reward.words2[11] = some (popArgs) from by decide)

theorem decreadIndex (k : Bool) (p : Preset) (b c r : BitVec 64) :
    decode ((linkedArr k p b c r)[start k + 1]'(by rw [callerLinkedArr_size];cases k <;> cases p <;> decide)) =
      some (readIndex) := by
  cases k <;> cases p
  · exact (show decode lantern_get_base_reward.words1[9] = some (readIndex) from by decide)
  · exact (show decode lantern_get_base_reward.words3[9] = some (readIndex) from by decide)
  · exact (show decode lantern_get_base_reward.words0[12] = some (readIndex) from by decide)
  · exact (show decode lantern_get_base_reward.words2[12] = some (readIndex) from by decide)

theorem decoffsetLo0 (k : Bool) (b c r : BitVec 64) :
    decode ((linkedArr k .mainnet b c r)[start k + 2]'(by rw [callerLinkedArr_size];cases k <;> decide)) =
      some (offsetLo) := by
  cases k
  · exact (show decode lantern_get_base_reward.words1[10] = some (offsetLo) from by decide)
  · exact (show decode lantern_get_base_reward.words0[13] = some (offsetLo) from by decide)

theorem decoffsetHi1 (k : Bool) (b c r : BitVec 64) :
    decode ((linkedArr k .mainnet b c r)[start k + 3]'(by rw [callerLinkedArr_size];cases k <;> decide)) =
      some (offsetHi) := by
  cases k
  · exact (show decode lantern_get_base_reward.words1[11] = some (offsetHi) from by decide)
  · exact (show decode lantern_get_base_reward.words0[14] = some (offsetHi) from by decide)

theorem decoffsetReg2 (k : Bool) (b c r : BitVec 64) :
    decode ((linkedArr k .mainnet b c r)[start k + 4]'(by rw [callerLinkedArr_size];cases k <;> decide)) =
      some (offsetReg) := by
  cases k
  · exact (show decode lantern_get_base_reward.words1[12] = some (offsetReg) from by decide)
  · exact (show decode lantern_get_base_reward.words0[15] = some (offsetReg) from by decide)

theorem deccountLo3 (k : Bool) (b c r : BitVec 64) :
    decode ((linkedArr k .mainnet b c r)[start k + 5]'(by rw [callerLinkedArr_size];cases k <;> decide)) =
      some (countLo) := by
  cases k
  · exact (show decode lantern_get_base_reward.words1[13] = some (countLo) from by decide)
  · exact (show decode lantern_get_base_reward.words0[16] = some (countLo) from by decide)

theorem decoffsetHi4 (k : Bool) (b c r : BitVec 64) :
    decode ((linkedArr k .mainnet b c r)[start k + 6]'(by rw [callerLinkedArr_size];cases k <;> decide)) =
      some (offsetHi) := by
  cases k
  · exact (show decode lantern_get_base_reward.words1[14] = some (offsetHi) from by decide)
  · exact (show decode lantern_get_base_reward.words0[17] = some (offsetHi) from by decide)

theorem deccountReg5 (k : Bool) (b c r : BitVec 64) :
    decode ((linkedArr k .mainnet b c r)[start k + 7]'(by rw [callerLinkedArr_size];cases k <;> decide)) =
      some (countReg) := by
  cases k
  · exact (show decode lantern_get_base_reward.words1[15] = some (countReg) from by decide)
  · exact (show decode lantern_get_base_reward.words0[18] = some (countReg) from by decide)

theorem decoffsetImm0 (k : Bool) (b c r : BitVec 64) :
    decode ((linkedArr k .minimal b c r)[start k + 2]'(by rw [callerLinkedArr_size];cases k <;> decide)) =
      some (offsetImm) := by
  cases k
  · exact (show decode lantern_get_base_reward.words3[10] = some (offsetImm) from by decide)
  · exact (show decode lantern_get_base_reward.words2[13] = some (offsetImm) from by decide)

theorem deccountImm1 (k : Bool) (b c r : BitVec 64) :
    decode ((linkedArr k .minimal b c r)[start k + 3]'(by rw [callerLinkedArr_size];cases k <;> decide)) =
      some (countImm) := by
  cases k
  · exact (show decode lantern_get_base_reward.words3[11] = some (countImm) from by decide)
  · exact (show decode lantern_get_base_reward.words2[14] = some (countImm) from by decide)

theorem decaddOffset (k : Bool) (p : Preset) (b c r : BitVec 64) :
    decode ((linkedArr k p b c r)[tail k p + 0]'(by rw [callerLinkedArr_size];cases k <;> cases p <;> decide)) =
      some (addOffset) := by
  cases k <;> cases p
  · exact (show decode lantern_get_base_reward.words1[16] = some (addOffset) from by decide)
  · exact (show decode lantern_get_base_reward.words3[12] = some (addOffset) from by decide)
  · exact (show decode lantern_get_base_reward.words0[19] = some (addOffset) from by decide)
  · exact (show decode lantern_get_base_reward.words2[15] = some (addOffset) from by decide)

theorem decaddIndex (k : Bool) (p : Preset) (b c r : BitVec 64) :
    decode ((linkedArr k p b c r)[tail k p + 1]'(by rw [callerLinkedArr_size];cases k <;> cases p <;> decide)) =
      some (addIndex) := by
  cases k <;> cases p
  · exact (show decode lantern_get_base_reward.words1[17] = some (addIndex) from by decide)
  · exact (show decode lantern_get_base_reward.words3[13] = some (addIndex) from by decide)
  · exact (show decode lantern_get_base_reward.words0[20] = some (addIndex) from by decide)
  · exact (show decode lantern_get_base_reward.words2[16] = some (addIndex) from by decide)

theorem decbalance (k : Bool) (p : Preset) (b c r : BitVec 64) :
    decode ((linkedArr k p b c r)[tail k p + 2]'(by rw [callerLinkedArr_size];cases k <;> cases p <;> decide)) =
      some (balance) := by
  cases k <;> cases p
  · exact (show decode lantern_get_base_reward.words1[18] = some (balance) from by decide)
  · exact (show decode lantern_get_base_reward.words3[14] = some (balance) from by decide)
  · exact (show decode lantern_get_base_reward.words0[21] = some (balance) from by decide)
  · exact (show decode lantern_get_base_reward.words2[17] = some (balance) from by decide)

theorem decdestination (k : Bool) (p : Preset) (b c r : BitVec 64) :
    decode ((linkedArr k p b c r)[tail k p + 8]'(by rw [callerLinkedArr_size];cases k <;> cases p <;> decide)) =
      some (destination) := by
  cases k <;> cases p
  · exact (show decode lantern_get_base_reward.words1[24] = some (destination) from by decide)
  · exact (show decode lantern_get_base_reward.words3[20] = some (destination) from by decide)
  · exact (show decode lantern_get_base_reward.words0[27] = some (destination) from by decide)
  · exact (show decode lantern_get_base_reward.words2[23] = some (destination) from by decide)

theorem decstore (k : Bool) (p : Preset) (b c r : BitVec 64) :
    decode ((linkedArr k p b c r)[tail k p + 9]'(by rw [callerLinkedArr_size];cases k <;> cases p <;> decide)) =
      some (store) := by
  cases k <;> cases p
  · exact (show decode lantern_get_base_reward.words1[25] = some (store) from by decide)
  · exact (show decode lantern_get_base_reward.words3[21] = some (store) from by decide)
  · exact (show decode lantern_get_base_reward.words0[28] = some (store) from by decide)
  · exact (show decode lantern_get_base_reward.words2[24] = some (store) from by decide)

theorem decsuccess (k : Bool) (p : Preset) (b c r : BitVec 64) :
    decode ((linkedArr k p b c r)[tail k p + 10]'(by rw [callerLinkedArr_size];cases k <;> cases p <;> decide)) =
      some (success) := by
  cases k <;> cases p
  · exact (show decode lantern_get_base_reward.words1[26] = some (success) from by decide)
  · exact (show decode lantern_get_base_reward.words3[22] = some (success) from by decide)
  · exact (show decode lantern_get_base_reward.words0[29] = some (success) from by decide)
  · exact (show decode lantern_get_base_reward.words2[25] = some (success) from by decide)

theorem decpop (k : Bool) (p : Preset) (b c r : BitVec 64) :
    decode ((linkedArr k p b c r)[tail k p + 11]'(by rw [callerLinkedArr_size];cases k <;> cases p <;> decide)) =
      some (pop k) := by
  cases k <;> cases p
  · exact (show decode lantern_get_base_reward.words1[27] = some (pop false) from by decide)
  · exact (show decode lantern_get_base_reward.words3[23] = some (pop false) from by decide)
  · exact (show decode lantern_get_base_reward.words0[30] = some (pop true) from by decide)
  · exact (show decode lantern_get_base_reward.words2[26] = some (pop true) from by decide)

theorem decretLR (k : Bool) (p : Preset) (b c r : BitVec 64) :
    decode ((linkedArr k p b c r)[tail k p + 12]'(by rw [callerLinkedArr_size];cases k <;> cases p <;> decide)) =
      some (retLR) := by
  cases k <;> cases p
  · exact (show decode lantern_get_base_reward.words1[28] = some (retLR) from by decide)
  · exact (show decode lantern_get_base_reward.words3[24] = some (retLR) from by decide)
  · exact (show decode lantern_get_base_reward.words0[31] = some (retLR) from by decide)
  · exact (show decode lantern_get_base_reward.words2[27] = some (retLR) from by decide)

theorem decfactor0 (p : Preset) (b c r : BitVec 64) :
    decode ((linkedArr true p b c r)[tail true p + 3]'(by rw [callerLinkedArr_size];cases p <;> decide)) =
      some (factor) := by
  cases p
  · exact (show decode lantern_get_base_reward.words0[22] = some (factor) from by decide)
  · exact (show decode lantern_get_base_reward.words2[18] = some (factor) from by decide)

theorem decscale1 (p : Preset) (b c r : BitVec 64) :
    decode ((linkedArr true p b c r)[tail true p + 4]'(by rw [callerLinkedArr_size];cases p <;> decide)) =
      some (scale) := by
  cases p
  · exact (show decode lantern_get_base_reward.words0[23] = some (scale) from by decide)
  · exact (show decode lantern_get_base_reward.words2[19] = some (scale) from by decide)

theorem decrootValue2 (p : Preset) (b c r : BitVec 64) :
    decode ((linkedArr true p b c r)[tail true p + 5]'(by rw [callerLinkedArr_size];cases p <;> decide)) =
      some (rootValue) := by
  cases p
  · exact (show decode lantern_get_base_reward.words0[24] = some (rootValue) from by decide)
  · exact (show decode lantern_get_base_reward.words2[20] = some (rootValue) from by decide)

theorem decdivide3 (p : Preset) (b c r : BitVec 64) :
    decode ((linkedArr true p b c r)[tail true p + 6]'(by rw [callerLinkedArr_size];cases p <;> decide)) =
      some (divide) := by
  cases p
  · exact (show decode lantern_get_base_reward.words0[25] = some (divide) from by decide)
  · exact (show decode lantern_get_base_reward.words2[21] = some (divide) from by decide)

theorem decquarter4 (p : Preset) (b c r : BitVec 64) :
    decode ((linkedArr true p b c r)[tail true p + 7]'(by rw [callerLinkedArr_size];cases p <;> decide)) =
      some (quarter) := by
  cases p
  · exact (show decode lantern_get_base_reward.words0[26] = some (quarter) from by decide)
  · exact (show decode lantern_get_base_reward.words2[22] = some (quarter) from by decide)

theorem decincLo0 (p : Preset) (b c r : BitVec 64) :
    decode ((linkedArr false p b c r)[tail false p + 3]'(by rw [callerLinkedArr_size];cases p <;> decide)) =
      some (incLo) := by
  cases p
  · exact (show decode lantern_get_base_reward.words1[19] = some (incLo) from by decide)
  · exact (show decode lantern_get_base_reward.words3[15] = some (incLo) from by decide)

theorem decincHi1 (p : Preset) (b c r : BitVec 64) :
    decode ((linkedArr false p b c r)[tail false p + 4]'(by rw [callerLinkedArr_size];cases p <;> decide)) =
      some (incHi) := by
  cases p
  · exact (show decode lantern_get_base_reward.words1[20] = some (incHi) from by decide)
  · exact (show decode lantern_get_base_reward.words3[16] = some (incHi) from by decide)

theorem decdivide2 (p : Preset) (b c r : BitVec 64) :
    decode ((linkedArr false p b c r)[tail false p + 5]'(by rw [callerLinkedArr_size];cases p <;> decide)) =
      some (divide) := by
  cases p
  · exact (show decode lantern_get_base_reward.words1[21] = some (divide) from by decide)
  · exact (show decode lantern_get_base_reward.words3[17] = some (divide) from by decide)

theorem decperInc3 (p : Preset) (b c r : BitVec 64) :
    decode ((linkedArr false p b c r)[tail false p + 6]'(by rw [callerLinkedArr_size];cases p <;> decide)) =
      some (perInc) := by
  cases p
  · exact (show decode lantern_get_base_reward.words1[22] = some (perInc) from by decide)
  · exact (show decode lantern_get_base_reward.words3[18] = some (perInc) from by decide)

theorem decproduct4 (p : Preset) (b c r : BitVec 64) :
    decode ((linkedArr false p b c r)[tail false p + 7]'(by rw [callerLinkedArr_size];cases p <;> decide)) =
      some (product) := by
  cases p
  · exact (show decode lantern_get_base_reward.words1[23] = some (product) from by decide)
  · exact (show decode lantern_get_base_reward.words3[19] = some (product) from by decide)

end Lantern.Proofs.ARM64.ValidatorReward
