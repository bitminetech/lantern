import LanternReference.CanBuilderCoverBid
import LanternModels.ARM64.lantern_can_builder_cover_bidImage
import LanternProofs.ARM64.Contract
import LanternProofs.ARM64.Helpers
import LanternProofs.ARM64.lantern_get_pending_balance_to_withdraw_for_builder.Equal
import LanternProofs.ARM64.lantern_can_builder_cover_bid.CalleeTrace

/-!
ARM64 (`Armv8.0-A`, AAPCS64) formal verification (`equal`, `publicTrace`, `nonVacuity`) for
`lantern_can_builder_cover_bid` (`fork` object, `gloas` × `mainnet`/`minimal`, L1 calling
`lantern_get_pending_balance_to_withdraw_for_builder`).
-/

namespace Lantern.Proofs.ARM64.lantern_can_builder_cover_bid

open Arm64
open Lantern.Models
open Lantern.Models.ARM64
open Lantern.Models.ARM64.lantern_can_builder_cover_bid
open Lantern.Reference
open Lantern.Reference.CanBuilderCoverBid
open Lantern.Contract
open Lantern.Proofs.ARM64.Contract
open Lantern.Proofs.ARM64.Helpers
open Lantern.Proofs.ARM64.Helpers.Mem

abbrev spec := Lantern.Reference.CanBuilderCoverBid.spec
abbrev argsList := Lantern.Reference.CanBuilderCoverBid.argsList

def presetWords : Preset → Array (BitVec 32)
  | .mainnet => words0
  | .minimal => words1

def callWordIdx : Preset → Nat
  | .mainnet => 28
  | .minimal => 24

theorem presetWords_size (p : Preset) :
    (presetWords p).size = match p with | .mainnet => 80 | .minimal => 72 := by
  cases p <;> rfl

def mkEvent (inst : Arm64.Instr) (s : Arm64.State) : Event :=
  { pc := s.pc
    low := s.sp
    accesses := dataAccesses inst s
    target := match inst with
      | .bl offset => some (s.pc + offset)
      | .blr rn => some (s.readReg64 rn)
      | _ => none }

def callImm (pc target : BitVec 64) : BitVec 26 :=
  ((target - pc) >>> 2).extractLsb' 0 26

def blWord (imm : BitVec 26) : BitVec 32 :=
  0b100101#6 ++ imm

def CallReach (pc target : BitVec 64) : Prop :=
  pc + ((callImm pc target).signExtend 64 <<< 2) = target

def linkedWords (p : Preset) (base cBase : BitVec 64) : List (BitVec 32) :=
  (presetWords p).toList.set (callWordIdx p)
    (blWord (callImm (base + BitVec.ofNat 64 (4 * callWordIdx p)) cBase))

private def linkedArr (p : Preset) (base cBase : BitVec 64) : Array (BitVec 32) :=
  (linkedWords p base cBase).toArray

private theorem linkedWords_length (p : Preset) (base cBase : BitVec 64) :
    (linkedWords p base cBase).length = (presetWords p).size := by
  simp [linkedWords]

private theorem linkedArr_size (p : Preset) (base cBase : BitVec 64) :
    (linkedArr p base cBase).size = (presetWords p).size := by
  simp [linkedArr, linkedWords]

private theorem linkedArr_getElem_ne (p : Preset) (base cBase : BitVec 64) (idx : Nat)
    (hidx : idx < (presetWords p).size) (hne : idx ≠ callWordIdx p) :
    (linkedArr p base cBase)[idx]'(by rw [linkedArr_size]; exact hidx) =
      (presetWords p)[idx]'hidx := by
  simp only [linkedArr, linkedWords, List.getElem_toArray]
  exact List.getElem_set_ne hne.symm (by simp; exact hidx)

private theorem linkedArr_getElem_call (p : Preset) (base cBase : BitVec 64) :
    (linkedArr p base cBase)[callWordIdx p]'(by
      rw [linkedArr_size]; cases p <;> decide) =
      blWord (callImm (base + BitVec.ofNat 64 (4 * callWordIdx p)) cBase) := by
  simp [linkedArr, linkedWords]

def stepBound (m : Lantern.Reference.Memory) (a : Args) : Nat :=
  (match a.preset with | .mainnet => 29 | .minimal => 25) +
  CalleeTrace.expectedSteps m (toCalleeArgs a 0) +
  (match a.preset with | .mainnet => 35 | .minimal => 31)

def fixEnv (e : Contract.Env) : Prop :=
  ∃ v ∈ variants,
    e.textBytes = 4 * (presetWords v.preset).size ∧
    e.entryOffset = 0 ∧
    e.mkEvent = mkEvent

def HasCallee (e : Contract.Env) (p : Preset) : Prop :=
  ∃ v ∈ variants, v.preset = p ∧
    e.textBytes = 4 * (presetWords p).size ∧
    e.entryOffset = 0 ∧
    e.mkEvent = mkEvent ∧
    ∃ cBase : BitVec 64,
      e.prog = Arm64.Program.ofWords e.base (linkedWords p e.base cBase) ∧
      CallReach (e.base + BitVec.ofNat 64 (4 * callWordIdx p)) cBase ∧
      e.calleeName cBase = "lantern_get_pending_balance_to_withdraw_for_builder" ∧
      (Arm64.Program.ofWords cBase (CalleeTrace.presetWords p).toList).CodeLoaded e.state.mem ∧
      (∀ q, Within cBase.toNat (4 * (CalleeTrace.presetWords p).size) q → ¬stack e q)

def machine : Lantern.Contract.Machine Args :=
  let base := Lantern.Proofs.ARM64.Contract.machine spec argsList fixEnv
  { base with admissible := fun e m a => base.admissible e m a ∧ HasCallee e a.preset }

/-! ### Decoded Instructions -/

@[reducible] private def iProStp0  : Arm64.Instr := .stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp (-112#64))
@[reducible] private def iProMovFp : Arm64.Instr := .addSubImm .W64 .ADD (.gpr 29#5) .sp 0#12 false
@[reducible] private def iProStp1  : Arm64.Instr := .stp .W64 (.gpr 19#5) (.gpr 20#5) (.Offset .sp 16#64)
@[reducible] private def iProStp2  : Arm64.Instr := .stp .W64 (.gpr 21#5) (.gpr 22#5) (.Offset .sp 32#64)
@[reducible] private def iProStp3  : Arm64.Instr := .stp .W64 (.gpr 23#5) (.gpr 24#5) (.Offset .sp 48#64)
@[reducible] private def iProStp4  : Arm64.Instr := .stp .W64 (.gpr 25#5) (.gpr 26#5) (.Offset .sp 64#64)
@[reducible] private def iProStp5  : Arm64.Instr := .stp .W64 (.gpr 27#5) (.gpr 28#5) (.Offset .sp 80#64)
@[reducible] private def iMov (rd rn : BitVec 5) : Arm64.Instr :=
  .logicalShift .W64 .ORR (.gpr rd) .xzr (.gpr rn) .LSL 0
@[reducible] private def iStrZeroOut : Arm64.Instr := .str .X64 .xzr (.Offset (.gpr 22#5) 0#64)
@[reducible] private def iLdrBIdx  : Arm64.Instr := .ldr .W64 .X64 false (.gpr 1#5) (.Offset (.gpr 20#5) 0#64)
@[reducible] private def imMovzOff : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 16#5) 0xc4f8#16 0
@[reducible] private def imMovkOff : Arm64.Instr := .moveWide .W64 .MOVK (.gpr 16#5) 0x0029#16 16
@[reducible] private def imLdrOff  : Arm64.Instr := .ldr .W64 .X64 false (.gpr 9#5) (.RegOffset (.gpr 0#5) (.gpr 16#5) .UXTX 0)
@[reducible] private def imMovzCnt : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 16#5) 0xc500#16 0
@[reducible] private def imMovkCnt : Arm64.Instr := .moveWide .W64 .MOVK (.gpr 16#5) 0x0029#16 16
@[reducible] private def imLdrCnt  : Arm64.Instr := .ldr .W64 .X64 false (.gpr 10#5) (.RegOffset (.gpr 0#5) (.gpr 16#5) .UXTX 0)
@[reducible] private def inLdrOff  : Arm64.Instr := .ldr .W64 .X64 false (.gpr 9#5) (.Offset (.gpr 0#5) 0x2978#64)
@[reducible] private def inLdrCnt  : Arm64.Instr := .ldr .W64 .X64 false (.gpr 10#5) (.Offset (.gpr 0#5) 0x2980#64)
@[reducible] private def iAddBase  : Arm64.Instr := .addSubShift .W64 .ADD (.gpr 9#5) (.gpr 0#5) (.gpr 9#5) .LSL 0
@[reducible] private def iCmpIdx   : Arm64.Instr := .addSubShift .W64 .SUBS .xzr (.gpr 1#5) (.gpr 10#5) .LSL 0
@[reducible] private def iBcs (off : BitVec 64) : Arm64.Instr := .bCond .CS off
@[reducible] private def iBcc (off : BitVec 64) : Arm64.Instr := .bCond .CC off
@[reducible] private def iMovzSz   : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 10#5) 0x60#16 0
@[reducible] private def iMadd     : Arm64.Instr := .dataProc3 .W64 .MADD (.gpr 9#5) (.gpr 1#5) (.gpr 10#5) (.gpr 9#5)
@[reducible] private def iAddTmp   : Arm64.Instr := .addSubImm .W64 .ADD (.gpr 2#5) .sp 0x60#12 false
@[reducible] private def iCbnz (off : BitVec 64) : Arm64.Instr := .cbz .W64 true (.gpr 0#5) off
@[reducible] private def iLdrBal   : Arm64.Instr := .ldr .W64 .X64 false (.gpr 10#5) (.Offset (.gpr 9#5) 0x48#64)
@[reducible] private def iLdrPend  : Arm64.Instr := .ldr .W64 .X64 false (.gpr 11#5) (.Offset .sp 0x60#64)
@[reducible] private def iMovzMin  : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 12#5) 0xca00#16 0
@[reducible] private def iMovkMin  : Arm64.Instr := .moveWide .W64 .MOVK (.gpr 12#5) 0x3b9a#16 16
@[reducible] private def iAddsMin  : Arm64.Instr := .addSubShift .W64 .ADDS (.gpr 11#5) (.gpr 11#5) (.gpr 12#5) .LSL 0
@[reducible] private def iCmpBal   : Arm64.Instr := .addSubShift .W64 .SUBS .xzr (.gpr 10#5) (.gpr 11#5) .LSL 0
@[reducible] private def iSubBal   : Arm64.Instr := .addSubShift .W64 .SUB (.gpr 10#5) (.gpr 10#5) (.gpr 11#5) .LSL 0
@[reducible] private def iLdrBid   : Arm64.Instr := .ldr .W64 .X64 false (.gpr 12#5) (.Offset (.gpr 21#5) 0#64)
@[reducible] private def iCmpRem   : Arm64.Instr := .addSubShift .W64 .SUBS .xzr (.gpr 10#5) (.gpr 12#5) .LSL 0
@[reducible] private def iCsetHs   : Arm64.Instr := .condSelect .W64 .CSINC (.gpr 10#5) .xzr .xzr .CC
@[reducible] private def iStrOut   : Arm64.Instr := .str .X64 (.gpr 10#5) (.Offset (.gpr 22#5) 0#64)
@[reducible] private def iMovRet (v : BitVec 16) : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 0#5) v 0
@[reducible] private def iEpLdp5   : Arm64.Instr := .ldp .W64 false (.gpr 27#5) (.gpr 28#5) (.Offset .sp 80#64)
@[reducible] private def iEpLdp4   : Arm64.Instr := .ldp .W64 false (.gpr 25#5) (.gpr 26#5) (.Offset .sp 64#64)
@[reducible] private def iEpLdp3   : Arm64.Instr := .ldp .W64 false (.gpr 23#5) (.gpr 24#5) (.Offset .sp 48#64)
@[reducible] private def iEpLdp2   : Arm64.Instr := .ldp .W64 false (.gpr 21#5) (.gpr 22#5) (.Offset .sp 32#64)
@[reducible] private def iEpLdp1   : Arm64.Instr := .ldp .W64 false (.gpr 19#5) (.gpr 20#5) (.Offset .sp 16#64)
@[reducible] private def iEpLdp0   : Arm64.Instr := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp 112#64)
@[reducible] private def iRet      : Arm64.Instr := .ret (.gpr 30#5)

-- Mainnet decodes
private theorem dec_m0  : decode words0[0]  = some iProStp0 := by decide
private theorem dec_m1  : decode words0[1]  = some iProMovFp := by decide
private theorem dec_m2  : decode words0[2]  = some iProStp1 := by decide
private theorem dec_m3  : decode words0[3]  = some iProStp2 := by decide
private theorem dec_m4  : decode words0[4]  = some iProStp3 := by decide
private theorem dec_m5  : decode words0[5]  = some iProStp4 := by decide
private theorem dec_m6  : decode words0[6]  = some iProStp5 := by decide
private theorem dec_m7  : decode words0[7]  = some (iMov 19 0) := by decide
private theorem dec_m8  : decode words0[8]  = some (iMov 20 1) := by decide
private theorem dec_m9  : decode words0[9]  = some (iMov 21 2) := by decide
private theorem dec_m10 : decode words0[10] = some (iMov 22 3) := by decide
private theorem dec_m11 : decode words0[11] = some iStrZeroOut := by decide
private theorem dec_m12 : decode words0[12] = some (iMov 0 19) := by decide
private theorem dec_m13 : decode words0[13] = some iLdrBIdx := by decide
private theorem dec_m14 : decode words0[14] = some imMovzOff := by decide
private theorem dec_m15 : decode words0[15] = some imMovkOff := by decide
private theorem dec_m16 : decode words0[16] = some imLdrOff := by decide
private theorem dec_m17 : decode words0[17] = some imMovzCnt := by decide
private theorem dec_m18 : decode words0[18] = some imMovkCnt := by decide
private theorem dec_m19 : decode words0[19] = some imLdrCnt := by decide
private theorem dec_m20 : decode words0[20] = some iAddBase := by decide
private theorem dec_m21 : decode words0[21] = some iCmpIdx := by decide
private theorem dec_m22 : decode words0[22] = some (iBcs 0xc8#64) := by decide
private theorem dec_m23 : decode words0[23] = some iMovzSz := by decide
private theorem dec_m24 : decode words0[24] = some iMadd := by decide
private theorem dec_m25 : decode words0[25] = some (iMov 0 19) := by decide
private theorem dec_m26 : decode words0[26] = some (iMov 1 20) := by decide
private theorem dec_m27 : decode words0[27] = some iAddTmp := by decide
private theorem dec_m29 : decode words0[29] = some (iCbnz 0x70#64) := by decide
private theorem dec_m30 : decode words0[30] = some (iMov 0 19) := by decide
private theorem dec_m31 : decode words0[31] = some iLdrBIdx := by decide
private theorem dec_m32 : decode words0[32] = some imMovzOff := by decide
private theorem dec_m33 : decode words0[33] = some imMovkOff := by decide
private theorem dec_m34 : decode words0[34] = some imLdrOff := by decide
private theorem dec_m35 : decode words0[35] = some imMovzCnt := by decide
private theorem dec_m36 : decode words0[36] = some imMovkCnt := by decide
private theorem dec_m37 : decode words0[37] = some imLdrCnt := by decide
private theorem dec_m38 : decode words0[38] = some iAddBase := by decide
private theorem dec_m39 : decode words0[39] = some iCmpIdx := by decide
private theorem dec_m40 : decode words0[40] = some (iBcs 0x80#64) := by decide
private theorem dec_m41 : decode words0[41] = some iMovzSz := by decide
private theorem dec_m42 : decode words0[42] = some iMadd := by decide
private theorem dec_m43 : decode words0[43] = some iLdrBal := by decide
private theorem dec_m44 : decode words0[44] = some iLdrPend := by decide
private theorem dec_m45 : decode words0[45] = some iMovzMin := by decide
private theorem dec_m46 : decode words0[46] = some iMovkMin := by decide
private theorem dec_m47 : decode words0[47] = some iAddsMin := by decide
private theorem dec_m48 : decode words0[48] = some (iBcs 0x40#64) := by decide
private theorem dec_m49 : decode words0[49] = some iCmpBal := by decide
private theorem dec_m50 : decode words0[50] = some (iBcc 0x18#64) := by decide
private theorem dec_m51 : decode words0[51] = some iSubBal := by decide
private theorem dec_m52 : decode words0[52] = some iLdrBid := by decide
private theorem dec_m53 : decode words0[53] = some iCmpRem := by decide
private theorem dec_m54 : decode words0[54] = some iCsetHs := by decide
private theorem dec_m55 : decode words0[55] = some iStrOut := by decide
private theorem dec_m56 : decode words0[56] = some (iMovRet 0#16) := by decide
private theorem dec_m57 : decode words0[57] = some iEpLdp5 := by decide
private theorem dec_m58 : decode words0[58] = some iEpLdp4 := by decide
private theorem dec_m59 : decode words0[59] = some iEpLdp3 := by decide
private theorem dec_m60 : decode words0[60] = some iEpLdp2 := by decide
private theorem dec_m61 : decode words0[61] = some iEpLdp1 := by decide
private theorem dec_m62 : decode words0[62] = some iEpLdp0 := by decide
private theorem dec_m63 : decode words0[63] = some iRet := by decide
private theorem dec_m64 : decode words0[64] = some (iMovRet 4#16) := by decide
private theorem dec_m65 : decode words0[65] = some iEpLdp5 := by decide
private theorem dec_m66 : decode words0[66] = some iEpLdp4 := by decide
private theorem dec_m67 : decode words0[67] = some iEpLdp3 := by decide
private theorem dec_m68 : decode words0[68] = some iEpLdp2 := by decide
private theorem dec_m69 : decode words0[69] = some iEpLdp1 := by decide
private theorem dec_m70 : decode words0[70] = some iEpLdp0 := by decide
private theorem dec_m71 : decode words0[71] = some iRet := by decide
private theorem dec_m72 : decode words0[72] = some (iMovRet 31#16) := by decide
private theorem dec_m73 : decode words0[73] = some iEpLdp5 := by decide
private theorem dec_m74 : decode words0[74] = some iEpLdp4 := by decide
private theorem dec_m75 : decode words0[75] = some iEpLdp3 := by decide
private theorem dec_m76 : decode words0[76] = some iEpLdp2 := by decide
private theorem dec_m77 : decode words0[77] = some iEpLdp1 := by decide
private theorem dec_m78 : decode words0[78] = some iEpLdp0 := by decide
private theorem dec_m79 : decode words0[79] = some iRet := by decide

-- Minimal decodes
private theorem dec_n0  : decode words1[0]  = some iProStp0 := by decide
private theorem dec_n1  : decode words1[1]  = some iProMovFp := by decide
private theorem dec_n2  : decode words1[2]  = some iProStp1 := by decide
private theorem dec_n3  : decode words1[3]  = some iProStp2 := by decide
private theorem dec_n4  : decode words1[4]  = some iProStp3 := by decide
private theorem dec_n5  : decode words1[5]  = some iProStp4 := by decide
private theorem dec_n6  : decode words1[6]  = some iProStp5 := by decide
private theorem dec_n7  : decode words1[7]  = some (iMov 19 0) := by decide
private theorem dec_n8  : decode words1[8]  = some (iMov 20 1) := by decide
private theorem dec_n9  : decode words1[9]  = some (iMov 21 2) := by decide
private theorem dec_n10 : decode words1[10] = some (iMov 22 3) := by decide
private theorem dec_n11 : decode words1[11] = some iStrZeroOut := by decide
private theorem dec_n12 : decode words1[12] = some (iMov 0 19) := by decide
private theorem dec_n13 : decode words1[13] = some iLdrBIdx := by decide
private theorem dec_n14 : decode words1[14] = some inLdrOff := by decide
private theorem dec_n15 : decode words1[15] = some inLdrCnt := by decide
private theorem dec_n16 : decode words1[16] = some iAddBase := by decide
private theorem dec_n17 : decode words1[17] = some iCmpIdx := by decide
private theorem dec_n18 : decode words1[18] = some (iBcs 0xb8#64) := by decide
private theorem dec_n19 : decode words1[19] = some iMovzSz := by decide
private theorem dec_n20 : decode words1[20] = some iMadd := by decide
private theorem dec_n21 : decode words1[21] = some (iMov 0 19) := by decide
private theorem dec_n22 : decode words1[22] = some (iMov 1 20) := by decide
private theorem dec_n23 : decode words1[23] = some iAddTmp := by decide
private theorem dec_n25 : decode words1[25] = some (iCbnz 0x60#64) := by decide
private theorem dec_n26 : decode words1[26] = some (iMov 0 19) := by decide
private theorem dec_n27 : decode words1[27] = some iLdrBIdx := by decide
private theorem dec_n28 : decode words1[28] = some inLdrOff := by decide
private theorem dec_n29 : decode words1[29] = some inLdrCnt := by decide
private theorem dec_n30 : decode words1[30] = some iAddBase := by decide
private theorem dec_n31 : decode words1[31] = some iCmpIdx := by decide
private theorem dec_n32 : decode words1[32] = some (iBcs 0x80#64) := by decide
private theorem dec_n33 : decode words1[33] = some iMovzSz := by decide
private theorem dec_n34 : decode words1[34] = some iMadd := by decide
private theorem dec_n35 : decode words1[35] = some iLdrBal := by decide
private theorem dec_n36 : decode words1[36] = some iLdrPend := by decide
private theorem dec_n37 : decode words1[37] = some iMovzMin := by decide
private theorem dec_n38 : decode words1[38] = some iMovkMin := by decide
private theorem dec_n39 : decode words1[39] = some iAddsMin := by decide
private theorem dec_n40 : decode words1[40] = some (iBcs 0x40#64) := by decide
private theorem dec_n41 : decode words1[41] = some iCmpBal := by decide
private theorem dec_n42 : decode words1[42] = some (iBcc 0x18#64) := by decide
private theorem dec_n43 : decode words1[43] = some iSubBal := by decide
private theorem dec_n44 : decode words1[44] = some iLdrBid := by decide
private theorem dec_n45 : decode words1[45] = some iCmpRem := by decide
private theorem dec_n46 : decode words1[46] = some iCsetHs := by decide
private theorem dec_n47 : decode words1[47] = some iStrOut := by decide
private theorem dec_n48 : decode words1[48] = some (iMovRet 0#16) := by decide
private theorem dec_n49 : decode words1[49] = some iEpLdp5 := by decide
private theorem dec_n50 : decode words1[50] = some iEpLdp4 := by decide
private theorem dec_n51 : decode words1[51] = some iEpLdp3 := by decide
private theorem dec_n52 : decode words1[52] = some iEpLdp2 := by decide
private theorem dec_n53 : decode words1[53] = some iEpLdp1 := by decide
private theorem dec_n54 : decode words1[54] = some iEpLdp0 := by decide
private theorem dec_n55 : decode words1[55] = some iRet := by decide
private theorem dec_n56 : decode words1[56] = some (iMovRet 4#16) := by decide
private theorem dec_n57 : decode words1[57] = some iEpLdp5 := by decide
private theorem dec_n58 : decode words1[58] = some iEpLdp4 := by decide
private theorem dec_n59 : decode words1[59] = some iEpLdp3 := by decide
private theorem dec_n60 : decode words1[60] = some iEpLdp2 := by decide
private theorem dec_n61 : decode words1[61] = some iEpLdp1 := by decide
private theorem dec_n62 : decode words1[62] = some iEpLdp0 := by decide
private theorem dec_n63 : decode words1[63] = some iRet := by decide
private theorem dec_n64 : decode words1[64] = some (iMovRet 31#16) := by decide
private theorem dec_n65 : decode words1[65] = some iEpLdp5 := by decide
private theorem dec_n66 : decode words1[66] = some iEpLdp4 := by decide
private theorem dec_n67 : decode words1[67] = some iEpLdp3 := by decide
private theorem dec_n68 : decode words1[68] = some iEpLdp2 := by decide
private theorem dec_n69 : decode words1[69] = some iEpLdp1 := by decide
private theorem dec_n70 : decode words1[70] = some iEpLdp0 := by decide
private theorem dec_n71 : decode words1[71] = some iRet := by decide

/-! ### Bitvector, Memory, BL-Decode & Composition Helpers -/

private theorem bv64_add_ofNat (b : BitVec 64) (x y : Nat) :
    b + BitVec.ofNat 64 x + BitVec.ofNat 64 y = b + BitVec.ofNat 64 (x + y) := by
  have : BitVec.ofNat 64 x + BitVec.ofNat 64 y = BitVec.ofNat 64 (x + y) := by bv_omega
  rw [BitVec.add_assoc, this]

private theorem bv64_sub112_add (sp : BitVec 64) (k : Nat) :
    (sp - 112#64) + BitVec.ofNat 64 k = sp - BitVec.ofNat 64 (112 - k) ∨ 112 < k := by
  by_cases hk : k ≤ 112
  · left; bv_omega
  · right; omega

private theorem bv64_sub112_add_le (sp : BitVec 64) (k : Nat) (hk : k ≤ 112) :
    (sp - 112#64) + BitVec.ofNat 64 k = sp - BitVec.ofNat 64 (112 - k) := by bv_omega

private theorem bv64_sub_add_j (x : BitVec 64) (a b c j : Nat) (h : b + c = a) :
    x - BitVec.ofNat 64 b + BitVec.ofNat 64 j = x - BitVec.ofNat 64 a + BitVec.ofNat 64 (c + j) := by
  have h1 : BitVec.ofNat 64 (c + j) = BitVec.ofNat 64 c + BitVec.ofNat 64 j := by bv_omega
  have h2 : x - BitVec.ofNat 64 a + BitVec.ofNat 64 c = x - BitVec.ofNat 64 b := by
    subst h; simp [BitVec.ofNat_add]; bv_omega
  rw [h1, ← BitVec.add_assoc, h2]

private theorem bv64_sub112_add_j_toNat (sp : BitVec 64) (h : 112 ≤ sp.toNat) (j : Nat) (hj : j < 112) :
    (sp - 112#64 + BitVec.ofNat 64 j).toNat = sp.toNat - 112 + j := by bv_omega

private theorem bv64_sub112_aligned (sp : BitVec 64) (h112 : 112 ≤ sp.toNat) (hal : sp.toNat % 16 = 0) :
    ((sp - 112#64) &&& 15#64 == 0#64) = true := by
  apply beq_iff_eq.mpr; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (15#64 : BitVec 64).toNat = 2 ^ 4 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, show (sp - 112#64).toNat = sp.toNat - 112 from by bv_omega,
    show (0#64 : BitVec 64).toNat = 0 from rfl]
  omega

private theorem readReg64_advancePC (s : Arm64.State) (r : Arm64.Reg) :
    s.advancePC.readReg64 r = s.readReg64 r := rfl

private theorem readReg64_setPC (s : Arm64.State) (pc : BitVec 64) (r : Arm64.Reg) :
    (s.setPC pc).readReg64 r = s.readReg64 r := rfl

private theorem readReg64_setPState (s : Arm64.State) (ps : PState) (r : Arm64.Reg) :
    (s.setPState ps).readReg64 r = s.readReg64 r := rfl

private theorem blWord_top (imm : BitVec 26) :
    blWord imm &&& 0xfc000000#32 = 0x94000000#32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [blWord, BitVec.getLsbD_and, BitVec.getLsbD_append]
  have hsplit : k < 26 ∨ k = 26 ∨ k = 27 ∨ k = 28 ∨ k = 29 ∨ k = 30 ∨ k = 31 := by omega
  rcases hsplit with hlt | rfl | rfl | rfl | rfl | rfl | rfl
  · have hf : (0xfc000000#32 : BitVec 32).getLsbD k = false := by revert hlt; revert k; decide
    have hf2 : (0x94000000#32 : BitVec 32).getLsbD k = false := by revert hlt; revert k; decide
    rw [hf, hf2, Bool.and_false]
  · rw [ite_eq_right (fun h => absurd h (by omega))]; decide
  · rw [ite_eq_right (fun h => absurd h (by omega))]; decide
  · rw [ite_eq_right (fun h => absurd h (by omega))]; decide
  · rw [ite_eq_right (fun h => absurd h (by omega))]; decide
  · rw [ite_eq_right (fun h => absurd h (by omega))]; decide
  · rw [ite_eq_right (fun h => absurd h (by omega))]; decide

private theorem blWord_mask_ne (imm : BitVec 26) (mask val : BitVec 32)
    (h : ((0x94000000#32 &&& (mask &&& 0xfc000000#32)) == (val &&& (mask &&& 0xfc000000#32))) = false) :
    (blWord imm &&& mask == val) = false := by
  apply Bool.eq_false_iff.mpr
  intro heq
  have h1 := congrArg (· &&& (mask &&& 0xfc000000#32)) (beq_iff_eq.mp heq)
  have h2 : (blWord imm &&& mask) &&& (mask &&& 0xfc000000#32) =
      (blWord imm &&& 0xfc000000#32) &&& (mask &&& 0xfc000000#32) := by
    apply BitVec.eq_of_getLsbD_eq; intro k _
    simp [BitVec.getLsbD_and, Bool.and_assoc, Bool.and_left_comm, Bool.and_comm]
  rw [h2, blWord_top] at h1
  exact Bool.false_ne_true (h.symm.trans (beq_iff_eq.mpr h1))

private theorem decode_blWord (imm : BitVec 26) :
    decode (blWord imm) = some (.bl ((imm.signExtend 64) <<< 2)) := by
  have hget31 : (blWord imm).getLsbD 31 = true := by
    simp only [blWord, BitVec.getLsbD_append]
    rw [ite_eq_right (fun h => absurd h (by omega))]
    decide
  have hextr : (blWord imm).extractLsb' 0 26 = imm := by
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    simp only [blWord, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    simp [hk]
  have htop : (blWord imm &&& 0x7c000000#32 == 0x14000000#32) = true := by
    apply beq_iff_eq.mpr
    have h1 := congrArg (· &&& 0x7c000000#32) (blWord_top imm)
    have h2 : (blWord imm &&& 0xfc000000#32) &&& 0x7c000000#32 = blWord imm &&& 0x7c000000#32 := by
      apply BitVec.eq_of_getLsbD_eq; intro k hk
      simp only [BitVec.getLsbD_and]
      have hmask : ∀ j : Nat, j < 32 →
          ((0xfc000000#32 : BitVec 32).getLsbD j && (0x7c000000#32 : BitVec 32).getLsbD j) =
            (0x7c000000#32 : BitVec 32).getLsbD j := by decide
      rw [Bool.and_assoc, hmask k hk]
    rw [h2] at h1
    exact h1.trans (by decide)
  have h6 := blWord_mask_ne imm 0xffffffff#32 0xd503201f#32 (by decide)
  have h11 := blWord_mask_ne imm 0xffe0001f#32 0xd4000001#32 (by decide)
  have h12 := blWord_mask_ne imm 0xffe0001f#32 0xd4200000#32 (by decide)
  have h13 := blWord_mask_ne imm 0xfffff01f#32 0xd503201f#32 (by decide)
  have h14 : (blWord imm &&& 0xffff0000#32 == 0#32 && blWord imm != 0#32) = false := by
    rw [blWord_mask_ne imm 0xffff0000#32 0#32 (by decide), Bool.false_and]
  have h15 := blWord_mask_ne imm 0xffffffe0#32 0xd50b7420#32 (by decide)
  have h16 := blWord_mask_ne imm 0x1f000000#32 0x10000000#32 (by decide)
  have h17 := blWord_mask_ne imm 0x1f800000#32 0x11000000#32 (by decide)
  have h18 := blWord_mask_ne imm 0x1f800000#32 0x12000000#32 (by decide)
  have h19 := blWord_mask_ne imm 0x1f800000#32 0x12800000#32 (by decide)
  have h20 := blWord_mask_ne imm 0x1f800000#32 0x13000000#32 (by decide)
  have h21 := blWord_mask_ne imm 0x7f800000#32 0x13800000#32 (by decide)
  have h00 : (blWord imm == 0xd503201f#32) = false := by
    apply Bool.eq_false_iff.mpr; intro heq
    have h0' := congrArg (· &&& 0xffffffff#32) (beq_iff_eq.mp heq)
    have : (blWord imm &&& 0xffffffff#32 == 0xd503201f#32) = true := beq_iff_eq.mpr (by simpa using h0')
    rw [h6] at this; exact Bool.false_ne_true this
  unfold decode
  simp only [htop, h00, h11, h12, h13, h14, h15,
    h16, h17, h18, h19, h20, h21, Bool.false_eq_true, ↓reduceIte, hget31, hextr]

private theorem fetchMem_ofWords_eq (base1 base2 : BitVec 64) (w1 w2 : List (BitVec 32))
    (m : Arm64.Memory) (pc : BitVec 64) :
    (Arm64.Program.ofWords base1 w1).fetchMem m pc =
      (Arm64.Program.ofWords base2 w2).fetchMem m pc := by
  simp [Arm64.Program.fetchMem, Arm64.Program.externAt?, Arm64.Program.hookAtOff?,
    Arm64.Program.ofWords]

private theorem dwalk_compose_call {base1 base2 : BitVec 64} {w1 w2 : List (BitVec 32)}
    {mkEv : Arm64.Instr → Arm64.State → Event} {f_final : Arm64.State} {evs_after : List Event} :
    ∀ {d : Nat} {s t : Arm64.State} {evs : List Event} {k : Nat},
      1 ≤ k →
      DWalk (Arm64.Program.ofWords base1 w1) mkEv d s t evs →
      DWalk (Arm64.Program.ofWords base2 w2) mkEv (k - 1) t f_final evs_after →
      DWalk (Arm64.Program.ofWords base2 w2) mkEv (d + k) s f_final (evs ++ evs_after)
  | _, s, _, _, k, hk, .last hrun hfetch hisret _, hafter => by
    have hfetch2 := (fetchMem_ofWords_eq base1 base2 w1 w2 s.mem s.pc).symm.trans hfetch
    have heval : ∀ instr, (Arm64.Program.ofWords base2 w2).evalInst instr s =
        (Arm64.Program.ofWords base1 w1).evalInst instr s := fun _ => rfl
    dsimp only [List.singleton_append]
    refine .step hrun hfetch2 (fun h => by omega) ?_
    rw [depthAfter_ret (0 + k) hisret, Nat.zero_add, heval]
    exact hafter
  | d, s, t, _, k, hk, .step hrun hfetch hinner hrest, hafter => by
    have hfetch2 := (fetchMem_ofWords_eq base1 base2 w1 w2 s.mem s.pc).symm.trans hfetch
    have heval : ∀ instr, (Arm64.Program.ofWords base2 w2).evalInst instr s =
        (Arm64.Program.ofWords base1 w1).evalInst instr s := fun _ => rfl
    dsimp only [List.cons_append]
    refine .step hrun hfetch2 (fun h => by omega) ?_
    rw [depthAfter_shift _ d k hinner, heval]
    exact dwalk_compose_call hk hrest hafter

abbrev floatingState :=
  Lantern.Proofs.ARM64.lantern_get_pending_balance_to_withdraw_for_builder.floatingState

private def scalarInstruction : Arm64.Instr → Bool
  | .ldr .. | .str .. | .moveWide .. | .addSubImm .. | .addSubShift ..
  | .b .. | .bCond .. | .cbz .. | .ret .. | .bl ..
  | .stp .. | .ldp .. | .logicalShift .. | .dataProc3 .. | .condSelect .. => true
  | _ => false

private theorem floatingState_writeReg64 (s : Arm64.State) (reg : Arm64.Reg) (v : BitVec 64) :
    floatingState (s.writeReg64 reg v) = floatingState s := rfl

private theorem floatingState_writeReg (s : Arm64.State) (width : Width) (reg : Arm64.Reg)
    (v : BitVec 64) : floatingState (s.writeReg width reg v) = floatingState s := rfl

private theorem floatingState_advancePC (s : Arm64.State) :
    floatingState s.advancePC = floatingState s := rfl

private theorem floatingState_setPState (s : Arm64.State) (ps : PState) :
    floatingState (s.setPState ps) = floatingState s := rfl

private theorem floatingState_setMem (s : Arm64.State) (mem : Arm64.Memory) :
    floatingState (s.setMem mem) = floatingState s := rfl

set_option linter.unusedSimpArgs false in
private theorem exec_preserves_floating (prog : Arm64.Program) (i : Arm64.Instr)
    (s : Arm64.State) (h : scalarInstruction i = true) :
    floatingState (prog.evalInst i s) = floatingState s := by
  cases i <;> simp only [scalarInstruction] at h <;> try contradiction
  all_goals simp only [Arm64.Program.evalInst, execInstWithSvc, execLdr, execStr,
    execAddSubImm, execAddSubShift, execMoveWide, execStp, execLdp, execLogicalShift,
    execDataProc3, execCondSelect, floatingState_advancePC, floatingState_writeReg]
  all_goals
    repeat' first
      | rfl
      | (simp only [floatingState_setPState, floatingState_advancePC, floatingState_writeReg,
          floatingState_writeReg64, floatingState_setMem] <;> done)
      | split

/-- A real ARM64 walk together with the noninteger register frame it establishes. -/
private def PreservingWalk (prog : Arm64.Program) (mkEvent : Arm64.Instr → Arm64.State → Event)
    (depth : Nat) (s f : Arm64.State) (evs : List Event) : Prop :=
  DWalk prog mkEvent depth s f evs ∧ floatingState f = floatingState s

private theorem PreservingWalk.last {prog : Arm64.Program} {mkEvent : Arm64.Instr → Arm64.State → Event}
    {s : Arm64.State} {i : Arm64.Instr}
    (running : s.status = .Running) (fetched : prog.fetchMem s.mem s.pc = some i)
    (ret : isReturn i = true) (alive : (prog.evalInst i s).status = .Running)
    (scalar : scalarInstruction i = true) :
    PreservingWalk prog mkEvent 0 s (prog.evalInst i s) [mkEvent i s] :=
  ⟨DWalk.last running fetched ret alive, exec_preserves_floating prog i s scalar⟩

private theorem dwalk_flat_step_state {P : Arm64.Program} {mkEv : Arm64.Instr → Arm64.State → Event}
    {s t f : Arm64.State} {i : Arm64.Instr} {evs : List Event}
    (hrun : s.status = .Running) (hfetch : P.fetchMem s.mem s.pc = some i)
    (hnr : isReturn i = false) (hnc : isCall i = false)
    (ht : t = P.evalInst i s) (hrest : PreservingWalk P mkEv 0 t f evs)
    (scalar : scalarInstruction i = true := by rfl) :
    PreservingWalk P mkEv 0 s f (mkEv i s :: evs) :=
  ⟨dwalk_flat_step hrun hfetch hnr hnc (ht ▸ hrest.1),
    hrest.2.trans (ht.symm ▸ exec_preserves_floating P i s scalar)⟩

private theorem caller_fetchAt {e : Contract.Env} {p : Preset} {cBase : BitVec 64}
    (hProg : e.prog = Arm64.Program.ofWords e.base (linkedWords p e.base cBase))
    (idx : Fin (presetWords p).size) (m : Arm64.Memory)
    (hload : e.prog.CodeLoaded m)
    (ins : Arm64.Instr)
    (hdec : decode ((linkedArr p e.base cBase)[idx.1]'(by rw [linkedArr_size]; exact idx.2)) = some ins) :
    e.prog.fetchMem m (e.base + BitVec.ofNat 64 (4 * idx.1)) = some ins := by
  have h1 := fetch_word_at e.base (linkedArr p e.base cBase) m (by
    change (Arm64.Program.ofWords e.base (linkedWords p e.base cBase)).CodeLoaded m
    exact hProg ▸ hload) ⟨idx.1, by rw [linkedArr_size]; exact idx.2⟩
  have hprog_eq : e.prog = Arm64.Program.ofWords e.base (linkedArr p e.base cBase).toList := hProg
  rw [hprog_eq, h1, hdec]

private theorem caller_fetchAt_ne {e : Contract.Env} {p : Preset} {cBase : BitVec 64}
    (hProg : e.prog = Arm64.Program.ofWords e.base (linkedWords p e.base cBase))
    (idx : Fin (presetWords p).size) (hne : idx.1 ≠ callWordIdx p) (m : Arm64.Memory)
    (hload : e.prog.CodeLoaded m)
    (ins : Arm64.Instr) (hdec : decode (presetWords p)[idx] = some ins) :
    e.prog.fetchMem m (e.base + BitVec.ofNat 64 (4 * idx.1)) = some ins := by
  apply caller_fetchAt hProg idx m hload ins
  rw [linkedArr_getElem_ne p e.base cBase idx.1 idx.2 hne]
  exact hdec

private theorem read8_write64_ne_of_forall (m : Arm64.Memory) (a v p : BitVec 64)
    (hne : ∀ k < 8, p ≠ a + BitVec.ofNat 64 k) :
    (m.write64 a v).read8 p = m.read8 p := by
  rw [Arm64.Memory.write64]
  rw [read8_write8_ne _ _ (hne 7 (by omega)),
      read8_write8_ne _ _ (hne 6 (by omega)),
      read8_write8_ne _ _ (hne 5 (by omega)),
      read8_write8_ne _ _ (hne 4 (by omega)),
      read8_write8_ne _ _ (hne 3 (by omega)),
      read8_write8_ne _ _ (hne 2 (by omega)),
      read8_write8_ne _ _ (hne 1 (by omega)),
      read8_write8_ne _ _ (hne 0 (by omega))]

private theorem canRead_of_perm_mono {m1 m2 : Arm64.Memory}
    (hp : ∀ p, m2.perm p = m1.perm p)
    (hl : ∀ p, m1.isLazyFree p = false → m2.isLazyFree p = false)
    (a : BitVec 64) (n : Nat) :
    m1.canRead a n = true → m2.canRead a n = true := by
  have hall : ∀ (f : Option Perm → Bool) (base : BitVec 64) (k : Nat),
      m2.allPerm f base k = m1.allPerm f base k := by
    intro f base k; induction k generalizing base with
    | zero => rfl
    | succ k ih => simp [Arm64.Memory.allPerm, hp, ih]
  have hallL : ∀ (base : BitVec 64) (k : Nat),
      m1.allNoLazyFree base k = true → m2.allNoLazyFree base k = true := by
    intro base k h1; induction k generalizing base with
    | zero => rfl
    | succ k ih =>
      simp only [Arm64.Memory.allNoLazyFree, Bool.and_eq_true, Bool.not_eq_true'] at h1 ⊢
      exact ⟨hl base h1.1, ih (base + 1#64) h1.2⟩
  intro h1; simp only [Arm64.Memory.canRead, Bool.and_eq_true] at h1 ⊢
  exact ⟨(hall _ _ _).trans h1.1, hallL a n h1.2⟩

private theorem canWrite_of_perm_eq {m1 m2 : Arm64.Memory}
    (hp : ∀ p, m2.perm p = m1.perm p) (a : BitVec 64) (n : Nat) :
    m2.canWrite a n = m1.canWrite a n := by
  have hall : ∀ (f : Option Perm → Bool) (base : BitVec 64) (k : Nat),
      m2.allPerm f base k = m1.allPerm f base k := by
    intro f base k; induction k generalizing base with
    | zero => rfl
    | succ k ih => simp [Arm64.Memory.allPerm, hp, ih]
  simp [Arm64.Memory.canWrite, hall]

private theorem codeLoaded_of_mem_eq {prog : Arm64.Program} {m1 m2 : Arm64.Memory}
    (hcl : prog.CodeLoaded m1)
    (hread : ∀ i < prog.code.length, m2.read8 (prog.base + BitVec.ofNat 64 i) = m1.read8 (prog.base + BitVec.ofNat 64 i))
    (hperm : ∀ p, m2.perm p = m1.perm p)
    (hlazy : ∀ p, m1.isLazyFree p = false → m2.isLazyFree p = false) :
    prog.CodeLoaded m2 := by
  unfold Arm64.Program.CodeLoaded at hcl ⊢
  rcases hcl with ⟨hb, hn, hbytes⟩
  refine ⟨hb, hn, fun i hi => ?_⟩
  obtain ⟨hr, hp, hl⟩ := hbytes i hi
  exact ⟨(hread i hi).trans hr, (hperm _).trans hp, hlazy _ hl⟩

private theorem u64At_eq_of_agree {m1 m2 : Lantern.Reference.Memory} {a : Nat}
    (h : ∀ j < 8, m1 (addr (a + j)) = m2 (addr (a + j))) :
    u64At m1 a = u64At m2 a := by
  simp only [u64At, readLE, byteAt]
  have h0 := h 0 (by omega); have h1 := h 1 (by omega); have h2 := h 2 (by omega); have h3 := h 3 (by omega)
  have h4 := h 4 (by omega); have h5 := h 5 (by omega); have h6 := h 6 (by omega); have h7 := h 7 (by omega)
  simp only [Nat.add_zero] at h0
  rw [h0, h1, h2, h3, h4, h5, h6, h7]

private theorem within_of_add {base len j : Nat} (hfit : Fits base len) (hj : j < len) :
    Within base len (addr base + BitVec.ofNat 64 j) := by
  unfold Fits at hfit; unfold Within
  have hlt : base + j < 2 ^ 64 := by omega
  have ha : (addr base + BitVec.ofNat 64 j).toNat = base + j := by
    simp only [addr, BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : base < 2 ^ 64), Nat.mod_eq_of_lt (by omega : j < 2 ^ 64), Nat.mod_eq_of_lt hlt]
  rw [ha]; omega

private theorem within_state_field (a : Args) (hfit : Fits a.state (beaconStateMinBytes a.preset))
    {off : Nat} (hoff : off + 8 ≤ beaconStateMinBytes a.preset) (j : Nat) (hj : j < 8) :
    Within a.state (beaconStateMinBytes a.preset) (addr (a.state + off) + BitVec.ofNat 64 j) := by
  unfold Fits at hfit
  rw [addr_add_nat (a.state + off) j (by omega)]
  unfold Within
  have ha : (addr (a.state + off + j)).toNat = a.state + off + j := by
    simp only [addr, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  rw [ha]; omega

private theorem dataAccesses_stp_pre112 (s : Arm64.State) :
    dataAccesses iProStp0 s = [⟨true, s.sp - 112#64, 8⟩, ⟨true, s.sp - 104#64, 8⟩] := by
  dsimp only [dataAccesses, iProStp0, evalAddrMode, State.readReg64]
  rw [show s.sp + -112#64 = s.sp - 112#64 from by bv_omega,
      show s.sp - 112#64 + 8#64 = s.sp - 104#64 from by bv_omega]

private theorem dataAccesses_stp_off (rt1 rt2 : BitVec 5) (off : BitVec 64) (s : Arm64.State) :
    dataAccesses (.stp .W64 (.gpr rt1) (.gpr rt2) (.Offset .sp off)) s =
      [⟨true, s.sp + off, 8⟩, ⟨true, s.sp + off + 8#64, 8⟩] := rfl

private theorem dataAccesses_ldp_off (rt1 rt2 : BitVec 5) (off : BitVec 64) (s : Arm64.State) :
    dataAccesses (.ldp .W64 false (.gpr rt1) (.gpr rt2) (.Offset .sp off)) s =
      [⟨false, s.sp + off, 8⟩, ⟨false, s.sp + off + 8#64, 8⟩] := rfl

private theorem dataAccesses_ldp_post112 (s : Arm64.State) :
    dataAccesses iEpLdp0 s = [⟨false, s.sp, 8⟩, ⟨false, s.sp + 8#64, 8⟩] := rfl

private theorem dataAccesses_str_gpr_off (rt : Arm64.Reg) (rn : BitVec 5) (_hrn : rn ≠ 31#5) (off : BitVec 64) (s : Arm64.State) :
    dataAccesses (.str .W64 rt (.Offset (.gpr rn) off)) s =
      [⟨true, s.readReg64 (.gpr rn) + off, 8⟩] := rfl

private theorem dataAccesses_ldr_gpr_off (rt : BitVec 5) (rn : BitVec 5) (_hrn : rn ≠ 31#5) (off : BitVec 64) (s : Arm64.State) :
    dataAccesses (.ldr .W64 .X64 false (.gpr rt) (.Offset (.gpr rn) off)) s =
      [⟨false, s.readReg64 (.gpr rn) + off, 8⟩] := rfl

/-! ### Instruction Step Lemmas -/

private theorem step_mov_reg (prog : Arm64.Program) (s : Arm64.State)
    (rd rn : BitVec 5) (hrd : rd ≠ 31#5) :
    let s' := prog.evalInst (iMov rd rn) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate = s.pstate ∧ s'.readReg64 (.gpr rd) = s.readReg64 (.gpr rn) ∧
    (∀ k : BitVec 5, k ≠ rd → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have heq : prog.evalInst (iMov rd rn) s = (s.writeReg64 (.gpr rd) (s.readReg64 (.gpr rn))).advancePC := by
    simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execLogicalShift, evalLogical,
      shiftVal, shift64, Nat.zero_mod, BitVec.shiftLeft_zero, Arm64.State.readReg,
      Arm64.State.readReg64, BitVec.zero_or, Arm64.State.writeReg]
    rfl
  rw [heq]
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ hrd _

private theorem step_movz (prog : Arm64.Program) (s : Arm64.State)
    (rd : BitVec 5) (hrd : rd ≠ 31#5) (imm16 : BitVec 16) :
    let s' := prog.evalInst (.moveWide .W64 .MOVZ (.gpr rd) imm16 0) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate = s.pstate ∧
    s'.readReg64 (.gpr rd) = imm16.zeroExtend 64 ∧
    (∀ k : BitVec 5, k ≠ rd → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have heq : prog.evalInst (.moveWide .W64 .MOVZ (.gpr rd) imm16 0) s =
      (s.writeReg64 (.gpr rd) (imm16.zeroExtend 64)).advancePC := by
    simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execMoveWide,
      Arm64.State.writeReg, BitVec.shiftLeft_zero]
  rw [heq]
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ hrd _

private theorem step_movk16 (prog : Arm64.Program) (s : Arm64.State)
    (rd : BitVec 5) (hrd : rd ≠ 31#5) (imm16 : BitVec 16) :
    let s' := prog.evalInst (.moveWide .W64 .MOVK (.gpr rd) imm16 16) s
    let prev := s.readReg64 (.gpr rd)
    let newVal := (prev &&& ~~~(0xffff#64 <<< 16)) ||| (imm16.zeroExtend 64 <<< 16)
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate = s.pstate ∧ s'.readReg64 (.gpr rd) = newVal ∧
    (∀ k : BitVec 5, k ≠ rd → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have heq : prog.evalInst (.moveWide .W64 .MOVK (.gpr rd) imm16 16) s =
      (s.writeReg64 (.gpr rd)
        ((s.readReg64 (.gpr rd) &&& ~~~(0xffff#64 <<< 16)) ||| (imm16.zeroExtend 64 <<< 16))).advancePC := by
    simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execMoveWide,
      Arm64.State.writeReg, Arm64.State.readReg]
  rw [heq]
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ hrd _

private theorem step_add_sp_imm (prog : Arm64.Program) (s : Arm64.State)
    (rd : BitVec 5) (hrd : rd ≠ 31#5) (imm : BitVec 12) :
    let s' := prog.evalInst (.addSubImm .W64 .ADD (.gpr rd) .sp imm false) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate = s.pstate ∧ s'.readReg64 (.gpr rd) = s.sp + imm.zeroExtend 64 ∧
    (∀ k : BitVec 5, k ≠ rd → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have heq : prog.evalInst (.addSubImm .W64 .ADD (.gpr rd) .sp imm false) s =
      (s.writeReg64 (.gpr rd) (s.sp + imm.zeroExtend 64)).advancePC := by
    simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execAddSubImm, evalAddSub,
      BitVec.zeroExtend_eq_setWidth, Bool.false_eq_true, ite_false, addWithCarry64_false_res,
      Arm64.State.readReg, Arm64.State.readReg64, Arm64.State.writeReg]
  rw [heq]
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ hrd _

private theorem step_ldr_off (prog : Arm64.Program) (s : Arm64.State)
    (rt rn : BitVec 5) (hrt : rt ≠ 31#5) (off ea : BitVec 64)
    (hea : s.readReg64 (.gpr rn) + off = ea)
    (hcan : s.mem.canRead ea 8 = true) :
    let s' := prog.evalInst (.ldr .W64 .X64 false (.gpr rt) (.Offset (.gpr rn) off)) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate = s.pstate ∧ s'.readReg64 (.gpr rt) = s.mem.read64 ea ∧
    (∀ k : BitVec 5, k ≠ rt → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have hmode : evalAddrMode s (.Offset (.gpr rn) off) = (ea, none) := by
    dsimp only [evalAddrMode]; rw [hea]
  have heq : prog.evalInst (.ldr .W64 .X64 false (.gpr rt) (.Offset (.gpr rn) off)) s =
      (s.writeReg64 (.gpr rt) (s.mem.read64 ea)).advancePC := by
    simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execLdr, checkAddrSPAligned,
      checkRegSPAligned, AddrMode.baseReg, hmode, MemWidth.bytes, Arm64.Memory.readSized,
      hcan, Bool.not_true, Bool.false_eq_true, ite_false, Arm64.State.writeReg]
  rw [heq]
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ hrt _

private theorem step_ldr_reg (prog : Arm64.Program) (s : Arm64.State)
    (rt rn rm : BitVec 5) (hrt : rt ≠ 31#5)
    (ea : BitVec 64) (hea : s.readReg64 (.gpr rn) + s.readReg64 (.gpr rm) = ea)
    (hcan : s.mem.canRead ea 8 = true) :
    let s' := prog.evalInst (.ldr .W64 .X64 false (.gpr rt) (.RegOffset (.gpr rn) (.gpr rm) .UXTX 0)) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate = s.pstate ∧ s'.readReg64 (.gpr rt) = s.mem.read64 ea ∧
    (∀ k : BitVec 5, k ≠ rt → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have hmode : evalAddrMode s (.RegOffset (.gpr rn) (.gpr rm) .UXTX 0) = (ea, none) := by
    dsimp only [evalAddrMode, extendVal]; rw [BitVec.shiftLeft_zero, hea]
  have heq : prog.evalInst (.ldr .W64 .X64 false (.gpr rt) (.RegOffset (.gpr rn) (.gpr rm) .UXTX 0)) s =
      (s.writeReg64 (.gpr rt) (s.mem.read64 ea)).advancePC := by
    simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execLdr, checkAddrSPAligned,
      checkRegSPAligned, AddrMode.baseReg, hmode, MemWidth.bytes, Arm64.Memory.readSized,
      hcan, Bool.not_true, Bool.false_eq_true, ite_false, Arm64.State.writeReg]
  rw [heq]
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ hrt _

private theorem step_ldr_sp (prog : Arm64.Program) (s : Arm64.State)
    (rt : BitVec 5) (hrt : rt ≠ 31#5) (off ea : BitVec 64)
    (hspA : checkAddrSPAligned s (.Offset .sp off) = true)
    (hea : s.sp + off = ea)
    (hcan : s.mem.canRead ea 8 = true) :
    let s' := prog.evalInst (.ldr .W64 .X64 false (.gpr rt) (.Offset .sp off)) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate = s.pstate ∧ s'.readReg64 (.gpr rt) = s.mem.read64 ea ∧
    (∀ k : BitVec 5, k ≠ rt → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have hmode : evalAddrMode s (.Offset .sp off) = (ea, none) := by
    dsimp only [evalAddrMode, State.readReg64]; rw [hea]
  have heq : prog.evalInst (.ldr .W64 .X64 false (.gpr rt) (.Offset .sp off)) s =
      (s.writeReg64 (.gpr rt) (s.mem.read64 ea)).advancePC := by
    simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execLdr, hspA, hmode,
      MemWidth.bytes, Arm64.Memory.readSized, hcan, Bool.not_true, Bool.false_eq_true,
      ite_false, Arm64.State.writeReg]
  rw [heq]
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ hrt _

private theorem step_str_off (prog : Arm64.Program) (s : Arm64.State)
    (rt : Arm64.Reg) (rn : BitVec 5) (off ea v : BitVec 64)
    (hea : s.readReg64 (.gpr rn) + off = ea)
    (hrt : s.readReg64 rt = v)
    (hcan : s.mem.canWrite ea 8 = true) :
    let s' := prog.evalInst (.str .X64 rt (.Offset (.gpr rn) off)) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem.write64 ea v ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate = s.pstate ∧ (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have hmode : evalAddrMode s (.Offset (.gpr rn) off) = (ea, none) := by
    dsimp only [evalAddrMode]; rw [hea]
  simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execStr, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, hmode, MemWidth.bytes, Arm64.Memory.writeSized,
    hcan, hrt, Bool.not_true, Bool.false_eq_true, ite_false, Arm64.State.advancePC,
    Arm64.State.setMem]
  refine ⟨trivial, trivial, trivial, trivial, trivial, fun _ => rfl⟩

private theorem step_add_shift (prog : Arm64.Program) (s : Arm64.State)
    (rd rn rm : BitVec 5) (hrd : rd ≠ 31#5) :
    let s' := prog.evalInst (.addSubShift .W64 .ADD (.gpr rd) (.gpr rn) (.gpr rm) .LSL 0) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate = s.pstate ∧ s'.readReg64 (.gpr rd) = s.readReg64 (.gpr rn) + s.readReg64 (.gpr rm) ∧
    (∀ k : BitVec 5, k ≠ rd → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have heq : prog.evalInst (.addSubShift .W64 .ADD (.gpr rd) (.gpr rn) (.gpr rm) .LSL 0) s =
      (s.writeReg64 (.gpr rd) (s.readReg64 (.gpr rn) + s.readReg64 (.gpr rm))).advancePC := by
    simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execAddSubShift, evalAddSub,
      shiftVal, shift64, Nat.zero_mod, BitVec.shiftLeft_zero, Bool.false_eq_true, ite_false,
      addWithCarry64_false_res, Arm64.State.readReg, Arm64.State.writeReg]
  rw [heq]
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ hrd _

private theorem sub_carry64_sum (x y : BitVec 64) :
    (1#65 + ((~~~y).setWidth 65 + x.setWidth 65)).toNat = 2 ^ 64 + x.toNat - y.toNat := by
  have hx := x.isLt; have hy := y.isLt
  have hny : (~~~y).toNat = 2 ^ 64 - 1 - y.toNat := by rw [BitVec.toNat_not]
  have hny65 : ((~~~y).setWidth 65).toNat = 2 ^ 64 - 1 - y.toNat := by
    rw [BitVec.toNat_setWidth, hny]; exact Nat.mod_eq_of_lt (by omega)
  have hx65 : (x.setWidth 65).toNat = x.toNat := by
    rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by omega)
  have h165 : (1#65 : BitVec 65).toNat = 1 := rfl
  have hinner : ((~~~y).setWidth 65 + x.setWidth 65).toNat = 2 ^ 64 - 1 - y.toNat + x.toNat := by
    rw [BitVec.toNat_add, hny65, hx65]; exact Nat.mod_eq_of_lt (by omega)
  rw [BitVec.toNat_add, h165, hinner, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem sub_carry64_c (x y : BitVec 64) :
    (AddWithCarry64 x (~~~y) true).2.c = decide (y.toNat ≤ x.toNat) := by
  unfold AddWithCarry64; dsimp only
  change (1#65 + ((~~~y).setWidth 65 + x.setWidth 65)).msb = decide (y.toNat ≤ x.toNat)
  have hx := x.isLt; have hy := y.isLt
  rw [BitVec.msb_eq_decide, sub_carry64_sum]
  by_cases h : y.toNat ≤ x.toNat <;> simp [h] <;> omega

private theorem addWithCarry64_sub_res (x y : BitVec 64) :
    (AddWithCarry64 x (~~~y) true).1 = x - y := by
  unfold AddWithCarry64; dsimp only
  apply BitVec.eq_of_toNat_eq
  change ((1#65 + ((~~~y).setWidth 65 + x.setWidth 65)).setWidth 64).toNat = (x - y).toNat
  rw [BitVec.toNat_setWidth, sub_carry64_sum, BitVec.toNat_sub]
  have hx := x.isLt; have hy := y.isLt
  by_cases h : y.toNat ≤ x.toNat
  · rw [show 2 ^ 64 + x.toNat - y.toNat = (x.toNat - y.toNat) + 2 ^ 64 by omega,
      show 2 ^ 64 - y.toNat + x.toNat = (x.toNat - y.toNat) + 2 ^ 64 by omega]
  · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega

private theorem step_sub_shift (prog : Arm64.Program) (s : Arm64.State)
    (rd rn rm : BitVec 5) (hrd : rd ≠ 31#5) :
    let s' := prog.evalInst (.addSubShift .W64 .SUB (.gpr rd) (.gpr rn) (.gpr rm) .LSL 0) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate = s.pstate ∧ s'.readReg64 (.gpr rd) = s.readReg64 (.gpr rn) - s.readReg64 (.gpr rm) ∧
    (∀ k : BitVec 5, k ≠ rd → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have heq : prog.evalInst (.addSubShift .W64 .SUB (.gpr rd) (.gpr rn) (.gpr rm) .LSL 0) s =
      (s.writeReg64 (.gpr rd) (s.readReg64 (.gpr rn) - s.readReg64 (.gpr rm))).advancePC := by
    simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execAddSubShift, evalAddSub,
      shiftVal, shift64, Nat.zero_mod, BitVec.shiftLeft_zero, Bool.false_eq_true,
      Arm64.State.readReg, Arm64.State.writeReg, ite_true, ite_false]
    rw [addWithCarry64_sub_res]
  rw [heq]
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ hrd _

private theorem step_adds_shift (prog : Arm64.Program) (s : Arm64.State)
    (rd rn rm : BitVec 5) (hrd : rd ≠ 31#5) :
    let s' := prog.evalInst (.addSubShift .W64 .ADDS (.gpr rd) (.gpr rn) (.gpr rm) .LSL 0) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate.c = decide (2 ^ 64 ≤ (s.readReg64 (.gpr rn)).toNat + (s.readReg64 (.gpr rm)).toNat) ∧
    s'.readReg64 (.gpr rd) = s.readReg64 (.gpr rn) + s.readReg64 (.gpr rm) ∧
    (∀ k : BitVec 5, k ≠ rd → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have heq : prog.evalInst (.addSubShift .W64 .ADDS (.gpr rd) (.gpr rn) (.gpr rm) .LSL 0) s =
      ((s.writeReg64 (.gpr rd) (s.readReg64 (.gpr rn) + s.readReg64 (.gpr rm))).setPState
        (AddWithCarry64 (s.readReg64 (.gpr rn)) (s.readReg64 (.gpr rm)) false).2).advancePC := by
    simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execAddSubShift, evalAddSub,
      shiftVal, shift64, Nat.zero_mod, BitVec.shiftLeft_zero,
      addWithCarry64_false_res, Arm64.State.readReg, Arm64.State.writeReg]
    rfl
  rw [heq]
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  · simp only [Arm64.State.advancePC, Arm64.State.setPState, addWithCarry64_false_c]
  · exact writeReg64_readReg64_same _ _ hrd _

private theorem step_cmp_subs (prog : Arm64.Program) (s : Arm64.State) (rn rm : BitVec 5) :
    let s' := prog.evalInst (.addSubShift .W64 .SUBS .xzr (.gpr rn) (.gpr rm) .LSL 0) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate.c = decide ((s.readReg64 (.gpr rm)).toNat ≤ (s.readReg64 (.gpr rn)).toNat) ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have heq : prog.evalInst (.addSubShift .W64 .SUBS .xzr (.gpr rn) (.gpr rm) .LSL 0) s =
      ((s.writeReg64 .xzr (AddWithCarry64 (s.readReg64 (.gpr rn)) (~~~(s.readReg64 (.gpr rm))) true).1).setPState
        (AddWithCarry64 (s.readReg64 (.gpr rn)) (~~~(s.readReg64 (.gpr rm))) true).2).advancePC := by
    simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execAddSubShift, evalAddSub,
      shiftVal, shift64, Nat.zero_mod, BitVec.shiftLeft_zero, Arm64.State.readReg, Arm64.State.writeReg]
    rfl
  rw [heq]
  refine ⟨rfl, rfl, rfl, rfl, ?_, fun k => ?_⟩
  · simp only [Arm64.State.advancePC, Arm64.State.setPState]; exact sub_carry64_c _ _
  · simp [Arm64.State.advancePC, Arm64.State.setPState, Arm64.State.writeReg64, Arm64.State.readReg64]

private theorem step_madd (prog : Arm64.Program) (s : Arm64.State)
    (rd rn rm ra : BitVec 5) (hrd : rd ≠ 31#5) :
    let s' := prog.evalInst (.dataProc3 .W64 .MADD (.gpr rd) (.gpr rn) (.gpr rm) (.gpr ra)) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate = s.pstate ∧
    s'.readReg64 (.gpr rd) = s.readReg64 (.gpr ra) + s.readReg64 (.gpr rn) * s.readReg64 (.gpr rm) ∧
    (∀ k : BitVec 5, k ≠ rd → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have heq : prog.evalInst (.dataProc3 .W64 .MADD (.gpr rd) (.gpr rn) (.gpr rm) (.gpr ra)) s =
      (s.writeReg64 (.gpr rd)
        (s.readReg64 (.gpr ra) + s.readReg64 (.gpr rn) * s.readReg64 (.gpr rm))).advancePC := by
    simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execDataProc3, Arm64.State.writeReg]
  rw [heq]
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ hrd _

private theorem step_cset_hs (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst iCsetHs s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate = s.pstate ∧
    s'.readReg64 (.gpr 10#5) = (if s.pstate.c then 1#64 else 0#64) ∧
    (∀ k : BitVec 5, k ≠ 10#5 → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have heq : prog.evalInst iCsetHs s =
      (s.writeReg64 (.gpr 10#5) (if s.pstate.c then 1#64 else 0#64)).advancePC := by
    unfold Arm64.Program.evalInst Arm64.execInstWithSvc iCsetHs execCondSelect
    by_cases hc : s.pstate.c = true <;>
      simp [ConditionHolds, hc, Arm64.State.readReg, Arm64.State.readReg64, Arm64.State.writeReg]
  rw [heq]
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ (by decide) _

private theorem step_bcond_cs (prog : Arm64.Program) (s : Arm64.State) (off : BitVec 64) :
    let s' := prog.evalInst (.bCond .CS off) s
    s'.pc = (if s.pstate.c = true then s.pc + off else s.pc + 4#64) ∧
    s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧ s'.pstate = s.pstate ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  by_cases hc : s.pstate.c = true
  · have heq : prog.evalInst (.bCond .CS off) s = s.setPC (s.pc + off) := by
      simp [Arm64.Program.evalInst, Arm64.execInstWithSvc, ConditionHolds, hc]
    rw [heq]; simp only [hc]
    exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
  · have heq : prog.evalInst (.bCond .CS off) s = s.advancePC := by
      simp [Arm64.Program.evalInst, Arm64.execInstWithSvc, ConditionHolds, hc]
    rw [heq]; simp only [hc]
    exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩

private theorem step_bcond_cc (prog : Arm64.Program) (s : Arm64.State) (off : BitVec 64) :
    let s' := prog.evalInst (.bCond .CC off) s
    s'.pc = (if s.pstate.c = false then s.pc + off else s.pc + 4#64) ∧
    s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧ s'.pstate = s.pstate ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  by_cases hc : s.pstate.c = false
  · have heq : prog.evalInst (.bCond .CC off) s = s.setPC (s.pc + off) := by
      simp [Arm64.Program.evalInst, Arm64.execInstWithSvc, ConditionHolds, hc]
    rw [heq]; simp only [hc]
    exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
  · have htrue : s.pstate.c = true := by cases h : s.pstate.c <;> simp_all
    have heq : prog.evalInst (.bCond .CC off) s = s.advancePC := by
      simp [Arm64.Program.evalInst, Arm64.execInstWithSvc, ConditionHolds, htrue]
    rw [heq]; simp only [hc]
    exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩

private theorem step_cbnz (prog : Arm64.Program) (s : Arm64.State)
    (rt : BitVec 5) (off : BitVec 64) :
    let s' := prog.evalInst (.cbz .W64 true (.gpr rt) off) s
    s'.pc = (if s.readReg64 (.gpr rt) != 0#64 then s.pc + off else s.pc + 4#64) ∧
    s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧ s'.pstate = s.pstate ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  by_cases hz : s.readReg64 (.gpr rt) = 0#64
  · have hnz : (s.readReg64 (.gpr rt) != 0#64) = false := by simp [hz]
    have heq : prog.evalInst (.cbz .W64 true (.gpr rt) off) s = s.advancePC := by
      simp [Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.State.readReg, hz]
    rw [heq, hnz]; exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
  · have hnz : (s.readReg64 (.gpr rt) != 0#64) = true := by simp [hz]
    have heq : prog.evalInst (.cbz .W64 true (.gpr rt) off) s = s.setPC (s.pc + off) := by
      simp [Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.State.readReg, hz]
    rw [heq, hnz]; exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩

private theorem step_stp_sp_off (prog : Arm64.Program) (s : Arm64.State)
    (rt1 rt2 : BitVec 5) (off : BitVec 64)
    (hspA : checkAddrSPAligned s (.Offset .sp off) = true)
    (hcw1 : s.mem.canWrite (s.sp + off) 8 = true)
    (hcw2 : s.mem.canWrite (s.sp + off + 8#64) 8 = true) :
    let s' := prog.evalInst (.stp .W64 (.gpr rt1) (.gpr rt2) (.Offset .sp off)) s
    s'.pc = s.pc + 4#64 ∧
    s'.mem = (s.mem.write64 (s.sp + off) (s.readReg64 (.gpr rt1))).write64
      (s.sp + off + 8#64) (s.readReg64 (.gpr rt2)) ∧
    s'.status = s.status ∧ s'.sp = s.sp ∧ s'.pstate = s.pstate ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have hea : evalAddrMode s (.Offset .sp off) = (s.sp + off, none) := rfl
  have heq : prog.evalInst (.stp .W64 (.gpr rt1) (.gpr rt2) (.Offset .sp off)) s =
      (s.setMem ((s.mem.write64 (s.sp + off) (s.readReg64 (.gpr rt1))).write64
        (s.sp + off + 8#64) (s.readReg64 (.gpr rt2)))).advancePC := by
    simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execStp, hspA, hea,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte, MemWidth.bytes, hcw1, hcw2, Arm64.Memory.writeSized]
    rfl
  rw [heq]
  exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩

private theorem step_ldp_sp_off (prog : Arm64.Program) (s : Arm64.State)
    (rt1 rt2 : BitVec 5) (off : BitVec 64)
    (hrt1 : rt1 ≠ 31#5) (hrt2 : rt2 ≠ 31#5) (hne : rt1 ≠ rt2)
    (hspA : checkAddrSPAligned s (.Offset .sp off) = true)
    (hcr1 : s.mem.canRead (s.sp + off) 8 = true)
    (hcr2 : s.mem.canRead (s.sp + off + 8#64) 8 = true) :
    let s' := prog.evalInst (.ldp .W64 false (.gpr rt1) (.gpr rt2) (.Offset .sp off)) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr rt1) = s.mem.read64 (s.sp + off) ∧
    s'.readReg64 (.gpr rt2) = s.mem.read64 (s.sp + off + 8#64) ∧
    (∀ k : BitVec 5, k ≠ rt1 → k ≠ rt2 → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have hea : evalAddrMode s (.Offset .sp off) = (s.sp + off, none) := rfl
  have heq : prog.evalInst (.ldp .W64 false (.gpr rt1) (.gpr rt2) (.Offset .sp off)) s =
      ((s.writeReg64 (.gpr rt1) (s.mem.read64 (s.sp + off))).writeReg64
        (.gpr rt2) (s.mem.read64 (s.sp + off + 8#64))).advancePC := by
    simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execLdp, hspA, hea,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte, MemWidth.bytes, hcr1, hcr2,
      Arm64.Memory.readSized, Arm64.State.writeReg]
    rfl
  rw [heq]
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, fun k hk1 hk2 => ?_⟩
  · rw [readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ hne,
        writeReg64_readReg64_same _ _ hrt1 _]
  · rw [readReg64_advancePC, writeReg64_readReg64_same _ _ hrt2 _]
  · rw [readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ hk2,
        writeReg64_readReg64_diff _ _ _ _ hk1]

private theorem step_ret (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst iRet s
    s'.pc = s.readReg64 (.gpr 30#5) ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.State.setPC]
  exact ⟨trivial, trivial, trivial, trivial, fun _ => rfl⟩


/-! ### Stack & Shared Epilogue / Prologue Helpers -/

private theorem step_stp_pre112 (prog : Arm64.Program) (s : Arm64.State)
    (hspA : checkAddrSPAligned s (.PreIndex .sp (-112#64)) = true)
    (hcw1 : s.mem.canWrite (s.sp - 112#64) 8 = true)
    (hcw2 : s.mem.canWrite (s.sp - 104#64) 8 = true) :
    let s' := prog.evalInst iProStp0 s
    s'.pc = s.pc + 4#64 ∧
    s'.mem = (s.mem.write64 (s.sp - 112#64) (s.readReg64 (.gpr 29#5))).write64
      (s.sp - 104#64) (s.readReg64 (.gpr 30#5)) ∧
    s'.status = s.status ∧ s'.sp = s.sp - 112#64 ∧ s'.pstate = s.pstate ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have hea : evalAddrMode s (.PreIndex .sp (-112#64)) = (s.sp - 112#64, some (.sp, s.sp - 112#64)) := by
    dsimp only [evalAddrMode, State.readReg64]; rw [show s.sp + -112#64 = s.sp - 112#64 from by bv_omega]
  have h8 : s.sp - 112#64 + 8#64 = s.sp - 104#64 := by bv_omega
  have heq : prog.evalInst iProStp0 s =
      ((s.setMem ((s.mem.write64 (s.sp - 112#64) (s.readReg64 (.gpr 29#5))).write64
        (s.sp - 104#64) (s.readReg64 (.gpr 30#5)))).writeReg64 .sp (s.sp - 112#64)).advancePC := by
    simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execStp, hspA, hea,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte, MemWidth.bytes, h8, hcw1, hcw2, Arm64.Memory.writeSized]
    rfl
  rw [heq]
  exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩

private theorem step_ldp_post112 (prog : Arm64.Program) (s : Arm64.State)
    (hspA : checkAddrSPAligned s (.PostIndex .sp 112#64) = true)
    (hcr1 : s.mem.canRead s.sp 8 = true)
    (hcr2 : s.mem.canRead (s.sp + 8#64) 8 = true) :
    let s' := prog.evalInst iEpLdp0 s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp + 112#64 ∧
    s'.readReg64 (.gpr 29#5) = s.mem.read64 s.sp ∧
    s'.readReg64 (.gpr 30#5) = s.mem.read64 (s.sp + 8#64) ∧
    (∀ k : BitVec 5, k ≠ 29#5 → k ≠ 30#5 → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have hea : evalAddrMode s (.PostIndex .sp 112#64) = (s.sp, some (.sp, s.sp + 112#64)) := rfl
  have heq : prog.evalInst iEpLdp0 s =
      (((s.writeReg64 .sp (s.sp + 112#64)).writeReg64 (.gpr 29#5) (s.mem.read64 s.sp)).writeReg64
        (.gpr 30#5) (s.mem.read64 (s.sp + 8#64))).advancePC := by
    simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execLdp, hspA, hea,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte, MemWidth.bytes, hcr1, hcr2,
      Arm64.Memory.readSized, Arm64.State.writeReg]
    rfl
  rw [heq]
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, fun k hk1 hk2 => ?_⟩
  · rw [readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ (by decide),
        writeReg64_readReg64_same _ _ (by decide)]
  · rw [readReg64_advancePC, writeReg64_readReg64_same _ _ (by decide)]
  · rw [readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ hk2,
        writeReg64_readReg64_diff _ _ _ _ hk1]
    rfl

private theorem pack_extractLsb8 (v : BitVec 64) :
    v.extractLsb' 56 8 ++ v.extractLsb' 48 8 ++ v.extractLsb' 40 8 ++ v.extractLsb' 32 8 ++
    v.extractLsb' 24 8 ++ v.extractLsb' 16 8 ++ v.extractLsb' 8 8 ++ v.extractLsb' 0 8 = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro k _
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', Nat.sub_sub]
  have hk_split : k < 8 ∨ (8 ≤ k ∧ k < 16) ∨ (16 ≤ k ∧ k < 24) ∨ (24 ≤ k ∧ k < 32) ∨
      (32 ≤ k ∧ k < 40) ∨ (40 ≤ k ∧ k < 48) ∨ (48 ≤ k ∧ k < 56) ∨ (56 ≤ k ∧ k < 64) := by omega
  rcases hk_split with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp [h]
  · simp [show ¬(k < 8) by omega, show k - 8 < 8 by omega]; congr 1; omega
  · simp [show ¬(k < 8) by omega, show ¬(k - 8 < 8) by omega, show k - 16 < 8 by omega]; congr 1; omega
  · simp [show ¬(k < 8) by omega, show ¬(k - 8 < 8) by omega, show ¬(k - 16 < 8) by omega,
      show k - 24 < 8 by omega]; congr 1; omega
  · simp [show ¬(k < 8) by omega, show ¬(k - 8 < 8) by omega, show ¬(k - 16 < 8) by omega,
      show ¬(k - 24 < 8) by omega, show k - 32 < 8 by omega]; congr 1; omega
  · simp [show ¬(k < 8) by omega, show ¬(k - 8 < 8) by omega, show ¬(k - 16 < 8) by omega,
      show ¬(k - 24 < 8) by omega, show ¬(k - 32 < 8) by omega, show k - 40 < 8 by omega]; congr 1; omega
  · simp [show ¬(k < 8) by omega, show ¬(k - 8 < 8) by omega, show ¬(k - 16 < 8) by omega,
      show ¬(k - 24 < 8) by omega, show ¬(k - 32 < 8) by omega, show ¬(k - 40 < 8) by omega,
      show k - 48 < 8 by omega]; congr 1; omega
  · simp [show ¬(k < 8) by omega, show ¬(k - 8 < 8) by omega, show ¬(k - 16 < 8) by omega,
      show ¬(k - 24 < 8) by omega, show ¬(k - 32 < 8) by omega, show ¬(k - 40 < 8) by omega,
      show ¬(k - 48 < 8) by omega, show k - 56 < 8 by omega]; congr 1; omega

private theorem read8_write64_byte_bv (m : Arm64.Memory) (a v : BitVec 64) (j : Nat) (hj : j < 8) :
    (m.write64 a v).read8 (a + BitVec.ofNat 64 j) = v.extractLsb' (8 * j) 8 := by
  have hne : ∀ i j, i < 8 → j < 8 → i ≠ j → a + BitVec.ofNat 64 i ≠ a + BitVec.ofNat 64 j := by
    intro i j hi hj hij h; apply hij; bv_omega
  rw [Arm64.Memory.write64]
  have hsplit : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases hsplit with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [read8_write8_ne _ _ (hne 0 7 (by omega) (by omega) (by omega)),
        read8_write8_ne _ _ (hne 0 6 (by omega) (by omega) (by omega)),
        read8_write8_ne _ _ (hne 0 5 (by omega) (by omega) (by omega)),
        read8_write8_ne _ _ (hne 0 4 (by omega) (by omega) (by omega)),
        read8_write8_ne _ _ (hne 0 3 (by omega) (by omega) (by omega)),
        read8_write8_ne _ _ (hne 0 2 (by omega) (by omega) (by omega)),
        read8_write8_ne _ _ (hne 0 1 (by omega) (by omega) (by omega)),
        show a + BitVec.ofNat 64 0 = a from BitVec.add_zero a]
    exact read8_write8_eq _ a (v.extractLsb' 0 8)
  · rw [read8_write8_ne _ _ (hne 1 7 (by omega) (by omega) (by omega)),
        read8_write8_ne _ _ (hne 1 6 (by omega) (by omega) (by omega)),
        read8_write8_ne _ _ (hne 1 5 (by omega) (by omega) (by omega)),
        read8_write8_ne _ _ (hne 1 4 (by omega) (by omega) (by omega)),
        read8_write8_ne _ _ (hne 1 3 (by omega) (by omega) (by omega)),
        read8_write8_ne _ _ (hne 1 2 (by omega) (by omega) (by omega))]
    exact read8_write8_eq _ (a + 1#64) (v.extractLsb' 8 8)
  · rw [read8_write8_ne _ _ (hne 2 7 (by omega) (by omega) (by omega)),
        read8_write8_ne _ _ (hne 2 6 (by omega) (by omega) (by omega)),
        read8_write8_ne _ _ (hne 2 5 (by omega) (by omega) (by omega)),
        read8_write8_ne _ _ (hne 2 4 (by omega) (by omega) (by omega)),
        read8_write8_ne _ _ (hne 2 3 (by omega) (by omega) (by omega))]
    exact read8_write8_eq _ (a + 2#64) (v.extractLsb' 16 8)
  · rw [read8_write8_ne _ _ (hne 3 7 (by omega) (by omega) (by omega)),
        read8_write8_ne _ _ (hne 3 6 (by omega) (by omega) (by omega)),
        read8_write8_ne _ _ (hne 3 5 (by omega) (by omega) (by omega)),
        read8_write8_ne _ _ (hne 3 4 (by omega) (by omega) (by omega))]
    exact read8_write8_eq _ (a + 3#64) (v.extractLsb' 24 8)
  · rw [read8_write8_ne _ _ (hne 4 7 (by omega) (by omega) (by omega)),
        read8_write8_ne _ _ (hne 4 6 (by omega) (by omega) (by omega)),
        read8_write8_ne _ _ (hne 4 5 (by omega) (by omega) (by omega))]
    exact read8_write8_eq _ (a + 4#64) (v.extractLsb' 32 8)
  · rw [read8_write8_ne _ _ (hne 5 7 (by omega) (by omega) (by omega)),
        read8_write8_ne _ _ (hne 5 6 (by omega) (by omega) (by omega))]
    exact read8_write8_eq _ (a + 5#64) (v.extractLsb' 40 8)
  · rw [read8_write8_ne _ _ (hne 6 7 (by omega) (by omega) (by omega))]
    exact read8_write8_eq _ (a + 6#64) (v.extractLsb' 48 8)
  · exact read8_write8_eq _ (a + 7#64) (v.extractLsb' 56 8)

private theorem read64_write64_eq (m : Arm64.Memory) (a v : BitVec 64) :
    (m.write64 a v).read64 a = v := by
  unfold Arm64.Memory.read64; dsimp only
  have hb (j : Nat) (hj : j < 8) := read8_write64_byte_bv m a v j hj
  have h0 : (m.write64 a v).read8 (a + 0#64) = v.extractLsb' 0 8 := by
    simpa [BitVec.add_zero] using hb 0 (by omega)
  have h1 := hb 1 (by omega); have h2 := hb 2 (by omega); have h3 := hb 3 (by omega)
  have h4 := hb 4 (by omega); have h5 := hb 5 (by omega); have h6 := hb 6 (by omega)
  have h7 := hb 7 (by omega)
  rw [h0, h1, h2, h3, h4, h5, h6, h7]
  exact pack_extractLsb8 v

private theorem read64_write64_disjoint (m : Arm64.Memory) (a b v : BitVec 64)
    (hdisj : ∀ j < 8, ∀ k < 8, a + BitVec.ofNat 64 j ≠ b + BitVec.ofNat 64 k) :
    (m.write64 b v).read64 a = m.read64 a := by
  unfold Arm64.Memory.read64; dsimp only
  have h0 : (m.write64 b v).read8 (a + 0#64) = m.read8 (a + 0#64) :=
    read8_write64_ne_of_forall m b v (a + 0#64) (fun k hk => hdisj 0 (by omega) k hk)
  rw [h0,
    read8_write64_ne_of_forall m b v (a + 1#64) (fun k hk => hdisj 1 (by omega) k hk),
    read8_write64_ne_of_forall m b v (a + 2#64) (fun k hk => hdisj 2 (by omega) k hk),
    read8_write64_ne_of_forall m b v (a + 3#64) (fun k hk => hdisj 3 (by omega) k hk),
    read8_write64_ne_of_forall m b v (a + 4#64) (fun k hk => hdisj 4 (by omega) k hk),
    read8_write64_ne_of_forall m b v (a + 5#64) (fun k hk => hdisj 5 (by omega) k hk),
    read8_write64_ne_of_forall m b v (a + 6#64) (fun k hk => hdisj 6 (by omega) k hk),
    read8_write64_ne_of_forall m b v (a + 7#64) (fun k hk => hdisj 7 (by omega) k hk)]

private theorem bv64_sub_disj_slot (sp : BitVec 64) (hsp : 112 ≤ sp.toNat) (a b : Nat)
    (ha : a ≤ 112) (hb : b ≤ 112) (hdisj : a + 8 ≤ b ∨ b + 8 ≤ a) :
    ∀ j < 8, ∀ k < 8, (sp - BitVec.ofNat 64 a) + BitVec.ofNat 64 j ≠
      (sp - BitVec.ofNat 64 b) + BitVec.ofNat 64 k := by
  intro j hj k hk heq
  have h := congrArg BitVec.toNat heq
  have h1 : ((sp - BitVec.ofNat 64 a) + BitVec.ofNat 64 j).toNat = sp.toNat - a + j := by bv_omega
  have h2 : ((sp - BitVec.ofNat 64 b) + BitVec.ofNat 64 k).toNat = sp.toNat - b + k := by bv_omega
  rw [h1, h2] at h; omega

private theorem bv64_sub_add_eq (sp : BitVec 64) (a b c : Nat) (h : c + b = a) :
    sp - BitVec.ofNat 64 a + BitVec.ofNat 64 b = sp - BitVec.ofNat 64 c := by bv_omega

private theorem bv64_sub_add_add_eq (sp : BitVec 64) (a b d e : Nat) (h : e + (b + d) = a) :
    sp - BitVec.ofNat 64 a + BitVec.ofNat 64 b + BitVec.ofNat 64 d = sp - BitVec.ofNat 64 e := by bv_omega

private theorem bv64_sub_add_add_112 (sp : BitVec 64) (b d sum : Nat) (h : b + d = sum) :
    sp - 112#64 + BitVec.ofNat 64 b + BitVec.ofNat 64 d = sp - 112#64 + BitVec.ofNat 64 sum := by bv_omega

private theorem bv64_sub112_add_j_off_toNat (sp : BitVec 64) (h112 : 112 ≤ sp.toNat)
    (off j : Nat) (hoff : off ≤ 104) (hj : j < 8) :
    (sp - 112#64 + BitVec.ofNat 64 off + BitVec.ofNat 64 j).toNat = sp.toNat - 112 + off + j := by bv_omega

private theorem bv64_sub_sub112_toNat (sp : BitVec 64) :
    (sp - (sp - 112#64)).toNat ≤ 112 := by bv_omega

private theorem checkAddrSPAligned_sp_offset (st : Arm64.State) (sp0 off : BitVec 64)
    (hsp : st.sp = sp0 - 112#64) (h112 : 112 ≤ sp0.toNat) (hal : sp0.toNat % 16 = 0) :
    checkAddrSPAligned st (.Offset .sp off) = true := by
  unfold checkAddrSPAligned checkRegSPAligned AddrMode.baseReg Arm64.State.spAligned
  rw [hsp]; exact bv64_sub112_aligned sp0 h112 hal

private theorem checkAddrSPAligned_sp_post (st : Arm64.State) (sp0 off : BitVec 64)
    (hsp : st.sp = sp0 - 112#64) (h112 : 112 ≤ sp0.toNat) (hal : sp0.toNat % 16 = 0) :
    checkAddrSPAligned st (.PostIndex .sp off) = true := by
  unfold checkAddrSPAligned checkRegSPAligned AddrMode.baseReg Arm64.State.spAligned
  rw [hsp]; exact bv64_sub112_aligned sp0 h112 hal

private theorem checkAddrSPAligned_sp0_pre (st : Arm64.State) (sp0 off : BitVec 64)
    (hsp : st.sp = sp0) (hal : sp0.toNat % 16 = 0) :
    checkAddrSPAligned st (.PreIndex .sp off) = true := by
  unfold checkAddrSPAligned checkRegSPAligned AddrMode.baseReg Arm64.State.spAligned
  rw [hsp]
  apply beq_iff_eq.mpr; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (15#64 : BitVec 64).toNat = 2 ^ 4 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, show (0#64 : BitVec 64).toNat = 0 from rfl, hal]

private def wordPCs (base : BitVec 64) (indices : List Nat) : List (BitVec 64) :=
  indices.map fun n => base + BitVec.ofNat 64 (4 * n)

private def epiloguePCs (base : BitVec 64) (n : Nat) : List (BitVec 64) :=
  wordPCs base [n, n + 1, n + 2, n + 3, n + 4, n + 5, n + 6]

private theorem epilogue_run (e : Contract.Env) (s : Arm64.State) (epIdx : Nat)
    (hmk : e.mkEvent = mkEvent)
    (hrun : s.status = .Running)
    (hsp : s.sp = e.state.sp - 112#64)
    (h112 : 112 ≤ e.state.sp.toNat) (hal : e.state.sp.toNat % 16 = 0)
    (hstackBytes : e.stackBytes = 112)
    (hpc : s.pc = e.base + BitVec.ofNat 64 (4 * epIdx))
    (hf0 : e.prog.fetchMem s.mem (e.base + BitVec.ofNat 64 (4 * epIdx)) = some iEpLdp5)
    (hf1 : e.prog.fetchMem s.mem (e.base + BitVec.ofNat 64 (4 * (epIdx + 1))) = some iEpLdp4)
    (hf2 : e.prog.fetchMem s.mem (e.base + BitVec.ofNat 64 (4 * (epIdx + 2))) = some iEpLdp3)
    (hf3 : e.prog.fetchMem s.mem (e.base + BitVec.ofNat 64 (4 * (epIdx + 3))) = some iEpLdp2)
    (hf4 : e.prog.fetchMem s.mem (e.base + BitVec.ofNat 64 (4 * (epIdx + 4))) = some iEpLdp1)
    (hf5 : e.prog.fetchMem s.mem (e.base + BitVec.ofNat 64 (4 * (epIdx + 5))) = some iEpLdp0)
    (hf6 : e.prog.fetchMem s.mem (e.base + BitVec.ofNat 64 (4 * (epIdx + 6))) = some iRet)
    (hcr : ∀ off, off ≤ 104 → s.mem.canRead (e.state.sp - 112#64 + BitVec.ofNat 64 off) 8 = true)
    (hs29 : s.mem.read64 (e.state.sp - 112#64) = e.state.readReg64 (argReg 29))
    (hs30 : s.mem.read64 (e.state.sp - 104#64) = e.state.readReg64 (argReg 30))
    (hs19 : s.mem.read64 (e.state.sp - 96#64) = e.state.readReg64 (argReg 19))
    (hs20 : s.mem.read64 (e.state.sp - 88#64) = e.state.readReg64 (argReg 20))
    (hs21 : s.mem.read64 (e.state.sp - 80#64) = e.state.readReg64 (argReg 21))
    (hs22 : s.mem.read64 (e.state.sp - 72#64) = e.state.readReg64 (argReg 22))
    (hs23 : s.mem.read64 (e.state.sp - 64#64) = e.state.readReg64 (argReg 23))
    (hs24 : s.mem.read64 (e.state.sp - 56#64) = e.state.readReg64 (argReg 24))
    (hs25 : s.mem.read64 (e.state.sp - 48#64) = e.state.readReg64 (argReg 25))
    (hs26 : s.mem.read64 (e.state.sp - 40#64) = e.state.readReg64 (argReg 26))
    (hs27 : s.mem.read64 (e.state.sp - 32#64) = e.state.readReg64 (argReg 27))
    (hs28 : s.mem.read64 (e.state.sp - 24#64) = e.state.readReg64 (argReg 28))
    (hs18 : s.readReg64 (argReg 18) = e.state.readReg64 (argReg 18)) :
    ∃ f evs, PreservingWalk e.prog e.mkEvent 0 s f evs ∧
      Returned e f ∧
      f.readReg64 (.gpr 0#5) = s.readReg64 (.gpr 0#5) ∧
      f.mem = s.mem ∧
      evs.length = 7 ∧
      (∀ ev ∈ evs, ev.target = none ∧ (e.state.sp - ev.low).toNat ≤ 112 ∧
        ∀ acc ∈ ev.accesses, acc.write = false ∧ ∀ q ∈ acc.addresses, stack e q) ∧
      evs.map Event.pc = epiloguePCs e.base epIdx := by
  have h112_80 := bv64_sub_add_eq e.state.sp 112 80 32 rfl
  have h112_88 := bv64_sub_add_add_eq e.state.sp 112 80 8 24 rfl
  have h112_64 := bv64_sub_add_eq e.state.sp 112 64 48 rfl
  have h112_72 := bv64_sub_add_add_eq e.state.sp 112 64 8 40 rfl
  have h112_48 := bv64_sub_add_eq e.state.sp 112 48 64 rfl
  have h112_56 := bv64_sub_add_add_eq e.state.sp 112 48 8 56 rfl
  have h112_32 := bv64_sub_add_eq e.state.sp 112 32 80 rfl
  have h112_40 := bv64_sub_add_add_eq e.state.sp 112 32 8 72 rfl
  have h112_16 := bv64_sub_add_eq e.state.sp 112 16 96 rfl
  have h112_24 := bv64_sub_add_add_eq e.state.sp 112 16 8 88 rfl
  have h112_8  := bv64_sub_add_eq e.state.sp 112 8 104 rfl
  have h112_0  := bv64_sub_add_eq e.state.sp 112 112 0 rfl
  rw [BitVec.sub_zero] at h112_0
  have hstk_off : ∀ off, off ≤ 104 → ∀ q ∈ (DataAccess.mk false (e.state.sp - 112#64 + BitVec.ofNat 64 off) 8).addresses, stack e q := by
    intro off hoff q hq
    simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hq
    rcases hq with ⟨j, hj, rfl⟩
    unfold stack; rw [hstackBytes, bv64_sub112_add_j_off_toNat e.state.sp h112 off j hoff hj]; omega
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = e.prog.evalInst iEpLdp5 s := ⟨_, rfl⟩
  have hst1 := step_ldp_sp_off e.prog s 27#5 28#5 80#64 (by decide) (by decide) (by decide)
    (checkAddrSPAligned_sp_offset s e.state.sp 80#64 hsp h112 hal)
    (by rw [hsp]; exact hcr 80 (by decide))
    (by rw [hsp, bv64_sub_add_add_112 e.state.sp 80 8 88 rfl]; exact hcr 88 (by decide))
  rw [← hs1] at hst1
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (4 * (epIdx + 1)) := by
    rw [hst1.1, hpc, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, bv64_add_ofNat,
      show 4 * epIdx + 4 = 4 * (epIdx + 1) by omega]
  have hs1_mem : s1.mem = s.mem := hst1.2.1
  have hs1_run : s1.status = .Running := by rw [hst1.2.2.1, hrun]
  have hs1_sp : s1.sp = e.state.sp - 112#64 := by rw [hst1.2.2.2.1, hsp]
  obtain ⟨s2, hs2⟩ : ∃ s2, s2 = e.prog.evalInst iEpLdp4 s1 := ⟨_, rfl⟩
  have hst2 := step_ldp_sp_off e.prog s1 25#5 26#5 64#64 (by decide) (by decide) (by decide)
    (checkAddrSPAligned_sp_offset s1 e.state.sp 64#64 hs1_sp h112 hal)
    (by rw [hs1_mem, hs1_sp]; exact hcr 64 (by decide))
    (by rw [hs1_mem, hs1_sp, bv64_sub_add_add_112 e.state.sp 64 8 72 rfl]; exact hcr 72 (by decide))
  rw [← hs2] at hst2
  have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (4 * (epIdx + 2)) := by
    rw [hst2.1, hs1_pc, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, bv64_add_ofNat,
      show 4 * (epIdx + 1) + 4 = 4 * (epIdx + 2) by omega]
  have hs2_mem : s2.mem = s.mem := hst2.2.1.trans hs1_mem
  have hs2_run : s2.status = .Running := by rw [hst2.2.2.1, hs1_run]
  have hs2_sp : s2.sp = e.state.sp - 112#64 := by rw [hst2.2.2.2.1, hs1_sp]
  obtain ⟨s3, hs3⟩ : ∃ s3, s3 = e.prog.evalInst iEpLdp3 s2 := ⟨_, rfl⟩
  have hst3 := step_ldp_sp_off e.prog s2 23#5 24#5 48#64 (by decide) (by decide) (by decide)
    (checkAddrSPAligned_sp_offset s2 e.state.sp 48#64 hs2_sp h112 hal)
    (by rw [hs2_mem, hs2_sp]; exact hcr 48 (by decide))
    (by rw [hs2_mem, hs2_sp, bv64_sub_add_add_112 e.state.sp 48 8 56 rfl]; exact hcr 56 (by decide))
  rw [← hs3] at hst3
  have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (4 * (epIdx + 3)) := by
    rw [hst3.1, hs2_pc, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, bv64_add_ofNat,
      show 4 * (epIdx + 2) + 4 = 4 * (epIdx + 3) by omega]
  have hs3_mem : s3.mem = s.mem := hst3.2.1.trans hs2_mem
  have hs3_run : s3.status = .Running := by rw [hst3.2.2.1, hs2_run]
  have hs3_sp : s3.sp = e.state.sp - 112#64 := by rw [hst3.2.2.2.1, hs2_sp]
  obtain ⟨s4, hs4⟩ : ∃ s4, s4 = e.prog.evalInst iEpLdp2 s3 := ⟨_, rfl⟩
  have hst4 := step_ldp_sp_off e.prog s3 21#5 22#5 32#64 (by decide) (by decide) (by decide)
    (checkAddrSPAligned_sp_offset s3 e.state.sp 32#64 hs3_sp h112 hal)
    (by rw [hs3_mem, hs3_sp]; exact hcr 32 (by decide))
    (by rw [hs3_mem, hs3_sp, bv64_sub_add_add_112 e.state.sp 32 8 40 rfl]; exact hcr 40 (by decide))
  rw [← hs4] at hst4
  have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (4 * (epIdx + 4)) := by
    rw [hst4.1, hs3_pc, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, bv64_add_ofNat,
      show 4 * (epIdx + 3) + 4 = 4 * (epIdx + 4) by omega]
  have hs4_mem : s4.mem = s.mem := hst4.2.1.trans hs3_mem
  have hs4_run : s4.status = .Running := by rw [hst4.2.2.1, hs3_run]
  have hs4_sp : s4.sp = e.state.sp - 112#64 := by rw [hst4.2.2.2.1, hs3_sp]
  obtain ⟨s5, hs5⟩ : ∃ s5, s5 = e.prog.evalInst iEpLdp1 s4 := ⟨_, rfl⟩
  have hst5 := step_ldp_sp_off e.prog s4 19#5 20#5 16#64 (by decide) (by decide) (by decide)
    (checkAddrSPAligned_sp_offset s4 e.state.sp 16#64 hs4_sp h112 hal)
    (by rw [hs4_mem, hs4_sp]; exact hcr 16 (by decide))
    (by rw [hs4_mem, hs4_sp, bv64_sub_add_add_112 e.state.sp 16 8 24 rfl]; exact hcr 24 (by decide))
  rw [← hs5] at hst5
  have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 (4 * (epIdx + 5)) := by
    rw [hst5.1, hs4_pc, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, bv64_add_ofNat,
      show 4 * (epIdx + 4) + 4 = 4 * (epIdx + 5) by omega]
  have hs5_mem : s5.mem = s.mem := hst5.2.1.trans hs4_mem
  have hs5_run : s5.status = .Running := by rw [hst5.2.2.1, hs4_run]
  have hs5_sp : s5.sp = e.state.sp - 112#64 := by rw [hst5.2.2.2.1, hs4_sp]
  obtain ⟨s6, hs6⟩ : ∃ s6, s6 = e.prog.evalInst iEpLdp0 s5 := ⟨_, rfl⟩
  have hst6 := step_ldp_post112 e.prog s5
    (checkAddrSPAligned_sp_post s5 e.state.sp 112#64 hs5_sp h112 hal)
    (by rw [hs5_mem, hs5_sp]; simpa using hcr 0 (by decide))
    (by rw [hs5_mem, hs5_sp]; exact hcr 8 (by decide))
  rw [← hs6] at hst6
  have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 (4 * (epIdx + 6)) := by
    rw [hst6.1, hs5_pc, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, bv64_add_ofNat,
      show 4 * (epIdx + 5) + 4 = 4 * (epIdx + 6) by omega]
  have hs6_mem : s6.mem = s.mem := hst6.2.1.trans hs5_mem
  have hs6_run : s6.status = .Running := by rw [hst6.2.2.1, hs5_run]
  have hs6_sp : s6.sp = e.state.sp := by rw [hst6.2.2.2.1, hs5_sp, h112_0]
  obtain ⟨f, hf_def⟩ : ∃ f, f = e.prog.evalInst iRet s6 := ⟨_, rfl⟩
  have hst7 := step_ret e.prog s6; rw [← hf_def] at hst7
  have hw6 : PreservingWalk e.prog e.mkEvent 0 s6 f [e.mkEvent iRet s6] := by
    rw [hf_def]
    exact .last hs6_run (by rw [hs6_pc, hs6_mem]; exact hf6) rfl (by rw [← hf_def, hst7.2.2.1]; exact hs6_run) rfl
  have hw5 := dwalk_flat_step_state hs5_run (by rw [hs5_pc, hs5_mem]; exact hf5) rfl rfl hs6 hw6
  have hw4 := dwalk_flat_step_state hs4_run (by rw [hs4_pc, hs4_mem]; exact hf4) rfl rfl hs5 hw5
  have hw3 := dwalk_flat_step_state hs3_run (by rw [hs3_pc, hs3_mem]; exact hf3) rfl rfl hs4 hw4
  have hw2 := dwalk_flat_step_state hs2_run (by rw [hs2_pc, hs2_mem]; exact hf2) rfl rfl hs3 hw3
  have hw1 := dwalk_flat_step_state hs1_run (by rw [hs1_pc, hs1_mem]; exact hf1) rfl rfl hs2 hw2
  have hw0 := dwalk_flat_step_state hrun (by rw [hpc]; exact hf0) rfl rfl hs1 hw1
  have hreg_post : ∀ k : BitVec 5, k ≠ 19#5 → k ≠ 20#5 → k ≠ 21#5 → k ≠ 22#5 →
      k ≠ 23#5 → k ≠ 24#5 → k ≠ 25#5 → k ≠ 26#5 → k ≠ 27#5 → k ≠ 28#5 →
      k ≠ 29#5 → k ≠ 30#5 → f.readReg64 (.gpr k) = s.readReg64 (.gpr k) := by
    intro k h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30
    rw [hst7.2.2.2.2 k, hst6.2.2.2.2.2.2 k h29 h30, hst5.2.2.2.2.2.2 k h19 h20,
        hst4.2.2.2.2.2.2 k h21 h22, hst3.2.2.2.2.2.2 k h23 h24,
        hst2.2.2.2.2.2.2 k h25 h26, hst1.2.2.2.2.2.2 k h27 h28]
  have hf_ret : Returned e f := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hst7.1, hst6.2.2.2.2.2.1, hs5_mem, hs5_sp, h112_8]; exact hs30
    · rw [hst7.2.2.2.1, hs6_sp]
    · intro k hk1 hk2
      have hcases : k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 ∨ k = 24 ∨ k = 25 ∨ k = 26 ∨ k = 27 ∨ k = 28 ∨ k = 29 := by omega
      dsimp only [argReg]
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hst7.2.2.2.2 19#5, hst6.2.2.2.2.2.2 _ (by decide) (by decide), hst5.2.2.2.2.1, hs4_mem, hs4_sp, h112_16]; exact hs19
      · rw [hst7.2.2.2.2 20#5, hst6.2.2.2.2.2.2 _ (by decide) (by decide), hst5.2.2.2.2.2.1, hs4_mem, hs4_sp, h112_24]; exact hs20
      · rw [hst7.2.2.2.2 21#5, hst6.2.2.2.2.2.2 _ (by decide) (by decide), hst5.2.2.2.2.2.2 _ (by decide) (by decide),
            hst4.2.2.2.2.1, hs3_mem, hs3_sp, h112_32]; exact hs21
      · rw [hst7.2.2.2.2 22#5, hst6.2.2.2.2.2.2 _ (by decide) (by decide), hst5.2.2.2.2.2.2 _ (by decide) (by decide),
            hst4.2.2.2.2.2.1, hs3_mem, hs3_sp, h112_40]; exact hs22
      · rw [hst7.2.2.2.2 23#5, hst6.2.2.2.2.2.2 _ (by decide) (by decide), hst5.2.2.2.2.2.2 _ (by decide) (by decide),
            hst4.2.2.2.2.2.2 _ (by decide) (by decide), hst3.2.2.2.2.1, hs2_mem, hs2_sp, h112_48]; exact hs23
      · rw [hst7.2.2.2.2 24#5, hst6.2.2.2.2.2.2 _ (by decide) (by decide), hst5.2.2.2.2.2.2 _ (by decide) (by decide),
            hst4.2.2.2.2.2.2 _ (by decide) (by decide), hst3.2.2.2.2.2.1, hs2_mem, hs2_sp, h112_56]; exact hs24
      · rw [hst7.2.2.2.2 25#5, hst6.2.2.2.2.2.2 _ (by decide) (by decide), hst5.2.2.2.2.2.2 _ (by decide) (by decide),
            hst4.2.2.2.2.2.2 _ (by decide) (by decide), hst3.2.2.2.2.2.2 _ (by decide) (by decide),
            hst2.2.2.2.2.1, hs1_mem, hs1_sp, h112_64]; exact hs25
      · rw [hst7.2.2.2.2 26#5, hst6.2.2.2.2.2.2 _ (by decide) (by decide), hst5.2.2.2.2.2.2 _ (by decide) (by decide),
            hst4.2.2.2.2.2.2 _ (by decide) (by decide), hst3.2.2.2.2.2.2 _ (by decide) (by decide),
            hst2.2.2.2.2.2.1, hs1_mem, hs1_sp, h112_72]; exact hs26
      · rw [hst7.2.2.2.2 27#5, hst6.2.2.2.2.2.2 _ (by decide) (by decide), hst5.2.2.2.2.2.2 _ (by decide) (by decide),
            hst4.2.2.2.2.2.2 _ (by decide) (by decide), hst3.2.2.2.2.2.2 _ (by decide) (by decide),
            hst2.2.2.2.2.2.2 _ (by decide) (by decide), hst1.2.2.2.2.1, hsp, h112_80]; exact hs27
      · rw [hst7.2.2.2.2 28#5, hst6.2.2.2.2.2.2 _ (by decide) (by decide), hst5.2.2.2.2.2.2 _ (by decide) (by decide),
            hst4.2.2.2.2.2.2 _ (by decide) (by decide), hst3.2.2.2.2.2.2 _ (by decide) (by decide),
            hst2.2.2.2.2.2.2 _ (by decide) (by decide), hst1.2.2.2.2.2.1, hsp, h112_88]; exact hs28
      · rw [hst7.2.2.2.2 29#5, hst6.2.2.2.2.1, hs5_mem, hs5_sp]; exact hs29
    · dsimp only [argReg]
      rw [hreg_post 18#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact hs18
  have hf_x0 : f.readReg64 (.gpr 0#5) = s.readReg64 (.gpr 0#5) :=
    hreg_post 0#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hf_mem : f.mem = s.mem := hst7.2.1.trans hs6_mem
  refine ⟨f, _, hw0, hf_ret, hf_x0, hf_mem, rfl, ?_, ?_⟩
  · intro ev hev
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
    have hlow := bv64_sub_sub112_toNat e.state.sp
    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨by rw [hmk]; rfl, by rw [hmk]; dsimp only [mkEvent]; rw [hsp]; exact hlow, fun acc ha => ?_⟩
      rw [hmk] at ha; dsimp only [mkEvent] at ha; rw [dataAccesses_ldp_off, hsp] at ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact ⟨rfl, hstk_off 80 (by decide)⟩
      · rw [bv64_sub_add_add_112 e.state.sp 80 8 88 rfl]; exact ⟨rfl, hstk_off 88 (by decide)⟩
    · refine ⟨by rw [hmk]; rfl, by rw [hmk]; dsimp only [mkEvent]; rw [hs1_sp]; exact hlow, fun acc ha => ?_⟩
      rw [hmk] at ha; dsimp only [mkEvent] at ha; rw [dataAccesses_ldp_off, hs1_sp] at ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact ⟨rfl, hstk_off 64 (by decide)⟩
      · rw [bv64_sub_add_add_112 e.state.sp 64 8 72 rfl]; exact ⟨rfl, hstk_off 72 (by decide)⟩
    · refine ⟨by rw [hmk]; rfl, by rw [hmk]; dsimp only [mkEvent]; rw [hs2_sp]; exact hlow, fun acc ha => ?_⟩
      rw [hmk] at ha; dsimp only [mkEvent] at ha; rw [dataAccesses_ldp_off, hs2_sp] at ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact ⟨rfl, hstk_off 48 (by decide)⟩
      · rw [bv64_sub_add_add_112 e.state.sp 48 8 56 rfl]; exact ⟨rfl, hstk_off 56 (by decide)⟩
    · refine ⟨by rw [hmk]; rfl, by rw [hmk]; dsimp only [mkEvent]; rw [hs3_sp]; exact hlow, fun acc ha => ?_⟩
      rw [hmk] at ha; dsimp only [mkEvent] at ha; rw [dataAccesses_ldp_off, hs3_sp] at ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact ⟨rfl, hstk_off 32 (by decide)⟩
      · rw [bv64_sub_add_add_112 e.state.sp 32 8 40 rfl]; exact ⟨rfl, hstk_off 40 (by decide)⟩
    · refine ⟨by rw [hmk]; rfl, by rw [hmk]; dsimp only [mkEvent]; rw [hs4_sp]; exact hlow, fun acc ha => ?_⟩
      rw [hmk] at ha; dsimp only [mkEvent] at ha; rw [dataAccesses_ldp_off, hs4_sp] at ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact ⟨rfl, hstk_off 16 (by decide)⟩
      · rw [bv64_sub_add_add_112 e.state.sp 16 8 24 rfl]; exact ⟨rfl, hstk_off 24 (by decide)⟩
    · refine ⟨by rw [hmk]; rfl, by rw [hmk]; dsimp only [mkEvent]; rw [hs5_sp]; exact hlow, fun acc ha => ?_⟩
      rw [hmk] at ha; dsimp only [mkEvent] at ha; rw [dataAccesses_ldp_post112, hs5_sp] at ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact ⟨rfl, by simpa using hstk_off 0 (by decide)⟩
      · exact ⟨rfl, hstk_off 8 (by decide)⟩
    · refine ⟨by rw [hmk]; rfl, by rw [hmk]; dsimp only [mkEvent]; rw [hs6_sp, BitVec.sub_self]; decide, fun acc ha => ?_⟩
      rw [hmk] at ha; simp [mkEvent, dataAccesses] at ha
  · simp only [List.map_cons, List.map_nil, hmk, mkEvent, hpc, hs1_pc, hs2_pc, hs3_pc, hs4_pc, hs5_pc, hs6_pc, wordPCs, epiloguePCs]

/-! ### Reusable Memory / Stack Preservation Helpers -/

private theorem bv64_sub112_add_96 (sp : BitVec 64) :
    sp - 112#64 + 96#64 = sp - 16#64 := by bv_omega

private theorem tmpOut_fits (sp : BitVec 64) (h112 : 112 ≤ sp.toNat) :
    Fits (sp - 16#64).toNat 8 ∧ (sp - 16#64).toNat < 2 ^ 64 := by
  have h1 : (sp - 16#64).toNat = sp.toNat - 16 := by bv_omega
  have hlt := sp.isLt
  unfold Fits; omega

private theorem tmpOut_aligned (sp : BitVec 64) (h112 : 112 ≤ sp.toNat) (hal : sp.toNat % 16 = 0) :
    (sp - 16#64).toNat % 8 = 0 := by
  have h1 : (sp - 16#64).toNat = sp.toNat - 16 := by bv_omega
  omega

private theorem tmpOut_in_stack (e : Contract.Env) (h112 : 112 ≤ e.state.sp.toNat)
    (hstackBytes : e.stackBytes = 112) :
    ∀ q, Within (e.state.sp - 16#64).toNat 8 q → stack e q := by
  intro q hq
  unfold Within at hq; unfold stack; rw [hstackBytes]
  have h1 : (e.state.sp - 16#64).toNat = e.state.sp.toNat - 16 := by bv_omega
  omega

private theorem tmpOut_disj_slot (sp : BitVec 64) (h112 : 112 ≤ sp.toNat) (off : Nat) (hoff : off ≤ 88) :
    ∀ j < 8, ∀ k < 8, (sp - 112#64 + BitVec.ofNat 64 off) + BitVec.ofNat 64 j ≠
      addr (sp - 16#64).toNat + BitVec.ofNat 64 k := by
  intro j hj k hk heq
  have h := congrArg BitVec.toNat heq
  have h1 : (sp - 112#64 + BitVec.ofNat 64 off + BitVec.ofNat 64 j).toNat = sp.toNat - 112 + off + j := by bv_omega
  have h2 : (addr (sp - 16#64).toNat + BitVec.ofNat 64 k).toNat = sp.toNat - 16 + k := by
    simp only [addr, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.toNat_add, BitVec.toNat_ofNat]
    have hsp := sp.isLt
    have h16 : (sp - 16#64).toNat = sp.toNat - 16 := by bv_omega
    rw [h16, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [h1, h2] at h; omega

private theorem read64_write64_outside_stack_slot (m : Arm64.Memory) (e : Contract.Env)
    (slot : BitVec 64) (hslot : ∀ j < 8, stack e (slot + BitVec.ofNat 64 j))
    (base : Nat) (hfit : Fits base 8) (hdisj : ∀ p, Within base 8 p → ¬stack e p) (v : BitVec 64) :
    (m.write64 (addr base) v).read64 slot = m.read64 slot := by
  apply read64_write64_disjoint
  intro j hj k hk heq
  exact hdisj _ (by rw [heq]; exact within_of_add hfit hk) (hslot j hj)

private theorem read64_eq_of_within_agree (mem : Arm64.Memory) (m : Lantern.Reference.Memory)
    (a : Nat) (_hfit : Fits a 8) (hm : ∀ j < 8, mem.read8 (addr (a + j)) = m (addr (a + j))) :
    mem.read64 (addr a) = BitVec.ofNat 64 (u64At m a) := by
  apply BitVec.eq_of_toNat_eq
  have h1 := read64_toNat_eq_u64At mem mem.read8 (fun _ => rfl) a
  have h2 := u64At_eq_of_agree (m1 := fun p => mem.read8 p) (m2 := m) (a := a) hm
  rw [h1, h2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u64At_lt m a)]

/-! ### Prologue (`0..13`) -/

private def ExtraArgRegs (before after : Arm64.State) : Prop :=
  ∀ k : Nat, 3 ≤ k → k < 8 → after.readReg64 (argReg k) = before.readReg64 (argReg k)

private theorem ExtraArgRegs.trans {before mid after : Arm64.State}
    (left : ExtraArgRegs before mid) (right : ExtraArgRegs mid after) : ExtraArgRegs before after :=
  fun k low high => (right k low high).trans (left k low high)

private structure PrologueOut (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args) where
  s14 : Arm64.State
  evs14 : List Event
  hwalk14 : ∀ f evsTail, PreservingWalk e.prog e.mkEvent 0 s14 f evsTail →
    PreservingWalk e.prog e.mkEvent 0 e.state f (evs14 ++ evsTail)
  hpc : s14.pc = e.base + 56#64
  hsp : s14.sp = e.state.sp - 112#64
  hrun : s14.status = .Running
  hperm : ∀ q, s14.mem.perm q = e.state.mem.perm q
  hlazy : ∀ q, e.state.mem.isLazyFree q = false → s14.mem.isLazyFree q = false
  hload : e.prog.CodeLoaded s14.mem
  hagree_nonstack : ∀ q, ¬stack e q → ¬Within a.out 8 q → s14.mem.read8 q = m q
  hout0 : ∀ j < 8, s14.mem.read8 (addr (a.out + j)) = 0#8
  hsaved29 : s14.mem.read64 (e.state.sp - 112#64) = e.state.readReg64 (argReg 29)
  hsaved30 : s14.mem.read64 (e.state.sp - 104#64) = e.state.readReg64 (argReg 30)
  hsaved19 : s14.mem.read64 (e.state.sp - 96#64) = e.state.readReg64 (argReg 19)
  hsaved20 : s14.mem.read64 (e.state.sp - 88#64) = e.state.readReg64 (argReg 20)
  hsaved21 : s14.mem.read64 (e.state.sp - 80#64) = e.state.readReg64 (argReg 21)
  hsaved22 : s14.mem.read64 (e.state.sp - 72#64) = e.state.readReg64 (argReg 22)
  hsaved23 : s14.mem.read64 (e.state.sp - 64#64) = e.state.readReg64 (argReg 23)
  hsaved24 : s14.mem.read64 (e.state.sp - 56#64) = e.state.readReg64 (argReg 24)
  hsaved25 : s14.mem.read64 (e.state.sp - 48#64) = e.state.readReg64 (argReg 25)
  hsaved26 : s14.mem.read64 (e.state.sp - 40#64) = e.state.readReg64 (argReg 26)
  hsaved27 : s14.mem.read64 (e.state.sp - 32#64) = e.state.readReg64 (argReg 27)
  hsaved28 : s14.mem.read64 (e.state.sp - 24#64) = e.state.readReg64 (argReg 28)
  hx0 : s14.readReg64 (.gpr 0#5) = addr a.state
  hx1 : s14.readReg64 (.gpr 1#5) = BitVec.ofNat 64 (builderIndexVal m a)
  hx19 : s14.readReg64 (.gpr 19#5) = addr a.state
  hx20 : s14.readReg64 (.gpr 20#5) = addr a.builderIndex
  hx21 : s14.readReg64 (.gpr 21#5) = addr a.bidAmount
  hx22 : s14.readReg64 (.gpr 22#5) = addr a.out
  hx18 : s14.readReg64 (argReg 18) = e.state.readReg64 (argReg 18)
  hlen : evs14.length = 14
  hacc : evs14.flatMap Event.accesses =
    [⟨true, e.state.sp - 112#64, 8⟩, ⟨true, e.state.sp - 104#64, 8⟩,
     ⟨true, e.state.sp - 96#64, 8⟩, ⟨true, e.state.sp - 88#64, 8⟩,
     ⟨true, e.state.sp - 80#64, 8⟩, ⟨true, e.state.sp - 72#64, 8⟩,
     ⟨true, e.state.sp - 64#64, 8⟩, ⟨true, e.state.sp - 56#64, 8⟩,
     ⟨true, e.state.sp - 48#64, 8⟩, ⟨true, e.state.sp - 40#64, 8⟩,
     ⟨true, e.state.sp - 32#64, 8⟩, ⟨true, e.state.sp - 24#64, 8⟩,
     ⟨true, addr a.out, 8⟩, ⟨false, addr a.builderIndex, 8⟩]
  hnocall : ∀ ev ∈ evs14, ev.target = none ∧ (e.state.sp - ev.low).toNat ≤ 112
  pcs : evs14.map Event.pc = wordPCs e.base [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]
  extraArgs : ExtraArgRegs e.state s14

private theorem stp_save_pair_mem {m : Arm64.Memory} (e : Contract.Env)
    (h112 : 112 ≤ e.state.sp.toNat) (hstackBytes : e.stackBytes = 112)
    (off : Nat) (hoff : off ≤ 80) (v1 v2 : BitVec 64) :
    let m' := (m.write64 (e.state.sp - 112#64 + BitVec.ofNat 64 off) v1).write64
      (e.state.sp - 112#64 + BitVec.ofNat 64 off + 8#64) v2
    (∀ q, ¬stack e q → m'.read8 q = m.read8 q) ∧
    (∀ q, m'.perm q = m.perm q) ∧
    (∀ q, m.isLazyFree q = false → m'.isLazyFree q = false) := by
  refine ⟨fun q hq => ?_, fun q => by simp [perm_write64], fun q hq => isLazyFree_write64_false _ _ _ _ (isLazyFree_write64_false _ _ _ _ hq)⟩
  have h1 : ∀ k < 8, q ≠ (e.state.sp - 112#64 + BitVec.ofNat 64 off) + BitVec.ofNat 64 k := by
    intro k hk heq; apply hq; unfold stack; rw [hstackBytes, heq]
    rw [bv64_sub112_add_j_off_toNat e.state.sp h112 off k (by omega) hk]; omega
  have h2 : ∀ k < 8, q ≠ (e.state.sp - 112#64 + BitVec.ofNat 64 off + 8#64) + BitVec.ofNat 64 k := by
    intro k hk heq; apply hq; unfold stack; rw [hstackBytes, heq]
    rw [bv64_sub_add_add_112 e.state.sp off 8 (off + 8) rfl,
        bv64_sub112_add_j_off_toNat e.state.sp h112 (off + 8) k (by omega) hk]; omega
  rw [read8_write64_ne_of_forall _ _ _ q h2, read8_write64_ne_of_forall _ _ _ q h1]

private theorem prologue_run (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (cBase : BitVec 64)
    (hProg : e.prog = Arm64.Program.ofWords e.base (linkedWords a.preset e.base cBase))
    (htb : e.textBytes = 4 * (presetWords a.preset).size)
    (hEntry : e.entryOffset = 0)
    (hmk : e.mkEvent = mkEvent)
    (hadm : Admissible (argsList a) (spec.stackBound .arm64 m a) (spec.readable m a) (spec.writable m a) e m) :
    Nonempty (PrologueOut e m a) := by
  have h112 : 112 ≤ e.state.sp.toNat := by simpa [spec, CanBuilderCoverBid.spec, stackBytes] using hadm.stackRoom
  have hal : e.state.sp.toNat % 16 = 0 := hadm.spAligned
  have hsb : e.stackBytes = 112 := hadm.stackBytes
  have hpc0 : e.state.pc = e.base + BitVec.ofNat 64 (4 * 0) := by
    rw [hadm.pc, hEntry, Nat.mul_zero]
  have hx0_0 : e.state.readReg64 (.gpr 0#5) = addr a.state := by
    simpa [argsList, CanBuilderCoverBid.argsList, argReg] using hadm.argRegs 0 (by simp [argsList, CanBuilderCoverBid.argsList])
  have hx1_0 : e.state.readReg64 (.gpr 1#5) = addr a.builderIndex := by
    simpa [argsList, CanBuilderCoverBid.argsList, argReg] using hadm.argRegs 1 (by simp [argsList, CanBuilderCoverBid.argsList])
  have hx2_0 : e.state.readReg64 (.gpr 2#5) = addr a.bidAmount := by
    simpa [argsList, CanBuilderCoverBid.argsList, argReg] using hadm.argRegs 2 (by simp [argsList, CanBuilderCoverBid.argsList])
  have hx3_0 : e.state.readReg64 (.gpr 3#5) = addr a.out := by
    simpa [argsList, CanBuilderCoverBid.argsList, argReg] using hadm.argRegs 3 (by simp [argsList, CanBuilderCoverBid.argsList])
  have hcw_off : ∀ off, off ≤ 104 → e.state.mem.canWrite (e.state.sp - 112#64 + BitVec.ofNat 64 off) 8 = true := by
    intro off hoff
    apply canWrite8_of_canWrite1; intro j hj
    apply (hadm.stackPerm _ _).2
    unfold stack; rw [hsb, bv64_sub112_add_j_off_toNat e.state.sp h112 off j hoff hj]; omega
  have hsz14 : 14 ≤ (presetWords a.preset).size := by cases a.preset <;> decide
  have hfetch_k : ∀ (k : Nat) (hk : k < 14) (mem : Arm64.Memory) (ins : Arm64.Instr),
      e.prog.CodeLoaded mem →
      decode ((presetWords a.preset)[k]'(by omega)) = some ins →
      e.prog.fetchMem mem (e.base + BitVec.ofNat 64 (4 * k)) = some ins := by
    intro k hk mem ins hld hdec
    have hne : k ≠ callWordIdx a.preset := by cases a.preset <;> dsimp [callWordIdx] <;> omega
    exact caller_fetchAt_ne hProg ⟨k, by omega⟩ hne mem hld ins hdec
  have hdec0  : decode ((presetWords a.preset)[0]'(by cases a.preset <;> decide)) = some iProStp0 := by cases a.preset <;> decide
  have hdec1  : decode ((presetWords a.preset)[1]'(by cases a.preset <;> decide)) = some iProMovFp := by cases a.preset <;> decide
  have hdec2  : decode ((presetWords a.preset)[2]'(by cases a.preset <;> decide)) = some iProStp1 := by cases a.preset <;> decide
  have hdec3  : decode ((presetWords a.preset)[3]'(by cases a.preset <;> decide)) = some iProStp2 := by cases a.preset <;> decide
  have hdec4  : decode ((presetWords a.preset)[4]'(by cases a.preset <;> decide)) = some iProStp3 := by cases a.preset <;> decide
  have hdec5  : decode ((presetWords a.preset)[5]'(by cases a.preset <;> decide)) = some iProStp4 := by cases a.preset <;> decide
  have hdec6  : decode ((presetWords a.preset)[6]'(by cases a.preset <;> decide)) = some iProStp5 := by cases a.preset <;> decide
  have hdec7  : decode ((presetWords a.preset)[7]'(by cases a.preset <;> decide)) = some (iMov 19#5 0#5) := by cases a.preset <;> decide
  have hdec8  : decode ((presetWords a.preset)[8]'(by cases a.preset <;> decide)) = some (iMov 20#5 1#5) := by cases a.preset <;> decide
  have hdec9  : decode ((presetWords a.preset)[9]'(by cases a.preset <;> decide)) = some (iMov 21#5 2#5) := by cases a.preset <;> decide
  have hdec10 : decode ((presetWords a.preset)[10]'(by cases a.preset <;> decide)) = some (iMov 22#5 3#5) := by cases a.preset <;> decide
  have hdec11 : decode ((presetWords a.preset)[11]'(by cases a.preset <;> decide)) = some iStrZeroOut := by cases a.preset <;> decide
  have hdec12 : decode ((presetWords a.preset)[12]'(by cases a.preset <;> decide)) = some (iMov 0#5 19#5) := by cases a.preset <;> decide
  have hdec13 : decode ((presetWords a.preset)[13]'(by cases a.preset <;> decide)) = some iLdrBIdx := by cases a.preset <;> decide
  have hcode_not_stk : ∀ mem1 mem2 : Arm64.Memory,
      (∀ q, ¬stack e q → mem2.read8 q = mem1.read8 q) →
      (∀ q, mem2.perm q = mem1.perm q) →
      (∀ q, mem1.isLazyFree q = false → mem2.isLazyFree q = false) →
      e.prog.CodeLoaded mem1 → e.prog.CodeLoaded mem2 := by
    intro mem1 mem2 hnr hp hl hld
    refine codeLoaded_of_mem_eq hld (fun i hi => hnr _ ?_) hp hl
    intro hst; apply (hadm.stackApart _ hst).1
    have hb : e.prog.base = e.base := by rw [hProg]; rfl
    have hlen : e.prog.code.length = 4 * (presetWords a.preset).size := by
      rw [hProg, ofWords_code_length, linkedWords_length]
    unfold image Within; rw [hb, htb]
    have hpl := hadm.placed; rw [htb] at hpl
    have hto : (e.base + BitVec.ofNat 64 i).toNat = e.base.toNat + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
        Nat.mod_eq_of_lt (by rw [hlen] at hi; omega)]
    rw [hto]; rw [hlen] at hi; omega
  -- Step 0: stp x29, x30, [sp, #-112]!
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = e.prog.evalInst iProStp0 e.state := ⟨_, rfl⟩
  have hst1 := step_stp_pre112 e.prog e.state
    (checkAddrSPAligned_sp0_pre e.state e.state.sp (-112#64) rfl hal)
    (by simpa using hcw_off 0 (by decide))
    (by rw [← bv64_sub_add_eq e.state.sp 112 8 104 rfl]; exact hcw_off 8 (by decide))
  rw [← hs1] at hst1
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (4 * 1) := by rw [hst1.1, hpc0, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, bv64_add_ofNat]
  have hs1_sp : s1.sp = e.state.sp - 112#64 := hst1.2.2.2.1
  have hs1_run : s1.status = .Running := hst1.2.2.1.trans hadm.running
  have hs1_ns : ∀ q, ¬stack e q → s1.mem.read8 q = e.state.mem.read8 q := by
    intro q hq
    have h1 : ∀ k < 8, q ≠ (e.state.sp - 112#64) + BitVec.ofNat 64 k := fun k hk heq => hq (by
      unfold stack; rw [hsb, heq, bv64_sub112_add_j_toNat e.state.sp h112 k (by omega)]; omega)
    have h2 : ∀ k < 8, q ≠ (e.state.sp - 104#64) + BitVec.ofNat 64 k := fun k hk heq => hq (by
      unfold stack; rw [hsb, heq, bv64_sub_add_j e.state.sp 112 104 8 k rfl,
        bv64_sub112_add_j_toNat e.state.sp h112 (8 + k) (by omega)]; omega)
    rw [hst1.2.1, read8_write64_ne_of_forall _ _ _ q h2, read8_write64_ne_of_forall _ _ _ q h1]
  have hs1_perm : ∀ q, s1.mem.perm q = e.state.mem.perm q := fun q => by
    rw [hst1.2.1, perm_write64, perm_write64]
  have hs1_lazy : ∀ q, e.state.mem.isLazyFree q = false → s1.mem.isLazyFree q = false := fun q hq => by
    rw [hst1.2.1]; exact isLazyFree_write64_false _ _ _ _ (isLazyFree_write64_false _ _ _ _ hq)
  have hs1_load := hcode_not_stk e.state.mem s1.mem hs1_ns hs1_perm hs1_lazy hadm.loaded
  -- Step 1: mov x29, sp
  obtain ⟨s2, hs2⟩ : ∃ s2, s2 = e.prog.evalInst iProMovFp s1 := ⟨_, rfl⟩
  have hst2 := step_add_sp_imm e.prog s1 29#5 (by decide) 0#12
  rw [← hs2] at hst2
  have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (4 * 2) := by
    rw [hst2.1, hs1_pc, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, bv64_add_ofNat]
  have hs2_mem : s2.mem = s1.mem := hst2.2.1
  have hs2_run : s2.status = .Running := hst2.2.2.1.trans hs1_run
  have hs2_sp : s2.sp = e.state.sp - 112#64 := hst2.2.2.2.1.trans hs1_sp
  -- Step 2: stp x19, x20, [sp, #16]
  obtain ⟨s3, hs3⟩ : ∃ s3, s3 = e.prog.evalInst iProStp1 s2 := ⟨_, rfl⟩
  have hcw2 : ∀ q, s2.mem.perm q = e.state.mem.perm q := fun q => by rw [hs2_mem]; exact hs1_perm q
  have hst3 := step_stp_sp_off e.prog s2 19#5 20#5 16#64
    (checkAddrSPAligned_sp_offset s2 e.state.sp 16#64 hs2_sp h112 hal)
    (by rw [canWrite_of_perm_eq hcw2, hs2_sp]; exact hcw_off 16 (by decide))
    (by rw [canWrite_of_perm_eq hcw2, hs2_sp, bv64_sub_add_add_112 e.state.sp 16 8 24 rfl]; exact hcw_off 24 (by decide))
  rw [← hs3] at hst3
  have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (4 * 3) := by
    rw [hst3.1, hs2_pc, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, bv64_add_ofNat]
  have hs3_sp : s3.sp = e.state.sp - 112#64 := hst3.2.2.2.1.trans hs2_sp
  have hs3_run : s3.status = .Running := hst3.2.2.1.trans hs2_run
  have hm3 := stp_save_pair_mem e h112 hsb 16 (by decide) (s2.readReg64 (.gpr 19#5)) (s2.readReg64 (.gpr 20#5)) (m := s2.mem)
  have hs3_mem_eq : s3.mem = (s2.mem.write64 (e.state.sp - 112#64 + 16#64) (s2.readReg64 (.gpr 19#5))).write64
      (e.state.sp - 112#64 + 16#64 + 8#64) (s2.readReg64 (.gpr 20#5)) := by rw [hst3.2.1, hs2_sp]
  have hs3_ns : ∀ q, ¬stack e q → s3.mem.read8 q = s2.mem.read8 q := fun q hq => hs3_mem_eq ▸ hm3.1 q hq
  have hs3_perm : ∀ q, s3.mem.perm q = s2.mem.perm q := fun q => hs3_mem_eq ▸ hm3.2.1 q
  have hs3_lazy : ∀ q, s2.mem.isLazyFree q = false → s3.mem.isLazyFree q = false := fun q hq => hs3_mem_eq ▸ hm3.2.2 q hq
  have hs3_load := hcode_not_stk s2.mem s3.mem hs3_ns hs3_perm hs3_lazy (hs2_mem ▸ hs1_load)
  -- Step 3: stp x21, x22, [sp, #32]
  obtain ⟨s4, hs4⟩ : ∃ s4, s4 = e.prog.evalInst iProStp2 s3 := ⟨_, rfl⟩
  have hcw3 : ∀ q, s3.mem.perm q = e.state.mem.perm q := fun q => (hs3_perm q).trans (hcw2 q)
  have hst4 := step_stp_sp_off e.prog s3 21#5 22#5 32#64
    (checkAddrSPAligned_sp_offset s3 e.state.sp 32#64 hs3_sp h112 hal)
    (by rw [canWrite_of_perm_eq hcw3, hs3_sp]; exact hcw_off 32 (by decide))
    (by rw [canWrite_of_perm_eq hcw3, hs3_sp, bv64_sub_add_add_112 e.state.sp 32 8 40 rfl]; exact hcw_off 40 (by decide))
  rw [← hs4] at hst4
  have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (4 * 4) := by
    rw [hst4.1, hs3_pc, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, bv64_add_ofNat]
  have hs4_sp : s4.sp = e.state.sp - 112#64 := hst4.2.2.2.1.trans hs3_sp
  have hs4_run : s4.status = .Running := hst4.2.2.1.trans hs3_run
  have hm4 := stp_save_pair_mem e h112 hsb 32 (by decide) (s3.readReg64 (.gpr 21#5)) (s3.readReg64 (.gpr 22#5)) (m := s3.mem)
  have hs4_mem_eq : s4.mem = (s3.mem.write64 (e.state.sp - 112#64 + 32#64) (s3.readReg64 (.gpr 21#5))).write64
      (e.state.sp - 112#64 + 32#64 + 8#64) (s3.readReg64 (.gpr 22#5)) := by rw [hst4.2.1, hs3_sp]
  have hs4_ns : ∀ q, ¬stack e q → s4.mem.read8 q = s3.mem.read8 q := fun q hq => hs4_mem_eq ▸ hm4.1 q hq
  have hs4_perm : ∀ q, s4.mem.perm q = s3.mem.perm q := fun q => hs4_mem_eq ▸ hm4.2.1 q
  have hs4_lazy : ∀ q, s3.mem.isLazyFree q = false → s4.mem.isLazyFree q = false := fun q hq => hs4_mem_eq ▸ hm4.2.2 q hq
  have hs4_load := hcode_not_stk s3.mem s4.mem hs4_ns hs4_perm hs4_lazy hs3_load
  -- Step 4: stp x23, x24, [sp, #48]
  obtain ⟨s5, hs5⟩ : ∃ s5, s5 = e.prog.evalInst iProStp3 s4 := ⟨_, rfl⟩
  have hcw4 : ∀ q, s4.mem.perm q = e.state.mem.perm q := fun q => (hs4_perm q).trans (hcw3 q)
  have hst5 := step_stp_sp_off e.prog s4 23#5 24#5 48#64
    (checkAddrSPAligned_sp_offset s4 e.state.sp 48#64 hs4_sp h112 hal)
    (by rw [canWrite_of_perm_eq hcw4, hs4_sp]; exact hcw_off 48 (by decide))
    (by rw [canWrite_of_perm_eq hcw4, hs4_sp, bv64_sub_add_add_112 e.state.sp 48 8 56 rfl]; exact hcw_off 56 (by decide))
  rw [← hs5] at hst5
  have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 (4 * 5) := by
    rw [hst5.1, hs4_pc, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, bv64_add_ofNat]
  have hs5_sp : s5.sp = e.state.sp - 112#64 := hst5.2.2.2.1.trans hs4_sp
  have hs5_run : s5.status = .Running := hst5.2.2.1.trans hs4_run
  have hm5 := stp_save_pair_mem e h112 hsb 48 (by decide) (s4.readReg64 (.gpr 23#5)) (s4.readReg64 (.gpr 24#5)) (m := s4.mem)
  have hs5_mem_eq : s5.mem = (s4.mem.write64 (e.state.sp - 112#64 + 48#64) (s4.readReg64 (.gpr 23#5))).write64
      (e.state.sp - 112#64 + 48#64 + 8#64) (s4.readReg64 (.gpr 24#5)) := by rw [hst5.2.1, hs4_sp]
  have hs5_ns : ∀ q, ¬stack e q → s5.mem.read8 q = s4.mem.read8 q := fun q hq => hs5_mem_eq ▸ hm5.1 q hq
  have hs5_perm : ∀ q, s5.mem.perm q = s4.mem.perm q := fun q => hs5_mem_eq ▸ hm5.2.1 q
  have hs5_lazy : ∀ q, s4.mem.isLazyFree q = false → s5.mem.isLazyFree q = false := fun q hq => hs5_mem_eq ▸ hm5.2.2 q hq
  have hs5_load := hcode_not_stk s4.mem s5.mem hs5_ns hs5_perm hs5_lazy hs4_load
  -- Step 5: stp x25, x26, [sp, #64]
  obtain ⟨s6, hs6⟩ : ∃ s6, s6 = e.prog.evalInst iProStp4 s5 := ⟨_, rfl⟩
  have hcw5 : ∀ q, s5.mem.perm q = e.state.mem.perm q := fun q => (hs5_perm q).trans (hcw4 q)
  have hst6 := step_stp_sp_off e.prog s5 25#5 26#5 64#64
    (checkAddrSPAligned_sp_offset s5 e.state.sp 64#64 hs5_sp h112 hal)
    (by rw [canWrite_of_perm_eq hcw5, hs5_sp]; exact hcw_off 64 (by decide))
    (by rw [canWrite_of_perm_eq hcw5, hs5_sp, bv64_sub_add_add_112 e.state.sp 64 8 72 rfl]; exact hcw_off 72 (by decide))
  rw [← hs6] at hst6
  have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 (4 * 6) := by
    rw [hst6.1, hs5_pc, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, bv64_add_ofNat]
  have hs6_sp : s6.sp = e.state.sp - 112#64 := hst6.2.2.2.1.trans hs5_sp
  have hs6_run : s6.status = .Running := hst6.2.2.1.trans hs5_run
  have hm6 := stp_save_pair_mem e h112 hsb 64 (by decide) (s5.readReg64 (.gpr 25#5)) (s5.readReg64 (.gpr 26#5)) (m := s5.mem)
  have hs6_mem_eq : s6.mem = (s5.mem.write64 (e.state.sp - 112#64 + 64#64) (s5.readReg64 (.gpr 25#5))).write64
      (e.state.sp - 112#64 + 64#64 + 8#64) (s5.readReg64 (.gpr 26#5)) := by rw [hst6.2.1, hs5_sp]
  have hs6_ns : ∀ q, ¬stack e q → s6.mem.read8 q = s5.mem.read8 q := fun q hq => hs6_mem_eq ▸ hm6.1 q hq
  have hs6_perm : ∀ q, s6.mem.perm q = s5.mem.perm q := fun q => hs6_mem_eq ▸ hm6.2.1 q
  have hs6_lazy : ∀ q, s5.mem.isLazyFree q = false → s6.mem.isLazyFree q = false := fun q hq => hs6_mem_eq ▸ hm6.2.2 q hq
  have hs6_load := hcode_not_stk s5.mem s6.mem hs6_ns hs6_perm hs6_lazy hs5_load
  -- Step 6: stp x27, x28, [sp, #80]
  obtain ⟨s7, hs7⟩ : ∃ s7, s7 = e.prog.evalInst iProStp5 s6 := ⟨_, rfl⟩
  have hcw6 : ∀ q, s6.mem.perm q = e.state.mem.perm q := fun q => (hs6_perm q).trans (hcw5 q)
  have hst7 := step_stp_sp_off e.prog s6 27#5 28#5 80#64
    (checkAddrSPAligned_sp_offset s6 e.state.sp 80#64 hs6_sp h112 hal)
    (by rw [canWrite_of_perm_eq hcw6, hs6_sp]; exact hcw_off 80 (by decide))
    (by rw [canWrite_of_perm_eq hcw6, hs6_sp, bv64_sub_add_add_112 e.state.sp 80 8 88 rfl]; exact hcw_off 88 (by decide))
  rw [← hs7] at hst7
  have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 (4 * 7) := by
    rw [hst7.1, hs6_pc, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, bv64_add_ofNat]
  have hs7_sp : s7.sp = e.state.sp - 112#64 := hst7.2.2.2.1.trans hs6_sp
  have hs7_run : s7.status = .Running := hst7.2.2.1.trans hs6_run
  have hm7 := stp_save_pair_mem e h112 hsb 80 (by decide) (s6.readReg64 (.gpr 27#5)) (s6.readReg64 (.gpr 28#5)) (m := s6.mem)
  have hs7_mem_eq : s7.mem = (s6.mem.write64 (e.state.sp - 112#64 + 80#64) (s6.readReg64 (.gpr 27#5))).write64
      (e.state.sp - 112#64 + 80#64 + 8#64) (s6.readReg64 (.gpr 28#5)) := by rw [hst7.2.1, hs6_sp]
  have hs7_ns : ∀ q, ¬stack e q → s7.mem.read8 q = s6.mem.read8 q := fun q hq => hs7_mem_eq ▸ hm7.1 q hq
  have hs7_perm : ∀ q, s7.mem.perm q = s6.mem.perm q := fun q => hs7_mem_eq ▸ hm7.2.1 q
  have hs7_lazy : ∀ q, s6.mem.isLazyFree q = false → s7.mem.isLazyFree q = false := fun q hq => hs7_mem_eq ▸ hm7.2.2 q hq
  have hs7_load := hcode_not_stk s6.mem s7.mem hs7_ns hs7_perm hs7_lazy hs6_load
  -- Steps 7..10: mov x19..x22, x0..x3
  obtain ⟨s8, hs8⟩ : ∃ s8, s8 = e.prog.evalInst (iMov 19#5 0#5) s7 := ⟨_, rfl⟩
  have hst8 := step_mov_reg e.prog s7 19#5 0#5 (by decide); rw [← hs8] at hst8
  obtain ⟨s9, hs9⟩ : ∃ s9, s9 = e.prog.evalInst (iMov 20#5 1#5) s8 := ⟨_, rfl⟩
  have hst9 := step_mov_reg e.prog s8 20#5 1#5 (by decide); rw [← hs9] at hst9
  obtain ⟨s10, hs10⟩ : ∃ s10, s10 = e.prog.evalInst (iMov 21#5 2#5) s9 := ⟨_, rfl⟩
  have hst10 := step_mov_reg e.prog s9 21#5 2#5 (by decide); rw [← hs10] at hst10
  obtain ⟨s11, hs11⟩ : ∃ s11, s11 = e.prog.evalInst (iMov 22#5 3#5) s10 := ⟨_, rfl⟩
  have hst11 := step_mov_reg e.prog s10 22#5 3#5 (by decide); rw [← hs11] at hst11
  have hs11_pc : s11.pc = e.base + BitVec.ofNat 64 (4 * 11) := by
    rw [hst11.1, hst10.1, hst9.1, hst8.1, hs7_pc,
      show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl,
      bv64_add_ofNat, bv64_add_ofNat, bv64_add_ofNat, bv64_add_ofNat]
  have hs11_mem : s11.mem = s7.mem := hst11.2.1.trans (hst10.2.1.trans (hst9.2.1.trans hst8.2.1))
  have hs11_sp : s11.sp = e.state.sp - 112#64 := hst11.2.2.2.1.trans (hst10.2.2.2.1.trans (hst9.2.2.2.1.trans (hst8.2.2.2.1.trans hs7_sp)))
  have hs11_run : s11.status = .Running := hst11.2.2.1.trans (hst10.2.2.1.trans (hst9.2.2.1.trans (hst8.2.2.1.trans hs7_run)))
  have hs11_ns : ∀ q, ¬stack e q → s11.mem.read8 q = m q := fun q hq => by
    rw [hs11_mem, hs7_ns q hq, hs6_ns q hq, hs5_ns q hq, hs4_ns q hq, hs3_ns q hq, hs2_mem, hs1_ns q hq, hadm.memory q]
  have hs11_perm : ∀ q, s11.mem.perm q = e.state.mem.perm q := fun q => by rw [hs11_mem]; exact (hs7_perm q).trans (hcw6 q)
  have hs11_lazy : ∀ q, e.state.mem.isLazyFree q = false → s11.mem.isLazyFree q = false := fun q hq => by
    rw [hs11_mem]; exact hs7_lazy q (hs6_lazy q (hs5_lazy q (hs4_lazy q (hs3_lazy q (hs2_mem ▸ hs1_lazy q hq)))))
  have hs11_x19 : s11.readReg64 (.gpr 19#5) = addr a.state := by
    rw [hst11.2.2.2.2.2.2 _ (by decide), hst10.2.2.2.2.2.2 _ (by decide), hst9.2.2.2.2.2.2 _ (by decide),
      hst8.2.2.2.2.2.1, hst7.2.2.2.2.2 _, hst6.2.2.2.2.2 _, hst5.2.2.2.2.2 _, hst4.2.2.2.2.2 _,
      hst3.2.2.2.2.2 _, hst2.2.2.2.2.2.2 _ (by decide), hst1.2.2.2.2.2 _, hx0_0]
  have hs11_x20 : s11.readReg64 (.gpr 20#5) = addr a.builderIndex := by
    rw [hst11.2.2.2.2.2.2 _ (by decide), hst10.2.2.2.2.2.2 _ (by decide), hst9.2.2.2.2.2.1,
      hst8.2.2.2.2.2.2 _ (by decide), hst7.2.2.2.2.2 _, hst6.2.2.2.2.2 _, hst5.2.2.2.2.2 _,
      hst4.2.2.2.2.2 _, hst3.2.2.2.2.2 _, hst2.2.2.2.2.2.2 _ (by decide), hst1.2.2.2.2.2 _, hx1_0]
  have hs11_x21 : s11.readReg64 (.gpr 21#5) = addr a.bidAmount := by
    rw [hst11.2.2.2.2.2.2 _ (by decide), hst10.2.2.2.2.2.1, hst9.2.2.2.2.2.2 _ (by decide),
      hst8.2.2.2.2.2.2 _ (by decide), hst7.2.2.2.2.2 _, hst6.2.2.2.2.2 _, hst5.2.2.2.2.2 _,
      hst4.2.2.2.2.2 _, hst3.2.2.2.2.2 _, hst2.2.2.2.2.2.2 _ (by decide), hst1.2.2.2.2.2 _, hx2_0]
  have hs11_x22 : s11.readReg64 (.gpr 22#5) = addr a.out := by
    rw [hst11.2.2.2.2.2.1, hst10.2.2.2.2.2.2 _ (by decide), hst9.2.2.2.2.2.2 _ (by decide),
      hst8.2.2.2.2.2.2 _ (by decide), hst7.2.2.2.2.2 _, hst6.2.2.2.2.2 _, hst5.2.2.2.2.2 _,
      hst4.2.2.2.2.2 _, hst3.2.2.2.2.2 _, hst2.2.2.2.2.2.2 _ (by decide), hst1.2.2.2.2.2 _, hx3_0]
  -- Step 11: str xzr, [x22]
  have hout_fit : Fits a.out 8 := hent.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hbi_fit : Fits a.builderIndex 8 := hent.2.2.2.2.2.2.2.2.2.1
  have hout_bidx : Apart a.out 8 a.builderIndex 8 := hent.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hcw11 : s11.mem.canWrite (addr a.out) 8 = true := by
    rw [canWrite_of_perm_eq hs11_perm]
    apply canWrite8_of_canWrite1; intro j hj
    exact (hadm.writePerm _ (within_of_add hout_fit hj)).2
  obtain ⟨s12, hs12⟩ : ∃ s12, s12 = e.prog.evalInst iStrZeroOut s11 := ⟨_, rfl⟩
  have hst12 := step_str_off e.prog s11 .xzr 22#5 0#64 (addr a.out) 0#64
    (by rw [hs11_x22, BitVec.add_zero]) rfl hcw11
  rw [← hs12] at hst12
  have hs12_pc : s12.pc = e.base + BitVec.ofNat 64 (4 * 12) := by
    rw [hst12.1, hs11_pc, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, bv64_add_ofNat]
  have hs12_sp : s12.sp = e.state.sp - 112#64 := hst12.2.2.2.1.trans hs11_sp
  have hs12_run : s12.status = .Running := hst12.2.2.1.trans hs11_run
  have hs12_perm : ∀ q, s12.mem.perm q = e.state.mem.perm q := fun q => by
    rw [hst12.2.1, perm_write64]; exact hs11_perm q
  have hs12_lazy : ∀ q, e.state.mem.isLazyFree q = false → s12.mem.isLazyFree q = false := fun q hq => by
    rw [hst12.2.1]; exact isLazyFree_write64_false _ _ _ _ (hs11_lazy q hq)
  have hs12_mem : s12.mem = s7.mem.write64 (addr a.out) 0#64 := by rw [hst12.2.1, hs11_mem]
  have hs12_load : e.prog.CodeLoaded s12.mem := by
    refine codeLoaded_of_mem_eq hs7_load (fun i hi => ?_) (fun q => by rw [hs12_mem, perm_write64]) (fun q hq => by rw [hs12_mem]; exact isLazyFree_write64_false _ _ _ _ hq)
    rw [hs12_mem]
    apply read8_write64_ne_of_forall; intro k hk heq
    apply hadm.dataApart (addr a.out + BitVec.ofNat 64 k) (within_of_add hout_fit hk)
    rw [← heq]; unfold image Within
    have hb : e.prog.base = e.base := by rw [hProg]; rfl
    have hlen : e.prog.code.length = 4 * (presetWords a.preset).size := by
      rw [hProg, ofWords_code_length, linkedWords_length]
    have hpl := hadm.placed; rw [htb] at hpl
    have hto : (e.base + BitVec.ofNat 64 i).toNat = e.base.toNat + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
        Nat.mod_eq_of_lt (by rw [hlen] at hi; omega)]
    rw [hb, hto, htb]; rw [hlen] at hi; omega
  -- Step 12: mov x0, x19
  obtain ⟨s13, hs13⟩ : ∃ s13, s13 = e.prog.evalInst (iMov 0#5 19#5) s12 := ⟨_, rfl⟩
  have hst13 := step_mov_reg e.prog s12 0#5 19#5 (by decide); rw [← hs13] at hst13
  have hs13_pc : s13.pc = e.base + BitVec.ofNat 64 (4 * 13) := by
    rw [hst13.1, hs12_pc, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, bv64_add_ofNat]
  have hs13_mem : s13.mem = s12.mem := hst13.2.1
  have hs13_sp : s13.sp = e.state.sp - 112#64 := hst13.2.2.2.1.trans hs12_sp
  have hs13_run : s13.status = .Running := hst13.2.2.1.trans hs12_run
  -- Step 13: ldr x1, [x20]
  have hcr13 : s13.mem.canRead (addr a.builderIndex) 8 = true := by
    rw [hs13_mem]
    apply canRead_of_perm_mono hs12_perm hs12_lazy
    apply canRead8_of_canRead1; intro j hj
    exact hadm.readPerm _ (Or.inr (Or.inr (Or.inr (Or.inl (within_of_add hbi_fit hj)))))
  have hs13_x20 : s13.readReg64 (.gpr 20#5) = addr a.builderIndex := by
    rw [hst13.2.2.2.2.2.2 _ (by decide), hst12.2.2.2.2.2 _, hs11_x20]
  obtain ⟨s14, hs14⟩ : ∃ s14, s14 = e.prog.evalInst iLdrBIdx s13 := ⟨_, rfl⟩
  have hst14 := step_ldr_off e.prog s13 1#5 20#5 (by decide) 0#64 (addr a.builderIndex)
    (by rw [hs13_x20, BitVec.add_zero]) hcr13
  rw [← hs14] at hst14
  have hs14_mem : s14.mem = s12.mem := hst14.2.1.trans hs13_mem
  have hs14_ns : ∀ q, ¬stack e q → ¬Within a.out 8 q → s14.mem.read8 q = m q := fun q hns hno => by
    rw [hs14_mem, hst12.2.1, read8_write64_outside _ a.out hout_fit 0#64 q hno, hs11_ns q hns]
  have hs14_out0 : ∀ j < 8, s14.mem.read8 (addr (a.out + j)) = 0#8 := fun j hj => by
    rw [hs14_mem, hst12.2.1, read8_write64_byte _ a.out hout_fit 0#64 j hj]; simp
  -- Saved slots helper: s14.mem.read64 slot = s7.mem.read64 slot (since str xzr, [x22] is outside stack)
  have hdisj_out : ∀ q, Within a.out 8 q → ¬stack e q := fun q hw hst => (hadm.stackApart q hst).2.2 hw
  have hs14_slot_eq : ∀ off, off ≤ 104 →
      s14.mem.read64 (e.state.sp - 112#64 + BitVec.ofNat 64 off) =
      s7.mem.read64 (e.state.sp - 112#64 + BitVec.ofNat 64 off) := fun off hoff => by
    rw [hs14_mem, hst12.2.1, hs11_mem]
    apply read64_write64_outside_stack_slot s7.mem e _ (fun j hj => by
      unfold stack; rw [hsb, bv64_sub112_add_j_off_toNat e.state.sp h112 off j hoff hj]; omega)
      a.out hout_fit hdisj_out 0#64
  -- Wait: use read64_write64_disjoint cleanly per slot!
  have hslot_later : ∀ (aOff bOff : Nat), aOff ≤ 104 → bOff ≤ 88 → (aOff + 8 ≤ bOff ∨ bOff + 16 ≤ aOff) →
      ∀ (mem : Arm64.Memory) (v1 v2 : BitVec 64),
        ((mem.write64 (e.state.sp - 112#64 + BitVec.ofNat 64 bOff) v1).write64
          (e.state.sp - 112#64 + BitVec.ofNat 64 bOff + 8#64) v2).read64
          (e.state.sp - 112#64 + BitVec.ofNat 64 aOff) =
        mem.read64 (e.state.sp - 112#64 + BitVec.ofNat 64 aOff) := fun aOff bOff ha hb hdisj mem v1 v2 => by
    have ha' := bv64_sub_add_eq e.state.sp 112 aOff (112 - aOff) (by omega)
    have hb1 := bv64_sub_add_eq e.state.sp 112 bOff (112 - bOff) (by omega)
    have hb2 := bv64_sub_add_add_eq e.state.sp 112 bOff 8 (112 - bOff - 8) (by omega)
    rw [ha', hb2, hb1]
    rw [read64_write64_disjoint _ _ _ v2 (bv64_sub_disj_slot e.state.sp h112 (112 - aOff) (112 - bOff - 8) (by omega) (by omega) (by omega))]
    exact read64_write64_disjoint _ _ _ v1 (bv64_sub_disj_slot e.state.sp h112 (112 - aOff) (112 - bOff) (by omega) (by omega) (by omega))
  -- Build walk 0..13
  have hw13 := fun (f : Arm64.State) (evs : List Event) (h : PreservingWalk e.prog e.mkEvent 0 s14 f evs) =>
    dwalk_flat_step_state hs13_run (by rw [hs13_pc, hs13_mem]; exact hfetch_k 13 (by decide) s12.mem iLdrBIdx hs12_load hdec13) rfl rfl hs14 h
  have hw12 := fun (f : Arm64.State) (evs : List Event) (h : PreservingWalk e.prog e.mkEvent 0 s14 f evs) =>
    dwalk_flat_step_state hs12_run (by rw [hs12_pc]; exact hfetch_k 12 (by decide) s12.mem (iMov 0#5 19#5) hs12_load hdec12) rfl rfl hs13 (hw13 f evs h)
  have hw11 := fun (f : Arm64.State) (evs : List Event) (h : PreservingWalk e.prog e.mkEvent 0 s14 f evs) =>
    dwalk_flat_step_state hs11_run (by rw [hs11_pc, hs11_mem]; exact hfetch_k 11 (by decide) s7.mem iStrZeroOut hs7_load hdec11) rfl rfl hs12 (hw12 f evs h)
  have hw10 := fun (f : Arm64.State) (evs : List Event) (h : PreservingWalk e.prog e.mkEvent 0 s14 f evs) =>
    dwalk_flat_step_state (hst10.2.2.1.trans (hst9.2.2.1.trans (hst8.2.2.1.trans hs7_run)))
      (by rw [hst10.1, hst9.1, hst8.1, hs7_pc, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, bv64_add_ofNat, bv64_add_ofNat, bv64_add_ofNat, hst10.2.1, hst9.2.1, hst8.2.1]
          exact hfetch_k 10 (by decide) s7.mem (iMov 22#5 3#5) hs7_load hdec10) rfl rfl hs11 (hw11 f evs h)
  have hw9 := fun (f : Arm64.State) (evs : List Event) (h : PreservingWalk e.prog e.mkEvent 0 s14 f evs) =>
    dwalk_flat_step_state (hst9.2.2.1.trans (hst8.2.2.1.trans hs7_run))
      (by rw [hst9.1, hst8.1, hs7_pc, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, bv64_add_ofNat, bv64_add_ofNat, hst9.2.1, hst8.2.1]
          exact hfetch_k 9 (by decide) s7.mem (iMov 21#5 2#5) hs7_load hdec9) rfl rfl hs10 (hw10 f evs h)
  have hw8 := fun (f : Arm64.State) (evs : List Event) (h : PreservingWalk e.prog e.mkEvent 0 s14 f evs) =>
    dwalk_flat_step_state (hst8.2.2.1.trans hs7_run)
      (by rw [hst8.1, hs7_pc, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, bv64_add_ofNat, hst8.2.1]; exact hfetch_k 8 (by decide) s7.mem (iMov 20#5 1#5) hs7_load hdec8) rfl rfl hs9 (hw9 f evs h)
  have hw7 := fun (f : Arm64.State) (evs : List Event) (h : PreservingWalk e.prog e.mkEvent 0 s14 f evs) =>
    dwalk_flat_step_state hs7_run (by rw [hs7_pc]; exact hfetch_k 7 (by decide) s7.mem (iMov 19#5 0#5) hs7_load hdec7) rfl rfl hs8 (hw8 f evs h)
  have hw6 := fun (f : Arm64.State) (evs : List Event) (h : PreservingWalk e.prog e.mkEvent 0 s14 f evs) =>
    dwalk_flat_step_state hs6_run (by rw [hs6_pc]; exact hfetch_k 6 (by decide) s6.mem iProStp5 hs6_load hdec6) rfl rfl hs7 (hw7 f evs h)
  have hw5 := fun (f : Arm64.State) (evs : List Event) (h : PreservingWalk e.prog e.mkEvent 0 s14 f evs) =>
    dwalk_flat_step_state hs5_run (by rw [hs5_pc]; exact hfetch_k 5 (by decide) s5.mem iProStp4 hs5_load hdec5) rfl rfl hs6 (hw6 f evs h)
  have hw4 := fun (f : Arm64.State) (evs : List Event) (h : PreservingWalk e.prog e.mkEvent 0 s14 f evs) =>
    dwalk_flat_step_state hs4_run (by rw [hs4_pc]; exact hfetch_k 4 (by decide) s4.mem iProStp3 hs4_load hdec4) rfl rfl hs5 (hw5 f evs h)
  have hw3 := fun (f : Arm64.State) (evs : List Event) (h : PreservingWalk e.prog e.mkEvent 0 s14 f evs) =>
    dwalk_flat_step_state hs3_run (by rw [hs3_pc]; exact hfetch_k 3 (by decide) s3.mem iProStp2 hs3_load hdec3) rfl rfl hs4 (hw4 f evs h)
  have hw2 := fun (f : Arm64.State) (evs : List Event) (h : PreservingWalk e.prog e.mkEvent 0 s14 f evs) =>
    dwalk_flat_step_state hs2_run (by rw [hs2_pc, hs2_mem]; exact hfetch_k 2 (by decide) s1.mem iProStp1 hs1_load hdec2) rfl rfl hs3 (hw3 f evs h)
  have hw1 := fun (f : Arm64.State) (evs : List Event) (h : PreservingWalk e.prog e.mkEvent 0 s14 f evs) =>
    dwalk_flat_step_state hs1_run (by rw [hs1_pc]; exact hfetch_k 1 (by decide) s1.mem iProMovFp hs1_load hdec1) rfl rfl hs2 (hw2 f evs h)
  have hw0 := fun (f : Arm64.State) (evs : List Event) (h : PreservingWalk e.prog e.mkEvent 0 s14 f evs) =>
    dwalk_flat_step_state hadm.running (by rw [hpc0]; exact hfetch_k 0 (by decide) e.state.mem iProStp0 hadm.loaded hdec0) rfl rfl hs1 (hw1 f evs h)
  refine ⟨⟨s14, [e.mkEvent iProStp0 e.state, e.mkEvent iProMovFp s1, e.mkEvent iProStp1 s2, e.mkEvent iProStp2 s3, e.mkEvent iProStp3 s4, e.mkEvent iProStp4 s5, e.mkEvent iProStp5 s6, e.mkEvent (iMov 19#5 0#5) s7, e.mkEvent (iMov 20#5 1#5) s8, e.mkEvent (iMov 21#5 2#5) s9, e.mkEvent (iMov 22#5 3#5) s10, e.mkEvent iStrZeroOut s11, e.mkEvent (iMov 0#5 19#5) s12, e.mkEvent iLdrBIdx s13], hw0, ?_, ?_, ?_, ?_, ?_, ?_, hs14_ns, hs14_out0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [hst14.1, hs13_pc, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, bv64_add_ofNat]
  · rw [hst14.2.2.2.1, hst13.2.2.2.1, hs12_sp]
  · rw [hst14.2.2.1, hst13.2.2.1, hs12_run]
  · intro q; rw [hs14_mem]; exact hs12_perm q
  · intro q hq; rw [hs14_mem]; exact hs12_lazy q hq
  · rw [hs14_mem]; exact hs12_load
  · rw [← BitVec.add_zero (e.state.sp - 112#64),
        show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl,
        hs14_slot_eq 0 (by decide), hs7_mem_eq, hslot_later 0 80 (by decide) (by decide) (by omega),
        hs6_mem_eq, hslot_later 0 64 (by decide) (by decide) (by omega),
        hs5_mem_eq, hslot_later 0 48 (by decide) (by decide) (by omega),
        hs4_mem_eq, hslot_later 0 32 (by decide) (by decide) (by omega),
        hs3_mem_eq, hslot_later 0 16 (by decide) (by decide) (by omega),
        hs2_mem, hst1.2.1]
    rw [show e.state.sp - 112#64 + BitVec.ofNat 64 0 = e.state.sp - 112#64 from BitVec.add_zero _,
        read64_write64_disjoint _ _ _ _ (bv64_sub_disj_slot e.state.sp h112 112 104 (by decide) (by decide) (by omega)),
        read64_write64_eq]
    rfl
  · rw [← bv64_sub_add_eq e.state.sp 112 8 104 rfl, hs14_slot_eq 8 (by decide), hs7_mem_eq,
        hslot_later 8 80 (by decide) (by decide) (by omega),
        hs6_mem_eq, hslot_later 8 64 (by decide) (by decide) (by omega),
        hs5_mem_eq, hslot_later 8 48 (by decide) (by decide) (by omega),
        hs4_mem_eq, hslot_later 8 32 (by decide) (by decide) (by omega),
        hs3_mem_eq, hslot_later 8 16 (by decide) (by decide) (by omega),
        hs2_mem, hst1.2.1]
    rw [bv64_sub_add_eq e.state.sp 112 8 104 rfl, read64_write64_eq]; rfl
  · rw [← bv64_sub_add_eq e.state.sp 112 16 96 rfl, hs14_slot_eq 16 (by decide), hs7_mem_eq,
        hslot_later 16 80 (by decide) (by decide) (by omega),
        hs6_mem_eq, hslot_later 16 64 (by decide) (by decide) (by omega),
        hs5_mem_eq, hslot_later 16 48 (by decide) (by decide) (by omega),
        hs4_mem_eq, hslot_later 16 32 (by decide) (by decide) (by omega),
        hs3_mem_eq, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl,
        read64_write64_disjoint _ _ _ _ (by
          rw [bv64_sub_add_add_eq e.state.sp 112 16 8 88 rfl, bv64_sub_add_eq e.state.sp 112 16 96 rfl]
          exact bv64_sub_disj_slot e.state.sp h112 96 88 (by decide) (by decide) (by omega)),
        read64_write64_eq, hst2.2.2.2.2.2.2 _ (by decide), hst1.2.2.2.2.2 _]; rfl
  · rw [← bv64_sub_add_eq e.state.sp 112 24 88 rfl, hs14_slot_eq 24 (by decide), hs7_mem_eq,
        hslot_later 24 80 (by decide) (by decide) (by omega),
        hs6_mem_eq, hslot_later 24 64 (by decide) (by decide) (by omega),
        hs5_mem_eq, hslot_later 24 48 (by decide) (by decide) (by omega),
        hs4_mem_eq, hslot_later 24 32 (by decide) (by decide) (by omega),
        hs3_mem_eq, bv64_sub_add_add_112 e.state.sp 16 8 24 rfl,
        read64_write64_eq, hst2.2.2.2.2.2.2 _ (by decide), hst1.2.2.2.2.2 _]; rfl
  · rw [← bv64_sub_add_eq e.state.sp 112 32 80 rfl, hs14_slot_eq 32 (by decide), hs7_mem_eq,
        hslot_later 32 80 (by decide) (by decide) (by omega),
        hs6_mem_eq, hslot_later 32 64 (by decide) (by decide) (by omega),
        hs5_mem_eq, hslot_later 32 48 (by decide) (by decide) (by omega),
        hs4_mem_eq, show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl,
        read64_write64_disjoint _ _ _ _ (by
          rw [bv64_sub_add_add_eq e.state.sp 112 32 8 72 rfl, bv64_sub_add_eq e.state.sp 112 32 80 rfl]
          exact bv64_sub_disj_slot e.state.sp h112 80 72 (by decide) (by decide) (by omega)),
        read64_write64_eq, hst3.2.2.2.2.2 _, hst2.2.2.2.2.2.2 _ (by decide), hst1.2.2.2.2.2 _]; rfl
  · rw [← bv64_sub_add_eq e.state.sp 112 40 72 rfl, hs14_slot_eq 40 (by decide), hs7_mem_eq,
        hslot_later 40 80 (by decide) (by decide) (by omega),
        hs6_mem_eq, hslot_later 40 64 (by decide) (by decide) (by omega),
        hs5_mem_eq, hslot_later 40 48 (by decide) (by decide) (by omega),
        hs4_mem_eq, bv64_sub_add_add_112 e.state.sp 32 8 40 rfl,
        read64_write64_eq, hst3.2.2.2.2.2 _, hst2.2.2.2.2.2.2 _ (by decide), hst1.2.2.2.2.2 _]; rfl
  · rw [← bv64_sub_add_eq e.state.sp 112 48 64 rfl, hs14_slot_eq 48 (by decide), hs7_mem_eq,
        hslot_later 48 80 (by decide) (by decide) (by omega),
        hs6_mem_eq, hslot_later 48 64 (by decide) (by decide) (by omega),
        hs5_mem_eq, show (48#64 : BitVec 64) = BitVec.ofNat 64 48 from rfl,
        read64_write64_disjoint _ _ _ _ (by
          rw [bv64_sub_add_add_eq e.state.sp 112 48 8 56 rfl, bv64_sub_add_eq e.state.sp 112 48 64 rfl]
          exact bv64_sub_disj_slot e.state.sp h112 64 56 (by decide) (by decide) (by omega)),
        read64_write64_eq, hst4.2.2.2.2.2 _, hst3.2.2.2.2.2 _, hst2.2.2.2.2.2.2 _ (by decide), hst1.2.2.2.2.2 _]; rfl
  · rw [← bv64_sub_add_eq e.state.sp 112 56 56 rfl, hs14_slot_eq 56 (by decide), hs7_mem_eq,
        hslot_later 56 80 (by decide) (by decide) (by omega),
        hs6_mem_eq, hslot_later 56 64 (by decide) (by decide) (by omega),
        hs5_mem_eq, bv64_sub_add_add_112 e.state.sp 48 8 56 rfl,
        read64_write64_eq, hst4.2.2.2.2.2 _, hst3.2.2.2.2.2 _, hst2.2.2.2.2.2.2 _ (by decide), hst1.2.2.2.2.2 _]; rfl
  · rw [← bv64_sub_add_eq e.state.sp 112 64 48 rfl, hs14_slot_eq 64 (by decide), hs7_mem_eq,
        hslot_later 64 80 (by decide) (by decide) (by omega),
        hs6_mem_eq, show (64#64 : BitVec 64) = BitVec.ofNat 64 64 from rfl,
        read64_write64_disjoint _ _ _ _ (by
          rw [bv64_sub_add_add_eq e.state.sp 112 64 8 40 rfl, bv64_sub_add_eq e.state.sp 112 64 48 rfl]
          exact bv64_sub_disj_slot e.state.sp h112 48 40 (by decide) (by decide) (by omega)),
        read64_write64_eq, hst5.2.2.2.2.2 _, hst4.2.2.2.2.2 _, hst3.2.2.2.2.2 _, hst2.2.2.2.2.2.2 _ (by decide), hst1.2.2.2.2.2 _]; rfl
  · rw [← bv64_sub_add_eq e.state.sp 112 72 40 rfl, hs14_slot_eq 72 (by decide), hs7_mem_eq,
        hslot_later 72 80 (by decide) (by decide) (by omega),
        hs6_mem_eq, bv64_sub_add_add_112 e.state.sp 64 8 72 rfl,
        read64_write64_eq, hst5.2.2.2.2.2 _, hst4.2.2.2.2.2 _, hst3.2.2.2.2.2 _, hst2.2.2.2.2.2.2 _ (by decide), hst1.2.2.2.2.2 _]; rfl
  · rw [← bv64_sub_add_eq e.state.sp 112 80 32 rfl, hs14_slot_eq 80 (by decide), hs7_mem_eq,
        show (80#64 : BitVec 64) = BitVec.ofNat 64 80 from rfl,
        read64_write64_disjoint _ _ _ _ (by
          rw [bv64_sub_add_add_eq e.state.sp 112 80 8 24 rfl, bv64_sub_add_eq e.state.sp 112 80 32 rfl]
          exact bv64_sub_disj_slot e.state.sp h112 32 24 (by decide) (by decide) (by omega)),
        read64_write64_eq, hst6.2.2.2.2.2 _, hst5.2.2.2.2.2 _, hst4.2.2.2.2.2 _, hst3.2.2.2.2.2 _,
        hst2.2.2.2.2.2.2 _ (by decide), hst1.2.2.2.2.2 _]; rfl
  · rw [← bv64_sub_add_eq e.state.sp 112 88 24 rfl, hs14_slot_eq 88 (by decide), hs7_mem_eq,
        bv64_sub_add_add_112 e.state.sp 80 8 88 rfl,
        read64_write64_eq, hst6.2.2.2.2.2 _, hst5.2.2.2.2.2 _, hst4.2.2.2.2.2 _, hst3.2.2.2.2.2 _,
        hst2.2.2.2.2.2.2 _ (by decide), hst1.2.2.2.2.2 _]; rfl
  · rw [hst14.2.2.2.2.2.2 _ (by decide), hst13.2.2.2.2.2.1, hst12.2.2.2.2.2 _, hs11_x19]
  · rw [hst14.2.2.2.2.2.1, hs13_mem, hst12.2.1, read64_write64_disjoint _ _ _ _ (fun j hj k hk heq => by
        have h1 := within_of_add hbi_fit hj
        have h2 := within_of_add hout_fit hk
        rw [heq] at h1
        unfold Apart at hout_bidx; unfold Within at h1 h2; omega)]
    dsimp only [builderIndexVal]
    exact read64_eq_of_within_agree s11.mem m a.builderIndex hbi_fit fun j hj => by
      apply hs11_ns
      intro hst
      apply (hadm.stackApart _ hst).2.1
      exact Or.inr (Or.inr (Or.inr (Or.inl (by
        rw [← addr_add_nat _ j (by unfold Fits at hbi_fit; omega)]
        exact within_of_add hbi_fit hj))))
  · rw [hst14.2.2.2.2.2.2 _ (by decide), hst13.2.2.2.2.2.2 _ (by decide), hst12.2.2.2.2.2 _, hs11_x19]
  · rw [hst14.2.2.2.2.2.2 _ (by decide), hst13.2.2.2.2.2.2 _ (by decide), hst12.2.2.2.2.2 _, hs11_x20]
  · rw [hst14.2.2.2.2.2.2 _ (by decide), hst13.2.2.2.2.2.2 _ (by decide), hst12.2.2.2.2.2 _, hs11_x21]
  · rw [hst14.2.2.2.2.2.2 _ (by decide), hst13.2.2.2.2.2.2 _ (by decide), hst12.2.2.2.2.2 _, hs11_x22]
  · dsimp only [argReg]
    rw [hst14.2.2.2.2.2.2 _ (by decide), hst13.2.2.2.2.2.2 _ (by decide), hst12.2.2.2.2.2 _,
        hst11.2.2.2.2.2.2 _ (by decide), hst10.2.2.2.2.2.2 _ (by decide), hst9.2.2.2.2.2.2 _ (by decide),
        hst8.2.2.2.2.2.2 _ (by decide), hst7.2.2.2.2.2 _, hst6.2.2.2.2.2 _, hst5.2.2.2.2.2 _,
        hst4.2.2.2.2.2 _, hst3.2.2.2.2.2 _, hst2.2.2.2.2.2.2 _ (by decide), hst1.2.2.2.2.2 _]
  · rfl
  · rw [hmk]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, mkEvent, dataAccesses_stp_pre112,
      iProStp1, iProStp2, iProStp3, iProStp4, iProStp5, dataAccesses_stp_off,
      iStrZeroOut, dataAccesses_str_gpr_off _ 22#5 (by decide),
      iLdrBIdx, dataAccesses_ldr_gpr_off 1#5 20#5 (by decide),
      hs1_sp, hs2_sp, hs3_sp, hs4_sp, hs5_sp, hs6_sp, hs11_x22, hs13_x20, BitVec.add_zero]
    simp only [dataAccesses, List.nil_append, List.cons_append]
    rw [bv64_sub_add_add_eq e.state.sp 112 16 8 88 rfl, bv64_sub_add_eq e.state.sp 112 16 96 rfl,
        bv64_sub_add_add_eq e.state.sp 112 32 8 72 rfl, bv64_sub_add_eq e.state.sp 112 32 80 rfl,
        bv64_sub_add_add_eq e.state.sp 112 48 8 56 rfl, bv64_sub_add_eq e.state.sp 112 48 64 rfl,
        bv64_sub_add_add_eq e.state.sp 112 64 8 40 rfl, bv64_sub_add_eq e.state.sp 112 64 48 rfl,
        bv64_sub_add_add_eq e.state.sp 112 80 8 24 rfl, bv64_sub_add_eq e.state.sp 112 80 32 rfl]
  · intro ev hev; simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨by rw [hmk]; rfl, by rw [hmk]; dsimp only [mkEvent]; rw [BitVec.sub_self]; decide⟩
    · exact ⟨by rw [hmk]; rfl, by rw [hmk]; dsimp only [mkEvent]; rw [hs1_sp]; exact bv64_sub_sub112_toNat e.state.sp⟩
    · exact ⟨by rw [hmk]; rfl, by rw [hmk]; dsimp only [mkEvent]; rw [hs2_sp]; exact bv64_sub_sub112_toNat e.state.sp⟩
    · exact ⟨by rw [hmk]; rfl, by rw [hmk]; dsimp only [mkEvent]; rw [hs3_sp]; exact bv64_sub_sub112_toNat e.state.sp⟩
    · exact ⟨by rw [hmk]; rfl, by rw [hmk]; dsimp only [mkEvent]; rw [hs4_sp]; exact bv64_sub_sub112_toNat e.state.sp⟩
    · exact ⟨by rw [hmk]; rfl, by rw [hmk]; dsimp only [mkEvent]; rw [hs5_sp]; exact bv64_sub_sub112_toNat e.state.sp⟩
    · exact ⟨by rw [hmk]; rfl, by rw [hmk]; dsimp only [mkEvent]; rw [hs6_sp]; exact bv64_sub_sub112_toNat e.state.sp⟩
    · exact ⟨by rw [hmk]; rfl, by rw [hmk]; dsimp only [mkEvent]; rw [hs7_sp]; exact bv64_sub_sub112_toNat e.state.sp⟩
    · exact ⟨by rw [hmk]; rfl, by rw [hmk]; dsimp only [mkEvent]; rw [hst8.2.2.2.1, hs7_sp]; exact bv64_sub_sub112_toNat e.state.sp⟩
    · exact ⟨by rw [hmk]; rfl, by rw [hmk]; dsimp only [mkEvent]; rw [hst9.2.2.2.1, hst8.2.2.2.1, hs7_sp]; exact bv64_sub_sub112_toNat e.state.sp⟩
    · exact ⟨by rw [hmk]; rfl, by rw [hmk]; dsimp only [mkEvent]; rw [hst10.2.2.2.1, hst9.2.2.2.1, hst8.2.2.2.1, hs7_sp]; exact bv64_sub_sub112_toNat e.state.sp⟩
    · exact ⟨by rw [hmk]; rfl, by rw [hmk]; dsimp only [mkEvent]; rw [hs11_sp]; exact bv64_sub_sub112_toNat e.state.sp⟩
    · exact ⟨by rw [hmk]; rfl, by rw [hmk]; dsimp only [mkEvent]; rw [hs12_sp]; exact bv64_sub_sub112_toNat e.state.sp⟩
    · exact ⟨by rw [hmk]; rfl, by rw [hmk]; dsimp only [mkEvent]; rw [hs13_sp]; exact bv64_sub_sub112_toNat e.state.sp⟩
  · simp only [List.map_cons, List.map_nil, hmk, mkEvent, wordPCs, hpc0,
      hs1_pc, hs2_pc, hs3_pc, hs4_pc, hs5_pc, hs6_pc, hs7_pc, hst8.1, hst9.1, hst10.1,
      hs11_pc, hs12_pc, hs13_pc]
    simp only [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, bv64_add_ofNat]
  · intro k low high
    rcases (by omega : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7)
      with rfl | rfl | rfl | rfl | rfl <;> simp only [argReg] <;>
      rw [hst14.2.2.2.2.2.2 _ (by decide), hst13.2.2.2.2.2.2 _ (by decide), hst12.2.2.2.2.2 _,
        hst11.2.2.2.2.2.2 _ (by decide), hst10.2.2.2.2.2.2 _ (by decide),
        hst9.2.2.2.2.2.2 _ (by decide), hst8.2.2.2.2.2.2 _ (by decide),
        hst7.2.2.2.2.2 _, hst6.2.2.2.2.2 _, hst5.2.2.2.2.2 _, hst4.2.2.2.2.2 _,
        hst3.2.2.2.2.2 _, hst2.2.2.2.2.2.2 _ (by decide), hst1.2.2.2.2.2 _]

/-! ### Additional Helpers for Call, Lookup, Compute & Composition -/

private theorem caller_fetchAt_eq_preset {e : Contract.Env} {p q : Preset} {cBase : BitVec 64}
    (hp : p = q)
    (hProg : e.prog = Arm64.Program.ofWords e.base (linkedWords p e.base cBase))
    (idx : Nat) (hidx : idx < (presetWords q).size) (hne : idx ≠ callWordIdx q) (m : Arm64.Memory)
    (hload : e.prog.CodeLoaded m) (ins : Arm64.Instr)
    (hdec : decode ((presetWords q)[idx]'hidx) = some ins) :
    e.prog.fetchMem m (e.base + BitVec.ofNat 64 (4 * idx)) = some ins := by
  subst hp
  exact caller_fetchAt_ne hProg ⟨idx, hidx⟩ hne m hload ins hdec

private theorem addr_add_uncond (x y : Nat) :
    addr x + BitVec.ofNat 64 y = addr (x + y) := by
  apply BitVec.eq_of_toNat_eq
  simp [addr, BitVec.toNat_add, BitVec.toNat_ofNat]

private theorem caller_fetchCall {e : Contract.Env} {p : Preset} {cBase : BitVec 64}
    (hProg : e.prog = Arm64.Program.ofWords e.base (linkedWords p e.base cBase))
    {m : Arm64.Memory} (hload : e.prog.CodeLoaded m) :
    e.prog.fetchMem m (e.base + BitVec.ofNat 64 (4 * callWordIdx p)) =
      some (.bl ((callImm (e.base + BitVec.ofNat 64 (4 * callWordIdx p)) cBase).signExtend 64 <<< 2)) := by
  have hidx' : callWordIdx p < (linkedArr p e.base cBase).size := by
    rw [linkedArr_size]; cases p <;> decide
  have h1 := fetch_word_at e.base (linkedArr p e.base cBase) m (by
    change (Arm64.Program.ofWords e.base (linkedWords p e.base cBase)).CodeLoaded m
    exact hProg ▸ hload) ⟨callWordIdx p, hidx'⟩
  have hprog_eq : e.prog = Arm64.Program.ofWords e.base (linkedArr p e.base cBase).toList := hProg
  rw [hprog_eq, h1, linkedArr_getElem_call]
  exact decode_blWord _

private theorem dataAccesses_ldr_gpr_reg (rt rn rm : BitVec 5) (_hrn : rn ≠ 31#5) (_hrm : rm ≠ 31#5)
    (s : Arm64.State) :
    dataAccesses (.ldr .W64 .X64 false (.gpr rt) (.RegOffset (.gpr rn) (.gpr rm) .UXTX 0)) s =
      [⟨false, s.readReg64 (.gpr rn) + s.readReg64 (.gpr rm), 8⟩] := by
  simp [dataAccesses, evalAddrMode, extendVal, MemWidth.bytes]

private theorem dataAccesses_ldr_sp (rt : BitVec 5) (off : BitVec 64) (s : Arm64.State) :
    dataAccesses (.ldr .W64 .X64 false (.gpr rt) (.Offset .sp off)) s =
      [⟨false, s.sp + off, 8⟩] := rfl

private theorem apart_of_disjoint_aligned8 {a b k : Nat}
    (ha : Fits a 8) (_hb : Fits b k) (ha8 : a % 8 = 0) (hb8 : b % 8 = 0)
    (hdisj : ∀ p, Within a 8 p → ¬Within b k p) : Apart a 8 b k := by
  by_cases h1 : a + 8 ≤ b
  · exact Or.inl h1
  · by_cases h2 : b + k ≤ a
    · exact Or.inr h2
    · exfalso
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · omega
      · have hp1 : a ≤ max a b ∧ max a b < a + 8 := by omega
        have hp2 : b ≤ max a b ∧ max a b < b + k := by omega
        have hlt : max a b < 2 ^ 64 := by unfold Fits at ha; omega
        have htoNat : (addr (max a b)).toNat = max a b := by
          simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
        exact hdisj (addr (max a b)) (by unfold Within; rw [htoNat]; exact hp1)
          (by unfold Within; rw [htoNat]; exact hp2)

private theorem twoPhaseOutcome_out_irrel
    (m : Lantern.Reference.Memory) (a : Args) (o1 o2 : Nat) :
    GetPendingBalanceToWithdrawForBuilder.twoPhaseOutcome m (toCalleeArgs a o1) =
      GetPendingBalanceToWithdrawForBuilder.twoPhaseOutcome m (toCalleeArgs a o2) := by
  have hw : ∀ rem idx acc,
      GetPendingBalanceToWithdrawForBuilder.withdrawalsLoopOutcome m (toCalleeArgs a o1) acc idx rem =
      GetPendingBalanceToWithdrawForBuilder.withdrawalsLoopOutcome m (toCalleeArgs a o2) acc idx rem := by
    intro rem
    induction rem with
    | zero => intro idx acc; rfl
    | succ rem ih =>
      intro idx acc
      simp only [GetPendingBalanceToWithdrawForBuilder.withdrawalsLoopOutcome]
      have hbi : GetPendingBalanceToWithdrawForBuilder.builderIndexVal m (toCalleeArgs a o1) =
          GetPendingBalanceToWithdrawForBuilder.builderIndexVal m (toCalleeArgs a o2) := rfl
      have hwi : GetPendingBalanceToWithdrawForBuilder.withdrawalBuilderIndex m (toCalleeArgs a o1) idx =
          GetPendingBalanceToWithdrawForBuilder.withdrawalBuilderIndex m (toCalleeArgs a o2) idx := rfl
      have hwa : GetPendingBalanceToWithdrawForBuilder.withdrawalAmount m (toCalleeArgs a o1) idx =
          GetPendingBalanceToWithdrawForBuilder.withdrawalAmount m (toCalleeArgs a o2) idx := rfl
      rw [hbi, hwi, hwa]
      split
      · split
        · exact ih _ _
        · rfl
      · exact ih _ _
  have hp : ∀ rem idx acc,
      GetPendingBalanceToWithdrawForBuilder.paymentsLoopOutcome m (toCalleeArgs a o1) acc idx rem =
      GetPendingBalanceToWithdrawForBuilder.paymentsLoopOutcome m (toCalleeArgs a o2) acc idx rem := by
    intro rem
    induction rem with
    | zero => intro idx acc; rfl
    | succ rem ih =>
      intro idx acc
      simp only [GetPendingBalanceToWithdrawForBuilder.paymentsLoopOutcome]
      have hbi : GetPendingBalanceToWithdrawForBuilder.builderIndexVal m (toCalleeArgs a o1) =
          GetPendingBalanceToWithdrawForBuilder.builderIndexVal m (toCalleeArgs a o2) := rfl
      have hpi : GetPendingBalanceToWithdrawForBuilder.paymentBuilderIndex m (toCalleeArgs a o1) idx =
          GetPendingBalanceToWithdrawForBuilder.paymentBuilderIndex m (toCalleeArgs a o2) idx := rfl
      have hpa : GetPendingBalanceToWithdrawForBuilder.paymentAmount m (toCalleeArgs a o1) idx =
          GetPendingBalanceToWithdrawForBuilder.paymentAmount m (toCalleeArgs a o2) idx := rfl
      rw [hbi, hpi, hpa]
      split
      · split
        · exact ih _ _
        · rfl
      · exact ih _ _
  simp only [GetPendingBalanceToWithdrawForBuilder.twoPhaseOutcome]
  have hpc : GetPendingBalanceToWithdrawForBuilder.partCount m (toCalleeArgs a o1) =
      GetPendingBalanceToWithdrawForBuilder.partCount m (toCalleeArgs a o2) := rfl
  rw [hpc, hw]
  cases GetPendingBalanceToWithdrawForBuilder.withdrawalsLoopOutcome m (toCalleeArgs a o2) 0 0
      (GetPendingBalanceToWithdrawForBuilder.partCount m (toCalleeArgs a o2)) with
  | none => rfl
  | some acc => exact hp _ _ _

private theorem twoPhaseOutcome_eq_of_agree
    {m1 m2 : Lantern.Reference.Memory} {cArgs : GetPendingBalanceToWithdrawForBuilder.Args}
    (hent : GetPendingBalanceToWithdrawForBuilder.entry m1 cArgs)
    (hagree : ∀ p, GetPendingBalanceToWithdrawForBuilder.readable m1 cArgs p → m1 p = m2 p) :
    GetPendingBalanceToWithdrawForBuilder.twoPhaseOutcome m1 cArgs =
      GetPendingBalanceToWithdrawForBuilder.twoPhaseOutcome m2 cArgs := by
  obtain ⟨hbi, _hpo, hpc, hwitems, hpitems⟩ :=
    CalleeTrace.pub_readable_eq hent (fun p hp _ => hagree p hp)
  have hw : ∀ rem idx acc, idx + rem ≤ GetPendingBalanceToWithdrawForBuilder.partCount m1 cArgs →
      GetPendingBalanceToWithdrawForBuilder.withdrawalsLoopOutcome m1 cArgs acc idx rem =
      GetPendingBalanceToWithdrawForBuilder.withdrawalsLoopOutcome m2 cArgs acc idx rem := by
    intro rem
    induction rem with
    | zero => intro idx acc _; rfl
    | succ rem ih =>
      intro idx acc hle
      simp only [GetPendingBalanceToWithdrawForBuilder.withdrawalsLoopOutcome]
      have hitem := hwitems idx (by omega)
      rw [hbi, hitem.1, hitem.2]
      split
      · split
        · exact ih _ _ (by omega)
        · rfl
      · exact ih _ _ (by omega)
  have hp : ∀ rem idx acc, idx + rem ≤ GetPendingBalanceToWithdrawForBuilder.paymentsCount cArgs.preset →
      GetPendingBalanceToWithdrawForBuilder.paymentsLoopOutcome m1 cArgs acc idx rem =
      GetPendingBalanceToWithdrawForBuilder.paymentsLoopOutcome m2 cArgs acc idx rem := by
    intro rem
    induction rem with
    | zero => intro idx acc _; rfl
    | succ rem ih =>
      intro idx acc hle
      simp only [GetPendingBalanceToWithdrawForBuilder.paymentsLoopOutcome]
      have hitem := hpitems idx (by omega)
      rw [hbi, hitem.1, hitem.2]
      split
      · split
        · exact ih _ _ (by omega)
        · rfl
      · exact ih _ _ (by omega)
  simp only [GetPendingBalanceToWithdrawForBuilder.twoPhaseOutcome]
  rw [← hpc, hw _ 0 0 (by omega)]
  cases GetPendingBalanceToWithdrawForBuilder.withdrawalsLoopOutcome m2 cArgs 0 0
      (GetPendingBalanceToWithdrawForBuilder.partCount m1 cArgs) with
  | none => rfl
  | some acc => exact hp _ 0 acc (by omega)

private theorem buildersOffset_lt_min (p : Preset) :
    buildersOffset p + 8 ≤ beaconStateMinBytes p ∧ buildersCountOffset p + 8 ≤ beaconStateMinBytes p := by
  cases p <;> decide

private theorem addr_add_buildersOffset (p : Preset) (st : Nat) (hst : Fits st (beaconStateMinBytes p)) :
    addr st + BitVec.ofNat 64 (buildersOffset p) = addr (st + buildersOffset p) ∧
    addr st + BitVec.ofNat 64 (buildersCountOffset p) = addr (st + buildersCountOffset p) := by
  have ⟨hlt1, hlt2⟩ := buildersOffset_lt_min p
  unfold Fits at hst
  exact ⟨addr_add_nat _ _ (by omega), addr_add_nat _ _ (by omega)⟩

private theorem buildersPartOffset_lt (m : Lantern.Reference.Memory) (a : Args) :
    buildersPartOffset m a < 2 ^ 64 ∧ buildersCount m a < 2 ^ 64 ∧
    builderIndexVal m a < 2 ^ 64 ∧ bidAmountVal m a < 2 ^ 64 :=
  ⟨u64At_lt m _, u64At_lt m _, u64At_lt m _, u64At_lt m _⟩

private theorem dataBytes_append (e : Contract.Env) (write : Bool) (evs1 evs2 : List Event) :
    dataBytes e write (evs1 ++ evs2) = dataBytes e write evs1 ++ dataBytes e write evs2 := by
  simp [dataBytes, List.flatMap_append, List.filter_append]

private theorem dataBytes_cons_nonmem (e : Contract.Env) (write : Bool) (ev : Event)
    (evs : List Event) (hacc : ev.accesses = []) :
    dataBytes e write (ev :: evs) = dataBytes e write evs := by
  simp [dataBytes, hacc]

private theorem dataBytes_append_stack (e : Contract.Env) (write : Bool)
    (evs1 evs2 : List Event)
    (hstk : ∀ ev ∈ evs2, ∀ acc ∈ ev.accesses, ∀ q ∈ acc.addresses, stack e q) :
    dataBytes e write (evs1 ++ evs2) = dataBytes e write evs1 := by
  rw [dataBytes_append]
  suffices h : dataBytes e write evs2 = [] by rw [h, List.append_nil]
  unfold dataBytes
  rw [List.filter_eq_nil_iff]
  intro q hq
  simp only [List.mem_flatMap, List.mem_filter] at hq
  rcases hq with ⟨acc, ⟨⟨ev, hev, hacc⟩, _⟩, hq⟩
  simp [hstk ev hev acc hacc q hq]

private theorem calls_append (e : Contract.Env) (evs1 evs2 : List Event) :
    calls e (evs1 ++ evs2) = calls e evs1 ++ calls e evs2 := by
  simp [calls, List.filterMap_append]

private theorem calls_eq_nil (e : Contract.Env) (evs : List Event)
    (hn : ∀ ev ∈ evs, ev.target = none) :
    calls e evs = [] := by
  induction evs with
  | nil => rfl
  | cons ev tl ih =>
    simp only [calls, List.filterMap_cons]
    have h1 := hn ev (List.mem_cons_self ..)
    rw [h1]
    exact ih (fun x hx => hn x (List.mem_cons_of_mem _ hx))

private theorem dataBytes_of_accesses_eq (e : Contract.Env) (write : Bool) (evs : List Event)
    (das : List DataAccess) (h : evs.flatMap Event.accesses = das) :
    dataBytes e write evs =
      (((das.filter fun a => a.write == write).flatMap DataAccess.addresses).filter
        fun p => !decide (stack e p) && !decide (image e p)) := by
  simp [dataBytes, h]

private def filterDataBytes (e : Contract.Env) (write : Bool) (das : List DataAccess) :
    List Lantern.Reference.Address :=
  ((das.filter fun a => a.write == write).flatMap DataAccess.addresses).filter
    fun p => !decide (stack e p) && !decide (image e p)

/-! ### Lookup Builders Array (`14..21` / `32..39` mainnet; `14..17` / `28..31` minimal) -/

private def lookupAccesses (_m : Lantern.Reference.Memory) (a : Args) : List DataAccess :=
  [⟨false, addr (a.state + buildersOffset a.preset), 8⟩,
   ⟨false, addr (a.state + buildersCountOffset a.preset), 8⟩]

private def lookupSteps (p : Preset) : Nat :=
  match p with | .mainnet => 8 | .minimal => 4

private def lookupPCs (base : BitVec 64) (p : Preset) (start : Nat) : List (BitVec 64) :=
  wordPCs base (([0, 1, 2, 3] ++ if p = Preset.mainnet then [4, 5, 6, 7] else []).map (start + ·))

private structure LookupOut (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (s0 sEnd : Arm64.State) (evs : List Event) (startIdx endIdx : Nat) : Prop where
  hwalk : ∀ f evsTail, PreservingWalk e.prog e.mkEvent 0 sEnd f evsTail →
    PreservingWalk e.prog e.mkEvent 0 s0 f (evs ++ evsTail)
  hpc : sEnd.pc = e.base + BitVec.ofNat 64 (4 * endIdx)
  hsp : sEnd.sp = s0.sp
  hmem : sEnd.mem = s0.mem
  hrun : sEnd.status = s0.status
  hc : sEnd.pstate.c = decide (buildersCount m a ≤ builderIndexVal m a)
  hx0 : sEnd.readReg64 (.gpr 0#5) = addr a.state
  hx1 : sEnd.readReg64 (.gpr 1#5) = BitVec.ofNat 64 (builderIndexVal m a)
  hx9 : sEnd.readReg64 (.gpr 9#5) = addr (a.state + buildersPartOffset m a)
  hx10 : sEnd.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (buildersCount m a)
  hx18 : sEnd.readReg64 (argReg 18) = s0.readReg64 (argReg 18)
  hx19 : sEnd.readReg64 (.gpr 19#5) = s0.readReg64 (.gpr 19#5)
  hx20 : sEnd.readReg64 (.gpr 20#5) = s0.readReg64 (.gpr 20#5)
  hx21 : sEnd.readReg64 (.gpr 21#5) = s0.readReg64 (.gpr 21#5)
  hx22 : sEnd.readReg64 (.gpr 22#5) = s0.readReg64 (.gpr 22#5)
  hlen : evs.length = lookupSteps a.preset
  hacc : evs.flatMap Event.accesses = lookupAccesses m a
  hnocall : ∀ ev ∈ evs, ev.target = none ∧ ev.low = s0.sp
  pcs : evs.map Event.pc = lookupPCs e.base a.preset startIdx
  extraArgs : ExtraArgRegs s0 sEnd

private theorem lookup_builders_run (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (s0 : Arm64.State) (startIdx : Nat) (cBase : BitVec 64)
    (hProg : e.prog = Arm64.Program.ofWords e.base (linkedWords a.preset e.base cBase))
    (hmk : e.mkEvent = mkEvent)
    (hload : e.prog.CodeLoaded s0.mem)
    (hrun : s0.status = .Running)
    (hpc : s0.pc = e.base + BitVec.ofNat 64 (4 * startIdx))
    (hstart : (a.preset = .mainnet ∧ (startIdx = 14 ∨ startIdx = 32)) ∨
              (a.preset = .minimal ∧ (startIdx = 14 ∨ startIdx = 28)))
    (hx0 : s0.readReg64 (.gpr 0#5) = addr a.state)
    (hx1 : s0.readReg64 (.gpr 1#5) = BitVec.ofNat 64 (builderIndexVal m a))
    (hent : spec.entry m a)
    (hagree_st : ∀ q, Within a.state (beaconStateMinBytes a.preset) q → s0.mem.read8 q = m q)
    (hcan_off : s0.mem.canRead (addr (a.state + buildersOffset a.preset)) 8 = true)
    (hcan_cnt : s0.mem.canRead (addr (a.state + buildersCountOffset a.preset)) 8 = true) :
    ∃ sEnd evs, LookupOut e m a s0 sEnd evs startIdx (startIdx + lookupSteps a.preset) := by
  have hsfit := hent.2.1
  have hlt := buildersPartOffset_lt m a
  have ⟨hbo_lt, hbc_lt⟩ := buildersOffset_lt_min a.preset
  have ⟨hea_off, hea_cnt⟩ := addr_add_buildersOffset a.preset a.state hsfit
  have hagree_off : ∀ j < 8, s0.mem.read8 (addr (a.state + buildersOffset a.preset + j)) =
      m (addr (a.state + buildersOffset a.preset + j)) := fun j hj => by
    apply hagree_st
    unfold Within
    rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hsfit; omega)]
    omega
  have hagree_cnt : ∀ j < 8, s0.mem.read8 (addr (a.state + buildersCountOffset a.preset + j)) =
      m (addr (a.state + buildersCountOffset a.preset + j)) := fun j hj => by
    apply hagree_st
    unfold Within
    rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hsfit; omega)]
    omega
  have hr64_off : s0.mem.read64 (addr (a.state + buildersOffset a.preset)) =
      BitVec.ofNat 64 (buildersPartOffset m a) :=
    read64_eq_of_within_agree s0.mem m (a.state + buildersOffset a.preset)
      (by unfold Fits at hsfit ⊢; omega) hagree_off
  have hr64_cnt : s0.mem.read64 (addr (a.state + buildersCountOffset a.preset)) =
      BitVec.ofNat 64 (buildersCount m a) :=
    read64_eq_of_within_agree s0.mem m (a.state + buildersCountOffset a.preset)
      (by unfold Fits at hsfit ⊢; omega) hagree_cnt
  have hpart_add : addr a.state + BitVec.ofNat 64 (buildersPartOffset m a) =
      addr (a.state + buildersPartOffset m a) :=
    addr_add_uncond a.state (buildersPartOffset m a)
  rcases hstart with ⟨hp, hs⟩ | ⟨hp, hs⟩
  · have hfetch := fun (idx : Nat) (hidx : idx < (presetWords .mainnet).size)
        (hne : idx ≠ callWordIdx .mainnet) ins hdec =>
      caller_fetchAt_eq_preset hp hProg idx hidx hne s0.mem hload ins hdec
    have hne_call : ∀ k < 8, startIdx + k ≠ callWordIdx .mainnet := by
      intro k hk; rcases hs with rfl | rfl <;> change _ ≠ 28 <;> omega
    have hsz : ∀ k < 8, startIdx + k < (presetWords .mainnet).size := by
      intro k hk; rcases hs with rfl | rfl <;> change _ < 80 <;> omega
    have hd0 : decode ((presetWords .mainnet)[startIdx + 0]'(hsz 0 (by omega))) = some imMovzOff := by
      rcases hs with rfl | rfl; exact dec_m14; exact dec_m32
    have hd1 : decode ((presetWords .mainnet)[startIdx + 1]'(hsz 1 (by omega))) = some imMovkOff := by
      rcases hs with rfl | rfl; exact dec_m15; exact dec_m33
    have hd2 : decode ((presetWords .mainnet)[startIdx + 2]'(hsz 2 (by omega))) = some imLdrOff := by
      rcases hs with rfl | rfl; exact dec_m16; exact dec_m34
    have hd3 : decode ((presetWords .mainnet)[startIdx + 3]'(hsz 3 (by omega))) = some imMovzCnt := by
      rcases hs with rfl | rfl; exact dec_m17; exact dec_m35
    have hd4 : decode ((presetWords .mainnet)[startIdx + 4]'(hsz 4 (by omega))) = some imMovkCnt := by
      rcases hs with rfl | rfl; exact dec_m18; exact dec_m36
    have hd5 : decode ((presetWords .mainnet)[startIdx + 5]'(hsz 5 (by omega))) = some imLdrCnt := by
      rcases hs with rfl | rfl; exact dec_m19; exact dec_m37
    have hd6 : decode ((presetWords .mainnet)[startIdx + 6]'(hsz 6 (by omega))) = some iAddBase := by
      rcases hs with rfl | rfl; exact dec_m20; exact dec_m38
    have hd7 : decode ((presetWords .mainnet)[startIdx + 7]'(hsz 7 (by omega))) = some iCmpIdx := by
      rcases hs with rfl | rfl; exact dec_m21; exact dec_m39
    -- Step 0: movz x16, #0xc4f8
    obtain ⟨s1, hs1⟩ : ∃ s1, s1 = e.prog.evalInst imMovzOff s0 := ⟨_, rfl⟩
    have hf0 : e.prog.fetchMem s0.mem s0.pc = some imMovzOff := by
      rw [hpc]; exact hfetch _ (hsz 0 (by omega)) (hne_call 0 (by omega)) _ hd0
    have hst1 := step_movz e.prog s0 16#5 (by decide) 0xc4f8#16
    rw [← hs1] at hst1
    have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (4 * (startIdx + 1)) := by
      rw [hst1.1, hpc, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, bv64_add_ofNat,
        show 4 * startIdx + 4 = 4 * (startIdx + 1) by omega]
    -- Step 1: movk x16, #0x0029, lsl #16
    obtain ⟨s2, hs2⟩ : ∃ s2, s2 = e.prog.evalInst imMovkOff s1 := ⟨_, rfl⟩
    have hf1 : e.prog.fetchMem s1.mem s1.pc = some imMovkOff := by
      rw [hs1_pc, hst1.2.1]; exact hfetch _ (hsz 1 (by omega)) (hne_call 1 (by omega)) _ hd1
    have hst2 := step_movk16 e.prog s1 16#5 (by decide) 0x0029#16
    rw [← hs2] at hst2
    have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (4 * (startIdx + 2)) := by
      rw [hst2.1, hs1_pc, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, bv64_add_ofNat,
        show 4 * (startIdx + 1) + 4 = 4 * (startIdx + 2) by omega]
    have hs2_x16 : s2.readReg64 (.gpr 16#5) = BitVec.ofNat 64 (buildersOffset a.preset) := by
      rw [hp, hst2.2.2.2.2.2.1, hst1.2.2.2.2.2.1]; decide
    have hs2_x0 : s2.readReg64 (.gpr 0#5) = addr a.state := by
      rw [hst2.2.2.2.2.2.2 _ (by decide), hst1.2.2.2.2.2.2 _ (by decide), hx0]
    -- Step 2: ldr x9, [x0, x16]
    have hea2 : s2.readReg64 (.gpr 0#5) + s2.readReg64 (.gpr 16#5) = addr (a.state + buildersOffset a.preset) := by
      rw [hs2_x0, hs2_x16]; exact hea_off
    obtain ⟨s3, hs3⟩ : ∃ s3, s3 = e.prog.evalInst imLdrOff s2 := ⟨_, rfl⟩
    have hf2 : e.prog.fetchMem s2.mem s2.pc = some imLdrOff := by
      rw [hs2_pc, hst2.2.1, hst1.2.1]; exact hfetch _ (hsz 2 (by omega)) (hne_call 2 (by omega)) _ hd2
    have hst3 := step_ldr_reg e.prog s2 9#5 0#5 16#5 (by decide)
      (addr (a.state + buildersOffset a.preset)) hea2 (by rw [hst2.2.1, hst1.2.1]; exact hcan_off)
    rw [← hs3] at hst3
    have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (4 * (startIdx + 3)) := by
      rw [hst3.1, hs2_pc, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, bv64_add_ofNat,
        show 4 * (startIdx + 2) + 4 = 4 * (startIdx + 3) by omega]
    have hs3_x9 : s3.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (buildersPartOffset m a) := by
      rw [hst3.2.2.2.2.2.1, hst2.2.1, hst1.2.1]; exact hr64_off
    -- Step 3: movz x16, #0xc500
    obtain ⟨s4, hs4⟩ : ∃ s4, s4 = e.prog.evalInst imMovzCnt s3 := ⟨_, rfl⟩
    have hf3 : e.prog.fetchMem s3.mem s3.pc = some imMovzCnt := by
      rw [hs3_pc, hst3.2.1, hst2.2.1, hst1.2.1]; exact hfetch _ (hsz 3 (by omega)) (hne_call 3 (by omega)) _ hd3
    have hst4 := step_movz e.prog s3 16#5 (by decide) 0xc500#16
    rw [← hs4] at hst4
    have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (4 * (startIdx + 4)) := by
      rw [hst4.1, hs3_pc, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, bv64_add_ofNat,
        show 4 * (startIdx + 3) + 4 = 4 * (startIdx + 4) by omega]
    -- Step 4: movk x16, #0x0029, lsl #16
    obtain ⟨s5, hs5⟩ : ∃ s5, s5 = e.prog.evalInst imMovkCnt s4 := ⟨_, rfl⟩
    have hf4 : e.prog.fetchMem s4.mem s4.pc = some imMovkCnt := by
      rw [hs4_pc, hst4.2.1, hst3.2.1, hst2.2.1, hst1.2.1]
      exact hfetch _ (hsz 4 (by omega)) (hne_call 4 (by omega)) _ hd4
    have hst5 := step_movk16 e.prog s4 16#5 (by decide) 0x0029#16
    rw [← hs5] at hst5
    have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 (4 * (startIdx + 5)) := by
      rw [hst5.1, hs4_pc, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, bv64_add_ofNat,
        show 4 * (startIdx + 4) + 4 = 4 * (startIdx + 5) by omega]
    have hs5_x16 : s5.readReg64 (.gpr 16#5) = BitVec.ofNat 64 (buildersCountOffset a.preset) := by
      rw [hp, hst5.2.2.2.2.2.1, hst4.2.2.2.2.2.1]; decide
    have hs5_x0 : s5.readReg64 (.gpr 0#5) = addr a.state := by
      rw [hst5.2.2.2.2.2.2 _ (by decide), hst4.2.2.2.2.2.2 _ (by decide),
          hst3.2.2.2.2.2.2 _ (by decide), hs2_x0]
    -- Step 5: ldr x10, [x0, x16]
    have hea5 : s5.readReg64 (.gpr 0#5) + s5.readReg64 (.gpr 16#5) = addr (a.state + buildersCountOffset a.preset) := by
      rw [hs5_x0, hs5_x16]; exact hea_cnt
    obtain ⟨s6, hs6⟩ : ∃ s6, s6 = e.prog.evalInst imLdrCnt s5 := ⟨_, rfl⟩
    have hf5 : e.prog.fetchMem s5.mem s5.pc = some imLdrCnt := by
      rw [hs5_pc, hst5.2.1, hst4.2.1, hst3.2.1, hst2.2.1, hst1.2.1]
      exact hfetch _ (hsz 5 (by omega)) (hne_call 5 (by omega)) _ hd5
    have hst6 := step_ldr_reg e.prog s5 10#5 0#5 16#5 (by decide)
      (addr (a.state + buildersCountOffset a.preset)) hea5
      (by rw [hst5.2.1, hst4.2.1, hst3.2.1, hst2.2.1, hst1.2.1]; exact hcan_cnt)
    rw [← hs6] at hst6
    have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 (4 * (startIdx + 6)) := by
      rw [hst6.1, hs5_pc, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, bv64_add_ofNat,
        show 4 * (startIdx + 5) + 4 = 4 * (startIdx + 6) by omega]
    have hs6_x10 : s6.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (buildersCount m a) := by
      rw [hst6.2.2.2.2.2.1, hst5.2.1, hst4.2.1, hst3.2.1, hst2.2.1, hst1.2.1]; exact hr64_cnt
    have hs6_x9 : s6.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (buildersPartOffset m a) := by
      rw [hst6.2.2.2.2.2.2 _ (by decide), hst5.2.2.2.2.2.2 _ (by decide),
          hst4.2.2.2.2.2.2 _ (by decide), hs3_x9]
    have hs6_x0 : s6.readReg64 (.gpr 0#5) = addr a.state := by
      rw [hst6.2.2.2.2.2.2 _ (by decide), hs5_x0]
    -- Step 6: add x9, x0, x9
    obtain ⟨s7, hs7⟩ : ∃ s7, s7 = e.prog.evalInst iAddBase s6 := ⟨_, rfl⟩
    have hf6 : e.prog.fetchMem s6.mem s6.pc = some iAddBase := by
      rw [hs6_pc, hst6.2.1, hst5.2.1, hst4.2.1, hst3.2.1, hst2.2.1, hst1.2.1]
      exact hfetch _ (hsz 6 (by omega)) (hne_call 6 (by omega)) _ hd6
    have hst7 := step_add_shift e.prog s6 9#5 0#5 9#5 (by decide)
    rw [← hs7] at hst7
    have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 (4 * (startIdx + 7)) := by
      rw [hst7.1, hs6_pc, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, bv64_add_ofNat,
        show 4 * (startIdx + 6) + 4 = 4 * (startIdx + 7) by omega]
    have hs7_x9 : s7.readReg64 (.gpr 9#5) = addr (a.state + buildersPartOffset m a) := by
      rw [hst7.2.2.2.2.2.1, hs6_x0, hs6_x9]; exact hpart_add
    have hs7_x10 : s7.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (buildersCount m a) := by
      rw [hst7.2.2.2.2.2.2 _ (by decide), hs6_x10]
    -- Step 7: cmp x1, x10
    obtain ⟨s8, hs8⟩ : ∃ s8, s8 = e.prog.evalInst iCmpIdx s7 := ⟨_, rfl⟩
    have hf7 : e.prog.fetchMem s7.mem s7.pc = some iCmpIdx := by
      rw [hs7_pc, hst7.2.1, hst6.2.1, hst5.2.1, hst4.2.1, hst3.2.1, hst2.2.1, hst1.2.1]
      exact hfetch _ (hsz 7 (by omega)) (hne_call 7 (by omega)) _ hd7
    have hst8 := step_cmp_subs e.prog s7 1#5 10#5
    rw [← hs8] at hst8
    have hreg_keep : ∀ k : BitVec 5, k ≠ 16#5 → k ≠ 9#5 → k ≠ 10#5 →
        s8.readReg64 (.gpr k) = s0.readReg64 (.gpr k) := fun k hk16 hk9 hk10 => by
      rw [hst8.2.2.2.2.2, hst7.2.2.2.2.2.2 k hk9, hst6.2.2.2.2.2.2 k hk10,
          hst5.2.2.2.2.2.2 k hk16, hst4.2.2.2.2.2.2 k hk16, hst3.2.2.2.2.2.2 k hk9,
          hst2.2.2.2.2.2.2 k hk16, hst1.2.2.2.2.2.2 k hk16]
    have hmem_all : s8.mem = s0.mem := by
      rw [hst8.2.1, hst7.2.1, hst6.2.1, hst5.2.1, hst4.2.1, hst3.2.1, hst2.2.1, hst1.2.1]
    have hrun_all : s8.status = s0.status := by
      rw [hst8.2.2.1, hst7.2.2.1, hst6.2.2.1, hst5.2.2.1, hst4.2.2.1, hst3.2.2.1, hst2.2.2.1, hst1.2.2.1]
    have hsp_all : s8.sp = s0.sp := by
      rw [hst8.2.2.2.1, hst7.2.2.2.1, hst6.2.2.2.1, hst5.2.2.2.1, hst4.2.2.2.1, hst3.2.2.2.1, hst2.2.2.2.1, hst1.2.2.2.1]
    let evs := [e.mkEvent imMovzOff s0, e.mkEvent imMovkOff s1, e.mkEvent imLdrOff s2,
      e.mkEvent imMovzCnt s3, e.mkEvent imMovkCnt s4, e.mkEvent imLdrCnt s5,
      e.mkEvent iAddBase s6, e.mkEvent iCmpIdx s7]
    refine ⟨s8, evs, ?_⟩
    refine ⟨?_, ?_, hsp_all, hmem_all, hrun_all, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by rw [hp]; rfl, ?_, ?_, ?_, ?_⟩
    · intro f evsTail htail
      refine dwalk_flat_step_state hrun hf0 rfl rfl hs1 ?_
      refine dwalk_flat_step_state (by rw [hst1.2.2.1, hrun]) hf1 rfl rfl hs2 ?_
      refine dwalk_flat_step_state (by rw [hst2.2.2.1, hst1.2.2.1, hrun]) hf2 rfl rfl hs3 ?_
      refine dwalk_flat_step_state (by rw [hst3.2.2.1, hst2.2.2.1, hst1.2.2.1, hrun]) hf3 rfl rfl hs4 ?_
      refine dwalk_flat_step_state (by rw [hst4.2.2.1, hst3.2.2.1, hst2.2.2.1, hst1.2.2.1, hrun]) hf4 rfl rfl hs5 ?_
      refine dwalk_flat_step_state (by rw [hst5.2.2.1, hst4.2.2.1, hst3.2.2.1, hst2.2.2.1, hst1.2.2.1, hrun]) hf5 rfl rfl hs6 ?_
      refine dwalk_flat_step_state (by rw [hst6.2.2.1, hst5.2.2.1, hst4.2.2.1, hst3.2.2.1, hst2.2.2.1, hst1.2.2.1, hrun]) hf6 rfl rfl hs7 ?_
      refine dwalk_flat_step_state (by rw [hst7.2.2.1, hst6.2.2.1, hst5.2.2.1, hst4.2.2.1, hst3.2.2.1, hst2.2.2.1, hst1.2.2.1, hrun]) hf7 rfl rfl hs8 htail
    · rw [hst8.1, hs7_pc, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, bv64_add_ofNat, hp,
        show 4 * (startIdx + 7) + 4 = 4 * (startIdx + lookupSteps .mainnet) by change 4 * (startIdx + 7) + 4 = 4 * (startIdx + 8); omega]
    · have hs7_x1 : s7.readReg64 (.gpr 1#5) = BitVec.ofNat 64 (builderIndexVal m a) := by
        rw [hst7.2.2.2.2.2.2 _ (by decide), hst6.2.2.2.2.2.2 _ (by decide),
            hst5.2.2.2.2.2.2 _ (by decide), hst4.2.2.2.2.2.2 _ (by decide),
            hst3.2.2.2.2.2.2 _ (by decide), hst2.2.2.2.2.2.2 _ (by decide),
            hst1.2.2.2.2.2.2 _ (by decide), hx1]
      rw [hst8.2.2.2.2.1, hs7_x10, hs7_x1,
        BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hlt.2.1, Nat.mod_eq_of_lt hlt.2.2.1]
    · exact hreg_keep 0#5 (by decide) (by decide) (by decide) |>.trans hx0
    · exact hreg_keep 1#5 (by decide) (by decide) (by decide) |>.trans hx1
    · rw [hst8.2.2.2.2.2, hs7_x9]
    · rw [hst8.2.2.2.2.2, hs7_x10]
    · exact hreg_keep 18#5 (by decide) (by decide) (by decide)
    · exact hreg_keep 19#5 (by decide) (by decide) (by decide)
    · exact hreg_keep 20#5 (by decide) (by decide) (by decide)
    · exact hreg_keep 21#5 (by decide) (by decide) (by decide)
    · exact hreg_keep 22#5 (by decide) (by decide) (by decide)
    · simp only [evs, List.flatMap_cons, List.flatMap_nil, List.append_nil, hmk, mkEvent]
      rw [dataAccesses_ldr_gpr_reg 9#5 0#5 16#5 (by decide) (by decide),
          dataAccesses_ldr_gpr_reg 10#5 0#5 16#5 (by decide) (by decide),
          hea2, hea5]
      simp [dataAccesses, lookupAccesses]
    · intro ev hev; simp only [evs, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact ⟨by rw [hmk]; rfl, by rw [hmk]; rfl⟩
      · exact ⟨by rw [hmk]; rfl, by rw [hmk]; dsimp only [mkEvent]; rw [hst1.2.2.2.1]⟩
      · exact ⟨by rw [hmk]; rfl, by rw [hmk]; dsimp only [mkEvent]; rw [hst2.2.2.2.1, hst1.2.2.2.1]⟩
      · exact ⟨by rw [hmk]; rfl, by rw [hmk]; dsimp only [mkEvent]; rw [hst3.2.2.2.1, hst2.2.2.2.1, hst1.2.2.2.1]⟩
      · exact ⟨by rw [hmk]; rfl, by rw [hmk]; dsimp only [mkEvent]; rw [hst4.2.2.2.1, hst3.2.2.2.1, hst2.2.2.2.1, hst1.2.2.2.1]⟩
      · exact ⟨by rw [hmk]; rfl, by rw [hmk]; dsimp only [mkEvent]; rw [hst5.2.2.2.1, hst4.2.2.2.1, hst3.2.2.2.1, hst2.2.2.2.1, hst1.2.2.2.1]⟩
      · exact ⟨by rw [hmk]; rfl, by rw [hmk]; dsimp only [mkEvent]; rw [hst6.2.2.2.1, hst5.2.2.2.1, hst4.2.2.2.1, hst3.2.2.2.1, hst2.2.2.2.1, hst1.2.2.2.1]⟩
      · exact ⟨by rw [hmk]; rfl, by rw [hmk]; dsimp only [mkEvent]; rw [hst7.2.2.2.1, hst6.2.2.2.1, hst5.2.2.2.1, hst4.2.2.2.1, hst3.2.2.2.1, hst2.2.2.2.1, hst1.2.2.2.1]⟩
    · simp [evs, hmk, mkEvent, hpc, hs1_pc, hs2_pc, hs3_pc, hs4_pc, hs5_pc, hs6_pc, hs7_pc,
        wordPCs, lookupPCs, hp]
    · intro k low high
      rcases (by omega : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7)
      with rfl | rfl | rfl | rfl | rfl <;> exact hreg_keep _ (by decide) (by decide) (by decide)
  · have hfetch := fun (idx : Nat) (hidx : idx < (presetWords .minimal).size)
        (hne : idx ≠ callWordIdx .minimal) ins hdec =>
      caller_fetchAt_eq_preset hp hProg idx hidx hne s0.mem hload ins hdec
    have hne_call : ∀ k < 4, startIdx + k ≠ callWordIdx .minimal := by
      intro k hk; rcases hs with rfl | rfl <;> change _ ≠ 24 <;> omega
    have hsz : ∀ k < 4, startIdx + k < (presetWords .minimal).size := by
      intro k hk; rcases hs with rfl | rfl <;> change _ < 72 <;> omega
    have hd0 : decode ((presetWords .minimal)[startIdx + 0]'(hsz 0 (by omega))) = some inLdrOff := by
      rcases hs with rfl | rfl; exact dec_n14; exact dec_n28
    have hd1 : decode ((presetWords .minimal)[startIdx + 1]'(hsz 1 (by omega))) = some inLdrCnt := by
      rcases hs with rfl | rfl; exact dec_n15; exact dec_n29
    have hd2 : decode ((presetWords .minimal)[startIdx + 2]'(hsz 2 (by omega))) = some iAddBase := by
      rcases hs with rfl | rfl; exact dec_n16; exact dec_n30
    have hd3 : decode ((presetWords .minimal)[startIdx + 3]'(hsz 3 (by omega))) = some iCmpIdx := by
      rcases hs with rfl | rfl; exact dec_n17; exact dec_n31
    -- Step 0: ldr x9, [x0, #0x2978]
    have hea0 : s0.readReg64 (.gpr 0#5) + 0x2978#64 = addr (a.state + buildersOffset a.preset) := by
      rw [hx0, show (0x2978#64 : BitVec 64) = BitVec.ofNat 64 (buildersOffset a.preset) by rw [hp]; rfl]; exact hea_off
    obtain ⟨s1, hs1⟩ : ∃ s1, s1 = e.prog.evalInst inLdrOff s0 := ⟨_, rfl⟩
    have hf0 : e.prog.fetchMem s0.mem s0.pc = some inLdrOff := by
      rw [hpc]; exact hfetch _ (hsz 0 (by omega)) (hne_call 0 (by omega)) _ hd0
    have hst1 := step_ldr_off e.prog s0 9#5 0#5 (by decide) 0x2978#64
      (addr (a.state + buildersOffset a.preset)) hea0 hcan_off
    rw [← hs1] at hst1
    have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (4 * (startIdx + 1)) := by
      rw [hst1.1, hpc, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, bv64_add_ofNat,
        show 4 * startIdx + 4 = 4 * (startIdx + 1) by omega]
    have hs1_x9 : s1.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (buildersPartOffset m a) := by
      rw [hst1.2.2.2.2.2.1]; exact hr64_off
    have hs1_x0 : s1.readReg64 (.gpr 0#5) = addr a.state := by
      rw [hst1.2.2.2.2.2.2 _ (by decide), hx0]
    -- Step 1: ldr x10, [x0, #0x2980]
    have hea1 : s1.readReg64 (.gpr 0#5) + 0x2980#64 = addr (a.state + buildersCountOffset a.preset) := by
      rw [hs1_x0, show (0x2980#64 : BitVec 64) = BitVec.ofNat 64 (buildersCountOffset a.preset) by rw [hp]; rfl]; exact hea_cnt
    obtain ⟨s2, hs2⟩ : ∃ s2, s2 = e.prog.evalInst inLdrCnt s1 := ⟨_, rfl⟩
    have hf1 : e.prog.fetchMem s1.mem s1.pc = some inLdrCnt := by
      rw [hs1_pc, hst1.2.1]; exact hfetch _ (hsz 1 (by omega)) (hne_call 1 (by omega)) _ hd1
    have hst2 := step_ldr_off e.prog s1 10#5 0#5 (by decide) 0x2980#64
      (addr (a.state + buildersCountOffset a.preset)) hea1 (by rw [hst1.2.1]; exact hcan_cnt)
    rw [← hs2] at hst2
    have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (4 * (startIdx + 2)) := by
      rw [hst2.1, hs1_pc, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, bv64_add_ofNat,
        show 4 * (startIdx + 1) + 4 = 4 * (startIdx + 2) by omega]
    have hs2_x10 : s2.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (buildersCount m a) := by
      rw [hst2.2.2.2.2.2.1, hst1.2.1]; exact hr64_cnt
    have hs2_x9 : s2.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (buildersPartOffset m a) := by
      rw [hst2.2.2.2.2.2.2 _ (by decide), hs1_x9]
    have hs2_x0 : s2.readReg64 (.gpr 0#5) = addr a.state := by
      rw [hst2.2.2.2.2.2.2 _ (by decide), hs1_x0]
    -- Step 2: add x9, x0, x9
    obtain ⟨s3, hs3⟩ : ∃ s3, s3 = e.prog.evalInst iAddBase s2 := ⟨_, rfl⟩
    have hf2 : e.prog.fetchMem s2.mem s2.pc = some iAddBase := by
      rw [hs2_pc, hst2.2.1, hst1.2.1]; exact hfetch _ (hsz 2 (by omega)) (hne_call 2 (by omega)) _ hd2
    have hst3 := step_add_shift e.prog s2 9#5 0#5 9#5 (by decide)
    rw [← hs3] at hst3
    have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (4 * (startIdx + 3)) := by
      rw [hst3.1, hs2_pc, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, bv64_add_ofNat,
        show 4 * (startIdx + 2) + 4 = 4 * (startIdx + 3) by omega]
    have hs3_x9 : s3.readReg64 (.gpr 9#5) = addr (a.state + buildersPartOffset m a) := by
      rw [hst3.2.2.2.2.2.1, hs2_x0, hs2_x9]; exact hpart_add
    have hs3_x10 : s3.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (buildersCount m a) := by
      rw [hst3.2.2.2.2.2.2 _ (by decide), hs2_x10]
    -- Step 3: cmp x1, x10
    obtain ⟨s4, hs4⟩ : ∃ s4, s4 = e.prog.evalInst iCmpIdx s3 := ⟨_, rfl⟩
    have hf3 : e.prog.fetchMem s3.mem s3.pc = some iCmpIdx := by
      rw [hs3_pc, hst3.2.1, hst2.2.1, hst1.2.1]; exact hfetch _ (hsz 3 (by omega)) (hne_call 3 (by omega)) _ hd3
    have hst4 := step_cmp_subs e.prog s3 1#5 10#5
    rw [← hs4] at hst4
    have hreg_keep : ∀ k : BitVec 5, k ≠ 9#5 → k ≠ 10#5 →
        s4.readReg64 (.gpr k) = s0.readReg64 (.gpr k) := fun k hk9 hk10 => by
      rw [hst4.2.2.2.2.2, hst3.2.2.2.2.2.2 k hk9, hst2.2.2.2.2.2.2 k hk10, hst1.2.2.2.2.2.2 k hk9]
    have hmem_all : s4.mem = s0.mem := by rw [hst4.2.1, hst3.2.1, hst2.2.1, hst1.2.1]
    have hrun_all : s4.status = s0.status := by rw [hst4.2.2.1, hst3.2.2.1, hst2.2.2.1, hst1.2.2.1]
    have hsp_all : s4.sp = s0.sp := by rw [hst4.2.2.2.1, hst3.2.2.2.1, hst2.2.2.2.1, hst1.2.2.2.1]
    let evs := [e.mkEvent inLdrOff s0, e.mkEvent inLdrCnt s1,
      e.mkEvent iAddBase s2, e.mkEvent iCmpIdx s3]
    refine ⟨s4, evs, ?_⟩
    refine ⟨?_, ?_, hsp_all, hmem_all, hrun_all, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by rw [hp]; rfl, ?_, ?_, ?_, ?_⟩
    · intro f evsTail htail
      refine dwalk_flat_step_state hrun hf0 rfl rfl hs1 ?_
      refine dwalk_flat_step_state (by rw [hst1.2.2.1, hrun]) hf1 rfl rfl hs2 ?_
      refine dwalk_flat_step_state (by rw [hst2.2.2.1, hst1.2.2.1, hrun]) hf2 rfl rfl hs3 ?_
      refine dwalk_flat_step_state (by rw [hst3.2.2.1, hst2.2.2.1, hst1.2.2.1, hrun]) hf3 rfl rfl hs4 htail
    · rw [hst4.1, hs3_pc, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, bv64_add_ofNat, hp,
        show 4 * (startIdx + 3) + 4 = 4 * (startIdx + lookupSteps .minimal) by change 4 * (startIdx + 3) + 4 = 4 * (startIdx + 4); omega]
    · have hs3_x1 : s3.readReg64 (.gpr 1#5) = BitVec.ofNat 64 (builderIndexVal m a) := by
        rw [hst3.2.2.2.2.2.2 _ (by decide), hst2.2.2.2.2.2.2 _ (by decide),
            hst1.2.2.2.2.2.2 _ (by decide), hx1]
      rw [hst4.2.2.2.2.1, hs3_x10, hs3_x1,
        BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hlt.2.1, Nat.mod_eq_of_lt hlt.2.2.1]
    · exact hreg_keep 0#5 (by decide) (by decide) |>.trans hx0
    · exact hreg_keep 1#5 (by decide) (by decide) |>.trans hx1
    · rw [hst4.2.2.2.2.2, hs3_x9]
    · rw [hst4.2.2.2.2.2, hs3_x10]
    · exact hreg_keep 18#5 (by decide) (by decide)
    · exact hreg_keep 19#5 (by decide) (by decide)
    · exact hreg_keep 20#5 (by decide) (by decide)
    · exact hreg_keep 21#5 (by decide) (by decide)
    · exact hreg_keep 22#5 (by decide) (by decide)
    · simp only [evs, List.flatMap_cons, List.flatMap_nil, List.append_nil, hmk, mkEvent]
      rw [dataAccesses_ldr_gpr_off 9#5 0#5 (by decide) 0x2978#64,
          dataAccesses_ldr_gpr_off 10#5 0#5 (by decide) 0x2980#64,
          hea0, hea1]
      simp [dataAccesses, lookupAccesses]
    · intro ev hev; simp only [evs, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl|rfl|rfl|rfl
      · exact ⟨by rw [hmk]; rfl, by rw [hmk]; rfl⟩
      · exact ⟨by rw [hmk]; rfl, by rw [hmk]; dsimp only [mkEvent]; rw [hst1.2.2.2.1]⟩
      · exact ⟨by rw [hmk]; rfl, by rw [hmk]; dsimp only [mkEvent]; rw [hst2.2.2.2.1, hst1.2.2.2.1]⟩
      · exact ⟨by rw [hmk]; rfl, by rw [hmk]; dsimp only [mkEvent]; rw [hst3.2.2.2.1, hst2.2.2.2.1, hst1.2.2.2.1]⟩
    · simp [evs, hmk, mkEvent, hpc, hs1_pc, hs2_pc, hs3_pc, wordPCs, lookupPCs, hp]
    · intro k low high
      rcases (by omega : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7)
      with rfl | rfl | rfl | rfl | rfl <;> exact hreg_keep _ (by decide) (by decide)

/-! ### Invalid-Index Tail (`b.cs -> invTail`) -/

private def invTailIdx : Preset → Nat
  | .mainnet => 72
  | .minimal => 64

private theorem invalid_idx_run (e : Contract.Env) (a : Args) (s : Arm64.State)
    (bcsIdx : Nat) (bcsOff : BitVec 64) (cBase : BitVec 64)
    (hProg : e.prog = Arm64.Program.ofWords e.base (linkedWords a.preset e.base cBase))
    (hmk : e.mkEvent = mkEvent)
    (hload : e.prog.CodeLoaded s.mem)
    (hrun : s.status = .Running)
    (hsp : s.sp = e.state.sp - 112#64)
    (h112 : 112 ≤ e.state.sp.toNat) (hal : e.state.sp.toNat % 16 = 0) (hstackBytes : e.stackBytes = 112)
    (hpc : s.pc = e.base + BitVec.ofNat 64 (4 * bcsIdx))
    (hbcs_idx : bcsIdx < (presetWords a.preset).size) (hbcs_ne : bcsIdx ≠ callWordIdx a.preset)
    (hdec_bcs : decode ((presetWords a.preset)[bcsIdx]'hbcs_idx) = some (iBcs bcsOff))
    (hoff : e.base + BitVec.ofNat 64 (4 * bcsIdx) + bcsOff =
      e.base + BitVec.ofNat 64 (4 * invTailIdx a.preset))
    (hc : s.pstate.c = true)
    (hcr : ∀ off, off ≤ 104 → s.mem.canRead (e.state.sp - 112#64 + BitVec.ofNat 64 off) 8 = true)
    (hs29 : s.mem.read64 (e.state.sp - 112#64) = e.state.readReg64 (argReg 29))
    (hs30 : s.mem.read64 (e.state.sp - 104#64) = e.state.readReg64 (argReg 30))
    (hs19 : s.mem.read64 (e.state.sp - 96#64) = e.state.readReg64 (argReg 19))
    (hs20 : s.mem.read64 (e.state.sp - 88#64) = e.state.readReg64 (argReg 20))
    (hs21 : s.mem.read64 (e.state.sp - 80#64) = e.state.readReg64 (argReg 21))
    (hs22 : s.mem.read64 (e.state.sp - 72#64) = e.state.readReg64 (argReg 22))
    (hs23 : s.mem.read64 (e.state.sp - 64#64) = e.state.readReg64 (argReg 23))
    (hs24 : s.mem.read64 (e.state.sp - 56#64) = e.state.readReg64 (argReg 24))
    (hs25 : s.mem.read64 (e.state.sp - 48#64) = e.state.readReg64 (argReg 25))
    (hs26 : s.mem.read64 (e.state.sp - 40#64) = e.state.readReg64 (argReg 26))
    (hs27 : s.mem.read64 (e.state.sp - 32#64) = e.state.readReg64 (argReg 27))
    (hs28 : s.mem.read64 (e.state.sp - 24#64) = e.state.readReg64 (argReg 28))
    (hs18 : s.readReg64 (argReg 18) = e.state.readReg64 (argReg 18)) :
    ∃ f evs, PreservingWalk e.prog e.mkEvent 0 s f evs ∧
      Returned e f ∧
      f.readReg64 (.gpr 0#5) = 31#64 ∧
      f.mem = s.mem ∧
      evs.length = 9 ∧
      (∀ ev ∈ evs, ev.target = none ∧ (e.state.sp - ev.low).toNat ≤ 112 ∧
        ∀ acc ∈ ev.accesses, acc.write = false ∧ ∀ q ∈ acc.addresses, stack e q) ∧
      evs.map Event.pc = wordPCs e.base [bcsIdx, invTailIdx a.preset] ++
        epiloguePCs e.base (invTailIdx a.preset + 1) := by
  have hfetch := fun (idx : Nat) (hidx : idx < (presetWords a.preset).size)
      (hne : idx ≠ callWordIdx a.preset) ins hdec =>
    caller_fetchAt_ne hProg ⟨idx, hidx⟩ hne s.mem hload ins hdec
  have hf_bcs : e.prog.fetchMem s.mem s.pc = some (iBcs bcsOff) := by
    rw [hpc]; exact hfetch bcsIdx hbcs_idx hbcs_ne _ hdec_bcs
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = e.prog.evalInst (iBcs bcsOff) s := ⟨_, rfl⟩
  have hst1 := step_bcond_cs e.prog s bcsOff
  rw [← hs1, hc] at hst1
  simp only [↓reduceIte] at hst1
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (4 * invTailIdx a.preset) := by
    rw [hst1.1, hpc]; exact hoff
  have hs1_mem : s1.mem = s.mem := hst1.2.1
  have hs1_run : s1.status = .Running := by rw [hst1.2.2.1, hrun]
  have hs1_sp : s1.sp = e.state.sp - 112#64 := by rw [hst1.2.2.2.1, hsp]
  have hs1_18 : s1.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) :=
    (hst1.2.2.2.2.2 18#5).trans hs18
  have hinv_lt : invTailIdx a.preset + 7 < (presetWords a.preset).size := by
    cases a.preset <;> decide
  have hinv_ne : ∀ k ≤ 7, invTailIdx a.preset + k ≠ callWordIdx a.preset := by
    intro k hk; cases a.preset <;> change _ ≠ _ <;> simp [invTailIdx, callWordIdx] <;> omega
  have hd_mov : decode ((presetWords a.preset)[invTailIdx a.preset]'(by cases a.preset <;> decide)) = some (iMovRet 31#16) := by
    cases a.preset; exact dec_m72; exact dec_n64
  have hf1 : e.prog.fetchMem s1.mem s1.pc = some (iMovRet 31#16) := by
    rw [hs1_pc, hs1_mem]; exact hfetch _ (by omega) (hinv_ne 0 (by omega)) _ hd_mov
  obtain ⟨s2, hs2⟩ : ∃ s2, s2 = e.prog.evalInst (iMovRet 31#16) s1 := ⟨_, rfl⟩
  have hst2 := step_movz e.prog s1 0#5 (by decide) 31#16
  rw [← hs2] at hst2
  have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (4 * (invTailIdx a.preset + 1)) := by
    rw [hst2.1, hs1_pc, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, bv64_add_ofNat,
      show 4 * invTailIdx a.preset + 4 = 4 * (invTailIdx a.preset + 1) by omega]
  have hs2_mem : s2.mem = s.mem := by rw [hst2.2.1, hs1_mem]
  have hs2_run : s2.status = .Running := by rw [hst2.2.2.1, hs1_run]
  have hs2_sp : s2.sp = e.state.sp - 112#64 := by rw [hst2.2.2.2.1, hs1_sp]
  have hs2_x0 : s2.readReg64 (.gpr 0#5) = 31#64 := by rw [hst2.2.2.2.2.2.1]; decide
  have hs2_18 : s2.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) :=
    (hst2.2.2.2.2.2.2 18#5 (by decide)).trans hs1_18
  have h_inv_decs :
      decode ((presetWords a.preset)[invTailIdx a.preset + 1]'(by cases a.preset <;> decide)) = some iEpLdp5 ∧
      decode ((presetWords a.preset)[invTailIdx a.preset + 2]'(by cases a.preset <;> decide)) = some iEpLdp4 ∧
      decode ((presetWords a.preset)[invTailIdx a.preset + 3]'(by cases a.preset <;> decide)) = some iEpLdp3 ∧
      decode ((presetWords a.preset)[invTailIdx a.preset + 4]'(by cases a.preset <;> decide)) = some iEpLdp2 ∧
      decode ((presetWords a.preset)[invTailIdx a.preset + 5]'(by cases a.preset <;> decide)) = some iEpLdp1 ∧
      decode ((presetWords a.preset)[invTailIdx a.preset + 6]'(by cases a.preset <;> decide)) = some iEpLdp0 ∧
      decode ((presetWords a.preset)[invTailIdx a.preset + 7]'(by cases a.preset <;> decide)) = some iRet := by
    clear hinv_lt hinv_ne hfetch hf_bcs s1 hs1 hst1 hs1_pc hs1_mem hs1_run hs1_sp hs1_18 hd_mov hf1 s2 hs2 hst2 hs2_pc hs2_mem hs2_run hs2_sp hs2_x0 hs2_18
    cases a.preset
    · exact ⟨dec_m73, dec_m74, dec_m75, dec_m76, dec_m77, dec_m78, dec_m79⟩
    · exact ⟨dec_n65, dec_n66, dec_n67, dec_n68, dec_n69, dec_n70, dec_n71⟩
  have hf_ep : ∀ (k : Nat) (hk : 1 ≤ k ∧ k ≤ 7) (hsz : invTailIdx a.preset + k < (presetWords a.preset).size)
      (ins : Arm64.Instr),
      decode ((presetWords a.preset)[invTailIdx a.preset + k]'hsz) = some ins →
      e.prog.fetchMem s2.mem (e.base + BitVec.ofNat 64 (4 * ((invTailIdx a.preset + 1) + (k - 1)))) = some ins := by
    intro k hk hsz ins hdec
    rw [hs2_mem, show (invTailIdx a.preset + 1) + (k - 1) = invTailIdx a.preset + k by omega]
    exact hfetch _ hsz (hinv_ne k hk.2) ins hdec
  have hf_ep0 : e.prog.fetchMem s2.mem (e.base + BitVec.ofNat 64 (4 * (invTailIdx a.preset + 1))) = some iEpLdp5 :=
    hf_ep 1 ⟨by omega, by omega⟩ _ iEpLdp5 h_inv_decs.1
  have hf_ep1 : e.prog.fetchMem s2.mem (e.base + BitVec.ofNat 64 (4 * (invTailIdx a.preset + 1 + 1))) = some iEpLdp4 :=
    hf_ep 2 ⟨by omega, by omega⟩ _ iEpLdp4 h_inv_decs.2.1
  have hf_ep2 : e.prog.fetchMem s2.mem (e.base + BitVec.ofNat 64 (4 * (invTailIdx a.preset + 1 + 2))) = some iEpLdp3 :=
    hf_ep 3 ⟨by omega, by omega⟩ _ iEpLdp3 h_inv_decs.2.2.1
  have hf_ep3 : e.prog.fetchMem s2.mem (e.base + BitVec.ofNat 64 (4 * (invTailIdx a.preset + 1 + 3))) = some iEpLdp2 :=
    hf_ep 4 ⟨by omega, by omega⟩ _ iEpLdp2 h_inv_decs.2.2.2.1
  have hf_ep4 : e.prog.fetchMem s2.mem (e.base + BitVec.ofNat 64 (4 * (invTailIdx a.preset + 1 + 4))) = some iEpLdp1 :=
    hf_ep 5 ⟨by omega, by omega⟩ _ iEpLdp1 h_inv_decs.2.2.2.2.1
  have hf_ep5 : e.prog.fetchMem s2.mem (e.base + BitVec.ofNat 64 (4 * (invTailIdx a.preset + 1 + 5))) = some iEpLdp0 :=
    hf_ep 6 ⟨by omega, by omega⟩ _ iEpLdp0 h_inv_decs.2.2.2.2.2.1
  have hf_ep6 : e.prog.fetchMem s2.mem (e.base + BitVec.ofNat 64 (4 * (invTailIdx a.preset + 1 + 6))) = some iRet :=
    hf_ep 7 ⟨by omega, by omega⟩ _ iRet h_inv_decs.2.2.2.2.2.2
  obtain ⟨f, evsEp, hwalkEp, hretEp, hf_x0, hf_mem, hlenEp, hallEp, pcsEp⟩ :=
    epilogue_run e s2 (invTailIdx a.preset + 1) hmk hs2_run hs2_sp h112 hal hstackBytes hs2_pc
      hf_ep0 hf_ep1 hf_ep2 hf_ep3 hf_ep4 hf_ep5 hf_ep6
      (fun off hoff => by rw [hs2_mem]; exact hcr off hoff)
      (by rw [hs2_mem]; exact hs29) (by rw [hs2_mem]; exact hs30)
      (by rw [hs2_mem]; exact hs19) (by rw [hs2_mem]; exact hs20)
      (by rw [hs2_mem]; exact hs21) (by rw [hs2_mem]; exact hs22)
      (by rw [hs2_mem]; exact hs23) (by rw [hs2_mem]; exact hs24)
      (by rw [hs2_mem]; exact hs25) (by rw [hs2_mem]; exact hs26)
      (by rw [hs2_mem]; exact hs27) (by rw [hs2_mem]; exact hs28) hs2_18
  refine ⟨f, e.mkEvent (iBcs bcsOff) s :: e.mkEvent (iMovRet 31#16) s1 :: evsEp, ?_, hretEp, ?_, ?_, ?_, ?_, ?_⟩
  · refine dwalk_flat_step_state hrun hf_bcs rfl rfl hs1 ?_
    exact dwalk_flat_step_state hs1_run hf1 rfl rfl hs2 hwalkEp
  · rw [hf_x0, hs2_x0]
  · rw [hf_mem, hs2_mem]
  · simp [hlenEp]
  · intro ev hev; simp only [List.mem_cons] at hev
    rcases hev with rfl | rfl | hevEp
    · refine ⟨by rw [hmk]; rfl, by rw [hmk]; dsimp only [mkEvent]; rw [hsp]; exact bv64_sub_sub112_toNat e.state.sp, fun acc ha => ?_⟩
      rw [hmk] at ha; simp [mkEvent, dataAccesses] at ha
    · refine ⟨by rw [hmk]; rfl, by rw [hmk]; dsimp only [mkEvent]; rw [hs1_sp]; exact bv64_sub_sub112_toNat e.state.sp, fun acc ha => ?_⟩
      rw [hmk] at ha; simp [mkEvent, dataAccesses] at ha
    · exact hallEp ev hevEp
  · simp only [List.map_cons, hmk, mkEvent, hpc, hs1_pc, pcsEp, wordPCs, List.map_nil,
      List.cons_append, List.nil_append]

/-! ### Pre-Call Setup & Callee Execution (`b.cs -> bl -> lantern_get_pending_balance_to_withdraw_for_builder`) -/

private abbrev leafABIMachine := Lantern.ARM64.lantern_get_pending_balance_to_withdraw_for_builder.ABI.machine
private abbrev leafABISpec := GetPendingBalanceToWithdrawForBuilder.ABI.spec
private abbrev leafABISteps := Lantern.ARM64.lantern_get_pending_balance_to_withdraw_for_builder.ABI.stepBound

def FullLeafChecked (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (fc : Arm64.State) (evs : List Event) : Prop :=
  ∀ full : AbiArgs, full.toArgs = a → abiEntry m full →
    (∀ q, Within full.state full.stateBytes q → e.state.mem.canRead q 1 = true ∧ ¬stack e q) →
    ∃ leaf scan,
      let ca := leafAbiArgs full (e.state.sp - 16#64).toNat
      let leafMem := leaf.state.mem.read8
      leafABISpec.entry leafMem ca ∧ leafABIMachine.admissible leaf leafMem ca ∧
      DWalk leaf.prog leaf.mkEvent 0 leaf.state fc scan ∧ scan.map Event.pc = evs.map Event.pc ∧
      leafABISpec.Guarantees .arm64 leafABISteps (leafABIMachine.stack leaf) leafMem ca (project leaf fc scan) ∧
      leafABIMachine.returned leaf fc

private def bcs1Idx : Preset → Nat
  | .mainnet => 22
  | .minimal => 18

private abbrev leafLegacyMachine := Lantern.ARM64.lantern_get_pending_balance_to_withdraw_for_builder.machine
private abbrev leafLegacySpec := GetPendingBalanceToWithdrawForBuilder.spec

private def LeafControl (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (cBase : BitVec 64) (pcs : List (BitVec 64)) : Prop :=
  ∃ (leaf : Env) (exit : Arm64.State) (scan : List Event),
    let ca := toCalleeArgs a (e.state.sp - 16#64).toNat
    let leafMem := leaf.state.mem.read8
    leafLegacySpec.entry leafMem ca ∧ leafLegacyMachine.admissible leaf leafMem ca ∧
    leaf.base = cBase ∧ leaf.textBytes =
      4 * (Lantern.Proofs.ARM64.lantern_get_pending_balance_to_withdraw_for_builder.presetWords a.preset).size ∧
    leaf.entryOffset = 0 ∧ leaf.stackBytes = 0 ∧ leaf.state.pc = cBase ∧
    leaf.state.sp = e.state.sp - 112#64 ∧
    leaf.state.readReg64 (argReg 30) = e.base + BitVec.ofNat 64 (4 * (callWordIdx a.preset + 1)) ∧
    ExtraArgRegs e.state leaf.state ∧
    GetPendingBalanceToWithdrawForBuilder.ABI.PublicInputsAgree m leafMem ca ∧
    DWalk leaf.prog leaf.mkEvent 0 leaf.state exit scan ∧ scan.map Event.pc = pcs

private structure PreCallOut (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (s0 fc : Arm64.State) (evs : List Event) (cBase : BitVec 64) : Prop where
  hwalk : ∀ f evsTail, PreservingWalk e.prog e.mkEvent 0 fc f evsTail →
    PreservingWalk e.prog e.mkEvent 0 s0 f (evs ++ evsTail)
  hpc : fc.pc = e.base + BitVec.ofNat 64 (4 * (callWordIdx a.preset + 1))
  hsp : fc.sp = e.state.sp - 112#64
  hrun : fc.status = .Running
  hperm : ∀ q, fc.mem.perm q = s0.mem.perm q
  hlazy : ∀ q, s0.mem.isLazyFree q = false → fc.mem.isLazyFree q = false
  hload : e.prog.CodeLoaded fc.mem
  hx18 : fc.readReg64 (argReg 18) = s0.readReg64 (argReg 18)
  hx19 : fc.readReg64 (.gpr 19#5) = addr a.state
  hx20 : fc.readReg64 (.gpr 20#5) = addr a.builderIndex
  hx21 : fc.readReg64 (.gpr 21#5) = addr a.bidAmount
  hx22 : fc.readReg64 (.gpr 22#5) = addr a.out
  hsaved29 : fc.mem.read64 (e.state.sp - 112#64) = e.state.readReg64 (argReg 29)
  hsaved30 : fc.mem.read64 (e.state.sp - 104#64) = e.state.readReg64 (argReg 30)
  hsaved19 : fc.mem.read64 (e.state.sp - 96#64) = e.state.readReg64 (argReg 19)
  hsaved20 : fc.mem.read64 (e.state.sp - 88#64) = e.state.readReg64 (argReg 20)
  hsaved21 : fc.mem.read64 (e.state.sp - 80#64) = e.state.readReg64 (argReg 21)
  hsaved22 : fc.mem.read64 (e.state.sp - 72#64) = e.state.readReg64 (argReg 22)
  hsaved23 : fc.mem.read64 (e.state.sp - 64#64) = e.state.readReg64 (argReg 23)
  hsaved24 : fc.mem.read64 (e.state.sp - 56#64) = e.state.readReg64 (argReg 24)
  hsaved25 : fc.mem.read64 (e.state.sp - 48#64) = e.state.readReg64 (argReg 25)
  hsaved26 : fc.mem.read64 (e.state.sp - 40#64) = e.state.readReg64 (argReg 26)
  hsaved27 : fc.mem.read64 (e.state.sp - 32#64) = e.state.readReg64 (argReg 27)
  hsaved28 : fc.mem.read64 (e.state.sp - 24#64) = e.state.readReg64 (argReg 28)
  hout0 : ∀ j < 8, fc.mem.read8 (addr (a.out + j)) = 0#8
  hagree_nonstack : ∀ q, ¬stack e q → ¬Within a.out 8 q → fc.mem.read8 q = m q
  hnone : GetPendingBalanceToWithdrawForBuilder.twoPhaseOutcome m (toCalleeArgs a 0) = none →
    fc.readReg64 (.gpr 0#5) = 4#64 ∧ fc.mem = s0.mem
  hsome : ∀ pending, GetPendingBalanceToWithdrawForBuilder.twoPhaseOutcome m (toCalleeArgs a 0) = some pending →
    pending < 2 ^ 64 ∧ fc.readReg64 (.gpr 0#5) = 0#64 ∧
    fc.mem = s0.mem.write64 (e.state.sp - 16#64) (BitVec.ofNat 64 pending)
  hlen : evs.length = 7 + CalleeTrace.expectedSteps m (toCalleeArgs a 0)
  hacc : evs.flatMap Event.accesses =
    CalleeTrace.expectedAccesses m (toCalleeArgs a (e.state.sp - 16#64).toNat)
  hcalls : calls e evs = ["lantern_get_pending_balance_to_withdraw_for_builder"]
  hlow : ∀ ev ∈ evs, (e.state.sp - ev.low).toNat ≤ 112

  fullLeaf : ∃ beforeLeaf leaf, evs = beforeLeaf ++ leaf ∧ FullLeafChecked e m a fc leaf ∧
    beforeLeaf.map Event.pc = wordPCs e.base
      [bcs1Idx a.preset, bcs1Idx a.preset + 1, bcs1Idx a.preset + 2, bcs1Idx a.preset + 3,
       bcs1Idx a.preset + 4, bcs1Idx a.preset + 5, callWordIdx a.preset] ∧
    LeafControl e m a cBase (leaf.map Event.pc)

private theorem dwalk_final_eq_of_mk {prog : Arm64.Program}
    {mk1 mk2 : Arm64.Instr → Arm64.State → Event}
    {d : Nat} {s t t' : Arm64.State} {evs evs' : List Event}
    (h₁ : ∀ i st, (mk1 i st).pc = st.pc) (h₂ : ∀ i st, (mk2 i st).pc = st.pc)
    (a : DWalk prog mk1 d s t evs) (b : DWalk prog mk2 d s t' evs') :
    t = t' ∧ evs.map Event.pc = evs'.map Event.pc := by
  induction a generalizing t' evs' with
  | last running fetched isret alive =>
    cases b with
    | last _ fetched' _ _ =>
      rw [fetched] at fetched'; cases fetched'
      exact ⟨rfl, by simp only [List.map_cons, List.map_nil, h₁, h₂]⟩
    | step _ fetched' inner _ =>
      rw [fetched] at fetched'; cases fetched'; exact absurd ⟨isret, rfl⟩ inner
  | step running fetched inner rest ih =>
    cases b with
    | last _ fetched' isret _ =>
      rw [fetched] at fetched'; cases fetched'; exact absurd ⟨isret, rfl⟩ inner
    | step _ fetched' _ rest' =>
      rw [fetched] at fetched'; cases fetched'
      obtain ⟨hfinal, hpcs⟩ := ih rest'
      exact ⟨hfinal, by simp only [List.map_cons, h₁, h₂, hpcs]⟩

private theorem preCall_and_callee_run (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (s0 : Arm64.State) (cBase : BitVec 64)
    (hadm : Contract.Admissible (argsList a) 112 (spec.readable m a) (spec.writable m a) e m)
    (htb : e.textBytes = 4 * (presetWords a.preset).size)
    (hReach : CallReach (e.base + BitVec.ofNat 64 (4 * callWordIdx a.preset)) cBase)
    (hCName : e.calleeName cBase = "lantern_get_pending_balance_to_withdraw_for_builder")
    (hCLoad0 : (Arm64.Program.ofWords cBase (CalleeTrace.presetWords a.preset).toList).CodeLoaded e.state.mem)
    (hCNotStk : ∀ q, Within cBase.toNat (4 * (CalleeTrace.presetWords a.preset).size) q → ¬stack e q)
    (hProg : e.prog = Arm64.Program.ofWords e.base (linkedWords a.preset e.base cBase))
    (hmk : e.mkEvent = mkEvent)
    (hload : e.prog.CodeLoaded s0.mem)
    (hrun : s0.status = .Running)
    (hsp : s0.sp = e.state.sp - 112#64)
    (hpc : s0.pc = e.base + BitVec.ofNat 64 (4 * (match a.preset with | .mainnet => 22 | .minimal => 18)))
    (hc : s0.pstate.c = false)
    (hperm : ∀ q, s0.mem.perm q = e.state.mem.perm q)
    (hlazy : ∀ q, e.state.mem.isLazyFree q = false → s0.mem.isLazyFree q = false)
    (hagree_nonstack : ∀ q, ¬stack e q → ¬Within a.out 8 q → s0.mem.read8 q = m q)
    (hout0 : ∀ j < 8, s0.mem.read8 (addr (a.out + j)) = 0#8)
    (hsaved29 : s0.mem.read64 (e.state.sp - 112#64) = e.state.readReg64 (argReg 29))
    (hsaved30 : s0.mem.read64 (e.state.sp - 104#64) = e.state.readReg64 (argReg 30))
    (hsaved19 : s0.mem.read64 (e.state.sp - 96#64) = e.state.readReg64 (argReg 19))
    (hsaved20 : s0.mem.read64 (e.state.sp - 88#64) = e.state.readReg64 (argReg 20))
    (hsaved21 : s0.mem.read64 (e.state.sp - 80#64) = e.state.readReg64 (argReg 21))
    (hsaved22 : s0.mem.read64 (e.state.sp - 72#64) = e.state.readReg64 (argReg 22))
    (hsaved23 : s0.mem.read64 (e.state.sp - 64#64) = e.state.readReg64 (argReg 23))
    (hsaved24 : s0.mem.read64 (e.state.sp - 56#64) = e.state.readReg64 (argReg 24))
    (hsaved25 : s0.mem.read64 (e.state.sp - 48#64) = e.state.readReg64 (argReg 25))
    (hsaved26 : s0.mem.read64 (e.state.sp - 40#64) = e.state.readReg64 (argReg 26))
    (hsaved27 : s0.mem.read64 (e.state.sp - 32#64) = e.state.readReg64 (argReg 27))
    (hsaved28 : s0.mem.read64 (e.state.sp - 24#64) = e.state.readReg64 (argReg 28))
    (_hx18 : s0.readReg64 (argReg 18) = e.state.readReg64 (argReg 18))
    (hx19 : s0.readReg64 (.gpr 19#5) = addr a.state)
    (hx20 : s0.readReg64 (.gpr 20#5) = addr a.builderIndex)
    (hx21 : s0.readReg64 (.gpr 21#5) = addr a.bidAmount)
    (hx22 : s0.readReg64 (.gpr 22#5) = addr a.out)
    (hent : spec.entry m a) (extra : ExtraArgRegs e.state s0) :
    ∃ fc evs, PreCallOut e m a s0 fc evs cBase := by
  have h112 : 112 ≤ e.state.sp.toNat := hadm.stackRoom
  have hstackBytes : e.stackBytes = 112 := hadm.stackBytes
  have hfetch := fun (idx : Nat) (hidx : idx < (presetWords a.preset).size)
      (hne : idx ≠ callWordIdx a.preset) ins hdec =>
    caller_fetchAt_ne hProg ⟨idx, hidx⟩ hne s0.mem hload ins hdec
  let bcsIdx : Nat := bcs1Idx a.preset
  have hbcs_idx_eq : callWordIdx a.preset = bcsIdx + 6 := by
    change callWordIdx a.preset = bcs1Idx a.preset + 6; cases a.preset <;> rfl
  have hsz_bcs : bcsIdx + 6 < (presetWords a.preset).size := by
    change bcs1Idx a.preset + 6 < (presetWords a.preset).size; cases a.preset <;> decide
  have hne_pre : ∀ k ≤ 5, bcsIdx + k ≠ callWordIdx a.preset := fun k hk => by omega
  have hpre_decs :
      (∃ off, decode ((presetWords a.preset)[bcs1Idx a.preset]'(by cases a.preset <;> decide)) = some (iBcs off)) ∧
      decode ((presetWords a.preset)[bcs1Idx a.preset + 1]'(by cases a.preset <;> decide)) = some iMovzSz ∧
      decode ((presetWords a.preset)[bcs1Idx a.preset + 2]'(by cases a.preset <;> decide)) = some iMadd ∧
      decode ((presetWords a.preset)[bcs1Idx a.preset + 3]'(by cases a.preset <;> decide)) = some (iMov 0 19) ∧
      decode ((presetWords a.preset)[bcs1Idx a.preset + 4]'(by cases a.preset <;> decide)) = some (iMov 1 20) ∧
      decode ((presetWords a.preset)[bcs1Idx a.preset + 5]'(by cases a.preset <;> decide)) = some iAddTmp := by
    clear hbcs_idx_eq hsz_bcs hne_pre hfetch h112 hstackBytes bcsIdx
    cases a.preset
    · exact ⟨⟨0xc8#64, dec_m22⟩, dec_m23, dec_m24, dec_m25, dec_m26, dec_m27⟩
    · exact ⟨⟨0xb8#64, dec_n18⟩, dec_n19, dec_n20, dec_n21, dec_n22, dec_n23⟩
  rcases hpre_decs with ⟨⟨bcsOff, hdec_bcs⟩, hd1, hd2, hd3, hd4, hd5⟩
  -- Step 0: b.cs (not taken)
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = e.prog.evalInst (iBcs bcsOff) s0 := ⟨_, rfl⟩
  have hf0 : e.prog.fetchMem s0.mem s0.pc = some (iBcs bcsOff) := by
    rw [hpc]; exact hfetch bcsIdx (by omega) (hne_pre 0 (by omega)) _ hdec_bcs
  have hst1 := step_bcond_cs e.prog s0 bcsOff
  rw [← hs1, hc] at hst1
  simp only [Bool.false_eq_true, ↓reduceIte] at hst1
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (4 * (bcsIdx + 1)) := by
    change s1.pc = e.base + BitVec.ofNat 64 (4 * (bcs1Idx a.preset + 1))
    rw [hst1.1, hpc, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, bv64_add_ofNat]
    congr 2
  -- Step 1: movz x10, #0x60
  obtain ⟨s2, hs2⟩ : ∃ s2, s2 = e.prog.evalInst iMovzSz s1 := ⟨_, rfl⟩
  have hf1 : e.prog.fetchMem s1.mem s1.pc = some iMovzSz := by
    rw [hs1_pc, hst1.2.1]; exact hfetch _ (by omega) (hne_pre 1 (by omega)) _ hd1
  have hst2 := step_movz e.prog s1 10#5 (by decide) 0x60#16
  rw [← hs2] at hst2
  have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (4 * (bcsIdx + 2)) := by
    rw [hst2.1, hs1_pc, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, bv64_add_ofNat,
      show 4 * (bcsIdx + 1) + 4 = 4 * (bcsIdx + 2) by omega]
  -- Step 2: madd x9, x1, x10, x9
  obtain ⟨s3, hs3⟩ : ∃ s3, s3 = e.prog.evalInst iMadd s2 := ⟨_, rfl⟩
  have hf2 : e.prog.fetchMem s2.mem s2.pc = some iMadd := by
    rw [hs2_pc, hst2.2.1, hst1.2.1]; exact hfetch _ (by omega) (hne_pre 2 (by omega)) _ hd2
  have hst3 := step_madd e.prog s2 9#5 1#5 10#5 9#5 (by decide)
  rw [← hs3] at hst3
  have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (4 * (bcsIdx + 3)) := by
    rw [hst3.1, hs2_pc, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, bv64_add_ofNat,
      show 4 * (bcsIdx + 2) + 4 = 4 * (bcsIdx + 3) by omega]
  -- Step 3: mov x0, x19
  obtain ⟨s4, hs4⟩ : ∃ s4, s4 = e.prog.evalInst (iMov 0 19) s3 := ⟨_, rfl⟩
  have hf3 : e.prog.fetchMem s3.mem s3.pc = some (iMov 0 19) := by
    rw [hs3_pc, hst3.2.1, hst2.2.1, hst1.2.1]; exact hfetch _ (by omega) (hne_pre 3 (by omega)) _ hd3
  have hst4 := step_mov_reg e.prog s3 0#5 19#5 (by decide)
  change s4 = e.prog.evalInst (iMov 0#5 19#5) s3 at hs4
  rw [← hs4] at hst4
  have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (4 * (bcsIdx + 4)) := by
    rw [hst4.1, hs3_pc, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, bv64_add_ofNat,
      show 4 * (bcsIdx + 3) + 4 = 4 * (bcsIdx + 4) by omega]
  -- Step 4: mov x1, x20
  obtain ⟨s5, hs5⟩ : ∃ s5, s5 = e.prog.evalInst (iMov 1 20) s4 := ⟨_, rfl⟩
  have hf4 : e.prog.fetchMem s4.mem s4.pc = some (iMov 1 20) := by
    rw [hs4_pc, hst4.2.1, hst3.2.1, hst2.2.1, hst1.2.1]; exact hfetch _ (by omega) (hne_pre 4 (by omega)) _ hd4
  have hst5 := step_mov_reg e.prog s4 1#5 20#5 (by decide)
  change s5 = e.prog.evalInst (iMov 1#5 20#5) s4 at hs5
  rw [← hs5] at hst5
  have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 (4 * (bcsIdx + 5)) := by
    rw [hst5.1, hs4_pc, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, bv64_add_ofNat,
      show 4 * (bcsIdx + 4) + 4 = 4 * (bcsIdx + 5) by omega]
  -- Step 5: add x2, sp, #0x60
  obtain ⟨s6, hs6⟩ : ∃ s6, s6 = e.prog.evalInst iAddTmp s5 := ⟨_, rfl⟩
  have hf5 : e.prog.fetchMem s5.mem s5.pc = some iAddTmp := by
    rw [hs5_pc, hst5.2.1, hst4.2.1, hst3.2.1, hst2.2.1, hst1.2.1]
    exact hfetch _ (by omega) (hne_pre 5 (by omega)) _ hd5
  have hst6 := step_add_sp_imm e.prog s5 2#5 (by decide) 0x60#12
  rw [← hs6] at hst6
  have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 (4 * callWordIdx a.preset) := by
    rw [hst6.1, hs5_pc, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, bv64_add_ofNat,
      hbcs_idx_eq, show 4 * (bcsIdx + 5) + 4 = 4 * (bcsIdx + 6) by omega]
  have hs6_mem : s6.mem = s0.mem := by
    rw [hst6.2.1, hst5.2.1, hst4.2.1, hst3.2.1, hst2.2.1, hst1.2.1]
  have hs6_run : s6.status = .Running := by
    rw [hst6.2.2.1, hst5.2.2.1, hst4.2.2.1, hst3.2.2.1, hst2.2.2.1, hst1.2.2.1, hrun]
  have hs6_sp : s6.sp = e.state.sp - 112#64 := by
    rw [hst6.2.2.2.1, hst5.2.2.2.1, hst4.2.2.2.1, hst3.2.2.2.1, hst2.2.2.2.1, hst1.2.2.2.1, hsp]
  have hs6_reg_keep : ∀ k : BitVec 5, k ≠ 10#5 → k ≠ 9#5 → k ≠ 0#5 → k ≠ 1#5 → k ≠ 2#5 →
      s6.readReg64 (.gpr k) = s0.readReg64 (.gpr k) := fun k hk10 hk9 hk0 hk1 hk2 => by
    rw [hst6.2.2.2.2.2.2 k hk2, hst5.2.2.2.2.2.2 k hk1, hst4.2.2.2.2.2.2 k hk0,
        hst3.2.2.2.2.2.2 k hk9, hst2.2.2.2.2.2.2 k hk10, hst1.2.2.2.2.2 k]
  have hs6_x0 : s6.readReg64 (.gpr 0#5) = addr a.state := by
    rw [hst6.2.2.2.2.2.2 _ (by decide), hst5.2.2.2.2.2.2 _ (by decide), hst4.2.2.2.2.2.1,
        hst3.2.2.2.2.2.2 _ (by decide), hst2.2.2.2.2.2.2 _ (by decide), hst1.2.2.2.2.2 19#5, hx19]
  have hs6_x1 : s6.readReg64 (.gpr 1#5) = addr a.builderIndex := by
    rw [hst6.2.2.2.2.2.2 _ (by decide), hst5.2.2.2.2.2.1, hst4.2.2.2.2.2.2 _ (by decide),
        hst3.2.2.2.2.2.2 _ (by decide), hst2.2.2.2.2.2.2 _ (by decide), hst1.2.2.2.2.2 20#5, hx20]
  have hs6_x2 : s6.readReg64 (.gpr 2#5) = e.state.sp - 16#64 := by
    rw [hst6.2.2.2.2.2.1, hst5.2.2.2.1, hst4.2.2.2.1, hst3.2.2.2.1, hst2.2.2.2.1, hst1.2.2.2.1, hsp]
    exact bv64_sub112_add_96 e.state.sp
  -- Step 6: bl cBase
  let callInstr : Arm64.Instr :=
    .bl ((callImm (e.base + BitVec.ofNat 64 (4 * callWordIdx a.preset)) cBase).signExtend 64 <<< 2)
  have hf6 : e.prog.fetchMem s6.mem s6.pc = some callInstr := by
    rw [hs6_pc, hs6_mem]; exact caller_fetchCall hProg hload
  obtain ⟨sc, hsc_def⟩ : ∃ sc, sc = e.prog.evalInst callInstr s6 := ⟨_, rfl⟩
  have hret_off : e.base + BitVec.ofNat 64 (4 * callWordIdx a.preset) + 4#64 =
      e.base + BitVec.ofNat 64 (4 * (callWordIdx a.preset + 1)) := by
    rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, bv64_add_ofNat,
      show 4 * callWordIdx a.preset + 4 = 4 * (callWordIdx a.preset + 1) by omega]
  have hsc_eq : sc = (s6.writeReg64 (.gpr 30#5)
      (e.base + BitVec.ofNat 64 (4 * (callWordIdx a.preset + 1)))).setPC cBase := by
    rw [hsc_def]; dsimp only [callInstr, Arm64.Program.evalInst, execInstWithSvc, Arm64.State.writeReg]
    have hpc_off : e.base + BitVec.ofNat 64 (4 * callWordIdx a.preset) +
        (callImm (e.base + BitVec.ofNat 64 (4 * callWordIdx a.preset)) cBase).signExtend 64 <<< 2 = cBase := hReach
    rw [hs6_pc, hpc_off, hret_off]
  have hsc_run : sc.status = .Running := by rw [hsc_eq]; exact hs6_run
  have hsc_pc : sc.pc = cBase := by rw [hsc_eq]; rfl
  have hsc_sp : sc.sp = e.state.sp - 112#64 := by rw [hsc_eq]; exact hs6_sp
  have hsc_mem : sc.mem = s0.mem := by rw [hsc_eq]; exact hs6_mem
  have hsc_x0 : sc.readReg64 (.gpr 0#5) = addr a.state := by
    rw [hsc_eq, readReg64_setPC, writeReg64_readReg64_diff _ 30#5 0#5 _ (by decide), hs6_x0]
  have hsc_x1 : sc.readReg64 (.gpr 1#5) = addr a.builderIndex := by
    rw [hsc_eq, readReg64_setPC, writeReg64_readReg64_diff _ 30#5 1#5 _ (by decide), hs6_x1]
  have hsc_x2 : sc.readReg64 (.gpr 2#5) = e.state.sp - 16#64 := by
    rw [hsc_eq, readReg64_setPC, writeReg64_readReg64_diff _ 30#5 2#5 _ (by decide), hs6_x2]
  have hsc_x30 : sc.readReg64 (argReg 30) = e.base + BitVec.ofNat 64 (4 * (callWordIdx a.preset + 1)) := by
    rw [hsc_eq, readReg64_setPC]; exact writeReg64_readReg64_same _ 30#5 (by decide) _
  have hsc_reg_keep : ∀ k : BitVec 5, k ≠ 30#5 → k ≠ 10#5 → k ≠ 9#5 → k ≠ 0#5 → k ≠ 1#5 → k ≠ 2#5 →
      sc.readReg64 (.gpr k) = s0.readReg64 (.gpr k) := fun k hk30 hk10 hk9 hk0 hk1 hk2 => by
    rw [hsc_eq, readReg64_setPC, writeReg64_readReg64_diff _ 30#5 k _ hk30,
        hs6_reg_keep k hk10 hk9 hk0 hk1 hk2]
  -- Build callee environments (eC1 with Callee.mkEv, eC2 with CalleeTrace.mkEv = Contract.mkEvent)
  let cProg := Arm64.Program.ofWords cBase (CalleeTrace.presetWords a.preset).toList
  have hcProg_len : cProg.code.length = 4 * (CalleeTrace.presetWords a.preset).size := by
    simp [cProg, ofWords_code_length]
  have hCLoad_sc : cProg.CodeLoaded sc.mem := by
    refine codeLoaded_of_mem_eq hCLoad0 (fun i hi => ?_) (fun p => hsc_mem ▸ hperm p)
      (fun p hp => hsc_mem ▸ hlazy p hp)
    have hcl0 := hCLoad0; rw [Arm64.Program.CodeLoaded] at hcl0
    have hcpl : cBase.toNat + cProg.code.length ≤ 2 ^ 64 := by
      have hcl_base : (Arm64.Program.ofWords cBase (CalleeTrace.presetWords a.preset).toList).base = cBase := rfl
      have hcl_len : (Arm64.Program.ofWords cBase (CalleeTrace.presetWords a.preset).toList).code.length = cProg.code.length := rfl
      rw [← hcl_base, ← hcl_len]
      exact hcl0.2.1
    have hwi : Within cBase.toNat (4 * (CalleeTrace.presetWords a.preset).size)
        (cBase + BitVec.ofNat 64 i) := by
      unfold Within
      rw [hcProg_len] at hi hcpl
      rw [BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
      omega
    have hns : ¬stack e (cBase + BitVec.ofNat 64 i) := hCNotStk _ hwi
    have hnw : ¬Within a.out 8 (cBase + BitVec.ofNat 64 i) := by
      intro hw
      have hw1 : spec.writable m a (cBase + BitVec.ofNat 64 i) := hw
      have hcw := (hadm.writePerm _ hw1).2
      have hrx : e.state.mem.perm (cBase + BitVec.ofNat 64 i) = some .rx :=
        (hcl0.2.2 i (by simpa [cProg, ofWords_code_length] using hi)).2.1
      simp only [Arm64.Memory.canWrite, Arm64.Memory.allPerm, Bool.and_eq_true, Bool.not_eq_true'] at hcw
      rw [hrx] at hcw
      revert hcw; decide
    change sc.mem.read8 (cBase + BitVec.ofNat 64 i) = e.state.mem.read8 (cBase + BitVec.ofNat 64 i)
    rw [hsc_mem, hagree_nonstack _ hns hnw, hadm.memory]
  let tmpOut : Nat := (e.state.sp - 16#64).toNat
  let cArgs : GetPendingBalanceToWithdrawForBuilder.Args := toCalleeArgs a tmpOut
  have ⟨htmpOut_fit, htmpOut_lt⟩ := tmpOut_fits e.state.sp h112
  have htmpOut_al : tmpOut % 8 = 0 := tmpOut_aligned e.state.sp h112 hadm.spAligned
  have htmp_in_stack : ∀ q, Within tmpOut 8 q → stack e q := tmpOut_in_stack e h112 hstackBytes
  have haddr_tmp : addr tmpOut = e.state.sp - 16#64 := by
    dsimp only [tmpOut, addr]; bv_omega
  have hcReadable_sub : ∀ q, GetPendingBalanceToWithdrawForBuilder.spec.readable m (toCalleeArgs a 0) q →
      spec.readable m a q := by
    intro q hq
    rcases hq with hq | hq | hq
    · exact Or.inl hq
    · exact Or.inr (Or.inr (Or.inl hq))
    · exact Or.inr (Or.inr (Or.inr (Or.inl hq)))
  have ⟨hsa, hsfit, _hbo_al, _hbo_ge, _hbpart, hwo_al, hwo_ge, hwpart,
    hbi_al, hbi_fit, _hbid_al, hbid_fit, hout_al, hout_fit,
    ha_st, _ha_b, ha_w, ha_bi, _ha_bid⟩ := hent
  have hsc_agree_readable : ∀ q, GetPendingBalanceToWithdrawForBuilder.spec.readable m (toCalleeArgs a 0) q →
      sc.mem.read8 q = m q := fun q hq => by
    have hns : ¬stack e q := fun hs => (hadm.stackApart q hs).2.1 (hcReadable_sub q hq)
    have hnw : ¬Within a.out 8 q := by
      intro hw
      rcases hq with hq | hq | hq
      · dsimp only [toCalleeArgs] at hq
        unfold Within at hw hq; unfold Apart at ha_st
        have : GetPendingBalanceToWithdrawForBuilder.beaconStateMinBytes a.preset ≤ beaconStateMinBytes a.preset := by
          cases a.preset <;> decide
        omega
      · unfold Within at hw hq; unfold Apart at ha_w
        have hw1 : GetPendingBalanceToWithdrawForBuilder.partOffset m (toCalleeArgs a 0) = withdrawalsPartOffset m a := rfl
        have hw2 : GetPendingBalanceToWithdrawForBuilder.partCount m (toCalleeArgs a 0) = withdrawalsPartCount m a := rfl
        have hw3 : GetPendingBalanceToWithdrawForBuilder.withdrawalMemBytes = CanBuilderCoverBid.withdrawalMemBytes := rfl
        rw [hw1, hw2, hw3] at hq
        dsimp only [toCalleeArgs] at hq
        omega
      · dsimp only [toCalleeArgs] at hq
        unfold Within at hw hq; unfold Apart at ha_bi; omega
    rw [hsc_mem]; exact hagree_nonstack q hns hnw
  have hsc_woff : GetPendingBalanceToWithdrawForBuilder.partOffset sc.mem.read8 cArgs =
      withdrawalsPartOffset m a := by
    apply u64At_eq_of_agree
    intro j hj
    apply hsc_agree_readable
    left; unfold Within
    have hlt_w : GetPendingBalanceToWithdrawForBuilder.builderPendingWithdrawalsOffset a.preset + 8 ≤
        GetPendingBalanceToWithdrawForBuilder.beaconStateMinBytes a.preset := by
      cases a.preset <;> decide
    have hlt_m : GetPendingBalanceToWithdrawForBuilder.beaconStateMinBytes a.preset ≤ beaconStateMinBytes a.preset := by
      cases a.preset <;> decide
    have hfit := hsfit; unfold Fits at hfit
    dsimp only [cArgs, toCalleeArgs]
    rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  have hsc_wcnt : GetPendingBalanceToWithdrawForBuilder.partCount sc.mem.read8 cArgs =
      withdrawalsPartCount m a := by
    apply u64At_eq_of_agree
    intro j hj
    apply hsc_agree_readable
    left; unfold Within
    have hlt_w : GetPendingBalanceToWithdrawForBuilder.builderPendingWithdrawalsCountOffset a.preset + 8 ≤
        GetPendingBalanceToWithdrawForBuilder.beaconStateMinBytes a.preset := by
      cases a.preset <;> decide
    have hlt_m : GetPendingBalanceToWithdrawForBuilder.beaconStateMinBytes a.preset ≤ beaconStateMinBytes a.preset := by
      cases a.preset <;> decide
    have hfit := hsfit; unfold Fits at hfit
    dsimp only [cArgs, toCalleeArgs]
    rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  have hcEntry : GetPendingBalanceToWithdrawForBuilder.spec.entry sc.mem.read8 cArgs := by
    dsimp only [GetPendingBalanceToWithdrawForBuilder.spec, GetPendingBalanceToWithdrawForBuilder.entry]
    refine ⟨hsa, hsfit, ?_, ?_, ?_, hbi_al, hbi_fit, htmpOut_al, htmpOut_fit, ?_, ?_, ?_⟩
    · rw [hsc_woff]; exact hwo_al
    · rw [hsc_woff]; exact hwo_ge
    · rw [hsc_woff, hsc_wcnt]; exact hwpart
    · exact apart_of_disjoint_aligned8 htmpOut_fit hsfit htmpOut_al hsa fun p hp1 hp2 =>
        (hadm.stackApart p (htmp_in_stack p hp1)).2.1 (Or.inl hp2)
    · rw [hsc_woff, hsc_wcnt]
      have hwo8 : (a.state + withdrawalsPartOffset m a) % 8 = 0 := by omega
      exact apart_of_disjoint_aligned8 htmpOut_fit hwpart htmpOut_al hwo8 fun p hp1 hp2 =>
        (hadm.stackApart p (htmp_in_stack p hp1)).2.1 (Or.inr (Or.inr (Or.inl hp2)))
    · exact apart_of_disjoint_aligned8 htmpOut_fit hbi_fit htmpOut_al hbi_al fun p hp1 hp2 =>
        (hadm.stackApart p (htmp_in_stack p hp1)).2.1 (Or.inr (Or.inr (Or.inr (Or.inl hp2))))
  have htp_eq : GetPendingBalanceToWithdrawForBuilder.twoPhaseOutcome sc.mem.read8 cArgs =
      GetPendingBalanceToWithdrawForBuilder.twoPhaseOutcome m (toCalleeArgs a 0) := by
    rw [twoPhaseOutcome_out_irrel sc.mem.read8 a tmpOut a.out, twoPhaseOutcome_out_irrel m a 0 a.out]
    symm
    apply twoPhaseOutcome_eq_of_agree
    · dsimp only [GetPendingBalanceToWithdrawForBuilder.entry, toCalleeArgs]
      have hmin_le : GetPendingBalanceToWithdrawForBuilder.beaconStateMinBytes a.preset ≤ beaconStateMinBytes a.preset := by
        cases a.preset <;> decide
      have ha_st_c : Apart a.out 8 a.state (GetPendingBalanceToWithdrawForBuilder.beaconStateMinBytes a.preset) := by
        unfold Apart at ha_st ⊢; omega
      exact ⟨hsa, hsfit, hwo_al, hwo_ge, hwpart, hbi_al, hbi_fit, hout_al, hout_fit, ha_st_c, ha_w, ha_bi⟩
    · intro p hp; exact (hsc_agree_readable p hp).symm
  have hct_pub_eq :
      CalleeTrace.expectedAccesses sc.mem.read8 cArgs =
        CalleeTrace.expectedAccesses m (toCalleeArgs a tmpOut) ∧
      CalleeTrace.expectedSteps sc.mem.read8 cArgs =
        CalleeTrace.expectedSteps m (toCalleeArgs a tmpOut) := by
    apply CalleeTrace.full_pub_eq hcEntry
    intro p hp _
    rcases hp with hq | hq | hq
    · exact hsc_agree_readable p (Or.inl hq)
    · rw [hsc_woff, hsc_wcnt] at hq
      exact hsc_agree_readable p (Or.inr (Or.inl hq))
    · exact hsc_agree_readable p (Or.inr (Or.inr hq))
  have hct_steps_irrel :
      CalleeTrace.expectedSteps m (toCalleeArgs a tmpOut) =
        CalleeTrace.expectedSteps m (toCalleeArgs a 0) :=
    CalleeTrace.expectedSteps_out_irrel m (toCalleeArgs a tmpOut) (toCalleeArgs a 0) rfl rfl rfl
  -- Construct eC1 and eC2
  let cProg1 := Arm64.Program.ofWords cBase
    (Lantern.Proofs.ARM64.lantern_get_pending_balance_to_withdraw_for_builder.presetWords a.preset).toList
  have hcw_eq : Lantern.Proofs.ARM64.lantern_get_pending_balance_to_withdraw_for_builder.presetWords a.preset =
      CalleeTrace.presetWords a.preset := by cases a.preset <;> rfl
  have hcProg1_eq : cProg1 = cProg := by simp [cProg1, cProg, hcw_eq]
  let eC1 : Contract.Env :=
    { state := sc
      prog := cProg1
      base := cBase
      textBytes := 4 * (Lantern.Proofs.ARM64.lantern_get_pending_balance_to_withdraw_for_builder.presetWords a.preset).size
      calleeName := fun _ => ""
      mkEvent := Lantern.Proofs.ARM64.lantern_get_pending_balance_to_withdraw_for_builder.mkEv
      stackBytes := 0
      entryOffset := 0 }
  let eC2 : Contract.Env :=
    { state := sc
      prog := cProg
      base := cBase
      textBytes := 4 * (CalleeTrace.presetWords a.preset).size
      calleeName := fun _ => ""
      mkEvent := CalleeTrace.mkEv
      stackBytes := 0
      entryOffset := 0 }
  have hcAdm_core : Contract.Admissible (GetPendingBalanceToWithdrawForBuilder.argsList cArgs) 0
      (GetPendingBalanceToWithdrawForBuilder.spec.readable sc.mem.read8 cArgs)
      (GetPendingBalanceToWithdrawForBuilder.spec.writable sc.mem.read8 cArgs) eC1 sc.mem.read8 :=
    { loaded := by change cProg1.CodeLoaded sc.mem; rw [hcProg1_eq]; exact hCLoad_sc
      placed := by
        have hcl := hCLoad_sc; rw [Arm64.Program.CodeLoaded] at hcl
        show cBase.toNat + 4 * (Lantern.Proofs.ARM64.lantern_get_pending_balance_to_withdraw_for_builder.presetWords a.preset).size ≤ 2 ^ 64
        rw [hcw_eq, ← hcProg_len]; exact hcl.2.1
      running := hsc_run
      pc := by simp [eC1, hsc_pc]
      memory := fun _ => rfl
      argCount := by simp [GetPendingBalanceToWithdrawForBuilder.argsList]
      argRegs := fun i hi => by
        have hi3 : i < 3 := by simpa [GetPendingBalanceToWithdrawForBuilder.argsList] using hi
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
        · exact hsc_x0
        · exact hsc_x1
        · change sc.readReg64 (.gpr 2#5) = BitVec.ofNat 64 tmpOut; rw [hsc_x2, ← haddr_tmp]
      argFit := fun x hx => by
        simp only [GetPendingBalanceToWithdrawForBuilder.argsList, List.mem_cons,
          List.not_mem_nil, or_false] at hx
        dsimp [cArgs, toCalleeArgs] at hx
        rcases hx with rfl | rfl | rfl
        · have : 0 < beaconStateMinBytes a.preset := by cases a.preset <;> decide
          unfold Fits at hsfit; omega
        · unfold Fits at hbi_fit; omega
        · exact htmpOut_lt
      spAligned := by
        change sc.sp.toNat % 16 = 0
        rw [hsc_sp, show (e.state.sp - 112#64).toNat = e.state.sp.toNat - 112 from by bv_omega]
        have h16 := hadm.spAligned; omega
      stackBytes := rfl
      stackRoom := by dsimp only [eC1]; exact Nat.zero_le _
      stackApart := fun p hp => by
        exfalso; unfold stack at hp
        change sc.sp.toNat - 0 ≤ p.toNat ∧ p.toNat < sc.sp.toNat at hp; omega
      dataApart := fun p hp => by
        have hwi : Within cBase.toNat (4 * (CalleeTrace.presetWords a.preset).size) p → ¬stack e p :=
          hCNotStk p
        intro himg
        apply hwi _ (htmp_in_stack p hp)
        simpa [image, eC1, hcw_eq] using himg
      stackPerm := fun p hp => by
        exfalso; unfold stack at hp
        change sc.sp.toNat - 0 ≤ p.toNat ∧ p.toNat < sc.sp.toNat at hp; omega
      readPerm := fun p hp => by
        have hns_r : spec.readable m a p := by
          rcases hp with hq | hq | hq
          · exact Or.inl hq
          · rw [hsc_woff, hsc_wcnt] at hq; exact Or.inr (Or.inr (Or.inl hq))
          · exact Or.inr (Or.inr (Or.inr (Or.inl hq)))
        exact canRead_of_perm_mono (fun q => hsc_mem ▸ hperm q)
          (fun q hq => hsc_mem ▸ hlazy q hq) p 1 (hadm.readPerm p hns_r)
      writePerm := fun p hp => by
        have hstk : stack e p := htmp_in_stack p hp
        have hpm := hadm.stackPerm p hstk
        refine ⟨canRead_of_perm_mono (fun q => hsc_mem ▸ hperm q)
            (fun q hq => hsc_mem ▸ hlazy q hq) p 1 hpm.1, ?_⟩
        rw [canWrite_of_perm_eq (fun q => hsc_mem ▸ hperm q)]
        exact hpm.2 }
  have hcAdm2 : Contract.Admissible (GetPendingBalanceToWithdrawForBuilder.argsList cArgs) 0
      (GetPendingBalanceToWithdrawForBuilder.spec.readable sc.mem.read8 cArgs)
      (GetPendingBalanceToWithdrawForBuilder.spec.writable sc.mem.read8 cArgs) eC2 sc.mem.read8 :=
    { hcAdm_core with
      loaded := hCLoad_sc
      placed := by simpa [eC1, eC2, hcw_eq] using hcAdm_core.placed
      dataApart := fun p hp himg => hcAdm_core.dataApart p hp (by simpa [image, eC1, eC2, hcw_eq] using himg) }
  have hcVar1 : Lantern.Proofs.ARM64.lantern_get_pending_balance_to_withdraw_for_builder.VariantMatch eC1 a.preset := by
    cases hp : a.preset
    · refine ⟨⟨none, .mainnet, some .gloas, 0⟩,
        by simp [Lantern.Models.ARM64.lantern_get_pending_balance_to_withdraw_for_builder.variants], rfl, ?_⟩
      simp [Lantern.Proofs.ARM64.lantern_get_pending_balance_to_withdraw_for_builder.HasImage,
        Lantern.Proofs.ARM64.lantern_get_pending_balance_to_withdraw_for_builder.variantWords,
        Lantern.Proofs.ARM64.lantern_get_pending_balance_to_withdraw_for_builder.presetWords, eC1, cProg1, hp]
    · refine ⟨⟨none, .minimal, some .gloas, 1⟩,
        by simp [Lantern.Models.ARM64.lantern_get_pending_balance_to_withdraw_for_builder.variants], rfl, ?_⟩
      simp [Lantern.Proofs.ARM64.lantern_get_pending_balance_to_withdraw_for_builder.HasImage,
        Lantern.Proofs.ARM64.lantern_get_pending_balance_to_withdraw_for_builder.variantWords,
        Lantern.Proofs.ARM64.lantern_get_pending_balance_to_withdraw_for_builder.presetWords, eC1, cProg1, hp]
  have hcVar2 : CalleeTrace.VariantMatch eC2 a.preset := by
    cases hp : a.preset
    · refine ⟨⟨none, .mainnet, some .gloas, 0⟩,
        by simp [Lantern.Models.ARM64.lantern_get_pending_balance_to_withdraw_for_builder.variants], rfl, ?_⟩
      simp [CalleeTrace.HasImage, CalleeTrace.variantWords, CalleeTrace.presetWords, eC2, cProg, hp]
    · refine ⟨⟨none, .minimal, some .gloas, 1⟩,
        by simp [Lantern.Models.ARM64.lantern_get_pending_balance_to_withdraw_for_builder.variants], rfl, ?_⟩
      simp [CalleeTrace.HasImage, CalleeTrace.variantWords, CalleeTrace.presetWords, eC2, cProg, hp]
  have hcAdm1 : Lantern.ARM64.lantern_get_pending_balance_to_withdraw_for_builder.machine.admissible
      eC1 sc.mem.read8 cArgs := by
    refine ⟨⟨?_, hcAdm_core⟩, hcVar1⟩
    rcases hcVar1 with ⟨v, hv, _, himg⟩
    exact ⟨v, hv, himg⟩
  obtain ⟨⟨fc, rc, evsC1, hwalkC1, hprojC1⟩, hUniqueC⟩ :=
    Lantern.ARM64.lantern_get_pending_balance_to_withdraw_for_builder.equal
      eC1 sc.mem.read8 cArgs hcEntry hcAdm1
  have ⟨_hGuarC0, hRetC⟩ := hUniqueC fc rc ⟨evsC1, hwalkC1, hprojC1⟩
  obtain ⟨fc2, evsC2, hwalkC2, hC2_acc, hC2_len, hC2_all, _hC2_perm, _hC2_lazy, hC2_none, hC2_some⟩ :=
    CalleeTrace.callee_trace_run eC2 sc.mem.read8 cArgs hcEntry hcAdm2 hcVar2
  have hwalkC1_in_cProg : DWalk cProg eC1.mkEvent 0 sc fc evsC1 := by
    rw [← hcProg1_eq]; exact hwalkC1
  obtain ⟨rfl, hLeafPCs⟩ := dwalk_final_eq_of_mk (fun _ _ => rfl) (fun _ _ => rfl) hwalkC1_in_cProg hwalkC2
  have fullLeaf : FullLeafChecked e m a fc evsC2 := by
    intro full same layout fullGrant
    cases same
    have hentry := leafAbiEntryOfScratch layout htmpOut_al htmpOut_fit
      (fun q hq hs => (fullGrant q hs).2 (htmp_in_stack q hq))
      (fun q hq hi => (hadm.stackApart q (htmp_in_stack q hq)).2.1 (Or.inr (Or.inr (Or.inr (Or.inl hi)))))
    have hentry' := leafAbiEntry_transfer hentry hsc_woff hsc_wcnt
    have hadm' : leafABIMachine.admissible eC1 sc.mem.read8 (leafAbiArgs full tmpOut) := by
      refine ⟨hcAdm1, fun q hq => ⟨?_, ?_⟩⟩
      · exact canRead_of_perm_mono (fun q => hsc_mem ▸ hperm q)
          (fun q hq => hsc_mem ▸ hlazy q hq) q 1 (fullGrant q hq).1
      · intro hstack
        change sc.sp.toNat - 0 ≤ q.toNat ∧ q.toNat < sc.sp.toNat at hstack
        omega
    have checked := (Lantern.ARM64.lantern_get_pending_balance_to_withdraw_for_builder.ABI.equal
      eC1 sc.mem.read8 (leafAbiArgs full tmpOut) hentry' hadm').2 fc (project eC1 fc evsC1)
        ⟨evsC1, hwalkC1, rfl⟩
    exact ⟨eC1, evsC1, hentry', hadm', hwalkC1, hLeafPCs, checked⟩
  have calleeFloating : floatingState fc = floatingState sc :=
    Lantern.Proofs.ARM64.lantern_get_pending_balance_to_withdraw_for_builder.exec_preserves_floatingState
      eC1 sc.mem.read8 cArgs hcEntry hcAdm1 ⟨evsC1, hwalkC1, hprojC1⟩
  have hfc_pc : fc.pc = e.base + BitVec.ofNat 64 (4 * (callWordIdx a.preset + 1)) :=
    hRetC.1.trans hsc_x30
  have hfc_sp : fc.sp = e.state.sp - 112#64 := hRetC.2.1.trans hsc_sp
  have hfc_run : fc.status = .Running := hwalkC2.alive
  have hfc_mem_cases :
      (GetPendingBalanceToWithdrawForBuilder.twoPhaseOutcome m (toCalleeArgs a 0) = none →
        fc.readReg64 (.gpr 0#5) = 4#64 ∧ fc.mem = s0.mem) ∧
      (∀ pending, GetPendingBalanceToWithdrawForBuilder.twoPhaseOutcome m (toCalleeArgs a 0) = some pending →
        pending < 2 ^ 64 ∧ fc.readReg64 (.gpr 0#5) = 0#64 ∧
        fc.mem = s0.mem.write64 (e.state.sp - 16#64) (BitVec.ofNat 64 pending)) := by
    refine ⟨fun hnone => ?_, fun pending hsome => ?_⟩
    · rw [← htp_eq] at hnone
      obtain ⟨hx0c, hmc⟩ := hC2_none hnone
      exact ⟨hx0c, hmc.trans hsc_mem⟩
    · rw [← htp_eq] at hsome
      obtain ⟨hltp, hx0c, hmc⟩ := hC2_some pending hsome
      dsimp only [cArgs, toCalleeArgs] at hmc
      exact ⟨hltp, hx0c, hmc.trans (by rw [hsc_mem, haddr_tmp])⟩
  have hfc_perm : ∀ q, fc.mem.perm q = s0.mem.perm q := fun q => by
    cases htp : GetPendingBalanceToWithdrawForBuilder.twoPhaseOutcome m (toCalleeArgs a 0) with
    | none => rw [(hfc_mem_cases.1 htp).2]
    | some pending => rw [(hfc_mem_cases.2 pending htp).2.2, perm_write64]
  have hfc_lazy : ∀ q, s0.mem.isLazyFree q = false → fc.mem.isLazyFree q = false := fun q hq => by
    cases htp : GetPendingBalanceToWithdrawForBuilder.twoPhaseOutcome m (toCalleeArgs a 0) with
    | none => rw [(hfc_mem_cases.1 htp).2]; exact hq
    | some pending => rw [(hfc_mem_cases.2 pending htp).2.2]; exact isLazyFree_write64_false _ _ _ _ hq
  have hfc_read_outside_tmp : ∀ q, (∀ k < 8, q ≠ e.state.sp - 16#64 + BitVec.ofNat 64 k) →
      fc.mem.read8 q = s0.mem.read8 q := fun q hq => by
    cases htp : GetPendingBalanceToWithdrawForBuilder.twoPhaseOutcome m (toCalleeArgs a 0) with
    | none => rw [(hfc_mem_cases.1 htp).2]
    | some pending =>
      rw [(hfc_mem_cases.2 pending htp).2.2]
      exact read8_write64_ne_of_forall s0.mem (e.state.sp - 16#64) (BitVec.ofNat 64 pending) q hq
  have hfc_read64_slot : ∀ off, off ≤ 88 →
      fc.mem.read64 (e.state.sp - 112#64 + BitVec.ofNat 64 off) =
        s0.mem.read64 (e.state.sp - 112#64 + BitVec.ofNat 64 off) := fun off hoff => by
    cases htp : GetPendingBalanceToWithdrawForBuilder.twoPhaseOutcome m (toCalleeArgs a 0) with
    | none => rw [(hfc_mem_cases.1 htp).2]
    | some pending =>
      rw [(hfc_mem_cases.2 pending htp).2.2, ← haddr_tmp]
      apply read64_write64_disjoint
      exact tmpOut_disj_slot e.state.sp h112 off hoff
  have hfc_load : e.prog.CodeLoaded fc.mem := by
    refine codeLoaded_of_mem_eq hload (fun i hi => ?_) hfc_perm hfc_lazy
    apply hfc_read_outside_tmp
    intro k hk heq
    have hstk_q : stack e (e.prog.base + BitVec.ofNat 64 i) := by
      rw [heq]; apply htmp_in_stack
      have hfit := htmpOut_fit; unfold Fits at hfit
      unfold Within; rw [← haddr_tmp, addr_add_nat _ k (by omega), addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega
    have hpe : e.prog.base = e.base := by rw [hProg]; rfl
    have hte : e.prog.code.length = e.textBytes := by
      rw [hProg, ofWords_code_length, linkedWords_length, htb]
    have hpl := hadm.placed
    have hi_lt : i < 2 ^ 64 := by rw [hte] at hi; omega
    have himg_q : image e (e.prog.base + BitVec.ofNat 64 i) := by
      unfold image Within
      rw [hpe, BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hi_lt,
        Nat.mod_eq_of_lt (by rw [← hte] at hpl; omega)]
      rw [hte] at hi; omega
    exact (hadm.stackApart _ hstk_q).1 himg_q
  have hfc_saved_reg : ∀ k, (19 ≤ k ∧ k ≤ 28 ∨ k = 18) →
      fc.readReg64 (argReg k) = sc.readReg64 (argReg k) := fun k hk => by
    rcases hk with ⟨h1, h2⟩ | rfl
    · exact hRetC.2.2.1 k h1 (by omega)
    · exact hRetC.2.2.2
  have hfc_agree_nonstack : ∀ q, ¬stack e q → ¬Within a.out 8 q → fc.mem.read8 q = m q := fun q hns hnw => by
    rw [hfc_read_outside_tmp q (fun k hk heq => hns (by
      rw [heq]; apply htmp_in_stack
      have hfit := htmpOut_fit; unfold Fits at hfit
      unfold Within; rw [← haddr_tmp, addr_add_nat _ k (by omega), addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega))]
    exact hagree_nonstack q hns hnw
  have hfc_hout0 : ∀ j < 8, fc.mem.read8 (addr (a.out + j)) = 0#8 := fun j hj => by
    have hwi : Within a.out 8 (addr (a.out + j)) := by
      have hout_fit := hent.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      unfold Within; unfold Fits at hout_fit
      rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    rw [hfc_read_outside_tmp _ (fun k hk heq => by
      have hstk : stack e (addr (a.out + j)) := by
        rw [heq]; apply htmp_in_stack
        have hfit := htmpOut_fit; unfold Fits at hfit
        unfold Within; rw [← haddr_tmp, addr_add_nat _ k (by omega), addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        omega
      exact (hadm.stackApart _ hstk).2.2 hwi)]
    exact hout0 j hj
  let evsPre : List Event :=
    [e.mkEvent (iBcs bcsOff) s0, e.mkEvent iMovzSz s1, e.mkEvent iMadd s2,
     e.mkEvent (iMov 0 19) s3, e.mkEvent (iMov 1 20) s4, e.mkEvent iAddTmp s5,
     e.mkEvent callInstr s6]
  have hevsPre_acc : evsPre.flatMap Event.accesses = [] := by
    simp [evsPre, hmk, mkEvent, dataAccesses]
  have hevsPre_calls : calls e evsPre = ["lantern_get_pending_balance_to_withdraw_for_builder"] := by
    unfold CallReach at hReach
    unfold calls
    simp only [evsPre, List.filterMap_cons, List.filterMap_nil, Option.map, hmk, mkEvent, hs6_pc, callInstr]
    rw [hReach, hCName]
  have hevsC_calls : calls e evsC2 = [] := by
    apply calls_eq_nil
    intro ev hev
    exact (hC2_all ev hev).2
  have hslot_eq : ∀ (off : Nat) (hoff : off ≤ 88) (orig : BitVec 64),
      s0.mem.read64 (e.state.sp - 112#64 + BitVec.ofNat 64 off) = orig →
      fc.mem.read64 (e.state.sp - 112#64 + BitVec.ofNat 64 off) = orig := by
    intro off hoff orig h0
    rw [hfc_read64_slot off hoff, h0]
  refine ⟨fc, evsPre ++ evsC2, ?_⟩
  refine ⟨?_, hfc_pc, hfc_sp, hfc_run, hfc_perm, hfc_lazy, hfc_load,
    (hfc_saved_reg 18 (Or.inr rfl)).trans (hsc_reg_keep 18#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)),
    (hfc_saved_reg 19 (Or.inl ⟨by omega, by omega⟩)).trans (Eq.trans (hsc_reg_keep 19#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) hx19),
    (hfc_saved_reg 20 (Or.inl ⟨by omega, by omega⟩)).trans (Eq.trans (hsc_reg_keep 20#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) hx20),
    (hfc_saved_reg 21 (Or.inl ⟨by omega, by omega⟩)).trans (Eq.trans (hsc_reg_keep 21#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) hx21),
    (hfc_saved_reg 22 (Or.inl ⟨by omega, by omega⟩)).trans (Eq.trans (hsc_reg_keep 22#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) hx22),
    (by have h := hslot_eq 0 (by decide) _ rfl; simp only [BitVec.add_zero] at h; exact h.trans hsaved29),
    (by have h := hslot_eq 8 (by decide) _ rfl; rw [bv64_sub112_add_le _ 8 (by decide), show BitVec.ofNat 64 (112 - 8) = 104#64 from rfl] at h; exact h.trans hsaved30),
    (by have h := hslot_eq 16 (by decide) _ rfl; rw [bv64_sub112_add_le _ 16 (by decide), show BitVec.ofNat 64 (112 - 16) = 96#64 from rfl] at h; exact h.trans hsaved19),
    (by have h := hslot_eq 24 (by decide) _ rfl; rw [bv64_sub112_add_le _ 24 (by decide), show BitVec.ofNat 64 (112 - 24) = 88#64 from rfl] at h; exact h.trans hsaved20),
    (by have h := hslot_eq 32 (by decide) _ rfl; rw [bv64_sub112_add_le _ 32 (by decide), show BitVec.ofNat 64 (112 - 32) = 80#64 from rfl] at h; exact h.trans hsaved21),
    (by have h := hslot_eq 40 (by decide) _ rfl; rw [bv64_sub112_add_le _ 40 (by decide), show BitVec.ofNat 64 (112 - 40) = 72#64 from rfl] at h; exact h.trans hsaved22),
    (by have h := hslot_eq 48 (by decide) _ rfl; rw [bv64_sub112_add_le _ 48 (by decide), show BitVec.ofNat 64 (112 - 48) = 64#64 from rfl] at h; exact h.trans hsaved23),
    (by have h := hslot_eq 56 (by decide) _ rfl; rw [bv64_sub112_add_le _ 56 (by decide), show BitVec.ofNat 64 (112 - 56) = 56#64 from rfl] at h; exact h.trans hsaved24),
    (by have h := hslot_eq 64 (by decide) _ rfl; rw [bv64_sub112_add_le _ 64 (by decide), show BitVec.ofNat 64 (112 - 64) = 48#64 from rfl] at h; exact h.trans hsaved25),
    (by have h := hslot_eq 72 (by decide) _ rfl; rw [bv64_sub112_add_le _ 72 (by decide), show BitVec.ofNat 64 (112 - 72) = 40#64 from rfl] at h; exact h.trans hsaved26),
    (by have h := hslot_eq 80 (by decide) _ rfl; rw [bv64_sub112_add_le _ 80 (by decide), show BitVec.ofNat 64 (112 - 80) = 32#64 from rfl] at h; exact h.trans hsaved27),
    (by have h := hslot_eq 88 (by decide) _ rfl; rw [bv64_sub112_add_le _ 88 (by decide), show BitVec.ofNat 64 (112 - 88) = 24#64 from rfl] at h; exact h.trans hsaved28),
    hfc_hout0, hfc_agree_nonstack, hfc_mem_cases.1, hfc_mem_cases.2,
    ?_, ?_, ?_, ?_, ⟨evsPre, evsC2, rfl, fullLeaf, ?_, ?_⟩⟩
  · intro f evsTail htail
    have h_comp : PreservingWalk e.prog e.mkEvent 1 sc f (evsC2 ++ evsTail) := by
      rw [hProg]
      have hmk_c : e.mkEvent = CalleeTrace.mkEv := by
        rw [hmk]; rfl
      rw [hmk_c]
      exact ⟨dwalk_compose_call (Nat.le_refl 1) hwalkC2 (by rw [← hProg, ← hmk_c]; exact htail.1),
        htail.2.trans calleeFloating⟩
    have h_bl : PreservingWalk e.prog e.mkEvent 0 s6 f (e.mkEvent callInstr s6 :: (evsC2 ++ evsTail)) :=
      ⟨.step hs6_run hf6 (by simp [isReturn])
        (by rw [depthAfter_call 0 (by simp [callInstr, isCall]), ← hsc_def]; exact h_comp.1),
        h_comp.2.trans (hsc_def.symm ▸ exec_preserves_floating _ _ _ (by rfl))⟩
    refine dwalk_flat_step_state hrun hf0 rfl rfl hs1 ?_
    refine dwalk_flat_step_state (by rw [hst1.2.2.1, hrun]) hf1 rfl rfl hs2 ?_
    refine dwalk_flat_step_state (by rw [hst2.2.2.1, hst1.2.2.1, hrun]) hf2 rfl rfl hs3 ?_
    refine dwalk_flat_step_state (by rw [hst3.2.2.1, hst2.2.2.1, hst1.2.2.1, hrun]) hf3 rfl rfl hs4 ?_
    refine dwalk_flat_step_state (by rw [hst4.2.2.1, hst3.2.2.1, hst2.2.2.1, hst1.2.2.1, hrun]) hf4 rfl rfl hs5 ?_
    exact dwalk_flat_step_state (by rw [hst5.2.2.1, hst4.2.2.1, hst3.2.2.1, hst2.2.2.1, hst1.2.2.1, hrun]) hf5 rfl rfl hs6 h_bl
  · simp only [evsPre, List.length_append, List.length_cons, List.length_nil]
    rw [hC2_len, hct_pub_eq.2, hct_steps_irrel]
  · rw [List.flatMap_append, hevsPre_acc, List.nil_append, hC2_acc, hct_pub_eq.1]
  · rw [calls_append, hevsPre_calls, hevsC_calls, List.append_nil]
  · intro ev hev; simp only [List.mem_append] at hev
    rcases hev with h1 | h2
    · simp only [evsPre, List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · rw [hmk]; dsimp only [mkEvent]; rw [hsp]; exact bv64_sub_sub112_toNat e.state.sp
      · rw [hmk]; dsimp only [mkEvent]; rw [hst1.2.2.2.1, hsp]; exact bv64_sub_sub112_toNat e.state.sp
      · rw [hmk]; dsimp only [mkEvent]; rw [hst2.2.2.2.1, hst1.2.2.2.1, hsp]; exact bv64_sub_sub112_toNat e.state.sp
      · rw [hmk]; dsimp only [mkEvent]; rw [hst3.2.2.2.1, hst2.2.2.2.1, hst1.2.2.2.1, hsp]; exact bv64_sub_sub112_toNat e.state.sp
      · rw [hmk]; dsimp only [mkEvent]; rw [hst4.2.2.2.1, hst3.2.2.2.1, hst2.2.2.2.1, hst1.2.2.2.1, hsp]; exact bv64_sub_sub112_toNat e.state.sp
      · rw [hmk]; dsimp only [mkEvent]; rw [hst5.2.2.2.1, hst4.2.2.2.1, hst3.2.2.2.1, hst2.2.2.2.1, hst1.2.2.2.1, hsp]; exact bv64_sub_sub112_toNat e.state.sp
      · rw [hmk]; dsimp only [mkEvent]; rw [hs6_sp]; exact bv64_sub_sub112_toNat e.state.sp
    · have hc_low := (hC2_all ev h2).1
      have hsc_sp_eq : eC2.state.sp = e.state.sp - 112#64 := hsc_sp
      rw [hsc_sp_eq] at hc_low
      rw [hc_low]; exact bv64_sub_sub112_toNat e.state.sp
  · simp only [evsPre, List.map_cons, List.map_nil, hmk, mkEvent, hpc, wordPCs,
      hs1_pc, hs2_pc, hs3_pc, hs4_pc, hs5_pc, hs6_pc, bcsIdx]
    cases a.preset <;> rfl
  · refine ⟨eC1, fc, evsC1, hcEntry, hcAdm1, rfl, rfl, rfl, rfl, hsc_pc, hsc_sp, hsc_x30, ?_, ?_,
      hwalkC1, hLeafPCs⟩
    · refine extra.trans ?_
      intro k low high
      rcases (by omega : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7)
      with rfl | rfl | rfl | rfl | rfl <;> exact hsc_reg_keep _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · have oldEntry : GetPendingBalanceToWithdrawForBuilder.entry m cArgs := by
        have current := hcEntry
        change GetPendingBalanceToWithdrawForBuilder.entry sc.mem.read8 cArgs at current
        unfold GetPendingBalanceToWithdrawForBuilder.entry at current ⊢
        rwa [hsc_woff, hsc_wcnt] at current
      apply GetPendingBalanceToWithdrawForBuilder.ABI.publicInputsAgree oldEntry
      intro q hq
      exact (hsc_agree_readable q hq.inFootprint).symm

/-! ### Post-Call Execution (`cbnz -> lookup #2 -> compute -> epilogue`) -/

private def okEpIdx : Preset → Nat
  | .mainnet => 57
  | .minimal => 49

private def ovTailIdx : Preset → Nat
  | .mainnet => 64
  | .minimal => 56

private def postCompIdx : Preset → Nat
  | .mainnet => 41
  | .minimal => 33

private def postcallAccesses (sp : BitVec 64) (m : Lantern.Reference.Memory) (a : Args) : List DataAccess :=
  if buildersCount m a ≤ builderIndexVal m a then []
  else match GetPendingBalanceToWithdrawForBuilder.twoPhaseOutcome m (toCalleeArgs a 0) with
  | none => []
  | some pending =>
    let base := [⟨false, addr a.builderIndex, 8⟩] ++ lookupAccesses m a ++
      [⟨false, addr (builderAddr m a (builderIndexVal m a) + builderBalanceOffset), 8⟩,
       ⟨false, sp - 16#64, 8⟩]
    if 2 ^ 64 ≤ minDepositAmount + pending then base
    else if builderBalance m a (builderIndexVal m a) < minDepositAmount + pending then base
    else base ++ [⟨false, addr a.bidAmount, 8⟩, ⟨true, addr a.out, 8⟩]

private def postcallSteps (m : Lantern.Reference.Memory) (a : Args) : Nat :=
  match GetPendingBalanceToWithdrawForBuilder.twoPhaseOutcome m (toCalleeArgs a 0) with
  | none => 8
  | some pending =>
    let lsteps := lookupSteps a.preset
    if 2 ^ 64 ≤ minDepositAmount + pending then 12 + lsteps + 8
    else if builderBalance m a (builderIndexVal m a) < minDepositAmount + pending then 14 + lsteps + 8
    else 20 + lsteps + 7

private theorem canWrite_succ (mem : Arm64.Memory) (p : BitVec 64) (n : Nat) :
    mem.canWrite p (n + 1) = (mem.canWrite p 1 && mem.canWrite (p + 1#64) n) := by
  simp [Arm64.Memory.canWrite, Arm64.Memory.allPerm, Bool.and_assoc]

private theorem canWrite8_of_canWrite1 (mem : Arm64.Memory) (base : Nat) (hfit : Fits base 8)
    (h : ∀ j < 8, mem.canWrite (addr (base + j)) 1 = true) :
    mem.canWrite (addr base) 8 = true := by
  unfold Fits at hfit
  have ha : ∀ j < 7, addr (base + j) + 1#64 = addr (base + (j + 1)) := fun j hj =>
    addr_add_nat (base + j) 1 (by omega)
  rw [show addr base = addr (base + 0) from rfl, canWrite_succ, h 0 (by omega), Bool.true_and, ha 0 (by omega),
      canWrite_succ, h 1 (by omega), Bool.true_and, ha 1 (by omega),
      canWrite_succ, h 2 (by omega), Bool.true_and, ha 2 (by omega),
      canWrite_succ, h 3 (by omega), Bool.true_and, ha 3 (by omega),
      canWrite_succ, h 4 (by omega), Bool.true_and, ha 4 (by omega),
      canWrite_succ, h 5 (by omega), Bool.true_and, ha 5 (by omega),
      canWrite_succ, h 6 (by omega), Bool.true_and, ha 6 (by omega)]
  exact h 7 (by omega)

private theorem builderBalance_fits (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hlt : builderIndexVal m a < buildersCount m a) :
    Fits (builderAddr m a (builderIndexVal m a) + builderBalanceOffset) 8 ∧
    ∀ j < 8, Within (a.state + buildersPartOffset m a) (builderMemBytes * buildersCount m a)
      (addr (builderAddr m a (builderIndexVal m a) + builderBalanceOffset + j)) := by
  have hpart := hent.2.2.2.2.1
  unfold Fits at hpart
  have hmul : builderMemBytes * builderIndexVal m a + builderBalanceOffset + 8 ≤
      builderMemBytes * buildersCount m a := by
    unfold builderMemBytes builderBalanceOffset
    have : 96 * (builderIndexVal m a + 1) ≤ 96 * buildersCount m a := Nat.mul_le_mul_left 96 hlt
    omega
  have hfit : Fits (builderAddr m a (builderIndexVal m a) + builderBalanceOffset) 8 := by
    unfold Fits builderAddr; omega
  refine ⟨hfit, fun j hj => ?_⟩
  unfold Within
  have hlt2 : builderAddr m a (builderIndexVal m a) + builderBalanceOffset + j < 2 ^ 64 := by
    change builderAddr m a (builderIndexVal m a) + builderBalanceOffset + 8 ≤ 2 ^ 64 at hfit; omega
  rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt2]
  unfold builderAddr; omega

private theorem postcall_ep_run (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    {cBase : BitVec 64}
    (hadm : Contract.Admissible (argsList a) 112 (spec.readable m a) (spec.writable m a) e m)
    (hProg : e.prog = Arm64.Program.ofWords e.base (linkedWords a.preset e.base cBase))
    (hmk : e.mkEvent = mkEvent)
    (s : Arm64.State) (epIdx : Nat)
    (_hsz_ep : epIdx + 6 < (presetWords a.preset).size)
    (hne_ep : ∀ k ≤ 6, epIdx + k ≠ callWordIdx a.preset)
    (hd0 : decode ((presetWords a.preset)[epIdx + 0]'(by omega)) = some iEpLdp5)
    (hd1 : decode ((presetWords a.preset)[epIdx + 1]'(by omega)) = some iEpLdp4)
    (hd2 : decode ((presetWords a.preset)[epIdx + 2]'(by omega)) = some iEpLdp3)
    (hd3 : decode ((presetWords a.preset)[epIdx + 3]'(by omega)) = some iEpLdp2)
    (hd4 : decode ((presetWords a.preset)[epIdx + 4]'(by omega)) = some iEpLdp1)
    (hd5 : decode ((presetWords a.preset)[epIdx + 5]'(by omega)) = some iEpLdp0)
    (hd6 : decode ((presetWords a.preset)[epIdx + 6]'(by omega)) = some iRet)
    (hs_run : s.status = .Running) (hs_sp : s.sp = e.state.sp - 112#64)
    (hs_pc : s.pc = e.base + BitVec.ofNat 64 (4 * epIdx))
    (hs_perm : ∀ q, s.mem.perm q = e.state.mem.perm q)
    (hs_lazy : ∀ q, e.state.mem.isLazyFree q = false → s.mem.isLazyFree q = false)
    (hs_s29 : s.mem.read64 (e.state.sp - 112#64) = e.state.readReg64 (argReg 29))
    (hs_s30 : s.mem.read64 (e.state.sp - 104#64) = e.state.readReg64 (argReg 30))
    (hs_s19 : s.mem.read64 (e.state.sp - 96#64) = e.state.readReg64 (argReg 19))
    (hs_s20 : s.mem.read64 (e.state.sp - 88#64) = e.state.readReg64 (argReg 20))
    (hs_s21 : s.mem.read64 (e.state.sp - 80#64) = e.state.readReg64 (argReg 21))
    (hs_s22 : s.mem.read64 (e.state.sp - 72#64) = e.state.readReg64 (argReg 22))
    (hs_s23 : s.mem.read64 (e.state.sp - 64#64) = e.state.readReg64 (argReg 23))
    (hs_s24 : s.mem.read64 (e.state.sp - 56#64) = e.state.readReg64 (argReg 24))
    (hs_s25 : s.mem.read64 (e.state.sp - 48#64) = e.state.readReg64 (argReg 25))
    (hs_s26 : s.mem.read64 (e.state.sp - 40#64) = e.state.readReg64 (argReg 26))
    (hs_s27 : s.mem.read64 (e.state.sp - 32#64) = e.state.readReg64 (argReg 27))
    (hs_s28 : s.mem.read64 (e.state.sp - 24#64) = e.state.readReg64 (argReg 28))
    (hs_s18 : s.readReg64 (argReg 18) = e.state.readReg64 (argReg 18))
    (hs_load : e.prog.CodeLoaded s.mem) :
    ∃ f evs, PreservingWalk e.prog e.mkEvent 0 s f evs ∧
      Returned e f ∧ f.readReg64 (.gpr 0#5) = s.readReg64 (.gpr 0#5) ∧
      f.mem = s.mem ∧ evs.length = 7 ∧
      (∀ ev ∈ evs, ev.target = none ∧ (e.state.sp - ev.low).toNat ≤ 112 ∧
        ∀ acc ∈ ev.accesses, acc.write = false ∧ ∀ q ∈ acc.addresses, stack e q) ∧
      evs.map Event.pc = epiloguePCs e.base epIdx := by
  have h112 : 112 ≤ e.state.sp.toNat := hadm.stackRoom
  have hstackBytes : e.stackBytes = 112 := hadm.stackBytes
  have hal := hadm.spAligned
  have hf : ∀ (k : Nat) (_hk : k ≤ 6) (ins : Arm64.Instr),
      decode ((presetWords a.preset)[epIdx + k]'(by omega)) = some ins →
      e.prog.fetchMem s.mem (e.base + BitVec.ofNat 64 (4 * (epIdx + k))) = some ins :=
    fun k hk ins hdec =>
      caller_fetchAt_ne hProg ⟨epIdx + k, by omega⟩ (hne_ep k hk) s.mem hs_load ins hdec
  exact epilogue_run e s epIdx hmk hs_run hs_sp h112 hal hstackBytes hs_pc
    (hf 0 (by omega) _ hd0) (hf 1 (by omega) _ hd1) (hf 2 (by omega) _ hd2)
    (hf 3 (by omega) _ hd3) (hf 4 (by omega) _ hd4) (hf 5 (by omega) _ hd5) (hf 6 (by omega) _ hd6)
    (fun off hoff => canRead_of_perm_mono hs_perm hs_lazy _ 8
      (canRead8_of_canRead1 _ _ fun j hj => (hadm.stackPerm _ (by
        unfold stack; rw [hstackBytes, bv64_sub112_add_j_off_toNat e.state.sp h112 off j hoff hj]; omega)).1))
    hs_s29 hs_s30 hs_s19 hs_s20 hs_s21 hs_s22 hs_s23 hs_s24 hs_s25 hs_s26 hs_s27 hs_s28 hs_s18

private theorem postcall_ok_ep_decs (p : Preset) :
    okEpIdx p + 6 < (presetWords p).size ∧
    (∀ k ≤ 6, okEpIdx p + k ≠ callWordIdx p) ∧
    decode ((presetWords p)[okEpIdx p + 0]'(by cases p <;> decide)) = some iEpLdp5 ∧
    decode ((presetWords p)[okEpIdx p + 1]'(by cases p <;> decide)) = some iEpLdp4 ∧
    decode ((presetWords p)[okEpIdx p + 2]'(by cases p <;> decide)) = some iEpLdp3 ∧
    decode ((presetWords p)[okEpIdx p + 3]'(by cases p <;> decide)) = some iEpLdp2 ∧
    decode ((presetWords p)[okEpIdx p + 4]'(by cases p <;> decide)) = some iEpLdp1 ∧
    decode ((presetWords p)[okEpIdx p + 5]'(by cases p <;> decide)) = some iEpLdp0 ∧
    decode ((presetWords p)[okEpIdx p + 6]'(by cases p <;> decide)) = some iRet := by
  cases p
  · exact ⟨by decide, fun k hk => by change 57 + k ≠ 28; omega,
      dec_m57, dec_m58, dec_m59, dec_m60, dec_m61, dec_m62, dec_m63⟩
  · exact ⟨by decide, fun k hk => by change 49 + k ≠ 24; omega,
      dec_n49, dec_n50, dec_n51, dec_n52, dec_n53, dec_n54, dec_n55⟩

private theorem postcall_ov_ep_decs (p : Preset) :
    ovTailIdx p + 7 < (presetWords p).size ∧
    (∀ k ≤ 7, ovTailIdx p + k ≠ callWordIdx p) ∧
    decode ((presetWords p)[ovTailIdx p + 0]'(by cases p <;> decide)) = some (iMovRet 4#16) ∧
    decode ((presetWords p)[ovTailIdx p + 1]'(by cases p <;> decide)) = some iEpLdp5 ∧
    decode ((presetWords p)[ovTailIdx p + 2]'(by cases p <;> decide)) = some iEpLdp4 ∧
    decode ((presetWords p)[ovTailIdx p + 3]'(by cases p <;> decide)) = some iEpLdp3 ∧
    decode ((presetWords p)[ovTailIdx p + 4]'(by cases p <;> decide)) = some iEpLdp2 ∧
    decode ((presetWords p)[ovTailIdx p + 5]'(by cases p <;> decide)) = some iEpLdp1 ∧
    decode ((presetWords p)[ovTailIdx p + 6]'(by cases p <;> decide)) = some iEpLdp0 ∧
    decode ((presetWords p)[ovTailIdx p + 7]'(by cases p <;> decide)) = some iRet := by
  cases p
  · exact ⟨by decide, fun k hk => by change 64 + k ≠ 28; omega,
      dec_m64, dec_m65, dec_m66, dec_m67, dec_m68, dec_m69, dec_m70, dec_m71⟩
  · exact ⟨by decide, fun k hk => by change 56 + k ≠ 24; omega,
      dec_n56, dec_n57, dec_n58, dec_n59, dec_n60, dec_n61, dec_n62, dec_n63⟩

private theorem postcall_comp_decs (p : Preset) :
    decode ((presetWords p)[postCompIdx p + 0]'(by cases p <;> decide)) = some iMovzSz ∧
    decode ((presetWords p)[postCompIdx p + 1]'(by cases p <;> decide)) = some iMadd ∧
    decode ((presetWords p)[postCompIdx p + 2]'(by cases p <;> decide)) = some iLdrBal ∧
    decode ((presetWords p)[postCompIdx p + 3]'(by cases p <;> decide)) = some iLdrPend ∧
    decode ((presetWords p)[postCompIdx p + 4]'(by cases p <;> decide)) = some iMovzMin ∧
    decode ((presetWords p)[postCompIdx p + 5]'(by cases p <;> decide)) = some iMovkMin ∧
    decode ((presetWords p)[postCompIdx p + 6]'(by cases p <;> decide)) = some iAddsMin ∧
    decode ((presetWords p)[postCompIdx p + 7]'(by cases p <;> decide)) = some (iBcs 0x40#64) ∧
    decode ((presetWords p)[postCompIdx p + 8]'(by cases p <;> decide)) = some iCmpBal ∧
    decode ((presetWords p)[postCompIdx p + 9]'(by cases p <;> decide)) = some (iBcc 0x18#64) ∧
    decode ((presetWords p)[postCompIdx p + 10]'(by cases p <;> decide)) = some iSubBal ∧
    decode ((presetWords p)[postCompIdx p + 11]'(by cases p <;> decide)) = some iLdrBid ∧
    decode ((presetWords p)[postCompIdx p + 12]'(by cases p <;> decide)) = some iCmpRem ∧
    decode ((presetWords p)[postCompIdx p + 13]'(by cases p <;> decide)) = some iCsetHs ∧
    decode ((presetWords p)[postCompIdx p + 14]'(by cases p <;> decide)) = some iStrOut ∧
    decode ((presetWords p)[postCompIdx p + 15]'(by cases p <;> decide)) = some (iMovRet 0#16) := by
  cases p
  · exact ⟨dec_m41, dec_m42, dec_m43, dec_m44, dec_m45, dec_m46, dec_m47, dec_m48,
           dec_m49, dec_m50, dec_m51, dec_m52, dec_m53, dec_m54, dec_m55, dec_m56⟩
  · exact ⟨dec_n33, dec_n34, dec_n35, dec_n36, dec_n37, dec_n38, dec_n39, dec_n40,
           dec_n41, dec_n42, dec_n43, dec_n44, dec_n45, dec_n46, dec_n47, dec_n48⟩

private def postCheckedPCs (base : BitVec 64) (p : Preset) : List (BitVec 64) :=
  let callIdx := callWordIdx p
  wordPCs base [callIdx + 1, callIdx + 2, callIdx + 3] ++
    lookupPCs base p (callIdx + 4) ++ wordPCs base [postCompIdx p - 1]

private def offsetsPCs (base : BitVec 64) (site : Nat) (offsets : List Nat) : List (BitVec 64) :=
  wordPCs base (offsets.map (site + ·))

private def postGePCs (base : BitVec 64) (p : Preset) : List (BitVec 64) :=
  offsetsPCs base (postCompIdx p) [10, 11, 12, 13, 14, 15] ++ epiloguePCs base (okEpIdx p)

private def postMiddlePCs (base : BitVec 64) (p : Preset) : List (BitVec 64) :=
  postCheckedPCs base p ++ offsetsPCs base (postCompIdx p) [0, 1, 2, 3, 4, 5, 6]

private def postPCs (base : BitVec 64) (m : Lantern.Reference.Memory) (a : Args) : List (BitVec 64) :=
  match GetPendingBalanceToWithdrawForBuilder.twoPhaseOutcome m (toCalleeArgs a 0) with
  | none => wordPCs base [callWordIdx a.preset + 1] ++ epiloguePCs base (okEpIdx a.preset)
  | some pending =>
    postMiddlePCs base a.preset ++
      if 2 ^ 64 ≤ minDepositAmount + pending then
        wordPCs base [postCompIdx a.preset + 7, ovTailIdx a.preset] ++
          epiloguePCs base (ovTailIdx a.preset + 1)
      else
        offsetsPCs base (postCompIdx a.preset) [7, 8, 9] ++
          if builderBalance m a (builderIndexVal m a) < minDepositAmount + pending then
            wordPCs base [okEpIdx a.preset - 1] ++ epiloguePCs base (okEpIdx a.preset)
          else postGePCs base a.preset

private theorem postcall_none_run (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (fc : Arm64.State) (cBase : BitVec 64)
    (hadm : Contract.Admissible (argsList a) 112 (spec.readable m a) (spec.writable m a) e m)
    (hProg : e.prog = Arm64.Program.ofWords e.base (linkedWords a.preset e.base cBase))
    (hmk : e.mkEvent = mkEvent)
    (hload : e.prog.CodeLoaded fc.mem)
    (hrun : fc.status = .Running)
    (hsp : fc.sp = e.state.sp - 112#64)
    (hpc : fc.pc = e.base + BitVec.ofNat 64 (4 * (callWordIdx a.preset + 1)))
    (hperm : ∀ q, fc.mem.perm q = e.state.mem.perm q)
    (hlazy : ∀ q, e.state.mem.isLazyFree q = false → fc.mem.isLazyFree q = false)
    (hx18 : fc.readReg64 (argReg 18) = e.state.readReg64 (argReg 18))
    (hsaved29 : fc.mem.read64 (e.state.sp - 112#64) = e.state.readReg64 (argReg 29))
    (hsaved30 : fc.mem.read64 (e.state.sp - 104#64) = e.state.readReg64 (argReg 30))
    (hsaved19 : fc.mem.read64 (e.state.sp - 96#64) = e.state.readReg64 (argReg 19))
    (hsaved20 : fc.mem.read64 (e.state.sp - 88#64) = e.state.readReg64 (argReg 20))
    (hsaved21 : fc.mem.read64 (e.state.sp - 80#64) = e.state.readReg64 (argReg 21))
    (hsaved22 : fc.mem.read64 (e.state.sp - 72#64) = e.state.readReg64 (argReg 22))
    (hsaved23 : fc.mem.read64 (e.state.sp - 64#64) = e.state.readReg64 (argReg 23))
    (hsaved24 : fc.mem.read64 (e.state.sp - 56#64) = e.state.readReg64 (argReg 24))
    (hsaved25 : fc.mem.read64 (e.state.sp - 48#64) = e.state.readReg64 (argReg 25))
    (hsaved26 : fc.mem.read64 (e.state.sp - 40#64) = e.state.readReg64 (argReg 26))
    (hsaved27 : fc.mem.read64 (e.state.sp - 32#64) = e.state.readReg64 (argReg 27))
    (hsaved28 : fc.mem.read64 (e.state.sp - 24#64) = e.state.readReg64 (argReg 28))
    (hagree_nonstack : ∀ q, ¬stack e q → ¬Within a.out 8 q → fc.mem.read8 q = m q)
    (htp : GetPendingBalanceToWithdrawForBuilder.twoPhaseOutcome m (toCalleeArgs a 0) = none)
    (hfc_x0 : fc.readReg64 (.gpr 0#5) = 4#64)
    (hfc_out0 : ∀ j < 8, fc.mem.read8 (addr (a.out + j)) = 0#8)
    (hvalid : ¬(buildersCount m a ≤ builderIndexVal m a)) :
    ∃ f evs, PreservingWalk e.prog e.mkEvent 0 fc f evs ∧
      Returned e f ∧
      spec.result m a (f.readReg64 (.gpr 0#5)).toNat f.mem.read8 ∧
      (∀ q, ¬stack e q → ¬Within a.out 8 q → f.mem.read8 q = m q) ∧
      evs.length = postcallSteps m a ∧
      dataBytes e false evs = filterDataBytes e false (postcallAccesses e.state.sp m a) ∧
      dataBytes e true evs = filterDataBytes e true (postcallAccesses e.state.sp m a) ∧
      calls e evs = [] ∧
      (∀ ev ∈ evs, (e.state.sp - ev.low).toNat ≤ 112) ∧
      evs.map Event.pc = postPCs e.base m a := by
  have hcb_sz : callWordIdx a.preset + 1 < (presetWords a.preset).size := by cases a.preset <;> decide
  have hcb_ne : callWordIdx a.preset + 1 ≠ callWordIdx a.preset := by omega
  have hd_cbnz : ∃ cbnzOff,
      decode ((presetWords a.preset)[callWordIdx a.preset + 1]'(by cases a.preset <;> decide)) = some (iCbnz cbnzOff) ∧
      e.base + BitVec.ofNat 64 (4 * (callWordIdx a.preset + 1)) + cbnzOff =
        e.base + BitVec.ofNat 64 (4 * okEpIdx a.preset) := by
    clear hcb_sz hcb_ne
    cases a.preset
    · exact ⟨0x70#64, dec_m29, by rw [BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)⟩
    · exact ⟨0x60#64, dec_n25, by rw [BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)⟩
  rcases hd_cbnz with ⟨cbnzOff, hdec_cbnz, hcbnz_target⟩
  have hfetch_cbnz : e.prog.fetchMem fc.mem fc.pc = some (iCbnz cbnzOff) := by
    rw [hpc]; exact caller_fetchAt_ne hProg ⟨callWordIdx a.preset + 1, hcb_sz⟩ hcb_ne fc.mem hload _ hdec_cbnz
  have hok_ep_decs := postcall_ok_ep_decs a.preset
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = e.prog.evalInst (iCbnz cbnzOff) fc := ⟨_, rfl⟩
  have hst1 := step_cbnz e.prog fc 0#5 cbnzOff
  rw [← hs1, hfc_x0] at hst1
  simp only [show (4#64 != 0#64) = true from rfl, ↓reduceIte] at hst1
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (4 * okEpIdx a.preset) := by
    rw [hst1.1, hpc]; exact hcbnz_target
  obtain ⟨f, evsEp, hwalkEp, hretEp, hf_x0, hf_mem, hlenEp, hallEp, pcsEp⟩ :=
    postcall_ep_run e m a hadm hProg hmk s1 (okEpIdx a.preset) hok_ep_decs.1 hok_ep_decs.2.1
      hok_ep_decs.2.2.1 hok_ep_decs.2.2.2.1 hok_ep_decs.2.2.2.2.1
      hok_ep_decs.2.2.2.2.2.1 hok_ep_decs.2.2.2.2.2.2.1 hok_ep_decs.2.2.2.2.2.2.2.1
      hok_ep_decs.2.2.2.2.2.2.2.2
      (by rw [hst1.2.2.1, hrun]) (by rw [hst1.2.2.2.1, hsp]) hs1_pc
      (fun q => by rw [hst1.2.1]; exact hperm q) (fun q hq => by rw [hst1.2.1]; exact hlazy q hq)
      (by rw [hst1.2.1]; exact hsaved29) (by rw [hst1.2.1]; exact hsaved30)
      (by rw [hst1.2.1]; exact hsaved19) (by rw [hst1.2.1]; exact hsaved20)
      (by rw [hst1.2.1]; exact hsaved21) (by rw [hst1.2.1]; exact hsaved22)
      (by rw [hst1.2.1]; exact hsaved23) (by rw [hst1.2.1]; exact hsaved24)
      (by rw [hst1.2.1]; exact hsaved25) (by rw [hst1.2.1]; exact hsaved26)
      (by rw [hst1.2.1]; exact hsaved27) (by rw [hst1.2.1]; exact hsaved28)
      ((hst1.2.2.2.2.2 18#5).trans hx18) (by rw [hst1.2.1]; exact hload)
  have hf_x0' : f.readReg64 (.gpr 0#5) = 4#64 := by rw [hf_x0, hst1.2.2.2.2.2, hfc_x0]
  have hf_mem' : f.mem = fc.mem := by rw [hf_mem, hst1.2.1]
  have hholds : HoldsU64 f.mem.read8 a.out 0 := by
    refine ⟨by decide, ?_⟩
    rw [u64At_eq_of_agree (m2 := fun _ => 0#8) (fun j hj => by rw [hf_mem', hfc_out0 j hj])]
    simp [u64At, readLE, byteAt]
  have hexp : expectedOutcome m a = .overflow := by
    unfold expectedOutcome; simp [hvalid, htp]
  have hres : spec.result m a (f.readReg64 (.gpr 0#5)).toNat f.mem.read8 := by
    dsimp only [spec, CanBuilderCoverBid.spec]; rw [result_eq_expectedOutcome, hexp]
    exact ⟨by rw [hf_x0']; decide, hholds⟩
  have hevs_stk : ∀ ev ∈ evsEp, ∀ acc ∈ ev.accesses, ∀ q ∈ acc.addresses, stack e q :=
    fun ev hev acc ha q hq => (hallEp ev hev).2.2 acc ha |>.2 q hq
  have hdb_false : dataBytes e false (e.mkEvent (iCbnz cbnzOff) fc :: evsEp) = [] := by
    rw [dataBytes_cons_nonmem _ _ _ _ (by rw [hmk]; rfl),
        ← List.nil_append evsEp, dataBytes_append_stack _ _ [] evsEp hevs_stk]; rfl
  have hdb_true : dataBytes e true (e.mkEvent (iCbnz cbnzOff) fc :: evsEp) = [] := by
    rw [dataBytes_cons_nonmem _ _ _ _ (by rw [hmk]; rfl),
        ← List.nil_append evsEp, dataBytes_append_stack _ _ [] evsEp hevs_stk]; rfl
  have hpa : postcallAccesses e.state.sp m a = [] := by
    unfold postcallAccesses; simp [hvalid, htp]
  refine ⟨f, e.mkEvent (iCbnz cbnzOff) fc :: evsEp,
    dwalk_flat_step_state hrun hfetch_cbnz rfl rfl hs1 hwalkEp, hretEp, hres, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hns hnw; rw [hf_mem']; exact hagree_nonstack q hns hnw
  · simp [postcallSteps, htp, hlenEp]
  · rw [hdb_false, hpa]; rfl
  · rw [hdb_true, hpa]; rfl
  · simp only [calls, List.filterMap_cons,
      show (e.mkEvent (iCbnz cbnzOff) fc).target = none by rw [hmk]; rfl]
    exact calls_eq_nil e evsEp (fun ev hev => (hallEp ev hev).1)
  · intro ev hev; rcases List.mem_cons.mp hev with rfl | hevEp
    · rw [hmk]; dsimp only [mkEvent]; rw [hsp]; exact bv64_sub_sub112_toNat e.state.sp
    · exact (hallEp ev hevEp).2.1
  · simp only [List.map_cons, hmk, mkEvent, hpc, pcsEp, postPCs, htp,
      wordPCs, List.map_nil, List.cons_append, List.nil_append]

private theorem postcall_some_ge_run (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (fc c9 : Arm64.State) (cBase : BitVec 64) (pending : Nat)
    (hadm : Contract.Admissible (argsList a) 112 (spec.readable m a) (spec.writable m a) e m)
    (hProg : e.prog = Arm64.Program.ofWords e.base (linkedWords a.preset e.base cBase))
    (hmk : e.mkEvent = mkEvent)
    (hload : e.prog.CodeLoaded fc.mem)
    (hperm : ∀ q, fc.mem.perm q = e.state.mem.perm q)
    (hlazy : ∀ q, e.state.mem.isLazyFree q = false → fc.mem.isLazyFree q = false)
    (hsaved29 : fc.mem.read64 (e.state.sp - 112#64) = e.state.readReg64 (argReg 29))
    (hsaved30 : fc.mem.read64 (e.state.sp - 104#64) = e.state.readReg64 (argReg 30))
    (hsaved19 : fc.mem.read64 (e.state.sp - 96#64) = e.state.readReg64 (argReg 19))
    (hsaved20 : fc.mem.read64 (e.state.sp - 88#64) = e.state.readReg64 (argReg 20))
    (hsaved21 : fc.mem.read64 (e.state.sp - 80#64) = e.state.readReg64 (argReg 21))
    (hsaved22 : fc.mem.read64 (e.state.sp - 72#64) = e.state.readReg64 (argReg 22))
    (hsaved23 : fc.mem.read64 (e.state.sp - 64#64) = e.state.readReg64 (argReg 23))
    (hsaved24 : fc.mem.read64 (e.state.sp - 56#64) = e.state.readReg64 (argReg 24))
    (hsaved25 : fc.mem.read64 (e.state.sp - 48#64) = e.state.readReg64 (argReg 25))
    (hsaved26 : fc.mem.read64 (e.state.sp - 40#64) = e.state.readReg64 (argReg 26))
    (hsaved27 : fc.mem.read64 (e.state.sp - 32#64) = e.state.readReg64 (argReg 27))
    (hsaved28 : fc.mem.read64 (e.state.sp - 24#64) = e.state.readReg64 (argReg 28))
    (hagree_nonstack : ∀ q, ¬stack e q → ¬Within a.out 8 q → fc.mem.read8 q = m q)
    (hent : spec.entry m a)
    (hvalid : ¬(buildersCount m a ≤ builderIndexVal m a))
    (htp : GetPendingBalanceToWithdrawForBuilder.twoPhaseOutcome m (toCalleeArgs a 0) = some pending)
    (hov : ¬(2 ^ 64 ≤ minDepositAmount + pending))
    (hblt : ¬(builderBalance m a (builderIndexVal m a) < minDepositAmount + pending))
    (hbal_lt : builderBalance m a (builderIndexVal m a) < 2 ^ 64)
    (hsum_lt : minDepositAmount + pending < 2 ^ 64)
    (hf_comp : ∀ (off : Nat), off ≤ 15 →
      ∀ (hsz : postCompIdx a.preset + off < (presetWords a.preset).size) ins,
      decode ((presetWords a.preset)[postCompIdx a.preset + off]'hsz) = some ins →
      e.prog.fetchMem fc.mem (e.base + BitVec.ofNat 64 (4 * (postCompIdx a.preset + off))) = some ins)
    (hc9_pc : c9.pc = e.base + BitVec.ofNat 64 (4 * (postCompIdx a.preset + 10)))
    (hc9_mem : c9.mem = fc.mem)
    (hc9_run : c9.status = .Running)
    (hc9_sp : c9.sp = e.state.sp - 112#64)
    (hc9_x10 : c9.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (builderBalance m a (builderIndexVal m a)))
    (hc9_x11 : c9.readReg64 (.gpr 11#5) = BitVec.ofNat 64 (minDepositAmount + pending))
    (hc9_x18 : c9.readReg64 (argReg 18) = e.state.readReg64 (argReg 18))
    (hc9_x21 : c9.readReg64 (.gpr 21#5) = addr a.bidAmount)
    (hc9_x22 : c9.readReg64 (.gpr 22#5) = addr a.out) :
    ∃ f evsGe, PreservingWalk e.prog e.mkEvent 0 c9 f evsGe ∧
      Returned e f ∧
      spec.result m a (f.readReg64 (.gpr 0#5)).toNat f.mem.read8 ∧
      (∀ q, ¬stack e q → ¬Within a.out 8 q → f.mem.read8 q = m q) ∧
      evsGe.length = 13 ∧
      (∀ b, dataBytes e b evsGe = filterDataBytes e b [⟨false, addr a.bidAmount, 8⟩, ⟨true, addr a.out, 8⟩]) ∧
      calls e evsGe = [] ∧
      (∀ ev ∈ evsGe, (e.state.sp - ev.low).toNat ≤ 112) ∧
      evsGe.map Event.pc = postGePCs e.base a.preset := by
  have h112 : 112 ≤ e.state.sp.toNat := hadm.stackRoom
  have hstackBytes : e.stackBytes = 112 := hadm.stackBytes
  have hlt := buildersPartOffset_lt m a
  have hsz_comp : postCompIdx a.preset + 15 < (presetWords a.preset).size := by cases a.preset <;> decide
  have ⟨_, _, _, _, _, _, _, _, _, _, hd_c10, hd_c11, hd_c12, hd_c13, hd_c14, hd_c15⟩ :=
    postcall_comp_decs a.preset
  have hok_ep_decs := postcall_ok_ep_decs a.preset
  have hle_bal : minDepositAmount + pending ≤ builderBalance m a (builderIndexVal m a) :=
    Nat.le_of_not_lt hblt
  obtain ⟨c10, hc10⟩ : ∃ c10, c10 = e.prog.evalInst iSubBal c9 := ⟨_, rfl⟩
  have hfc10 : e.prog.fetchMem c9.mem c9.pc = some iSubBal := by
    rw [hc9_pc, hc9_mem]; exact hf_comp 10 (by omega) (by omega) _ hd_c10
  have hstc10 := step_sub_shift e.prog c9 10#5 10#5 11#5 (by decide)
  rw [← hc10] at hstc10
  have hc10_pc : c10.pc = e.base + BitVec.ofNat 64 (4 * (postCompIdx a.preset + 11)) := by
    rw [hstc10.1, hc9_pc, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, bv64_add_ofNat,
      show 4 * (postCompIdx a.preset + 10) + 4 = 4 * (postCompIdx a.preset + 11) by omega]
  have hc10_x10 : c10.readReg64 (.gpr 10#5) =
      BitVec.ofNat 64 (builderBalance m a (builderIndexVal m a) - (minDepositAmount + pending)) := by
    rw [hstc10.2.2.2.2.2.1, hc9_x10, hc9_x11]
    have := hbal_lt; have := hsum_lt; have := hle_bal
    bv_omega
  have hc10_x21 : c10.readReg64 (.gpr 21#5) = addr a.bidAmount := by
    rw [hstc10.2.2.2.2.2.2 _ (by decide), hc9_x21]
  have hc10_mem : c10.mem = fc.mem := by rw [hstc10.2.1, hc9_mem]
  have hbid_ea : c10.readReg64 (.gpr 21#5) + 0#64 = addr a.bidAmount := by
    rw [hc10_x21, BitVec.add_zero]
  have hcan_bid : c10.mem.canRead (addr a.bidAmount) 8 = true := by
    rw [hc10_mem]
    refine canRead_of_perm_mono hperm hlazy _ 8 (canRead8_of_canRead1 _ _ fun j hj =>
      hadm.readPerm _ (Or.inr (Or.inr (Or.inr (Or.inr (by
        have hf := hent.2.2.2.2.2.2.2.2.2.2.2.1; unfold Fits at hf
        unfold Within; rw [addr_add_nat _ j (by omega), addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega))))))
  have hbid_agree : ∀ j < 8, c10.mem.read8 (addr (a.bidAmount + j)) = m (addr (a.bidAmount + j)) := fun j hj => by
    rw [hc10_mem]
    apply hagree_nonstack
    · exact fun hs => (hadm.stackApart _ hs).2.1 (Or.inr (Or.inr (Or.inr (Or.inr (by
        have hf := hent.2.2.2.2.2.2.2.2.2.2.2.1; unfold Fits at hf
        unfold Within; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)))))
    · have ha_bid := hent.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      have hf := hent.2.2.2.2.2.2.2.2.2.2.2.1; unfold Fits at hf
      unfold Within; unfold Apart at ha_bid
      rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  obtain ⟨c11, hc11⟩ : ∃ c11, c11 = e.prog.evalInst iLdrBid c10 := ⟨_, rfl⟩
  have hfc11 : e.prog.fetchMem c10.mem c10.pc = some iLdrBid := by
    rw [hc10_pc, hc10_mem]; exact hf_comp 11 (by omega) (by omega) _ hd_c11
  have hstc11 := step_ldr_off e.prog c10 12#5 21#5 (by decide) 0#64 (addr a.bidAmount) hbid_ea hcan_bid
  rw [← hc11] at hstc11
  have hc11_pc : c11.pc = e.base + BitVec.ofNat 64 (4 * (postCompIdx a.preset + 12)) := by
    rw [hstc11.1, hc10_pc, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, bv64_add_ofNat,
      show 4 * (postCompIdx a.preset + 11) + 4 = 4 * (postCompIdx a.preset + 12) by omega]
  have hc11_x12 : c11.readReg64 (.gpr 12#5) = BitVec.ofNat 64 (bidAmountVal m a) := by
    rw [hstc11.2.2.2.2.2.1]
    exact read64_eq_of_within_agree c10.mem m a.bidAmount hent.2.2.2.2.2.2.2.2.2.2.2.1 hbid_agree
  have hc11_x10 : c11.readReg64 (.gpr 10#5) =
      BitVec.ofNat 64 (builderBalance m a (builderIndexVal m a) - (minDepositAmount + pending)) := by
    rw [hstc11.2.2.2.2.2.2 _ (by decide), hc10_x10]
  obtain ⟨c12, hc12⟩ : ∃ c12, c12 = e.prog.evalInst iCmpRem c11 := ⟨_, rfl⟩
  have hfc12 : e.prog.fetchMem c11.mem c11.pc = some iCmpRem := by
    rw [hc11_pc, hstc11.2.1, hc10_mem]; exact hf_comp 12 (by omega) (by omega) _ hd_c12
  have hstc12 := step_cmp_subs e.prog c11 10#5 12#5
  rw [← hc12] at hstc12
  have hc12_pc : c12.pc = e.base + BitVec.ofNat 64 (4 * (postCompIdx a.preset + 13)) := by
    rw [hstc12.1, hc11_pc, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, bv64_add_ofNat,
      show 4 * (postCompIdx a.preset + 12) + 4 = 4 * (postCompIdx a.preset + 13) by omega]
  have hc12_c : c12.pstate.c =
      decide (bidAmountVal m a ≤ builderBalance m a (builderIndexVal m a) - (minDepositAmount + pending)) := by
    rw [hstc12.2.2.2.2.1, hc11_x10, hc11_x12, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hlt.2.2.2, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨c13, hc13⟩ : ∃ c13, c13 = e.prog.evalInst iCsetHs c12 := ⟨_, rfl⟩
  have hfc13 : e.prog.fetchMem c12.mem c12.pc = some iCsetHs := by
    rw [hc12_pc, hstc12.2.1, hstc11.2.1, hc10_mem]
    exact hf_comp 13 (by omega) (by omega) _ hd_c13
  have hstc13 := step_cset_hs e.prog c12
  rw [← hc13] at hstc13
  have hc13_pc : c13.pc = e.base + BitVec.ofNat 64 (4 * (postCompIdx a.preset + 14)) := by
    rw [hstc13.1, hc12_pc, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, bv64_add_ofNat,
      show 4 * (postCompIdx a.preset + 13) + 4 = 4 * (postCompIdx a.preset + 14) by omega]
  let cover := decide (bidAmountVal m a ≤ builderBalance m a (builderIndexVal m a) - (minDepositAmount + pending))
  have hc13_x10 : c13.readReg64 (.gpr 10#5) = if cover then 1#64 else 0#64 := by
    rw [hstc13.2.2.2.2.2.1, hc12_c]
  have hc13_x22 : c13.readReg64 (.gpr 22#5) = addr a.out := by
    rw [hstc13.2.2.2.2.2.2 _ (by decide), hstc12.2.2.2.2.2,
        hstc11.2.2.2.2.2.2 _ (by decide), hstc10.2.2.2.2.2.2 _ (by decide), hc9_x22]
  have hc13_mem : c13.mem = fc.mem := by
    rw [hstc13.2.1, hstc12.2.1, hstc11.2.1, hc10_mem]
  have hout_fit := hent.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hout_ea : c13.readReg64 (.gpr 22#5) + 0#64 = addr a.out := by
    rw [hc13_x22, BitVec.add_zero]
  have hcw_out : c13.mem.canWrite (addr a.out) 8 = true := by
    rw [hc13_mem, canWrite_of_perm_eq hperm]
    exact canWrite8_of_canWrite1 e.state.mem a.out hout_fit fun j hj =>
      (hadm.writePerm _ (by
        unfold Fits at hout_fit; dsimp only [spec, CanBuilderCoverBid.spec]; unfold CanBuilderCoverBid.writable Within
        dsimp only [addr]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)).2
  obtain ⟨c14, hc14⟩ : ∃ c14, c14 = e.prog.evalInst iStrOut c13 := ⟨_, rfl⟩
  have hfc14 : e.prog.fetchMem c13.mem c13.pc = some iStrOut := by
    rw [hc13_pc, hc13_mem]; exact hf_comp 14 (by omega) (by omega) _ hd_c14
  have hstc14 := step_str_off e.prog c13 (.gpr 10#5) 22#5 0#64 (addr a.out)
    (if cover then 1#64 else 0#64) hout_ea hc13_x10 hcw_out
  rw [← hc14] at hstc14
  have hc14_pc : c14.pc = e.base + BitVec.ofNat 64 (4 * (postCompIdx a.preset + 15)) := by
    rw [hstc14.1, hc13_pc, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, bv64_add_ofNat,
      show 4 * (postCompIdx a.preset + 14) + 4 = 4 * (postCompIdx a.preset + 15) by omega]
  have hc14_mem : c14.mem = fc.mem.write64 (addr a.out) (if cover then 1#64 else 0#64) := by
    rw [hstc14.2.1, hc13_mem]
  obtain ⟨c15, hc15⟩ : ∃ c15, c15 = e.prog.evalInst (iMovRet 0#16) c14 := ⟨_, rfl⟩
  have hok_eq : postCompIdx a.preset + 16 = okEpIdx a.preset := by cases a.preset <;> rfl
  have hc14_perm : ∀ q, c14.mem.perm q = e.state.mem.perm q := fun q => by
    rw [hc14_mem, perm_write64, hperm q]
  have hc14_lazy : ∀ q, e.state.mem.isLazyFree q = false → c14.mem.isLazyFree q = false := fun q hq => by
    rw [hc14_mem]; exact isLazyFree_write64_false _ _ _ _ (hlazy q hq)
  have hc14_load : e.prog.CodeLoaded c14.mem := by
    refine codeLoaded_of_mem_eq hload (fun i hi => ?_)
      (fun q => by rw [hc14_mem, perm_write64])
      (fun q hq => by rw [hc14_mem]; exact isLazyFree_write64_false _ _ _ _ hq)
    rw [hc14_mem]
    apply read8_write64_ne_of_forall
    intro k hk heq
    have hwi : Within a.out 8 (e.prog.base + BitVec.ofNat 64 i) := by
      rw [heq]; unfold Fits at hout_fit; unfold Within
      rw [addr_add_nat _ _ (by omega), addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega
    have hcw := (hadm.writePerm _ hwi).2
    have hcl := hload; rw [Arm64.Program.CodeLoaded] at hcl
    have hrx : e.state.mem.perm (e.prog.base + BitVec.ofNat 64 i) = some .rx := by
      rw [← hperm]; exact (hcl.2.2 i hi).2.1
    simp only [Arm64.Memory.canWrite, Arm64.Memory.allPerm, Bool.and_eq_true, Bool.not_eq_true'] at hcw
    rw [hrx] at hcw; revert hcw; decide
  have hfc15 : e.prog.fetchMem c14.mem c14.pc = some (iMovRet 0#16) := by
    rw [hc14_pc]
    exact caller_fetchAt_ne hProg ⟨postCompIdx a.preset + 15, by omega⟩
      (show postCompIdx a.preset + 15 ≠ callWordIdx a.preset by
        cases a.preset <;> simp [postCompIdx, callWordIdx])
      c14.mem hc14_load _ hd_c15
  have hstc15 := step_movz e.prog c14 0#5 (by decide) 0#16
  rw [← hc15] at hstc15
  have hc15_pc : c15.pc = e.base + BitVec.ofNat 64 (4 * okEpIdx a.preset) := by
    rw [hstc15.1, hc14_pc, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, bv64_add_ofNat,
      show 4 * (postCompIdx a.preset + 15) + 4 = 4 * okEpIdx a.preset by rw [← hok_eq]; omega]
  have hc15_x0 : c15.readReg64 (.gpr 0#5) = 0#64 := by rw [hstc15.2.2.2.2.2.1]; decide
  have hc15_mem : c15.mem = c14.mem := hstc15.2.1
  have hc15_slot : ∀ off, off ≤ 88 → c15.mem.read64 (e.state.sp - 112#64 + BitVec.ofNat 64 off) =
      fc.mem.read64 (e.state.sp - 112#64 + BitVec.ofNat 64 off) := fun off hoff => by
    rw [hc15_mem, hc14_mem]
    apply read64_write64_outside_stack_slot fc.mem e _ (fun j hj => by
      unfold stack; rw [hstackBytes, bv64_sub112_add_j_off_toNat e.state.sp h112 off j (by omega) hj]; omega)
      a.out hout_fit (fun p hp hs => (hadm.stackApart p hs).2.2 hp) _
  obtain ⟨f, evsEp, hwalkEp, hretEp, hf_x0, hf_mem, hlenEp, hallEp, pcsEp⟩ :=
    postcall_ep_run e m a hadm hProg hmk c15 (okEpIdx a.preset) hok_ep_decs.1 hok_ep_decs.2.1
      hok_ep_decs.2.2.1 hok_ep_decs.2.2.2.1 hok_ep_decs.2.2.2.2.1
      hok_ep_decs.2.2.2.2.2.1 hok_ep_decs.2.2.2.2.2.2.1 hok_ep_decs.2.2.2.2.2.2.2.1
      hok_ep_decs.2.2.2.2.2.2.2.2
      (by rw [hstc15.2.2.1, hstc14.2.2.1, hstc13.2.2.1, hstc12.2.2.1, hstc11.2.2.1,
        hstc10.2.2.1, hc9_run])
      (by rw [hstc15.2.2.2.1, hstc14.2.2.2.1, hstc13.2.2.2.1, hstc12.2.2.2.1, hstc11.2.2.2.1,
        hstc10.2.2.2.1, hc9_sp]) hc15_pc
      (fun q => by rw [hc15_mem]; exact hc14_perm q)
      (fun q hq => by rw [hc15_mem]; exact hc14_lazy q hq)
      (by have h := hc15_slot 0 (by decide); rw [show (BitVec.ofNat 64 0 : BitVec 64) = 0#64 from rfl, BitVec.add_zero] at h; rw [h]; exact hsaved29)
      (by have h := hc15_slot 8 (by decide); rw [bv64_sub112_add_le _ 8 (by decide)] at h; rw [h]; exact hsaved30)
      (by have h := hc15_slot 16 (by decide); rw [bv64_sub112_add_le _ 16 (by decide)] at h; rw [h]; exact hsaved19)
      (by have h := hc15_slot 24 (by decide); rw [bv64_sub112_add_le _ 24 (by decide)] at h; rw [h]; exact hsaved20)
      (by have h := hc15_slot 32 (by decide); rw [bv64_sub112_add_le _ 32 (by decide)] at h; rw [h]; exact hsaved21)
      (by have h := hc15_slot 40 (by decide); rw [bv64_sub112_add_le _ 40 (by decide)] at h; rw [h]; exact hsaved22)
      (by have h := hc15_slot 48 (by decide); rw [bv64_sub112_add_le _ 48 (by decide)] at h; rw [h]; exact hsaved23)
      (by have h := hc15_slot 56 (by decide); rw [bv64_sub112_add_le _ 56 (by decide)] at h; rw [h]; exact hsaved24)
      (by have h := hc15_slot 64 (by decide); rw [bv64_sub112_add_le _ 64 (by decide)] at h; rw [h]; exact hsaved25)
      (by have h := hc15_slot 72 (by decide); rw [bv64_sub112_add_le _ 72 (by decide)] at h; rw [h]; exact hsaved26)
      (by have h := hc15_slot 80 (by decide); rw [bv64_sub112_add_le _ 80 (by decide)] at h; rw [h]; exact hsaved27)
      (by have h := hc15_slot 88 (by decide); rw [bv64_sub112_add_le _ 88 (by decide)] at h; rw [h]; exact hsaved28)
      (by change c15.readReg64 (.gpr 18#5) = _
          rw [hstc15.2.2.2.2.2.2 _ (by decide), hstc14.2.2.2.2.2, hstc13.2.2.2.2.2.2 _ (by decide),
            hstc12.2.2.2.2.2, hstc11.2.2.2.2.2.2 _ (by decide), hstc10.2.2.2.2.2.2 _ (by decide)]
          exact hc9_x18)
      (by rw [hc15_mem]; exact hc14_load)
  have hf_x0' : f.readReg64 (.gpr 0#5) = 0#64 := by rw [hf_x0, hc15_x0]
  have hf_mem' : f.mem = fc.mem.write64 (addr a.out) (if cover then 1#64 else 0#64) := by
    rw [hf_mem, hc15_mem, hc14_mem]
  have hholds : HoldsU64 f.mem.read8 a.out (if cover then 1 else 0) := by
    refine ⟨by split <;> decide, ?_⟩
    rw [hf_mem']
    have hrw := readLE_write64 fc.mem a.out (if cover then 1#64 else 0#64) hout_fit
    rw [hrw]
    split <;> decide
  have hexp : expectedOutcome m a = .ok cover := by
    unfold expectedOutcome; simp [hvalid, htp, hov, hblt, cover]
  have hres : spec.result m a (f.readReg64 (.gpr 0#5)).toNat f.mem.read8 := by
    dsimp only [spec, CanBuilderCoverBid.spec]; rw [result_eq_expectedOutcome, hexp]
    exact ⟨by rw [hf_x0']; rfl, hholds⟩
  let evsComp2 : List Event :=
    [e.mkEvent iSubBal c9, e.mkEvent iLdrBid c10, e.mkEvent iCmpRem c11,
     e.mkEvent iCsetHs c12, e.mkEvent iStrOut c13, e.mkEvent (iMovRet 0#16) c14]
  let evsGe := evsComp2 ++ evsEp
  have hevs_stk : ∀ ev ∈ evsEp, ∀ acc ∈ ev.accesses, ∀ q ∈ acc.addresses, stack e q :=
    fun ev hev acc ha q hq => (hallEp ev hev).2.2 acc ha |>.2 q hq
  have hcomp2_acc : evsComp2.flatMap Event.accesses =
      [⟨false, addr a.bidAmount, 8⟩, ⟨true, addr a.out, 8⟩] := by
    simp only [evsComp2, List.flatMap_cons, List.flatMap_nil, List.append_nil, hmk, mkEvent]
    rw [dataAccesses_ldr_gpr_off 12#5 21#5 (by decide) 0#64, hbid_ea,
        dataAccesses_str_gpr_off (.gpr 10#5) 22#5 (by decide) 0#64, hout_ea]
    simp [dataAccesses]
  have hdb_ge : ∀ b, dataBytes e b evsGe =
      filterDataBytes e b [⟨false, addr a.bidAmount, 8⟩, ⟨true, addr a.out, 8⟩] := fun b => by
    rw [dataBytes_append_stack _ _ evsComp2 evsEp hevs_stk,
        dataBytes_of_accesses_eq e b evsComp2 _ hcomp2_acc]
    rfl
  refine ⟨f, evsGe, ?_, hretEp, hres, ?_, ?_, hdb_ge, ?_, ?_, ?_⟩
  · refine dwalk_flat_step_state hc9_run hfc10 rfl rfl hc10 ?_
    refine dwalk_flat_step_state (by rw [hstc10.2.2.1, hc9_run]) hfc11 rfl rfl hc11 ?_
    refine dwalk_flat_step_state (by rw [hstc11.2.2.1, hstc10.2.2.1, hc9_run]) hfc12 rfl rfl hc12 ?_
    refine dwalk_flat_step_state (by rw [hstc12.2.2.1, hstc11.2.2.1, hstc10.2.2.1, hc9_run]) hfc13 rfl rfl hc13 ?_
    refine dwalk_flat_step_state (by rw [hstc13.2.2.1, hstc12.2.2.1, hstc11.2.2.1, hstc10.2.2.1, hc9_run]) hfc14 rfl rfl hc14 ?_
    exact dwalk_flat_step_state (by rw [hstc14.2.2.1, hstc13.2.2.1, hstc12.2.2.1, hstc11.2.2.1, hstc10.2.2.1, hc9_run]) hfc15 rfl rfl hc15 hwalkEp
  · intro q hns hnw
    rw [hf_mem', read8_write64_ne_of_forall _ _ _ q (fun k hk heq => hnw (by
      rw [heq]; unfold Fits at hout_fit; unfold Within
      rw [addr_add_nat _ _ (by omega), addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega))]
    exact hagree_nonstack q hns hnw
  · simp [evsGe, evsComp2, hlenEp]
  · simp only [evsGe, calls, List.filterMap_append]
    have h1 : calls e evsComp2 = [] := by simp [evsComp2, calls, hmk, mkEvent]
    have h2 : calls e evsEp = [] := calls_eq_nil e evsEp (fun ev hev => (hallEp ev hev).1)
    rw [show (evsComp2.filterMap fun ev => ev.target.map e.calleeName) = [] from h1,
        show (evsEp.filterMap fun ev => ev.target.map e.calleeName) = [] from h2]
    rfl
  · intro ev hev; simp only [evsGe, List.mem_append, evsComp2, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with (rfl|rfl|rfl|rfl|rfl|rfl) | h3
    · rw [hmk]; dsimp only [mkEvent]; rw [hc9_sp]; exact bv64_sub_sub112_toNat e.state.sp
    · rw [hmk]; dsimp only [mkEvent]; rw [hstc10.2.2.2.1, hc9_sp]; exact bv64_sub_sub112_toNat e.state.sp
    · rw [hmk]; dsimp only [mkEvent]; rw [hstc11.2.2.2.1, hstc10.2.2.2.1, hc9_sp]; exact bv64_sub_sub112_toNat e.state.sp
    · rw [hmk]; dsimp only [mkEvent]; rw [hstc12.2.2.2.1, hstc11.2.2.2.1, hstc10.2.2.2.1, hc9_sp]; exact bv64_sub_sub112_toNat e.state.sp
    · rw [hmk]; dsimp only [mkEvent]; rw [hstc13.2.2.2.1, hstc12.2.2.2.1, hstc11.2.2.2.1, hstc10.2.2.2.1, hc9_sp]; exact bv64_sub_sub112_toNat e.state.sp
    · rw [hmk]; dsimp only [mkEvent]; rw [hstc14.2.2.2.1, hstc13.2.2.2.1, hstc12.2.2.2.1, hstc11.2.2.2.1, hstc10.2.2.2.1, hc9_sp]; exact bv64_sub_sub112_toNat e.state.sp
    · exact (hallEp ev h3).2.1
  · simp only [evsGe, evsComp2, List.map_append, List.map_cons, List.map_nil,
      hmk, mkEvent, hc9_pc, hc10_pc, hc11_pc, hc12_pc, hc13_pc, hc14_pc, pcsEp, postGePCs,
      offsetsPCs, wordPCs]

private theorem postcall_some_tail_run (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (fc c6 : Arm64.State) (cBase : BitVec 64) (pending : Nat) (evsMid : List Event)
    (hadm : Contract.Admissible (argsList a) 112 (spec.readable m a) (spec.writable m a) e m)
    (hProg : e.prog = Arm64.Program.ofWords e.base (linkedWords a.preset e.base cBase))
    (hmk : e.mkEvent = mkEvent)
    (hload : e.prog.CodeLoaded fc.mem)
    (hperm : ∀ q, fc.mem.perm q = e.state.mem.perm q)
    (hlazy : ∀ q, e.state.mem.isLazyFree q = false → fc.mem.isLazyFree q = false)
    (hsaved29 : fc.mem.read64 (e.state.sp - 112#64) = e.state.readReg64 (argReg 29))
    (hsaved30 : fc.mem.read64 (e.state.sp - 104#64) = e.state.readReg64 (argReg 30))
    (hsaved19 : fc.mem.read64 (e.state.sp - 96#64) = e.state.readReg64 (argReg 19))
    (hsaved20 : fc.mem.read64 (e.state.sp - 88#64) = e.state.readReg64 (argReg 20))
    (hsaved21 : fc.mem.read64 (e.state.sp - 80#64) = e.state.readReg64 (argReg 21))
    (hsaved22 : fc.mem.read64 (e.state.sp - 72#64) = e.state.readReg64 (argReg 22))
    (hsaved23 : fc.mem.read64 (e.state.sp - 64#64) = e.state.readReg64 (argReg 23))
    (hsaved24 : fc.mem.read64 (e.state.sp - 56#64) = e.state.readReg64 (argReg 24))
    (hsaved25 : fc.mem.read64 (e.state.sp - 48#64) = e.state.readReg64 (argReg 25))
    (hsaved26 : fc.mem.read64 (e.state.sp - 40#64) = e.state.readReg64 (argReg 26))
    (hsaved27 : fc.mem.read64 (e.state.sp - 32#64) = e.state.readReg64 (argReg 27))
    (hsaved28 : fc.mem.read64 (e.state.sp - 24#64) = e.state.readReg64 (argReg 28))
    (hout0 : ∀ j < 8, fc.mem.read8 (addr (a.out + j)) = 0#8)
    (hagree_nonstack : ∀ q, ¬stack e q → ¬Within a.out 8 q → fc.mem.read8 q = m q)
    (hent : spec.entry m a)
    (hvalid : ¬(buildersCount m a ≤ builderIndexVal m a))
    (htp : GetPendingBalanceToWithdrawForBuilder.twoPhaseOutcome m (toCalleeArgs a 0) = some pending)
    (_hp_lt : pending < 2 ^ 64)
    (hf_comp : ∀ (off : Nat), off ≤ 15 →
      ∀ (hsz : postCompIdx a.preset + off < (presetWords a.preset).size) ins,
      decode ((presetWords a.preset)[postCompIdx a.preset + off]'hsz) = some ins →
      e.prog.fetchMem fc.mem (e.base + BitVec.ofNat 64 (4 * (postCompIdx a.preset + off))) = some ins)
    (hc6_pc : c6.pc = e.base + BitVec.ofNat 64 (4 * (postCompIdx a.preset + 7)))
    (hc6_c : c6.pstate.c = decide (2 ^ 64 ≤ minDepositAmount + pending))
    (hc6_x10 : c6.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (builderBalance m a (builderIndexVal m a)))
    (hc6_x11 : c6.readReg64 (.gpr 11#5) = BitVec.ofNat 64 (minDepositAmount + pending))
    (hc6_mem : c6.mem = fc.mem)
    (hc6_run : c6.status = .Running)
    (hc6_sp : c6.sp = e.state.sp - 112#64)
    (hc6_x18 : c6.readReg64 (argReg 18) = e.state.readReg64 (argReg 18))
    (hc6_x21 : c6.readReg64 (.gpr 21#5) = addr a.bidAmount)
    (hc6_x22 : c6.readReg64 (.gpr 22#5) = addr a.out)
    (hmid_walk : ∀ f evsTail, PreservingWalk e.prog e.mkEvent 0 c6 f evsTail →
      PreservingWalk e.prog e.mkEvent 0 fc f (evsMid ++ evsTail))
    (hmid_len : evsMid.length = 11 + lookupSteps a.preset)
    (hmid_acc : evsMid.flatMap Event.accesses =
      [⟨false, addr a.builderIndex, 8⟩] ++ lookupAccesses m a ++
      [⟨false, addr (builderAddr m a (builderIndexVal m a) + builderBalanceOffset), 8⟩,
       ⟨false, e.state.sp - 16#64, 8⟩])
    (hmid_calls : calls e evsMid = [])
    (hmid_low : ∀ ev ∈ evsMid, (e.state.sp - ev.low).toNat ≤ 112)
    (midPCs : evsMid.map Event.pc = postMiddlePCs e.base a.preset) :
    ∃ f evs, PreservingWalk e.prog e.mkEvent 0 fc f evs ∧
      Returned e f ∧
      spec.result m a (f.readReg64 (.gpr 0#5)).toNat f.mem.read8 ∧
      (∀ q, ¬stack e q → ¬Within a.out 8 q → f.mem.read8 q = m q) ∧
      evs.length = postcallSteps m a ∧
      dataBytes e false evs = filterDataBytes e false (postcallAccesses e.state.sp m a) ∧
      dataBytes e true evs = filterDataBytes e true (postcallAccesses e.state.sp m a) ∧
      calls e evs = [] ∧
      (∀ ev ∈ evs, (e.state.sp - ev.low).toNat ≤ 112) ∧
      evs.map Event.pc = postPCs e.base m a := by
  have hsz_comp : postCompIdx a.preset + 15 < (presetWords a.preset).size := by cases a.preset <;> decide
  have ⟨_, _, _, _, _, _, _, hd_c7, hd_c8, hd_c9, _, _, _, _, _, hd_c15⟩ :=
    postcall_comp_decs a.preset
  have hok_ep_decs := postcall_ok_ep_decs a.preset
  have hov_ep_decs := postcall_ov_ep_decs a.preset
  have hfc7 : e.prog.fetchMem c6.mem c6.pc = some (iBcs 0x40#64) := by
    rw [hc6_pc, hc6_mem]; exact hf_comp 7 (by omega) (by omega) _ hd_c7
  obtain ⟨c7, hc7⟩ : ∃ c7, c7 = e.prog.evalInst (iBcs 0x40#64) c6 := ⟨_, rfl⟩
  have hst_c7 := step_bcond_cs e.prog c6 0x40#64
  rw [← hc7, hc6_c] at hst_c7
  by_cases hov : 2 ^ 64 ≤ minDepositAmount + pending
  · simp only [hov, decide_true, ↓reduceIte] at hst_c7
    have hc7_pc : c7.pc = e.base + BitVec.ofNat 64 (4 * ovTailIdx a.preset) := by
      rw [hst_c7.1, hc6_pc, BitVec.add_assoc]
      exact congrArg (e.base + ·) (by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        cases a.preset <;> decide)
    have hc7_mem : c7.mem = fc.mem := by rw [hst_c7.2.1, hc6_mem]
    obtain ⟨c8, hc8⟩ : ∃ c8, c8 = e.prog.evalInst (iMovRet 4#16) c7 := ⟨_, rfl⟩
    have hfc8 : e.prog.fetchMem c7.mem c7.pc = some (iMovRet 4#16) := by
      rw [hc7_pc, hc7_mem]
      exact caller_fetchAt_ne hProg ⟨ovTailIdx a.preset, by omega⟩ (hov_ep_decs.2.1 0 (by omega))
        fc.mem hload _ hov_ep_decs.2.2.1
    have hstc8 := step_movz e.prog c7 0#5 (by decide) 4#16
    rw [← hc8] at hstc8
    have hc8_pc : c8.pc = e.base + BitVec.ofNat 64 (4 * (ovTailIdx a.preset + 1)) := by
      rw [hstc8.1, hc7_pc, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, bv64_add_ofNat,
        show 4 * ovTailIdx a.preset + 4 = 4 * (ovTailIdx a.preset + 1) by omega]
    have hc8_x0 : c8.readReg64 (.gpr 0#5) = 4#64 := by rw [hstc8.2.2.2.2.2.1]; decide
    have hc8_mem : c8.mem = fc.mem := by rw [hstc8.2.1, hc7_mem]
    obtain ⟨f, evsEp, hwalkEp, hretEp, hf_x0, hf_mem, hlenEp, hallEp, pcsEp⟩ :=
      postcall_ep_run e m a hadm hProg hmk c8 (ovTailIdx a.preset + 1) (by omega)
        (fun k hk => by simpa [Nat.add_assoc, Nat.add_comm 1 k] using hov_ep_decs.2.1 (k + 1) (by omega))
        hov_ep_decs.2.2.2.1 hov_ep_decs.2.2.2.2.1 hov_ep_decs.2.2.2.2.2.1
        hov_ep_decs.2.2.2.2.2.2.1 hov_ep_decs.2.2.2.2.2.2.2.1
        hov_ep_decs.2.2.2.2.2.2.2.2.1 hov_ep_decs.2.2.2.2.2.2.2.2.2
        (by rw [hstc8.2.2.1, hst_c7.2.2.1, hc6_run])
        (by rw [hstc8.2.2.2.1, hst_c7.2.2.2.1, hc6_sp]) hc8_pc
        (fun q => by rw [hc8_mem]; exact hperm q)
        (fun q hq => by rw [hc8_mem]; exact hlazy q hq)
        (by rw [hc8_mem]; exact hsaved29) (by rw [hc8_mem]; exact hsaved30)
        (by rw [hc8_mem]; exact hsaved19) (by rw [hc8_mem]; exact hsaved20)
        (by rw [hc8_mem]; exact hsaved21) (by rw [hc8_mem]; exact hsaved22)
        (by rw [hc8_mem]; exact hsaved23) (by rw [hc8_mem]; exact hsaved24)
        (by rw [hc8_mem]; exact hsaved25) (by rw [hc8_mem]; exact hsaved26)
        (by rw [hc8_mem]; exact hsaved27) (by rw [hc8_mem]; exact hsaved28)
        (by change c8.readReg64 (.gpr 18#5) = _
            rw [hstc8.2.2.2.2.2.2 _ (by decide), hst_c7.2.2.2.2.2]; exact hc6_x18)
        (by rw [hc8_mem]; exact hload)
    have hf_x0' : f.readReg64 (.gpr 0#5) = 4#64 := by rw [hf_x0, hc8_x0]
    have hf_mem' : f.mem = fc.mem := by rw [hf_mem, hc8_mem]
    have hholds : HoldsU64 f.mem.read8 a.out 0 := by
      refine ⟨by decide, ?_⟩
      rw [u64At_eq_of_agree (m2 := fun _ => 0#8) (fun j hj => by rw [hf_mem', hout0 j hj])]
      simp [u64At, readLE, byteAt]
    have hexp : expectedOutcome m a = .overflow := by
      unfold expectedOutcome; simp [hvalid, htp, hov]
    have hres : spec.result m a (f.readReg64 (.gpr 0#5)).toNat f.mem.read8 := by
      dsimp only [spec, CanBuilderCoverBid.spec]; rw [result_eq_expectedOutcome, hexp]
      exact ⟨by rw [hf_x0']; decide, hholds⟩
    let evsTail := [e.mkEvent (iBcs 0x40#64) c6, e.mkEvent (iMovRet 4#16) c7] ++ evsEp
    have hevs_stk : ∀ ev ∈ evsEp, ∀ acc ∈ ev.accesses, ∀ q ∈ acc.addresses, stack e q :=
      fun ev hev acc ha q hq => (hallEp ev hev).2.2 acc ha |>.2 q hq
    have hdb_tail : ∀ b, dataBytes e b (evsMid ++ evsTail) = dataBytes e b evsMid := fun b => by
      rw [dataBytes_append]
      have h1 : dataBytes e b evsTail = [] := by
        simp only [evsTail, List.cons_append, List.nil_append]
        rw [dataBytes_cons_nonmem _ _ _ _ (by rw [hmk]; rfl),
            dataBytes_cons_nonmem _ _ _ _ (by rw [hmk]; rfl),
            ← List.nil_append evsEp, dataBytes_append_stack _ _ [] evsEp hevs_stk]
        rfl
      rw [h1, List.append_nil]
    have hpa : postcallAccesses e.state.sp m a =
        [⟨false, addr a.builderIndex, 8⟩] ++ lookupAccesses m a ++
        [⟨false, addr (builderAddr m a (builderIndexVal m a) + builderBalanceOffset), 8⟩,
         ⟨false, e.state.sp - 16#64, 8⟩] := by
      unfold postcallAccesses; simp [hvalid, htp, hov]
    refine ⟨f, evsMid ++ evsTail, ?_, hretEp, hres, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · apply hmid_walk
      refine dwalk_flat_step_state hc6_run hfc7 rfl rfl hc7 ?_
      exact dwalk_flat_step_state (by rw [hst_c7.2.2.1, hc6_run]) hfc8 rfl rfl hc8 hwalkEp
    · intro q hns hnw; rw [hf_mem']; exact hagree_nonstack q hns hnw
    · simp [evsTail, postcallSteps, htp, hov, hmid_len, hlenEp]; omega
    · rw [hdb_tail false, hpa]; exact dataBytes_of_accesses_eq e false evsMid _ hmid_acc
    · rw [hdb_tail true, hpa]; exact dataBytes_of_accesses_eq e true evsMid _ hmid_acc
    · rw [calls_append, hmid_calls, List.nil_append]
      simp only [evsTail, calls, List.cons_append, List.nil_append, List.filterMap_cons,
        show (e.mkEvent (iBcs 0x40#64) c6).target = none by rw [hmk]; rfl,
        show (e.mkEvent (iMovRet 4#16) c7).target = none by rw [hmk]; rfl]
      exact calls_eq_nil e evsEp (fun ev hev => (hallEp ev hev).1)
    · intro ev hev; simp only [evsTail, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with h1 | (rfl | rfl) | hevEp
      · exact hmid_low ev h1
      · rw [hmk]; dsimp only [mkEvent]; rw [hc6_sp]; exact bv64_sub_sub112_toNat e.state.sp
      · rw [hmk]; dsimp only [mkEvent]; rw [hst_c7.2.2.2.1, hc6_sp]; exact bv64_sub_sub112_toNat e.state.sp
      · exact (hallEp ev hevEp).2.1
    · simp only [evsTail, List.map_append, List.map_cons, List.map_nil, hmk, mkEvent,
        hc6_pc, hc7_pc, pcsEp, midPCs, postPCs, htp, hov, ite_true, wordPCs]
  · simp only [hov, decide_false, Bool.false_eq_true, ↓reduceIte] at hst_c7
    have hc7_pc : c7.pc = e.base + BitVec.ofNat 64 (4 * (postCompIdx a.preset + 8)) := by
      rw [hst_c7.1, hc6_pc, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, bv64_add_ofNat,
        show 4 * (postCompIdx a.preset + 7) + 4 = 4 * (postCompIdx a.preset + 8) by omega]
    have hc7_mem : c7.mem = fc.mem := by rw [hst_c7.2.1, hc6_mem]
    obtain ⟨c8, hc8⟩ : ∃ c8, c8 = e.prog.evalInst iCmpBal c7 := ⟨_, rfl⟩
    have hfc8 : e.prog.fetchMem c7.mem c7.pc = some iCmpBal := by
      rw [hc7_pc, hc7_mem]; exact hf_comp 8 (by omega) (by omega) _ hd_c8
    have hstc8 := step_cmp_subs e.prog c7 10#5 11#5
    rw [← hc8] at hstc8
    have hc8_pc : c8.pc = e.base + BitVec.ofNat 64 (4 * (postCompIdx a.preset + 9)) := by
      rw [hstc8.1, hc7_pc, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, bv64_add_ofNat,
        show 4 * (postCompIdx a.preset + 8) + 4 = 4 * (postCompIdx a.preset + 9) by omega]
    have hsum_lt : minDepositAmount + pending < 2 ^ 64 := Nat.lt_of_not_le hov
    have hbal_lt : builderBalance m a (builderIndexVal m a) < 2 ^ 64 := u64At_lt m _
    have hc8_c : c8.pstate.c =
        decide (minDepositAmount + pending ≤ builderBalance m a (builderIndexVal m a)) := by
      rw [hstc8.2.2.2.2.1, hst_c7.2.2.2.2.2 10#5, hst_c7.2.2.2.2.2 11#5, hc6_x10, hc6_x11,
        BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hsum_lt, Nat.mod_eq_of_lt hbal_lt]
    have hc8_mem : c8.mem = fc.mem := by rw [hstc8.2.1, hc7_mem]
    have hc8_run : c8.status = .Running := by rw [hstc8.2.2.1, hst_c7.2.2.1, hc6_run]
    have hc8_sp : c8.sp = e.state.sp - 112#64 := by rw [hstc8.2.2.2.1, hst_c7.2.2.2.1, hc6_sp]
    have hc8_x10 : c8.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (builderBalance m a (builderIndexVal m a)) := by
      rw [hstc8.2.2.2.2.2, hst_c7.2.2.2.2.2, hc6_x10]
    have hc8_x11 : c8.readReg64 (.gpr 11#5) = BitVec.ofNat 64 (minDepositAmount + pending) := by
      rw [hstc8.2.2.2.2.2, hst_c7.2.2.2.2.2, hc6_x11]
    have hc8_x18 : c8.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) := by
      change c8.readReg64 (.gpr 18#5) = _
      rw [hstc8.2.2.2.2.2, hst_c7.2.2.2.2.2]; exact hc6_x18
    have hc8_x21 : c8.readReg64 (.gpr 21#5) = addr a.bidAmount := by
      rw [hstc8.2.2.2.2.2, hst_c7.2.2.2.2.2, hc6_x21]
    have hc8_x22 : c8.readReg64 (.gpr 22#5) = addr a.out := by
      rw [hstc8.2.2.2.2.2, hst_c7.2.2.2.2.2, hc6_x22]
    have hfc9 : e.prog.fetchMem c8.mem c8.pc = some (iBcc 0x18#64) := by
      rw [hc8_pc, hc8_mem]; exact hf_comp 9 (by omega) (by omega) _ hd_c9
    obtain ⟨c9, hc9⟩ : ∃ c9, c9 = e.prog.evalInst (iBcc 0x18#64) c8 := ⟨_, rfl⟩
    have hst_c9 := step_bcond_cc e.prog c8 0x18#64
    rw [← hc9, hc8_c] at hst_c9
    by_cases hblt : builderBalance m a (builderIndexVal m a) < minDepositAmount + pending
    · have hcc : decide (minDepositAmount + pending ≤ builderBalance m a (builderIndexVal m a)) = false := by
        simp [Nat.not_le.mpr hblt]
      simp only [hcc, ↓reduceIte] at hst_c9
      have hc9_pc : c9.pc = e.base + BitVec.ofNat 64 (4 * (okEpIdx a.preset - 1)) := by
        rw [hst_c9.1, hc8_pc, BitVec.add_assoc]
        exact congrArg (e.base + ·) (by
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
          cases a.preset <;> decide)
      have hc9_mem : c9.mem = fc.mem := by rw [hst_c9.2.1, hc8_mem]
      have hok1_idx : postCompIdx a.preset + 15 = okEpIdx a.preset - 1 := by cases a.preset <;> rfl
      obtain ⟨c10, hc10⟩ : ∃ c10, c10 = e.prog.evalInst (iMovRet 0#16) c9 := ⟨_, rfl⟩
      have hfc10 : e.prog.fetchMem c9.mem c9.pc = some (iMovRet 0#16) := by
        rw [hc9_pc, hc9_mem, ← hok1_idx]; exact hf_comp 15 (by omega) (by omega) _ hd_c15
      have hstc10 := step_movz e.prog c9 0#5 (by decide) 0#16
      rw [← hc10] at hstc10
      have hc10_pc : c10.pc = e.base + BitVec.ofNat 64 (4 * okEpIdx a.preset) := by
        rw [hstc10.1, hc9_pc, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, bv64_add_ofNat,
          show 4 * (okEpIdx a.preset - 1) + 4 = 4 * okEpIdx a.preset by cases a.preset <;> decide]
      have hc10_x0 : c10.readReg64 (.gpr 0#5) = 0#64 := by rw [hstc10.2.2.2.2.2.1]; decide
      have hc10_mem : c10.mem = fc.mem := by rw [hstc10.2.1, hc9_mem]
      obtain ⟨f, evsEp, hwalkEp, hretEp, hf_x0, hf_mem, hlenEp, hallEp, pcsEp⟩ :=
        postcall_ep_run e m a hadm hProg hmk c10 (okEpIdx a.preset) hok_ep_decs.1 hok_ep_decs.2.1
          hok_ep_decs.2.2.1 hok_ep_decs.2.2.2.1 hok_ep_decs.2.2.2.2.1
          hok_ep_decs.2.2.2.2.2.1 hok_ep_decs.2.2.2.2.2.2.1 hok_ep_decs.2.2.2.2.2.2.2.1
          hok_ep_decs.2.2.2.2.2.2.2.2
          (by rw [hstc10.2.2.1, hst_c9.2.2.1, hc8_run])
          (by rw [hstc10.2.2.2.1, hst_c9.2.2.2.1, hc8_sp]) hc10_pc
          (fun q => by rw [hc10_mem]; exact hperm q)
          (fun q hq => by rw [hc10_mem]; exact hlazy q hq)
          (by rw [hc10_mem]; exact hsaved29) (by rw [hc10_mem]; exact hsaved30)
          (by rw [hc10_mem]; exact hsaved19) (by rw [hc10_mem]; exact hsaved20)
          (by rw [hc10_mem]; exact hsaved21) (by rw [hc10_mem]; exact hsaved22)
          (by rw [hc10_mem]; exact hsaved23) (by rw [hc10_mem]; exact hsaved24)
          (by rw [hc10_mem]; exact hsaved25) (by rw [hc10_mem]; exact hsaved26)
          (by rw [hc10_mem]; exact hsaved27) (by rw [hc10_mem]; exact hsaved28)
          (by change c10.readReg64 (.gpr 18#5) = _
              rw [hstc10.2.2.2.2.2.2 _ (by decide), hst_c9.2.2.2.2.2]; exact hc8_x18)
          (by rw [hc10_mem]; exact hload)
      have hf_x0' : f.readReg64 (.gpr 0#5) = 0#64 := by rw [hf_x0, hc10_x0]
      have hf_mem' : f.mem = fc.mem := by rw [hf_mem, hc10_mem]
      have hholds : HoldsU64 f.mem.read8 a.out 0 := by
        refine ⟨by decide, ?_⟩
        rw [u64At_eq_of_agree (m2 := fun _ => 0#8) (fun j hj => by rw [hf_mem', hout0 j hj])]
        simp [u64At, readLE, byteAt]
      have hexp : expectedOutcome m a = .ok false := by
        unfold expectedOutcome; simp [hvalid, htp, hov, hblt]
      have hres : spec.result m a (f.readReg64 (.gpr 0#5)).toNat f.mem.read8 := by
        dsimp only [spec, CanBuilderCoverBid.spec]; rw [result_eq_expectedOutcome, hexp]
        exact ⟨by rw [hf_x0']; rfl, by simpa using hholds⟩
      let evsTail := [e.mkEvent (iBcs 0x40#64) c6, e.mkEvent iCmpBal c7,
        e.mkEvent (iBcc 0x18#64) c8, e.mkEvent (iMovRet 0#16) c9] ++ evsEp
      have hevs_stk : ∀ ev ∈ evsEp, ∀ acc ∈ ev.accesses, ∀ q ∈ acc.addresses, stack e q :=
        fun ev hev acc ha q hq => (hallEp ev hev).2.2 acc ha |>.2 q hq
      have hdb_tail : ∀ b, dataBytes e b (evsMid ++ evsTail) = dataBytes e b evsMid := fun b => by
        rw [dataBytes_append]
        have h1 : dataBytes e b evsTail = [] := by
          simp only [evsTail, List.cons_append, List.nil_append]
          rw [dataBytes_cons_nonmem _ _ _ _ (by rw [hmk]; rfl),
              dataBytes_cons_nonmem _ _ _ _ (by rw [hmk]; rfl),
              dataBytes_cons_nonmem _ _ _ _ (by rw [hmk]; rfl),
              dataBytes_cons_nonmem _ _ _ _ (by rw [hmk]; rfl),
              ← List.nil_append evsEp, dataBytes_append_stack _ _ [] evsEp hevs_stk]
          rfl
        rw [h1, List.append_nil]
      have hpa : postcallAccesses e.state.sp m a =
          [⟨false, addr a.builderIndex, 8⟩] ++ lookupAccesses m a ++
          [⟨false, addr (builderAddr m a (builderIndexVal m a) + builderBalanceOffset), 8⟩,
           ⟨false, e.state.sp - 16#64, 8⟩] := by
        unfold postcallAccesses; simp [hvalid, htp, hov, hblt]
      refine ⟨f, evsMid ++ evsTail, ?_, hretEp, hres, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · apply hmid_walk
        refine dwalk_flat_step_state hc6_run hfc7 rfl rfl hc7 ?_
        refine dwalk_flat_step_state (by rw [hst_c7.2.2.1, hc6_run]) hfc8 rfl rfl hc8 ?_
        refine dwalk_flat_step_state hc8_run hfc9 rfl rfl hc9 ?_
        exact dwalk_flat_step_state (by rw [hst_c9.2.2.1, hc8_run]) hfc10 rfl rfl hc10 hwalkEp
      · intro q hns hnw; rw [hf_mem']; exact hagree_nonstack q hns hnw
      · simp [evsTail, postcallSteps, htp, hov, hblt, hmid_len, hlenEp]; omega
      · rw [hdb_tail false, hpa]; exact dataBytes_of_accesses_eq e false evsMid _ hmid_acc
      · rw [hdb_tail true, hpa]; exact dataBytes_of_accesses_eq e true evsMid _ hmid_acc
      · rw [calls_append, hmid_calls, List.nil_append]
        simp only [evsTail, calls, List.cons_append, List.nil_append, List.filterMap_cons,
          show (e.mkEvent (iBcs 0x40#64) c6).target = none by rw [hmk]; rfl,
          show (e.mkEvent iCmpBal c7).target = none by rw [hmk]; rfl,
          show (e.mkEvent (iBcc 0x18#64) c8).target = none by rw [hmk]; rfl,
          show (e.mkEvent (iMovRet 0#16) c9).target = none by rw [hmk]; rfl]
        exact calls_eq_nil e evsEp (fun ev hev => (hallEp ev hev).1)
      · intro ev hev; simp only [evsTail, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
        rcases hev with h1 | (rfl | rfl | rfl | rfl) | hevEp
        · exact hmid_low ev h1
        · rw [hmk]; dsimp only [mkEvent]; rw [hc6_sp]; exact bv64_sub_sub112_toNat e.state.sp
        · rw [hmk]; dsimp only [mkEvent]; rw [hst_c7.2.2.2.1, hc6_sp]; exact bv64_sub_sub112_toNat e.state.sp
        · rw [hmk]; dsimp only [mkEvent]; rw [hc8_sp]; exact bv64_sub_sub112_toNat e.state.sp
        · rw [hmk]; dsimp only [mkEvent]; rw [hst_c9.2.2.2.1, hc8_sp]; exact bv64_sub_sub112_toNat e.state.sp
        · exact (hallEp ev hevEp).2.1
      · simp only [evsTail, List.map_append, List.map_cons, List.map_nil, hmk, mkEvent,
          hc6_pc, hc7_pc, hc8_pc, hc9_pc, pcsEp, midPCs, postPCs, htp, hov, hblt,
          ite_false, ite_true, offsetsPCs, wordPCs, List.cons_append, List.nil_append]
    · have hle_bal : minDepositAmount + pending ≤ builderBalance m a (builderIndexVal m a) :=
        Nat.le_of_not_lt hblt
      have hcc : decide (minDepositAmount + pending ≤ builderBalance m a (builderIndexVal m a)) = true := by
        simp [hle_bal]
      simp only [hcc, Bool.true_eq_false, ↓reduceIte] at hst_c9
      have hc9_pc : c9.pc = e.base + BitVec.ofNat 64 (4 * (postCompIdx a.preset + 10)) := by
        rw [hst_c9.1, hc8_pc, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, bv64_add_ofNat,
          show 4 * (postCompIdx a.preset + 9) + 4 = 4 * (postCompIdx a.preset + 10) by omega]
      have hc9_mem : c9.mem = fc.mem := by rw [hst_c9.2.1, hc8_mem]
      obtain ⟨f, evsGe, hwalkGe, hretGe, hresGe, hagreeGe, hlenGe, hdbGe, hcallsGe, hlowGe, pcsGe⟩ :=
        postcall_some_ge_run e m a fc c9 cBase pending hadm hProg hmk hload hperm hlazy
          hsaved29 hsaved30 hsaved19 hsaved20 hsaved21 hsaved22 hsaved23 hsaved24 hsaved25 hsaved26 hsaved27 hsaved28
          hagree_nonstack hent hvalid htp hov hblt hbal_lt hsum_lt hf_comp hc9_pc hc9_mem
          (by rw [hst_c9.2.2.1, hc8_run]) (by rw [hst_c9.2.2.2.1, hc8_sp])
          (by rw [hst_c9.2.2.2.2.2, hc8_x10]) (by rw [hst_c9.2.2.2.2.2, hc8_x11])
          (by change c9.readReg64 (.gpr 18#5) = _
              rw [hst_c9.2.2.2.2.2]; exact hc8_x18)
          (by rw [hst_c9.2.2.2.2.2, hc8_x21]) (by rw [hst_c9.2.2.2.2.2, hc8_x22])
      let evsPre := [e.mkEvent (iBcs 0x40#64) c6, e.mkEvent iCmpBal c7, e.mkEvent (iBcc 0x18#64) c8]
      let evsTail := evsPre ++ evsGe
      have hdb_full : ∀ b, dataBytes e b (evsMid ++ evsTail) =
          filterDataBytes e b (evsMid.flatMap Event.accesses ++
            [⟨false, addr a.bidAmount, 8⟩, ⟨true, addr a.out, 8⟩]) := fun b => by
        rw [dataBytes_append, show evsTail = evsPre ++ evsGe from rfl, dataBytes_append]
        have hpre0 : dataBytes e b evsPre = [] := by
          simp only [evsPre]
          rw [dataBytes_cons_nonmem _ _ _ _ (by rw [hmk]; rfl),
              dataBytes_cons_nonmem _ _ _ _ (by rw [hmk]; rfl),
              dataBytes_cons_nonmem _ _ _ _ (by rw [hmk]; rfl)]
          rfl
        rw [hpre0, List.nil_append, hdbGe b,
            dataBytes_of_accesses_eq e b evsMid (evsMid.flatMap Event.accesses) rfl]
        simp only [filterDataBytes, List.filter_append, List.flatMap_append]
      have hpa : postcallAccesses e.state.sp m a =
          [⟨false, addr a.builderIndex, 8⟩] ++ lookupAccesses m a ++
          [⟨false, addr (builderAddr m a (builderIndexVal m a) + builderBalanceOffset), 8⟩,
           ⟨false, e.state.sp - 16#64, 8⟩] ++
          [⟨false, addr a.bidAmount, 8⟩, ⟨true, addr a.out, 8⟩] := by
        unfold postcallAccesses; simp [hvalid, htp, hov, hblt]
      refine ⟨f, evsMid ++ evsTail, ?_, hretGe, hresGe, hagreeGe, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · apply hmid_walk
        refine dwalk_flat_step_state hc6_run hfc7 rfl rfl hc7 ?_
        refine dwalk_flat_step_state (by rw [hst_c7.2.2.1, hc6_run]) hfc8 rfl rfl hc8 ?_
        exact dwalk_flat_step_state hc8_run hfc9 rfl rfl hc9 hwalkGe
      · simp [evsTail, evsPre, postcallSteps, htp, hov, hblt, hmid_len, hlenGe]; omega
      · rw [hdb_full false, hpa, hmid_acc]
      · rw [hdb_full true, hpa, hmid_acc]
      · rw [calls_append, hmid_calls, List.nil_append, show evsTail = evsPre ++ evsGe from rfl, calls_append, hcallsGe, List.append_nil]
        simp [evsPre, calls, hmk, mkEvent]
      · intro ev hev; simp only [evsTail, List.mem_append, evsPre, List.mem_cons, List.not_mem_nil, or_false] at hev
        rcases hev with h1 | (rfl | rfl | rfl) | h3
        · exact hmid_low ev h1
        · rw [hmk]; dsimp only [mkEvent]; rw [hc6_sp]; exact bv64_sub_sub112_toNat e.state.sp
        · rw [hmk]; dsimp only [mkEvent]; rw [hst_c7.2.2.2.1, hc6_sp]; exact bv64_sub_sub112_toNat e.state.sp
        · rw [hmk]; dsimp only [mkEvent]; rw [hc8_sp]; exact bv64_sub_sub112_toNat e.state.sp
        · exact hlowGe ev h3
      · simp only [evsTail, evsPre, List.map_append, List.map_cons, List.map_nil, hmk, mkEvent,
          hc6_pc, hc7_pc, hc8_pc, pcsGe, midPCs, postPCs, htp, hov, hblt,
          ite_false, offsetsPCs, wordPCs]

/-- The repeated builder lookup, ending immediately before balance arithmetic. -/
private structure PostChecked (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (fc s5 : Arm64.State) (evs : List Event) : Prop where
  pc : s5.pc = e.base + BitVec.ofNat 64 (4 * postCompIdx a.preset)
  mem : s5.mem = fc.mem
  run : s5.status = .Running
  sp : s5.sp = e.state.sp - 112#64
  x1 : s5.readReg64 (.gpr 1#5) = BitVec.ofNat 64 (builderIndexVal m a)
  x9 : s5.readReg64 (.gpr 9#5) = addr (a.state + buildersPartOffset m a)
  x18 : s5.readReg64 (argReg 18) = e.state.readReg64 (argReg 18)
  x21 : s5.readReg64 (.gpr 21#5) = addr a.bidAmount
  x22 : s5.readReg64 (.gpr 22#5) = addr a.out
  walk : ∀ f tail, PreservingWalk e.prog e.mkEvent 0 s5 f tail → PreservingWalk e.prog e.mkEvent 0 fc f (evs ++ tail)
  len : evs.length = 4 + lookupSteps a.preset
  accesses : evs.flatMap Event.accesses = [⟨false, addr a.builderIndex, 8⟩] ++ lookupAccesses m a
  noCalls : calls e evs = []
  low : ∀ ev ∈ evs, (e.state.sp - ev.low).toNat ≤ 112
  pcs : evs.map Event.pc = postCheckedPCs e.base a.preset

private theorem postcall_checked_run (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (fc : Arm64.State) (cBase : BitVec 64)
    (hadm : Contract.Admissible (argsList a) 112 (spec.readable m a) (spec.writable m a) e m)
    (hProg : e.prog = Arm64.Program.ofWords e.base (linkedWords a.preset e.base cBase))
    (hmk : e.mkEvent = mkEvent)
    (hload : e.prog.CodeLoaded fc.mem)
    (hrun : fc.status = .Running)
    (hsp : fc.sp = e.state.sp - 112#64)
    (hpc : fc.pc = e.base + BitVec.ofNat 64 (4 * (callWordIdx a.preset + 1)))
    (hperm : ∀ q, fc.mem.perm q = e.state.mem.perm q)
    (hlazy : ∀ q, e.state.mem.isLazyFree q = false → fc.mem.isLazyFree q = false)
    (hx18 : fc.readReg64 (argReg 18) = e.state.readReg64 (argReg 18))
    (hx19 : fc.readReg64 (.gpr 19#5) = addr a.state)
    (hx20 : fc.readReg64 (.gpr 20#5) = addr a.builderIndex)
    (hx21 : fc.readReg64 (.gpr 21#5) = addr a.bidAmount)
    (hx22 : fc.readReg64 (.gpr 22#5) = addr a.out)
    (hagree_nonstack : ∀ q, ¬stack e q → ¬Within a.out 8 q → fc.mem.read8 q = m q)
    (hent : spec.entry m a) (hvalid : ¬(buildersCount m a ≤ builderIndexVal m a))
    (hfc_x0 : fc.readReg64 (.gpr 0#5) = 0#64) :
    ∃ s5 evs, PostChecked e m a fc s5 evs := by
  have hfetch := fun (idx : Nat) (hidx : idx < (presetWords a.preset).size)
      (hne : idx ≠ callWordIdx a.preset) ins hdec =>
    caller_fetchAt_ne hProg ⟨idx, hidx⟩ hne fc.mem hload ins hdec
  have hcb_sz : callWordIdx a.preset + 1 < (presetWords a.preset).size := by cases a.preset <;> decide
  have hcb_ne : callWordIdx a.preset + 1 ≠ callWordIdx a.preset := by omega
  have hd_cbnz : ∃ cbnzOff,
      decode ((presetWords a.preset)[callWordIdx a.preset + 1]'(by cases a.preset <;> decide)) = some (iCbnz cbnzOff) ∧
      e.base + BitVec.ofNat 64 (4 * (callWordIdx a.preset + 1)) + cbnzOff =
        e.base + BitVec.ofNat 64 (4 * okEpIdx a.preset) := by
    clear hcb_sz hcb_ne
    cases a.preset
    · exact ⟨0x70#64, dec_m29, by rw [BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)⟩
    · exact ⟨0x60#64, dec_n25, by rw [BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)⟩
  rcases hd_cbnz with ⟨cbnzOff, hdec_cbnz, _hcbnz_target⟩
  have hfetch_cbnz : e.prog.fetchMem fc.mem fc.pc = some (iCbnz cbnzOff) := by
    rw [hpc]; exact hfetch _ hcb_sz hcb_ne _ hdec_cbnz
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = e.prog.evalInst (iCbnz cbnzOff) fc := ⟨_, rfl⟩
  have hst1 := step_cbnz e.prog fc 0#5 cbnzOff
  rw [← hs1, hfc_x0] at hst1
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hst1
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (4 * (callWordIdx a.preset + 2)) := by
    rw [hst1.1, hpc, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, bv64_add_ofNat,
      show 4 * (callWordIdx a.preset + 1) + 4 = 4 * (callWordIdx a.preset + 2) by omega]
  have h_lkp2_sz : callWordIdx a.preset + 3 < (presetWords a.preset).size := by cases a.preset <;> decide
  have hd_mov0 : decode ((presetWords a.preset)[callWordIdx a.preset + 2]'(by cases a.preset <;> decide)) = some (iMov 0 19) := by
    cases a.preset; exact dec_m30; exact dec_n26
  have hd_ldr1 : decode ((presetWords a.preset)[callWordIdx a.preset + 3]'(by cases a.preset <;> decide)) = some iLdrBIdx := by
    cases a.preset; exact dec_m31; exact dec_n27
  obtain ⟨s2, hs2⟩ : ∃ s2, s2 = e.prog.evalInst (iMov 0 19) s1 := ⟨_, rfl⟩
  have hf1 : e.prog.fetchMem s1.mem s1.pc = some (iMov 0 19) := by
    rw [hs1_pc, hst1.2.1]; exact hfetch _ (by omega) (by omega) _ hd_mov0
  have hst2 := step_mov_reg e.prog s1 0#5 19#5 (by decide)
  change s2 = e.prog.evalInst (iMov 0#5 19#5) s1 at hs2
  rw [← hs2] at hst2
  have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (4 * (callWordIdx a.preset + 3)) := by
    rw [hst2.1, hs1_pc, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, bv64_add_ofNat,
      show 4 * (callWordIdx a.preset + 2) + 4 = 4 * (callWordIdx a.preset + 3) by omega]
  have hs2_x0 : s2.readReg64 (.gpr 0#5) = addr a.state := by
    rw [hst2.2.2.2.2.2.1, hst1.2.2.2.2.2, hx19]
  have hs2_x20 : s2.readReg64 (.gpr 20#5) = addr a.builderIndex := by
    rw [hst2.2.2.2.2.2.2 _ (by decide), hst1.2.2.2.2.2, hx20]
  have hbidx_agree : ∀ j < 8, s2.mem.read8 (addr (a.builderIndex + j)) = m (addr (a.builderIndex + j)) := fun j hj => by
    rw [hst2.2.1, hst1.2.1]
    apply hagree_nonstack
    · exact fun hs => (hadm.stackApart _ hs).2.1 (Or.inr (Or.inr (Or.inr (Or.inl (by
        have hf := hent.2.2.2.2.2.2.2.2.2.1; unfold Fits at hf
        unfold Within; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)))))
    · have ha_bi := hent.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hf := hent.2.2.2.2.2.2.2.2.2.1; unfold Fits at hf
      unfold Within; unfold Apart at ha_bi
      rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  have hea2 : s2.readReg64 (.gpr 20#5) + 0#64 = addr a.builderIndex := by
    rw [hs2_x20, BitVec.add_zero]
  have hcan_bi : s2.mem.canRead (addr a.builderIndex) 8 = true := by
    rw [hst2.2.1, hst1.2.1]
    refine canRead_of_perm_mono hperm hlazy _ 8 (canRead8_of_canRead1 _ _ fun j hj =>
      hadm.readPerm _ (Or.inr (Or.inr (Or.inr (Or.inl (by
        have hf := hent.2.2.2.2.2.2.2.2.2.1; unfold Fits at hf
        unfold Within; rw [addr_add_nat _ j (by omega), addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega))))))
  obtain ⟨s3, hs3⟩ : ∃ s3, s3 = e.prog.evalInst iLdrBIdx s2 := ⟨_, rfl⟩
  have hf2 : e.prog.fetchMem s2.mem s2.pc = some iLdrBIdx := by
    rw [hs2_pc, hst2.2.1, hst1.2.1]; exact hfetch _ h_lkp2_sz (by omega) _ hd_ldr1
  have hst3 := step_ldr_off e.prog s2 1#5 20#5 (by decide) 0#64 (addr a.builderIndex) hea2 hcan_bi
  rw [← hs3] at hst3
  have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (4 * (callWordIdx a.preset + 4)) := by
    rw [hst3.1, hs2_pc, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, bv64_add_ofNat,
      show 4 * (callWordIdx a.preset + 3) + 4 = 4 * (callWordIdx a.preset + 4) by omega]
  have hs3_mem : s3.mem = fc.mem := by rw [hst3.2.1, hst2.2.1, hst1.2.1]
  have hs3_run : s3.status = .Running := by rw [hst3.2.2.1, hst2.2.2.1, hst1.2.2.1, hrun]
  have hs3_sp : s3.sp = e.state.sp - 112#64 := by rw [hst3.2.2.2.1, hst2.2.2.2.1, hst1.2.2.2.1, hsp]
  have hs3_x0 : s3.readReg64 (.gpr 0#5) = addr a.state := by
    rw [hst3.2.2.2.2.2.2 _ (by decide), hs2_x0]
  have hs3_x1 : s3.readReg64 (.gpr 1#5) = BitVec.ofNat 64 (builderIndexVal m a) := by
    rw [hst3.2.2.2.2.2.1]
    exact read64_eq_of_within_agree s2.mem m a.builderIndex hent.2.2.2.2.2.2.2.2.2.1 hbidx_agree
  have hs3_x18 : s3.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) := by
    change s3.readReg64 (.gpr 18#5) = _
    rw [hst3.2.2.2.2.2.2 _ (by decide), hst2.2.2.2.2.2.2 _ (by decide), hst1.2.2.2.2.2]
    exact hx18
  have hs3_x21 : s3.readReg64 (.gpr 21#5) = addr a.bidAmount := by
    rw [hst3.2.2.2.2.2.2 _ (by decide), hst2.2.2.2.2.2.2 _ (by decide), hst1.2.2.2.2.2, hx21]
  have hs3_x22 : s3.readReg64 (.gpr 22#5) = addr a.out := by
    rw [hst3.2.2.2.2.2.2 _ (by decide), hst2.2.2.2.2.2.2 _ (by decide), hst1.2.2.2.2.2, hx22]
  have hstart2 : (a.preset = .mainnet ∧ (callWordIdx a.preset + 4 = 14 ∨ callWordIdx a.preset + 4 = 32)) ∨
      (a.preset = .minimal ∧ (callWordIdx a.preset + 4 = 14 ∨ callWordIdx a.preset + 4 = 28)) := by
    cases a.preset <;> simp [callWordIdx]
  have hagree_st : ∀ q, Within a.state (beaconStateMinBytes a.preset) q → s3.mem.read8 q = m q := fun q hq => by
    rw [hs3_mem]
    apply hagree_nonstack
    · exact fun hs => (hadm.stackApart _ hs).2.1 (Or.inl hq)
    · have ha_st := hent.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      unfold Apart at ha_st; unfold Within at hq ⊢; omega
  have hcan_off : s3.mem.canRead (addr (a.state + buildersOffset a.preset)) 8 = true := by
    rw [hs3_mem]
    refine canRead_of_perm_mono hperm hlazy _ 8 (canRead8_of_canRead1 _ _ fun j hj =>
      hadm.readPerm _ (Or.inl (by
        have hsfit := hent.2.1; unfold Fits at hsfit
        have hlt_o := (buildersOffset_lt_min a.preset).1
        unfold Within; rw [addr_add_nat _ j (by omega), addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)))
  have hcan_cnt : s3.mem.canRead (addr (a.state + buildersCountOffset a.preset)) 8 = true := by
    rw [hs3_mem]
    refine canRead_of_perm_mono hperm hlazy _ 8 (canRead8_of_canRead1 _ _ fun j hj =>
      hadm.readPerm _ (Or.inl (by
        have hsfit := hent.2.1; unfold Fits at hsfit
        have hlt_c := (buildersOffset_lt_min a.preset).2
        have hfit_c : a.state + buildersCountOffset a.preset + j < 2 ^ 64 := by omega
        unfold Within; rw [addr_add_nat _ j (by omega), addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfit_c]; omega)))
  obtain ⟨s4, evsLkp, hLkp⟩ := lookup_builders_run e m a s3 (callWordIdx a.preset + 4) cBase
    hProg hmk (by rw [hs3_mem]; exact hload) hs3_run hs3_pc hstart2 hs3_x0 hs3_x1 hent hagree_st hcan_off hcan_cnt
  have hnot_c : s4.pstate.c = false := by rw [hLkp.hc]; simp [hvalid]
  have hbcs2_idx : callWordIdx a.preset + 4 + lookupSteps a.preset = postCompIdx a.preset - 1 := by
    cases a.preset <;> rfl
  have hpc_bcs2 : s4.pc = e.base + BitVec.ofNat 64 (4 * (postCompIdx a.preset - 1)) := by
    rw [hLkp.hpc, hbcs2_idx]
  have hd_bcs2 : decode ((presetWords a.preset)[postCompIdx a.preset - 1]'(by cases a.preset <;> decide)) =
      some (iBcs 0x80#64) := by
    cases a.preset; exact dec_m40; exact dec_n32
  have hf_bcs2 : e.prog.fetchMem s4.mem s4.pc = some (iBcs 0x80#64) := by
    rw [hpc_bcs2, hLkp.hmem, hs3_mem]
    exact hfetch _ (by cases a.preset <;> decide)
      (by cases a.preset <;> simp [postCompIdx, callWordIdx]) _ hd_bcs2
  obtain ⟨s5, hs5⟩ : ∃ s5, s5 = e.prog.evalInst (iBcs 0x80#64) s4 := ⟨_, rfl⟩
  have hst5 := step_bcond_cs e.prog s4 0x80#64
  rw [← hs5, hnot_c] at hst5
  simp only [Bool.false_eq_true, ↓reduceIte] at hst5
  have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 (4 * (postCompIdx a.preset)) := by
    rw [hst5.1, hpc_bcs2, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, bv64_add_ofNat,
      show 4 * (postCompIdx a.preset - 1) + 4 = 4 * postCompIdx a.preset by cases a.preset <;> decide]
  let evsPre := [e.mkEvent (iCbnz cbnzOff) fc, e.mkEvent (iMov 0 19) s1, e.mkEvent iLdrBIdx s2]
  let evs := evsPre ++ evsLkp ++ [e.mkEvent (iBcs 0x80#64) s4]
  refine ⟨s5, evs, ⟨hs5_pc, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [hst5.2.1, hLkp.hmem, hs3_mem]
  · rw [hst5.2.2.1, hLkp.hrun, hs3_run]
  · rw [hst5.2.2.2.1, hLkp.hsp, hs3_sp]
  · rw [hst5.2.2.2.2.2 1#5, hLkp.hx1]
  · rw [hst5.2.2.2.2.2 9#5, hLkp.hx9]
  · change s5.readReg64 (.gpr 18#5) = _
    rw [hst5.2.2.2.2.2 18#5]
    change s4.readReg64 (argReg 18) = _
    exact hLkp.hx18.trans hs3_x18
  · rw [hst5.2.2.2.2.2 21#5, hLkp.hx21, hs3_x21]
  · rw [hst5.2.2.2.2.2 22#5, hLkp.hx22, hs3_x22]
  · intro f tail hw
    simp only [evs, evsPre, List.append_assoc, List.cons_append, List.nil_append]
    refine dwalk_flat_step_state hrun hfetch_cbnz rfl rfl hs1 ?_
    refine dwalk_flat_step_state (by rw [hst1.2.2.1, hrun]) hf1 rfl rfl hs2 ?_
    refine dwalk_flat_step_state (by rw [hst2.2.2.1, hst1.2.2.1, hrun]) hf2 rfl rfl hs3 ?_
    apply hLkp.hwalk
    exact dwalk_flat_step_state (hLkp.hrun.trans hs3_run) hf_bcs2 rfl rfl hs5 hw
  · simp [evs, evsPre, hLkp.hlen]; omega
  · rw [List.flatMap_append, List.flatMap_append, hLkp.hacc]
    simp only [evsPre, List.flatMap_cons, List.flatMap_nil, List.append_nil, hmk, mkEvent]
    rw [dataAccesses_ldr_gpr_off 1#5 20#5 (by decide) 0#64, hs2_x20, BitVec.add_zero]
    simp [dataAccesses]
  · apply calls_eq_nil
    intro ev hev
    simp only [evs, List.mem_append, List.mem_singleton] at hev
    rcases hev with (h1 | h2) | rfl
    · simp only [evsPre, List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with rfl | rfl | rfl <;> · rw [hmk]; rfl
    · exact (hLkp.hnocall ev h2).1
    · rw [hmk]; rfl
  · intro ev hev
    simp only [evs, List.mem_append, List.mem_singleton] at hev
    rcases hev with (h1 | h2) | rfl
    · simp only [evsPre, List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with rfl | rfl | rfl
      · rw [hmk]; dsimp only [mkEvent]; rw [hsp]; exact bv64_sub_sub112_toNat e.state.sp
      · rw [hmk]; dsimp only [mkEvent]; rw [hst1.2.2.2.1, hsp]; exact bv64_sub_sub112_toNat e.state.sp
      · rw [hmk]; dsimp only [mkEvent]; rw [hst2.2.2.2.1, hst1.2.2.2.1, hsp]; exact bv64_sub_sub112_toNat e.state.sp
    · rw [(hLkp.hnocall ev h2).2, hs3_sp]; exact bv64_sub_sub112_toNat e.state.sp
    · rw [hmk]; dsimp only [mkEvent]; rw [hLkp.hsp, hs3_sp]; exact bv64_sub_sub112_toNat e.state.sp
  · simp only [evs, evsPre, List.map_append, List.map_cons, List.map_nil, hmk, mkEvent,
      hpc, hs1_pc, hs2_pc, hLkp.pcs, hpc_bcs2, postCheckedPCs, wordPCs, List.cons_append, List.nil_append]

/-- Final balance and carry values, together with the exact seven-instruction trace. -/
private structure PostComputed (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (fc s5 c6 : Arm64.State) (pending : Nat) (evs : List Event) : Prop where
  pc : c6.pc = e.base + BitVec.ofNat 64 (4 * (postCompIdx a.preset + 7))
  carry : c6.pstate.c = decide (2 ^ 64 ≤ minDepositAmount + pending)
  x10 : c6.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (builderBalance m a (builderIndexVal m a))
  x11 : c6.readReg64 (.gpr 11#5) = BitVec.ofNat 64 (minDepositAmount + pending)
  mem : c6.mem = fc.mem
  run : c6.status = .Running
  sp : c6.sp = e.state.sp - 112#64
  x18 : c6.readReg64 (argReg 18) = e.state.readReg64 (argReg 18)
  x21 : c6.readReg64 (.gpr 21#5) = addr a.bidAmount
  x22 : c6.readReg64 (.gpr 22#5) = addr a.out
  walk : ∀ f tail, PreservingWalk e.prog e.mkEvent 0 c6 f tail → PreservingWalk e.prog e.mkEvent 0 s5 f (evs ++ tail)
  len : evs.length = 7
  accesses : evs.flatMap Event.accesses =
    [⟨false, addr (builderAddr m a (builderIndexVal m a) + builderBalanceOffset), 8⟩,
     ⟨false, e.state.sp - 16#64, 8⟩]
  noCalls : calls e evs = []
  low : ∀ ev ∈ evs, (e.state.sp - ev.low).toNat ≤ 112
  pcs : evs.map Event.pc = offsetsPCs e.base (postCompIdx a.preset) [0, 1, 2, 3, 4, 5, 6]

private theorem postcall_fetch (e : Contract.Env) (a : Args) (fc : Arm64.State) (cBase : BitVec 64)
    (hProg : e.prog = Arm64.Program.ofWords e.base (linkedWords a.preset e.base cBase))
    (hload : e.prog.CodeLoaded fc.mem) (off : Nat) (_hoff : off ≤ 15)
    (hsz : postCompIdx a.preset + off < (presetWords a.preset).size) (ins : Arm64.Instr)
    (hdec : decode ((presetWords a.preset)[postCompIdx a.preset + off]'hsz) = some ins) :
    e.prog.fetchMem fc.mem (e.base + BitVec.ofNat 64 (4 * (postCompIdx a.preset + off))) = some ins :=
  caller_fetchAt_ne hProg ⟨postCompIdx a.preset + off, hsz⟩
    (show postCompIdx a.preset + off ≠ callWordIdx a.preset by
      cases a.preset <;> simp [postCompIdx, callWordIdx] <;> omega)
    fc.mem hload ins hdec

private structure PostBalance (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (fc s5 c2 : Arm64.State) (evs : List Event) : Prop where
  pc : c2.pc = e.base + BitVec.ofNat 64 (4 * (postCompIdx a.preset + 3))
  mem : c2.mem = fc.mem
  run : c2.status = .Running
  sp : c2.sp = e.state.sp - 112#64
  x10 : c2.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (builderBalance m a (builderIndexVal m a))
  x18 : c2.readReg64 (argReg 18) = e.state.readReg64 (argReg 18)
  x21 : c2.readReg64 (.gpr 21#5) = addr a.bidAmount
  x22 : c2.readReg64 (.gpr 22#5) = addr a.out
  walk : ∀ f tail, PreservingWalk e.prog e.mkEvent 0 c2 f tail → PreservingWalk e.prog e.mkEvent 0 s5 f (evs ++ tail)
  len : evs.length = 3
  accesses : evs.flatMap Event.accesses =
    [⟨false, addr (builderAddr m a (builderIndexVal m a) + builderBalanceOffset), 8⟩]
  noCalls : calls e evs = []
  low : ∀ ev ∈ evs, (e.state.sp - ev.low).toNat ≤ 112
  pcs : evs.map Event.pc = offsetsPCs e.base (postCompIdx a.preset) [0, 1, 2]

private theorem postcall_balance_run (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (fc s5 : Arm64.State) (cBase : BitVec 64) (evsChecked : List Event)
    (hadm : Contract.Admissible (argsList a) 112 (spec.readable m a) (spec.writable m a) e m)
    (hProg : e.prog = Arm64.Program.ofWords e.base (linkedWords a.preset e.base cBase))
    (hmk : e.mkEvent = mkEvent) (hload : e.prog.CodeLoaded fc.mem)
    (hperm : ∀ q, fc.mem.perm q = e.state.mem.perm q)
    (hlazy : ∀ q, e.state.mem.isLazyFree q = false → fc.mem.isLazyFree q = false)
    (hagree_nonstack : ∀ q, ¬stack e q → ¬Within a.out 8 q → fc.mem.read8 q = m q)
    (hent : spec.entry m a) (hvalid : ¬(buildersCount m a ≤ builderIndexVal m a))
    (hchecked : PostChecked e m a fc s5 evsChecked) :
    ∃ c2 evs, PostBalance e m a fc s5 c2 evs := by
  have hsz_comp : postCompIdx a.preset + 15 < (presetWords a.preset).size := by cases a.preset <;> decide
  have hf_comp_fc := postcall_fetch e a fc cBase hProg hload
  obtain ⟨hd_c0, hd_c1, hd_c2, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ :=
    postcall_comp_decs a.preset
  obtain ⟨c0, hc0⟩ : ∃ c0, c0 = e.prog.evalInst iMovzSz s5 := ⟨_, rfl⟩
  have hfc0 : e.prog.fetchMem s5.mem s5.pc = some iMovzSz := by
    rw [hchecked.pc, hchecked.mem]; exact hf_comp_fc 0 (by omega) (by omega) _ hd_c0
  have hstc0 := step_movz e.prog s5 10#5 (by decide) 0x60#16
  rw [← hc0] at hstc0
  have hc0_pc : c0.pc = e.base + BitVec.ofNat 64 (4 * (postCompIdx a.preset + 1)) := by
    rw [hstc0.1, hchecked.pc, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, bv64_add_ofNat,
      show 4 * postCompIdx a.preset + 4 = 4 * (postCompIdx a.preset + 1) by omega]
  obtain ⟨c1, hc1⟩ : ∃ c1, c1 = e.prog.evalInst iMadd c0 := ⟨_, rfl⟩
  have hfc1 : e.prog.fetchMem c0.mem c0.pc = some iMadd := by
    rw [hc0_pc, hstc0.2.1, hchecked.mem]; exact hf_comp_fc 1 (by omega) (by omega) _ hd_c1
  have hstc1 := step_madd e.prog c0 9#5 1#5 10#5 9#5 (by decide)
  rw [← hc1] at hstc1
  have hc1_pc : c1.pc = e.base + BitVec.ofNat 64 (4 * (postCompIdx a.preset + 2)) := by
    rw [hstc1.1, hc0_pc, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, bv64_add_ofNat,
      show 4 * (postCompIdx a.preset + 1) + 4 = 4 * (postCompIdx a.preset + 2) by omega]
  have hb_lt_cnt : builderIndexVal m a < buildersCount m a := Nat.lt_of_not_le hvalid
  have ⟨hbal_fit, hbal_within⟩ := builderBalance_fits m a hent hb_lt_cnt
  have hc1_x9 : c1.readReg64 (.gpr 9#5) = addr (builderAddr m a (builderIndexVal m a)) := by
    rw [hstc1.2.2.2.2.2.1, hstc0.2.2.2.2.2.2 9#5 (by decide),
        hstc0.2.2.2.2.2.2 1#5 (by decide), hstc0.2.2.2.2.2.1,
        hchecked.x9, hchecked.x1]
    change addr (a.state + buildersPartOffset m a) + BitVec.ofNat 64 (builderIndexVal m a) *
      BitVec.ofNat 64 96 = addr (builderAddr m a (builderIndexVal m a))
    simp only [addr, builderAddr, builderMemBytes, ← BitVec.ofNat_mul, ← BitVec.ofNat_add]
    rw [Nat.mul_comm (builderIndexVal m a) 96]
  have hbal_ea : c1.readReg64 (.gpr 9#5) + 0x48#64 =
      addr (builderAddr m a (builderIndexVal m a) + builderBalanceOffset) := by
    rw [hc1_x9]; exact addr_add_nat _ builderBalanceOffset (by have := hbal_fit; unfold Fits at this; omega)
  have hc1_mem : c1.mem = fc.mem := by rw [hstc1.2.1, hstc0.2.1, hchecked.mem]
  have hcan_bal : c1.mem.canRead (addr (builderAddr m a (builderIndexVal m a) + builderBalanceOffset)) 8 = true := by
    have hbal_p : ∀ j < 8, fc.mem.canRead (addr (builderAddr m a (builderIndexVal m a) + builderBalanceOffset) + BitVec.ofNat 64 j) 1 = true := by
      intro j hj
      have hw : spec.readable m a (addr (builderAddr m a (builderIndexVal m a) + builderBalanceOffset) + BitVec.ofNat 64 j) := by
        have hf := hbal_fit; unfold Fits at hf
        rw [addr_add_nat _ j (by omega)]
        exact Or.inr (Or.inl (hbal_within j hj))
      exact canRead_of_perm_mono hperm hlazy _ 1 (hadm.readPerm _ hw)
    rw [hc1_mem]; exact canRead8_of_canRead1 _ _ hbal_p
  have hbal_agree : ∀ j < 8, c1.mem.read8 (addr (builderAddr m a (builderIndexVal m a) + builderBalanceOffset + j)) =
      m (addr (builderAddr m a (builderIndexVal m a) + builderBalanceOffset + j)) := fun j hj => by
    rw [hc1_mem]
    apply hagree_nonstack
    · exact fun hs => (hadm.stackApart _ hs).2.1 (Or.inr (Or.inl (hbal_within j hj)))
    · have ha_b := hent.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hw := hbal_within j hj
      unfold Apart at ha_b; unfold Within at hw ⊢; omega
  obtain ⟨c2, hc2⟩ : ∃ c2, c2 = e.prog.evalInst iLdrBal c1 := ⟨_, rfl⟩
  have hfc2 : e.prog.fetchMem c1.mem c1.pc = some iLdrBal := by
    rw [hc1_pc, hc1_mem]; exact hf_comp_fc 2 (by omega) (by omega) _ hd_c2
  have hstc2 := step_ldr_off e.prog c1 10#5 9#5 (by decide) 0x48#64
    (addr (builderAddr m a (builderIndexVal m a) + builderBalanceOffset)) hbal_ea hcan_bal
  rw [← hc2] at hstc2
  have hc2_pc : c2.pc = e.base + BitVec.ofNat 64 (4 * (postCompIdx a.preset + 3)) := by
    rw [hstc2.1, hc1_pc, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, bv64_add_ofNat,
      show 4 * (postCompIdx a.preset + 2) + 4 = 4 * (postCompIdx a.preset + 3) by omega]
  have hc2_x10 : c2.readReg64 (.gpr 10#5) =
      BitVec.ofNat 64 (builderBalance m a (builderIndexVal m a)) := by
    rw [hstc2.2.2.2.2.2.1]
    exact read64_eq_of_within_agree c1.mem m _ hbal_fit hbal_agree
  have hc2_sp : c2.sp = e.state.sp - 112#64 := by
    rw [hstc2.2.2.2.1, hstc1.2.2.2.1, hstc0.2.2.2.1, hchecked.sp]
  have hc2_mem : c2.mem = fc.mem := by rw [hstc2.2.1, hc1_mem]
  have hc2_run : c2.status = .Running := by
    rw [hstc2.2.2.1, hstc1.2.2.1, hstc0.2.2.1, hchecked.run]
  have hregs : ∀ k : BitVec 5, k ≠ 9#5 → k ≠ 10#5 →
      c2.readReg64 (.gpr k) = s5.readReg64 (.gpr k) := by
    intro k h9 h10
    rw [hstc2.2.2.2.2.2.2 _ h10, hstc1.2.2.2.2.2.2 _ h9, hstc0.2.2.2.2.2.2 _ h10]
  let evs := [e.mkEvent iMovzSz s5, e.mkEvent iMadd c0, e.mkEvent iLdrBal c1]
  refine ⟨c2, evs, ⟨hc2_pc, hc2_mem, hc2_run, hc2_sp, hc2_x10, ?_, ?_, ?_, ?_, rfl, ?_, ?_, ?_, ?_⟩⟩
  · exact (hregs 18#5 (by decide) (by decide)).trans hchecked.x18
  · exact (hregs 21#5 (by decide) (by decide)).trans hchecked.x21
  · exact (hregs 22#5 (by decide) (by decide)).trans hchecked.x22
  · intro f tail hw
    simp only [evs, List.cons_append, List.nil_append]
    refine dwalk_flat_step_state hchecked.run hfc0 rfl rfl hc0 ?_
    refine dwalk_flat_step_state (hstc0.2.2.1.trans hchecked.run) hfc1 rfl rfl hc1 ?_
    exact dwalk_flat_step_state (hstc1.2.2.1.trans (hstc0.2.2.1.trans hchecked.run)) hfc2 rfl rfl hc2 hw
  · simp only [evs, List.flatMap_cons, List.flatMap_nil, List.append_nil, hmk, mkEvent]
    rw [dataAccesses_ldr_gpr_off 10#5 9#5 (by decide) 0x48#64, hbal_ea]
    simp [dataAccesses]
  · simp [evs, calls, hmk, mkEvent]
  · intro v hv
    simp only [evs, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl
    · rw [hmk]; dsimp only [mkEvent]; rw [hchecked.sp]; exact bv64_sub_sub112_toNat e.state.sp
    · rw [hmk]; dsimp only [mkEvent]; rw [hstc0.2.2.2.1, hchecked.sp]; exact bv64_sub_sub112_toNat e.state.sp
    · rw [hmk]; dsimp only [mkEvent]; rw [hstc1.2.2.2.1, hstc0.2.2.2.1, hchecked.sp]
      exact bv64_sub_sub112_toNat e.state.sp
  · simp only [evs, List.map_cons, List.map_nil, hmk, mkEvent, hchecked.pc,
      hc0_pc, hc1_pc, offsetsPCs, wordPCs, Nat.add_zero]

private structure PostPending (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (fc s5 c3 : Arm64.State) (pending : Nat) (evs : List Event) : Prop where
  pc : c3.pc = e.base + BitVec.ofNat 64 (4 * (postCompIdx a.preset + 4))
  mem : c3.mem = fc.mem
  run : c3.status = .Running
  sp : c3.sp = e.state.sp - 112#64
  x10 : c3.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (builderBalance m a (builderIndexVal m a))
  x11 : c3.readReg64 (.gpr 11#5) = BitVec.ofNat 64 pending
  x18 : c3.readReg64 (argReg 18) = e.state.readReg64 (argReg 18)
  x21 : c3.readReg64 (.gpr 21#5) = addr a.bidAmount
  x22 : c3.readReg64 (.gpr 22#5) = addr a.out
  walk : ∀ f tail, PreservingWalk e.prog e.mkEvent 0 c3 f tail → PreservingWalk e.prog e.mkEvent 0 s5 f (evs ++ tail)
  len : evs.length = 4
  accesses : evs.flatMap Event.accesses =
    [⟨false, addr (builderAddr m a (builderIndexVal m a) + builderBalanceOffset), 8⟩,
     ⟨false, e.state.sp - 16#64, 8⟩]
  noCalls : calls e evs = []
  low : ∀ ev ∈ evs, (e.state.sp - ev.low).toNat ≤ 112
  pcs : evs.map Event.pc = offsetsPCs e.base (postCompIdx a.preset) [0, 1, 2, 3]

private theorem postcall_pending_run (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (fc s5 c2 : Arm64.State) (cBase : BitVec 64) (pending : Nat) (evsBal : List Event)
    (hadm : Contract.Admissible (argsList a) 112 (spec.readable m a) (spec.writable m a) e m)
    (hProg : e.prog = Arm64.Program.ofWords e.base (linkedWords a.preset e.base cBase))
    (hmk : e.mkEvent = mkEvent) (hload : e.prog.CodeLoaded fc.mem)
    (hperm : ∀ q, fc.mem.perm q = e.state.mem.perm q)
    (hlazy : ∀ q, e.state.mem.isLazyFree q = false → fc.mem.isLazyFree q = false)
    (hfc_pend : fc.mem.read64 (e.state.sp - 16#64) = BitVec.ofNat 64 pending)
    (hbal : PostBalance e m a fc s5 c2 evsBal) :
    ∃ c3 evs, PostPending e m a fc s5 c3 pending evs := by
  have h112 : 112 ≤ e.state.sp.toNat := hadm.stackRoom
  have hstackBytes : e.stackBytes = 112 := hadm.stackBytes
  have hcr : ∀ off, off ≤ 104 → fc.mem.canRead (e.state.sp - 112#64 + BitVec.ofNat 64 off) 8 = true := by
    intro off hoff
    refine canRead_of_perm_mono hperm hlazy _ 8 ?_
    apply canRead8_of_canRead1
    intro j hj
    apply (hadm.stackPerm _ ?_).1
    unfold stack; rw [hstackBytes, bv64_sub112_add_j_off_toNat e.state.sp h112 off j hoff hj]; omega
  have hf_comp_fc := postcall_fetch e a fc cBase hProg hload
  obtain ⟨_, _, _, hd_c3, _, _, _, _, _, _, _, _, _, _, _, _⟩ := postcall_comp_decs a.preset
  have hpend_ea : c2.sp + 0x60#64 = e.state.sp - 16#64 := by
    rw [hbal.sp]; exact bv64_sub112_add_96 e.state.sp
  obtain ⟨c3, hc3⟩ : ∃ c3, c3 = e.prog.evalInst iLdrPend c2 := ⟨_, rfl⟩
  have hfc3 : e.prog.fetchMem c2.mem c2.pc = some iLdrPend := by
    rw [hbal.pc, hbal.mem]; exact hf_comp_fc 3 (by omega) (by cases a.preset <;> decide) _ hd_c3
  have hcan_pend : c2.mem.canRead (e.state.sp - 16#64) 8 = true := by
    rw [hbal.mem, ← bv64_sub112_add_96 e.state.sp]
    exact hcr 96 (by decide)
  have hstc3 := step_ldr_sp e.prog c2 11#5 (by decide) 0x60#64 (e.state.sp - 16#64)
    (checkAddrSPAligned_sp_offset c2 e.state.sp 96#64 hbal.sp h112 hadm.spAligned) hpend_ea hcan_pend
  rw [← hc3] at hstc3
  have hc3_pc : c3.pc = e.base + BitVec.ofNat 64 (4 * (postCompIdx a.preset + 4)) := by
    rw [hstc3.1, hbal.pc, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, bv64_add_ofNat,
      show 4 * (postCompIdx a.preset + 3) + 4 = 4 * (postCompIdx a.preset + 4) by omega]
  have hc3_x11 : c3.readReg64 (.gpr 11#5) = BitVec.ofNat 64 pending := by
    rw [hstc3.2.2.2.2.2.1, hbal.mem]; exact hfc_pend
  let ev := e.mkEvent iLdrPend c2
  refine ⟨c3, evsBal ++ [ev],
    ⟨hc3_pc, hstc3.2.1.trans hbal.mem, hstc3.2.2.1.trans hbal.run,
      hstc3.2.2.2.1.trans hbal.sp, ?_, hc3_x11, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact (hstc3.2.2.2.2.2.2 _ (by decide)).trans hbal.x10
  · exact (hstc3.2.2.2.2.2.2 18#5 (by decide)).trans hbal.x18
  · exact (hstc3.2.2.2.2.2.2 _ (by decide)).trans hbal.x21
  · exact (hstc3.2.2.2.2.2.2 _ (by decide)).trans hbal.x22
  · intro f steps hw
    rw [List.append_assoc]
    exact hbal.walk f _ (dwalk_flat_step_state hbal.run hfc3 rfl rfl hc3 hw)
  · rw [List.length_append, hbal.len]; rfl
  · rw [List.flatMap_append, hbal.accesses]
    simp only [ev, List.flatMap_cons, List.flatMap_nil, List.append_nil, hmk, mkEvent]
    rw [dataAccesses_ldr_sp 11#5 0x60#64, hpend_ea]
    rfl
  · rw [calls_append, hbal.noCalls, List.nil_append]
    simp [ev, calls, hmk, mkEvent]
  · intro v hv
    rcases List.mem_append.mp hv with h | h
    · exact hbal.low v h
    · simp only [List.mem_singleton] at h
      subst v
      dsimp only [ev]
      rw [hmk]; dsimp only [mkEvent]; rw [hbal.sp]
      exact bv64_sub_sub112_toNat e.state.sp
  · simp only [List.map_append, hbal.pcs, ev, List.map_cons, List.map_nil, hmk, mkEvent,
      hbal.pc, offsetsPCs, wordPCs, List.cons_append, List.nil_append]

private theorem minimum_gwei_words :
    ((0xca00#64 &&& ~~~(0xffff#64 <<< 16)) ||| ((0x3b9a#16).zeroExtend 64 <<< 16)) =
      BitVec.ofNat 64 minDepositAmount := by decide

private theorem minimum_add_carry (pending : Nat) (h : pending < 2 ^ 64) :
    decide (2 ^ 64 ≤ (BitVec.ofNat 64 pending).toNat +
      (BitVec.ofNat 64 minDepositAmount).toNat) =
      decide (2 ^ 64 ≤ minDepositAmount + pending) := by
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h,
    Nat.mod_eq_of_lt (by decide : minDepositAmount < 2 ^ 64), Nat.add_comm pending minDepositAmount]

private theorem minimum_add_result (pending : Nat) :
    BitVec.ofNat 64 pending + BitVec.ofNat 64 minDepositAmount =
      BitVec.ofNat 64 (minDepositAmount + pending) := by
  rw [← BitVec.ofNat_add, Nat.add_comm pending minDepositAmount]

private theorem postcall_compute_run (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (fc s5 : Arm64.State) (cBase : BitVec 64) (pending : Nat) (evsChecked : List Event)
    (hadm : Contract.Admissible (argsList a) 112 (spec.readable m a) (spec.writable m a) e m)
    (hProg : e.prog = Arm64.Program.ofWords e.base (linkedWords a.preset e.base cBase))
    (hmk : e.mkEvent = mkEvent) (hload : e.prog.CodeLoaded fc.mem)
    (hperm : ∀ q, fc.mem.perm q = e.state.mem.perm q)
    (hlazy : ∀ q, e.state.mem.isLazyFree q = false → fc.mem.isLazyFree q = false)
    (hagree_nonstack : ∀ q, ¬stack e q → ¬Within a.out 8 q → fc.mem.read8 q = m q)
    (hent : spec.entry m a) (hvalid : ¬(buildersCount m a ≤ builderIndexVal m a))
    (hp_lt : pending < 2 ^ 64)
    (hfc_pend : fc.mem.read64 (e.state.sp - 16#64) = BitVec.ofNat 64 pending)
    (hchecked : PostChecked e m a fc s5 evsChecked) :
    ∃ c6 evs, PostComputed e m a fc s5 c6 pending evs := by
  obtain ⟨c2, evsBal, hbal⟩ := postcall_balance_run e m a fc s5 cBase evsChecked
    hadm hProg hmk hload hperm hlazy hagree_nonstack hent hvalid hchecked
  obtain ⟨c3, evsRead, hloaded⟩ := postcall_pending_run e m a fc s5 c2 cBase pending evsBal
    hadm hProg hmk hload hperm hlazy hfc_pend hbal
  have hsz_comp : postCompIdx a.preset + 15 < (presetWords a.preset).size := by cases a.preset <;> decide
  have hf_comp_fc := postcall_fetch e a fc cBase hProg hload
  obtain ⟨_, _, _, _, hd_c4, hd_c5, hd_c6, _, _, _, _, _, _, _, _, _⟩ := postcall_comp_decs a.preset
  obtain ⟨c4, hc4⟩ : ∃ c4, c4 = e.prog.evalInst iMovzMin c3 := ⟨_, rfl⟩
  have hfc4 : e.prog.fetchMem c3.mem c3.pc = some iMovzMin := by
    rw [hloaded.pc, hloaded.mem]; exact hf_comp_fc 4 (by omega) (by omega) _ hd_c4
  have hstc4 := step_movz e.prog c3 12#5 (by decide) 0xca00#16
  rw [← hc4] at hstc4
  have hc4_pc : c4.pc = e.base + BitVec.ofNat 64 (4 * (postCompIdx a.preset + 5)) := by
    rw [hstc4.1, hloaded.pc, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, bv64_add_ofNat,
      show 4 * (postCompIdx a.preset + 4) + 4 = 4 * (postCompIdx a.preset + 5) by omega]
  obtain ⟨c5, hc5⟩ : ∃ c5, c5 = e.prog.evalInst iMovkMin c4 := ⟨_, rfl⟩
  have hfc5 : e.prog.fetchMem c4.mem c4.pc = some iMovkMin := by
    rw [hc4_pc, hstc4.2.1, hloaded.mem]; exact hf_comp_fc 5 (by omega) (by omega) _ hd_c5
  have hstc5 := step_movk16 e.prog c4 12#5 (by decide) 0x3b9a#16
  rw [← hc5] at hstc5
  have hc5_pc : c5.pc = e.base + BitVec.ofNat 64 (4 * (postCompIdx a.preset + 6)) := by
    rw [hstc5.1, hc4_pc, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, bv64_add_ofNat,
      show 4 * (postCompIdx a.preset + 5) + 4 = 4 * (postCompIdx a.preset + 6) by omega]
  have hc5_x12 : c5.readReg64 (.gpr 12#5) = BitVec.ofNat 64 minDepositAmount := by
    rw [hstc5.2.2.2.2.2.1, hstc4.2.2.2.2.2.1]
    exact minimum_gwei_words
  have hc5_x11 : c5.readReg64 (.gpr 11#5) = BitVec.ofNat 64 pending := by
    rw [hstc5.2.2.2.2.2.2 _ (by decide), hstc4.2.2.2.2.2.2 _ (by decide), hloaded.x11]
  have hc5_x10 : c5.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (builderBalance m a (builderIndexVal m a)) := by
    rw [hstc5.2.2.2.2.2.2 _ (by decide), hstc4.2.2.2.2.2.2 _ (by decide),
        hloaded.x10]
  obtain ⟨c6, hc6⟩ : ∃ c6, c6 = e.prog.evalInst iAddsMin c5 := ⟨_, rfl⟩
  have hfc6 : e.prog.fetchMem c5.mem c5.pc = some iAddsMin := by
    rw [hc5_pc, hstc5.2.1, hstc4.2.1, hloaded.mem]; exact hf_comp_fc 6 (by omega) (by omega) _ hd_c6
  have hstc6 := step_adds_shift e.prog c5 11#5 11#5 12#5 (by decide)
  rw [← hc6] at hstc6
  have hc6_pc : c6.pc = e.base + BitVec.ofNat 64 (4 * (postCompIdx a.preset + 7)) := by
    rw [hstc6.1, hc5_pc, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, bv64_add_ofNat,
      show 4 * (postCompIdx a.preset + 6) + 4 = 4 * (postCompIdx a.preset + 7) by omega]
  have hc6_c : c6.pstate.c = decide (2 ^ 64 ≤ minDepositAmount + pending) := by
    rw [hstc6.2.2.2.2.1, hc5_x11, hc5_x12]
    exact minimum_add_carry pending hp_lt
  have hc6_x11 : c6.readReg64 (.gpr 11#5) = BitVec.ofNat 64 (minDepositAmount + pending) := by
    rw [hstc6.2.2.2.2.2.1, hc5_x11, hc5_x12]
    exact minimum_add_result pending
  have hc6_x10 : c6.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (builderBalance m a (builderIndexVal m a)) := by
    rw [hstc6.2.2.2.2.2.2 _ (by decide), hc5_x10]
  have hc6_mem : c6.mem = fc.mem := by
    rw [hstc6.2.1, hstc5.2.1, hstc4.2.1, hloaded.mem]
  have hc6_run : c6.status = .Running := by
    rw [hstc6.2.2.1, hstc5.2.2.1, hstc4.2.2.1, hloaded.run]
  have hc6_sp : c6.sp = e.state.sp - 112#64 := by
    rw [hstc6.2.2.2.1, hstc5.2.2.2.1, hstc4.2.2.2.1, hloaded.sp]
  have hc6_x18 : c6.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) := by
    change c6.readReg64 (.gpr 18#5) = e.state.readReg64 (argReg 18)
    rw [hstc6.2.2.2.2.2.2 _ (by decide), hstc5.2.2.2.2.2.2 _ (by decide), hstc4.2.2.2.2.2.2 _ (by decide)]
    exact hloaded.x18
  have hc6_x21 : c6.readReg64 (.gpr 21#5) = addr a.bidAmount := by
    rw [hstc6.2.2.2.2.2.2 _ (by decide), hstc5.2.2.2.2.2.2 _ (by decide), hstc4.2.2.2.2.2.2 _ (by decide), hloaded.x21]
  have hc6_x22 : c6.readReg64 (.gpr 22#5) = addr a.out := by
    rw [hstc6.2.2.2.2.2.2 _ (by decide), hstc5.2.2.2.2.2.2 _ (by decide), hstc4.2.2.2.2.2.2 _ (by decide), hloaded.x22]
  let tailEvents := [e.mkEvent iMovzMin c3, e.mkEvent iMovkMin c4, e.mkEvent iAddsMin c5]
  let evs := evsRead ++ tailEvents
  refine ⟨c6, evs, ⟨hc6_pc, hc6_c, hc6_x10, hc6_x11, hc6_mem, hc6_run, hc6_sp,
    hc6_x18, hc6_x21, hc6_x22, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro f steps hw
    simp only [evs, List.append_assoc]
    apply hloaded.walk
    simp only [tailEvents, List.cons_append, List.nil_append]
    refine dwalk_flat_step_state hloaded.run hfc4 rfl rfl hc4 ?_
    refine dwalk_flat_step_state (hstc4.2.2.1.trans hloaded.run) hfc5 rfl rfl hc5 ?_
    exact dwalk_flat_step_state (hstc5.2.2.1.trans (hstc4.2.2.1.trans hloaded.run)) hfc6 rfl rfl hc6 hw
  · rw [List.length_append, hloaded.len]; rfl
  · rw [List.flatMap_append, hloaded.accesses]
    simp [tailEvents, hmk, mkEvent, dataAccesses]
  · rw [calls_append, hloaded.noCalls, List.nil_append]
    simp [tailEvents, calls, hmk, mkEvent]
  · intro v hv
    rcases List.mem_append.mp hv with h | h
    · exact hloaded.low v h
    · simp only [tailEvents, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl
      · rw [hmk]; dsimp only [mkEvent]; rw [hloaded.sp]; exact bv64_sub_sub112_toNat e.state.sp
      · rw [hmk]; dsimp only [mkEvent]; rw [hstc4.2.2.2.1, hloaded.sp]; exact bv64_sub_sub112_toNat e.state.sp
      · rw [hmk]; dsimp only [mkEvent]; rw [hstc5.2.2.2.1, hstc4.2.2.2.1, hloaded.sp]
        exact bv64_sub_sub112_toNat e.state.sp
  · simp only [evs, tailEvents, List.map_append, hloaded.pcs, List.map_cons, List.map_nil, hmk, mkEvent,
      hloaded.pc, hc4_pc, hc5_pc, offsetsPCs, wordPCs, List.cons_append, List.nil_append]

private theorem postcall_some_run (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (fc : Arm64.State) (cBase : BitVec 64) (pending : Nat)
    (hadm : Contract.Admissible (argsList a) 112 (spec.readable m a) (spec.writable m a) e m)
    (hProg : e.prog = Arm64.Program.ofWords e.base (linkedWords a.preset e.base cBase))
    (hmk : e.mkEvent = mkEvent)
    (hload : e.prog.CodeLoaded fc.mem)
    (hrun : fc.status = .Running)
    (hsp : fc.sp = e.state.sp - 112#64)
    (hpc : fc.pc = e.base + BitVec.ofNat 64 (4 * (callWordIdx a.preset + 1)))
    (hperm : ∀ q, fc.mem.perm q = e.state.mem.perm q)
    (hlazy : ∀ q, e.state.mem.isLazyFree q = false → fc.mem.isLazyFree q = false)
    (hx18 : fc.readReg64 (argReg 18) = e.state.readReg64 (argReg 18))
    (hx19 : fc.readReg64 (.gpr 19#5) = addr a.state)
    (hx20 : fc.readReg64 (.gpr 20#5) = addr a.builderIndex)
    (hx21 : fc.readReg64 (.gpr 21#5) = addr a.bidAmount)
    (hx22 : fc.readReg64 (.gpr 22#5) = addr a.out)
    (hsaved29 : fc.mem.read64 (e.state.sp - 112#64) = e.state.readReg64 (argReg 29))
    (hsaved30 : fc.mem.read64 (e.state.sp - 104#64) = e.state.readReg64 (argReg 30))
    (hsaved19 : fc.mem.read64 (e.state.sp - 96#64) = e.state.readReg64 (argReg 19))
    (hsaved20 : fc.mem.read64 (e.state.sp - 88#64) = e.state.readReg64 (argReg 20))
    (hsaved21 : fc.mem.read64 (e.state.sp - 80#64) = e.state.readReg64 (argReg 21))
    (hsaved22 : fc.mem.read64 (e.state.sp - 72#64) = e.state.readReg64 (argReg 22))
    (hsaved23 : fc.mem.read64 (e.state.sp - 64#64) = e.state.readReg64 (argReg 23))
    (hsaved24 : fc.mem.read64 (e.state.sp - 56#64) = e.state.readReg64 (argReg 24))
    (hsaved25 : fc.mem.read64 (e.state.sp - 48#64) = e.state.readReg64 (argReg 25))
    (hsaved26 : fc.mem.read64 (e.state.sp - 40#64) = e.state.readReg64 (argReg 26))
    (hsaved27 : fc.mem.read64 (e.state.sp - 32#64) = e.state.readReg64 (argReg 27))
    (hsaved28 : fc.mem.read64 (e.state.sp - 24#64) = e.state.readReg64 (argReg 28))
    (hout0 : ∀ j < 8, fc.mem.read8 (addr (a.out + j)) = 0#8)
    (hagree_nonstack : ∀ q, ¬stack e q → ¬Within a.out 8 q → fc.mem.read8 q = m q)
    (hent : spec.entry m a)
    (hvalid : ¬(buildersCount m a ≤ builderIndexVal m a))
    (htp : GetPendingBalanceToWithdrawForBuilder.twoPhaseOutcome m (toCalleeArgs a 0) = some pending)
    (hp_lt : pending < 2 ^ 64)
    (hfc_x0 : fc.readReg64 (.gpr 0#5) = 0#64)
    (hfc_pend : fc.mem.read64 (e.state.sp - 16#64) = BitVec.ofNat 64 pending) :
    ∃ f evs, PreservingWalk e.prog e.mkEvent 0 fc f evs ∧
      Returned e f ∧
      spec.result m a (f.readReg64 (.gpr 0#5)).toNat f.mem.read8 ∧
      (∀ q, ¬stack e q → ¬Within a.out 8 q → f.mem.read8 q = m q) ∧
      evs.length = postcallSteps m a ∧
      dataBytes e false evs = filterDataBytes e false (postcallAccesses e.state.sp m a) ∧
      dataBytes e true evs = filterDataBytes e true (postcallAccesses e.state.sp m a) ∧
      calls e evs = [] ∧
      (∀ ev ∈ evs, (e.state.sp - ev.low).toNat ≤ 112) ∧
      evs.map Event.pc = postPCs e.base m a := by
  obtain ⟨s5, evsChecked, hchecked⟩ := postcall_checked_run e m a fc cBase hadm hProg hmk hload hrun hsp hpc
    hperm hlazy hx18 hx19 hx20 hx21 hx22 hagree_nonstack hent hvalid hfc_x0
  obtain ⟨c6, evsCompute, hcompute⟩ := postcall_compute_run e m a fc s5 cBase pending evsChecked
    hadm hProg hmk hload hperm hlazy hagree_nonstack hent hvalid hp_lt hfc_pend hchecked
  let evsMid := evsChecked ++ evsCompute
  have hmid_walk : ∀ f tail, PreservingWalk e.prog e.mkEvent 0 c6 f tail →
      PreservingWalk e.prog e.mkEvent 0 fc f (evsMid ++ tail) := by
    intro f tail hret
    simp only [evsMid, List.append_assoc]
    exact hchecked.walk f _ (hcompute.walk f tail hret)
  have hmid_len : evsMid.length = 11 + lookupSteps a.preset := by
    rw [List.length_append, hchecked.len, hcompute.len]; omega
  have hmid_acc : evsMid.flatMap Event.accesses =
      [⟨false, addr a.builderIndex, 8⟩] ++ lookupAccesses m a ++
      [⟨false, addr (builderAddr m a (builderIndexVal m a) + builderBalanceOffset), 8⟩,
       ⟨false, e.state.sp - 16#64, 8⟩] := by
    rw [List.flatMap_append, hchecked.accesses, hcompute.accesses]
  have hmid_calls : calls e evsMid = [] := by
    rw [calls_append, hchecked.noCalls, hcompute.noCalls]; rfl
  have hmid_low : ∀ ev ∈ evsMid, (e.state.sp - ev.low).toNat ≤ 112 := by
    intro ev hv
    rcases List.mem_append.mp hv with h | h
    · exact hchecked.low ev h
    · exact hcompute.low ev h
  have midPCs : evsMid.map Event.pc = postMiddlePCs e.base a.preset := by
    rw [List.map_append, hchecked.pcs, hcompute.pcs]; rfl
  exact postcall_some_tail_run e m a fc c6 cBase pending evsMid hadm hProg hmk hload hperm hlazy
    hsaved29 hsaved30 hsaved19 hsaved20 hsaved21 hsaved22 hsaved23 hsaved24 hsaved25 hsaved26 hsaved27 hsaved28
    hout0 hagree_nonstack hent hvalid htp hp_lt (postcall_fetch e a fc cBase hProg hload) hcompute.pc hcompute.carry hcompute.x10 hcompute.x11 hcompute.mem hcompute.run
    hcompute.sp hcompute.x18 hcompute.x21 hcompute.x22 hmid_walk hmid_len hmid_acc hmid_calls hmid_low midPCs

private theorem postcall_run (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (fc : Arm64.State) (cBase : BitVec 64)
    (hadm : Contract.Admissible (argsList a) 112 (spec.readable m a) (spec.writable m a) e m)
    (hProg : e.prog = Arm64.Program.ofWords e.base (linkedWords a.preset e.base cBase))
    (hmk : e.mkEvent = mkEvent)
    (hload : e.prog.CodeLoaded fc.mem)
    (hrun : fc.status = .Running)
    (hsp : fc.sp = e.state.sp - 112#64)
    (hpc : fc.pc = e.base + BitVec.ofNat 64 (4 * (callWordIdx a.preset + 1)))
    (hperm : ∀ q, fc.mem.perm q = e.state.mem.perm q)
    (hlazy : ∀ q, e.state.mem.isLazyFree q = false → fc.mem.isLazyFree q = false)
    (hx18 : fc.readReg64 (argReg 18) = e.state.readReg64 (argReg 18))
    (hx19 : fc.readReg64 (.gpr 19#5) = addr a.state)
    (hx20 : fc.readReg64 (.gpr 20#5) = addr a.builderIndex)
    (hx21 : fc.readReg64 (.gpr 21#5) = addr a.bidAmount)
    (hx22 : fc.readReg64 (.gpr 22#5) = addr a.out)
    (hsaved29 : fc.mem.read64 (e.state.sp - 112#64) = e.state.readReg64 (argReg 29))
    (hsaved30 : fc.mem.read64 (e.state.sp - 104#64) = e.state.readReg64 (argReg 30))
    (hsaved19 : fc.mem.read64 (e.state.sp - 96#64) = e.state.readReg64 (argReg 19))
    (hsaved20 : fc.mem.read64 (e.state.sp - 88#64) = e.state.readReg64 (argReg 20))
    (hsaved21 : fc.mem.read64 (e.state.sp - 80#64) = e.state.readReg64 (argReg 21))
    (hsaved22 : fc.mem.read64 (e.state.sp - 72#64) = e.state.readReg64 (argReg 22))
    (hsaved23 : fc.mem.read64 (e.state.sp - 64#64) = e.state.readReg64 (argReg 23))
    (hsaved24 : fc.mem.read64 (e.state.sp - 56#64) = e.state.readReg64 (argReg 24))
    (hsaved25 : fc.mem.read64 (e.state.sp - 48#64) = e.state.readReg64 (argReg 25))
    (hsaved26 : fc.mem.read64 (e.state.sp - 40#64) = e.state.readReg64 (argReg 26))
    (hsaved27 : fc.mem.read64 (e.state.sp - 32#64) = e.state.readReg64 (argReg 27))
    (hsaved28 : fc.mem.read64 (e.state.sp - 24#64) = e.state.readReg64 (argReg 28))
    (hout0 : ∀ j < 8, fc.mem.read8 (addr (a.out + j)) = 0#8)
    (hagree_nonstack : ∀ q, ¬stack e q → ¬Within a.out 8 q → fc.mem.read8 q = m q)
    (hnone : GetPendingBalanceToWithdrawForBuilder.twoPhaseOutcome m (toCalleeArgs a 0) = none →
      fc.readReg64 (.gpr 0#5) = 4#64 ∧ ∀ j < 8, fc.mem.read8 (addr (a.out + j)) = 0#8)
    (hsome : ∀ pending, GetPendingBalanceToWithdrawForBuilder.twoPhaseOutcome m (toCalleeArgs a 0) = some pending →
      pending < 2 ^ 64 ∧ fc.readReg64 (.gpr 0#5) = 0#64 ∧
      fc.mem.read64 (e.state.sp - 16#64) = BitVec.ofNat 64 pending)
    (hent : spec.entry m a)
    (hvalid : ¬(buildersCount m a ≤ builderIndexVal m a)) :
    ∃ f evs, PreservingWalk e.prog e.mkEvent 0 fc f evs ∧
      Returned e f ∧
      spec.result m a (f.readReg64 (.gpr 0#5)).toNat f.mem.read8 ∧
      (∀ q, ¬stack e q → ¬Within a.out 8 q → f.mem.read8 q = m q) ∧
      evs.length = postcallSteps m a ∧
      dataBytes e false evs = filterDataBytes e false (postcallAccesses e.state.sp m a) ∧
      dataBytes e true evs = filterDataBytes e true (postcallAccesses e.state.sp m a) ∧
      calls e evs = [] ∧
      (∀ ev ∈ evs, (e.state.sp - ev.low).toNat ≤ 112) ∧
      evs.map Event.pc = postPCs e.base m a := by
  cases htp : GetPendingBalanceToWithdrawForBuilder.twoPhaseOutcome m (toCalleeArgs a 0) with
  | none =>
    obtain ⟨hfc_x0, hfc_out0⟩ := hnone htp
    exact postcall_none_run e m a fc cBase hadm hProg hmk hload hrun hsp hpc hperm hlazy hx18
      hsaved29 hsaved30 hsaved19 hsaved20 hsaved21 hsaved22 hsaved23 hsaved24 hsaved25 hsaved26 hsaved27 hsaved28
      hagree_nonstack htp hfc_x0 hfc_out0 hvalid
  | some pending =>
    obtain ⟨hp_lt, hfc_x0, hfc_pend⟩ := hsome pending htp
    exact postcall_some_run e m a fc cBase pending hadm hProg hmk hload hrun hsp hpc hperm hlazy
      hx18 hx19 hx20 hx21 hx22
      hsaved29 hsaved30 hsaved19 hsaved20 hsaved21 hsaved22 hsaved23 hsaved24 hsaved25 hsaved26 hsaved27 hsaved28
      hout0 hagree_nonstack hent hvalid htp hp_lt hfc_x0 hfc_pend

/-! ### Top-Level Evaluation, `equal`, `publicTrace`, and `nonVacuity` -/

private def fullExpectedAccesses (sp : BitVec 64) (m : Lantern.Reference.Memory) (a : Args) :
    List DataAccess :=
  [⟨true, addr a.out, 8⟩, ⟨false, addr a.builderIndex, 8⟩] ++ lookupAccesses m a ++
  (if buildersCount m a ≤ builderIndexVal m a then []
   else CalleeTrace.expectedAccesses m (toCalleeArgs a (sp - 16#64).toNat) ++
     postcallAccesses sp m a)

private def fullExpectedSteps (m : Lantern.Reference.Memory) (a : Args) : Nat :=
  14 + lookupSteps a.preset +
  (if buildersCount m a ≤ builderIndexVal m a then 9
   else 7 + CalleeTrace.expectedSteps m (toCalleeArgs a 0) + postcallSteps m a)

private def fullExpectedCalls (m : Lantern.Reference.Memory) (a : Args) : List String :=
  if buildersCount m a ≤ builderIndexVal m a then []
  else ["lantern_get_pending_balance_to_withdraw_for_builder"]

private theorem postcallSteps_le (m : Lantern.Reference.Memory) (a : Args) :
    postcallSteps m a ≤ (match a.preset with | .mainnet => 35 | .minimal => 31) := by
  unfold postcallSteps lookupSteps
  cases a.preset <;>
  · dsimp only
    cases GetPendingBalanceToWithdrawForBuilder.twoPhaseOutcome m (toCalleeArgs a 0) with
    | none => simp only; omega
    | some p =>
      dsimp only
      by_cases h1 : 2 ^ 64 ≤ minDepositAmount + p
      · simp only [h1, ↓reduceIte]; omega
      · by_cases h2 : builderBalance m a (builderIndexVal m a) < minDepositAmount + p
        · simp only [h1, h2, ↓reduceIte]; omega
        · simp only [h1, h2, ↓reduceIte]; omega

private theorem fullExpectedSteps_le_stepBound (m : Lantern.Reference.Memory) (a : Args) :
    fullExpectedSteps m a ≤ stepBound m a := by
  have hpost := postcallSteps_le m a
  unfold fullExpectedSteps stepBound lookupSteps
  by_cases hge : buildersCount m a ≤ builderIndexVal m a
  · simp only [hge, ↓reduceIte]
    cases a.preset <;> dsimp only <;> omega
  · simp only [hge, ↓reduceIte]
    cases hp : a.preset <;> simp only [hp] at hpost ⊢ <;> omega

private theorem foldl_max_le (f : Event → Nat) (evs : List Event) (init bound : Nat)
    (hinit : init ≤ bound) (hevs : ∀ ev ∈ evs, f ev ≤ bound) :
    (evs.map f).foldl max init ≤ bound := by
  induction evs generalizing init with
  | nil => exact hinit
  | cons ev tl ih =>
    simp only [List.map_cons, List.foldl_cons]
    exact ih _ (Nat.max_le.mpr ⟨hinit, hevs ev (List.mem_cons_self ..)⟩)
      (fun x hx => hevs x (List.mem_cons_of_mem _ hx))

private theorem dataAccess_in_within (w : Bool) (base : Nat) (hfit : Fits base 8) :
    ∀ q ∈ (DataAccess.mk w (addr base) 8).addresses, Within base 8 q := by
  intro q hq
  simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hq
  rcases hq with ⟨j, hj, rfl⟩
  unfold Fits at hfit; unfold Within
  rw [addr_add_nat _ _ (by omega), addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem fullExpectedAccesses_spec (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a)
    (hadm : Contract.Admissible (argsList a) 112 (spec.readable m a) (spec.writable m a) e m)
    (q : Lantern.Reference.Address) :
    (q ∈ filterDataBytes e false (fullExpectedAccesses e.state.sp m a) → spec.readable m a q) ∧
    (q ∈ filterDataBytes e true (fullExpectedAccesses e.state.sp m a) → spec.writable m a q) := by
  have h112 : 112 ≤ e.state.sp.toNat := hadm.stackRoom
  have ⟨htmp_fit, _htmp_lt⟩ := tmpOut_fits e.state.sp h112
  have htmp_al := tmpOut_aligned e.state.sp h112 hadm.spAligned
  have htmp_stk := tmpOut_in_stack e h112 hadm.stackBytes
  have haddr_tmp : addr (e.state.sp - 16#64).toNat = e.state.sp - 16#64 := by
    unfold addr; bv_omega
  let tmpOut := (e.state.sp - 16#64).toNat
  let cArgs := toCalleeArgs a tmpOut
  have hcEntry : GetPendingBalanceToWithdrawForBuilder.spec.entry m cArgs := by
    dsimp only [GetPendingBalanceToWithdrawForBuilder.spec, GetPendingBalanceToWithdrawForBuilder.entry]
    exact ⟨hent.1, hent.2.1, hent.2.2.2.2.2.1, hent.2.2.2.2.2.2.1, hent.2.2.2.2.2.2.2.1,
      hent.2.2.2.2.2.2.2.2.1, hent.2.2.2.2.2.2.2.2.2.1, htmp_al, htmp_fit,
      apart_of_disjoint_aligned8 htmp_fit hent.2.1 htmp_al hent.1 (fun p hp1 hp2 =>
        (hadm.stackApart p (htmp_stk p hp1)).2.1 (Or.inl hp2)),
      apart_of_disjoint_aligned8 htmp_fit hent.2.2.2.2.2.2.2.1 htmp_al
        (by have h1 := hent.1; have h2 := hent.2.2.2.2.2.1
            change (a.state + withdrawalsPartOffset m a) % 8 = 0; omega)
        (fun p hp1 hp2 => (hadm.stackApart p (htmp_stk p hp1)).2.1 (Or.inr (Or.inr (Or.inl hp2)))),
      apart_of_disjoint_aligned8 htmp_fit hent.2.2.2.2.2.2.2.2.2.1 htmp_al hent.2.2.2.2.2.2.2.2.1
        (fun p hp1 hp2 => (hadm.stackApart p (htmp_stk p hp1)).2.1 (Or.inr (Or.inr (Or.inr (Or.inl hp2)))))⟩
  have hct_readable : ∀ p, GetPendingBalanceToWithdrawForBuilder.spec.readable m cArgs p →
      spec.readable m a p := by
    intro p hp
    rcases hp with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  have hct_spec := CalleeTrace.expectedAccesses_spec m cArgs hcEntry
  have hst_off_fit : Fits (a.state + buildersOffset a.preset) 8 := by
    have := hent.2.1; have := (buildersOffset_lt_min a.preset).1; unfold Fits at *; omega
  have hst_cnt_fit : Fits (a.state + buildersCountOffset a.preset) 8 := by
    have := hent.2.1; have := (buildersOffset_lt_min a.preset).2; unfold Fits at *; omega
  have hst_off_r : ∀ p ∈ (DataAccess.mk false (addr (a.state + buildersOffset a.preset)) 8).addresses,
      spec.readable m a p := fun p hp => Or.inl (by
    have hw := dataAccess_in_within false _ hst_off_fit p hp
    have := (buildersOffset_lt_min a.preset).1; unfold Within at *; omega)
  have hst_cnt_r : ∀ p ∈ (DataAccess.mk false (addr (a.state + buildersCountOffset a.preset)) 8).addresses,
      spec.readable m a p := fun p hp => Or.inl (by
    have hw := dataAccess_in_within false _ hst_cnt_fit p hp
    have := (buildersOffset_lt_min a.preset).2; unfold Within at *; omega)
  have hbi_r : ∀ p ∈ (DataAccess.mk false (addr a.builderIndex) 8).addresses, spec.readable m a p :=
    fun p hp => Or.inr (Or.inr (Or.inr (Or.inl (dataAccess_in_within false _ hent.2.2.2.2.2.2.2.2.2.1 p hp))))
  have hbid_r : ∀ p ∈ (DataAccess.mk false (addr a.bidAmount) 8).addresses, spec.readable m a p :=
    fun p hp => Or.inr (Or.inr (Or.inr (Or.inr (dataAccess_in_within false _ hent.2.2.2.2.2.2.2.2.2.2.2.1 p hp))))
  have hout_w : ∀ p ∈ (DataAccess.mk true (addr a.out) 8).addresses, spec.writable m a p :=
    fun p hp => dataAccess_in_within true _ hent.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p hp
  have hfilter_mem : ∀ b das, q ∈ filterDataBytes e b das →
      ∃ da ∈ das, da.write = b ∧ q ∈ da.addresses ∧ ¬stack e q := by
    intro b das hq
    simp only [filterDataBytes, List.mem_filter, List.mem_flatMap, Bool.and_eq_true,
      Bool.not_eq_true', decide_eq_false_iff_not] at hq
    rcases hq with ⟨⟨da, ⟨hda, hwb⟩, hqa⟩, hns, _⟩
    exact ⟨da, hda, beq_iff_eq.mp hwb, hqa, hns⟩
  refine ⟨fun hq => ?_, fun hq => ?_⟩
  · obtain ⟨da, hda, hwr, hqa, hns⟩ := hfilter_mem false _ hq
    unfold fullExpectedAccesses lookupAccesses at hda
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hda
    rcases hda with ((rfl | rfl) | (rfl | rfl)) | hrest
    · cases hwr
    · exact hbi_r q hqa
    · exact hst_off_r q hqa
    · exact hst_cnt_r q hqa
    · by_cases hge : buildersCount m a ≤ builderIndexVal m a
      · simp [hge] at hrest
      · simp only [hge, ↓reduceIte, List.mem_append] at hrest
        rcases hrest with hct | hpc
        · exact hct_readable q ((hct_spec da hct).2 hwr q hqa)
        · unfold postcallAccesses at hpc
          simp only [hge, ↓reduceIte] at hpc
          cases htp : GetPendingBalanceToWithdrawForBuilder.twoPhaseOutcome m (toCalleeArgs a 0) with
          | none => simp [htp] at hpc
          | some pend =>
            simp only [htp] at hpc
            have hlt := Nat.lt_of_not_le hge
            have ⟨hbal_fit, hbal_w⟩ := builderBalance_fits m a hent hlt
            have hbal_r : ∀ p ∈ (DataAccess.mk false
                (addr (builderAddr m a (builderIndexVal m a) + builderBalanceOffset)) 8).addresses,
                spec.readable m a p := fun p hp => by
              simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
              rcases hp with ⟨j, hj, rfl⟩
              unfold Fits at hbal_fit
              rw [addr_add_nat _ _ (by omega)]
              exact Or.inr (Or.inl (hbal_w j hj))
            have htmp_r : ∀ p ∈ (DataAccess.mk false (e.state.sp - 16#64) 8).addresses, stack e p := by
              intro p hp
              simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
              rcases hp with ⟨j, hj, rfl⟩
              apply htmp_stk; unfold Within
              have hadd : (e.state.sp - 16#64 + BitVec.ofNat 64 j).toNat =
                  (e.state.sp - 16#64).toNat + j := by
                unfold Fits at htmp_fit; bv_omega
              rw [hadd]; omega
            by_cases h1 : 2 ^ 64 ≤ minDepositAmount + pend
            · simp only [h1, ↓reduceIte, lookupAccesses, List.mem_append, List.mem_cons,
                List.not_mem_nil, or_false] at hpc
              rcases hpc with (rfl | (rfl | rfl)) | (rfl | rfl)
              · exact hbi_r q hqa
              · exact hst_off_r q hqa
              · exact hst_cnt_r q hqa
              · exact hbal_r q hqa
              · exact absurd (htmp_r q hqa) hns
            · by_cases h2 : builderBalance m a (builderIndexVal m a) < minDepositAmount + pend
              · simp only [h1, h2, ↓reduceIte, lookupAccesses, List.mem_append, List.mem_cons,
                  List.not_mem_nil, or_false] at hpc
                rcases hpc with (rfl | (rfl | rfl)) | (rfl | rfl)
                · exact hbi_r q hqa
                · exact hst_off_r q hqa
                · exact hst_cnt_r q hqa
                · exact hbal_r q hqa
                · exact absurd (htmp_r q hqa) hns
              · simp only [h1, h2, ↓reduceIte, lookupAccesses, List.mem_append, List.mem_cons,
                  List.not_mem_nil, or_false] at hpc
                rcases hpc with (((rfl | (rfl | rfl)) | (rfl | rfl)) | rfl | rfl)
                · exact hbi_r q hqa
                · exact hst_off_r q hqa
                · exact hst_cnt_r q hqa
                · exact hbal_r q hqa
                · exact absurd (htmp_r q hqa) hns
                · exact hbid_r q hqa
                · cases hwr
  · obtain ⟨da, hda, hwr, hqa, hns⟩ := hfilter_mem true _ hq
    unfold fullExpectedAccesses lookupAccesses at hda
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hda
    rcases hda with ((rfl | rfl) | (rfl | rfl)) | hrest
    · exact hout_w q hqa
    · cases hwr
    · cases hwr
    · cases hwr
    · by_cases hge : buildersCount m a ≤ builderIndexVal m a
      · simp [hge] at hrest
      · simp only [hge, ↓reduceIte, List.mem_append] at hrest
        rcases hrest with hct | hpc
        · have hw := (hct_spec da hct).1 hwr q hqa
          exact absurd (htmp_stk q hw) hns
        · unfold postcallAccesses at hpc
          simp only [hge, ↓reduceIte] at hpc
          cases htp : GetPendingBalanceToWithdrawForBuilder.twoPhaseOutcome m (toCalleeArgs a 0) with
          | none => simp [htp] at hpc
          | some pend =>
            simp only [htp] at hpc
            by_cases h1 : 2 ^ 64 ≤ minDepositAmount + pend
            · simp only [h1, ↓reduceIte, lookupAccesses, List.mem_append, List.mem_cons,
                List.not_mem_nil, or_false] at hpc
              rcases hpc with (rfl | (rfl | rfl)) | (rfl | rfl) <;> cases hwr
            · by_cases h2 : builderBalance m a (builderIndexVal m a) < minDepositAmount + pend
              · simp only [h1, h2, ↓reduceIte, lookupAccesses, List.mem_append, List.mem_cons,
                  List.not_mem_nil, or_false] at hpc
                rcases hpc with (rfl | (rfl | rfl)) | (rfl | rfl) <;> cases hwr
              · simp only [h1, h2, ↓reduceIte, lookupAccesses, List.mem_append, List.mem_cons,
                  List.not_mem_nil, or_false] at hpc
                rcases hpc with (((rfl | (rfl | rfl)) | (rfl | rfl)) | rfl | rfl)
                · cases hwr
                · cases hwr
                · cases hwr
                · cases hwr
                · cases hwr
                · cases hwr
                · exact hout_w q hqa

private def expectedPCs (base : BitVec 64) (m : Lantern.Reference.Memory) (a : Args)
    (leaf : List (BitVec 64)) : List (BitVec 64) :=
  wordPCs base [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] ++ lookupPCs base a.preset 14 ++
  if buildersCount m a ≤ builderIndexVal m a then
    wordPCs base [bcs1Idx a.preset, invTailIdx a.preset] ++ epiloguePCs base (invTailIdx a.preset + 1)
  else
    wordPCs base [bcs1Idx a.preset, bcs1Idx a.preset + 1, bcs1Idx a.preset + 2, bcs1Idx a.preset + 3,
      bcs1Idx a.preset + 4, bcs1Idx a.preset + 5, callWordIdx a.preset] ++ leaf ++ postPCs base m a

private def ControlChecked (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (evs : List Event) : Prop :=
  ∃ cBase leaf,
    e.prog = Arm64.Program.ofWords e.base (linkedWords a.preset e.base cBase) ∧
    CallReach (e.base + BitVec.ofNat 64 (4 * callWordIdx a.preset)) cBase ∧
    (builderIndexVal m a < buildersCount m a → LeafControl e m a cBase leaf) ∧
    evs.map Event.pc = expectedPCs e.base m a leaf

private theorem eval_fn (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a)
    (hadm_all : machine.admissible e m a) :
    ∃ f evs, PreservingWalk e.prog e.mkEvent 0 e.state f evs ∧
      Returned e f ∧
      spec.result m a (f.readReg64 (.gpr 0#5)).toNat f.mem.read8 ∧
      (∀ q, ¬spec.writable m a q → ¬stack e q → f.mem.read8 q = m q) ∧
      (evs.map (fun ev => (e.state.sp - ev.low).toNat)).foldl max 0 ≤ 112 ∧
      evs.length = fullExpectedSteps m a ∧
      dataBytes e false evs = filterDataBytes e false (fullExpectedAccesses e.state.sp m a) ∧
      dataBytes e true evs = filterDataBytes e true (fullExpectedAccesses e.state.sp m a) ∧
      calls e evs = fullExpectedCalls m a ∧
      (builderIndexVal m a < buildersCount m a →
        ∃ beforeLeaf leaf suffix fc, evs = beforeLeaf ++ leaf ++ suffix ∧ FullLeafChecked e m a fc leaf) ∧
      ControlChecked e m a evs := by
  obtain ⟨⟨hfix, hadm⟩, _v, _hv, hvp, htb, hEntry, hmk, cBase, hProg, hReach, hCName, hCLoad0, hCNotStk⟩ := hadm_all
  have h112 : 112 ≤ e.state.sp.toNat := hadm.stackRoom
  obtain ⟨po⟩ := prologue_run e m a hent cBase hProg htb hEntry hmk hadm
  have hagree_st : ∀ q, Within a.state (beaconStateMinBytes a.preset) q → po.s14.mem.read8 q = m q := fun q hq => by
    apply po.hagree_nonstack
    · exact fun hs => (hadm.stackApart q hs).2.1 (Or.inl hq)
    · have ha_st := hent.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      unfold Within at hq ⊢; unfold Apart at ha_st; omega
  have hcan_off : po.s14.mem.canRead (addr (a.state + buildersOffset a.preset)) 8 = true := by
    refine canRead_of_perm_mono po.hperm po.hlazy _ 8 (canRead8_of_canRead1 _ _ fun j hj =>
      hadm.readPerm _ (Or.inl (by
        have hsfit := hent.2.1; unfold Fits at hsfit
        have hlt_o := (buildersOffset_lt_min a.preset).1
        have hfit_o : a.state + buildersOffset a.preset + j < 2 ^ 64 := by omega
        unfold Within; rw [addr_add_nat _ j (by omega), addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfit_o]; omega)))
  have hcan_cnt : po.s14.mem.canRead (addr (a.state + buildersCountOffset a.preset)) 8 = true := by
    refine canRead_of_perm_mono po.hperm po.hlazy _ 8 (canRead8_of_canRead1 _ _ fun j hj =>
      hadm.readPerm _ (Or.inl (by
        have hsfit := hent.2.1; unfold Fits at hsfit
        have hlt_c := (buildersOffset_lt_min a.preset).2
        have hfit_c : a.state + buildersCountOffset a.preset + j < 2 ^ 64 := by omega
        unfold Within; rw [addr_add_nat _ j (by omega), addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfit_c]; omega)))
  have hstart1 : (a.preset = .mainnet ∧ (14 = 14 ∨ 14 = 32)) ∨
      (a.preset = .minimal ∧ (14 = 14 ∨ 14 = 28)) := by
    cases a.preset <;> simp
  obtain ⟨sL, evsL, hLkp⟩ := lookup_builders_run e m a po.s14 14 cBase
    hProg hmk po.hload po.hrun po.hpc hstart1 po.hx0 po.hx1 hent hagree_st hcan_off hcan_cnt
  have hbcs1_eq : 14 + lookupSteps a.preset = (match a.preset with | .mainnet => 22 | .minimal => 18) := by
    cases a.preset <;> rfl
  have hL_sp : sL.sp = e.state.sp - 112#64 := hLkp.hsp.trans po.hsp
  have hL_run : sL.status = .Running := hLkp.hrun.trans po.hrun
  have hL_mem : sL.mem = po.s14.mem := hLkp.hmem
  have hL_pc : sL.pc = e.base + BitVec.ofNat 64 (4 * (match a.preset with | .mainnet => 22 | .minimal => 18)) := by
    rw [hLkp.hpc, hbcs1_eq]
  have hpo_stk : ∀ x ∈ ([⟨true, e.state.sp - 112#64, 8⟩, ⟨true, e.state.sp - 104#64, 8⟩,
      ⟨true, e.state.sp - 96#64, 8⟩, ⟨true, e.state.sp - 88#64, 8⟩,
      ⟨true, e.state.sp - 80#64, 8⟩, ⟨true, e.state.sp - 72#64, 8⟩,
      ⟨true, e.state.sp - 64#64, 8⟩, ⟨true, e.state.sp - 56#64, 8⟩,
      ⟨true, e.state.sp - 48#64, 8⟩, ⟨true, e.state.sp - 40#64, 8⟩,
      ⟨true, e.state.sp - 32#64, 8⟩, ⟨true, e.state.sp - 24#64, 8⟩] : List DataAccess),
      ∀ q ∈ x.addresses, stack e q := by
    intro x hx q hq
    simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hq
    rcases hq with ⟨j, hj, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    · have hsb : e.stackBytes = 112 := hadm.stackBytes; unfold stack; rw [hsb]; bv_omega
  have hpo_db : ∀ b, dataBytes e b po.evs14 =
      filterDataBytes e b [⟨true, addr a.out, 8⟩, ⟨false, addr a.builderIndex, 8⟩] := fun b => by
    unfold dataBytes filterDataBytes
    rw [po.hacc]
    have hsplit : ([⟨true, e.state.sp - 112#64, 8⟩, ⟨true, e.state.sp - 104#64, 8⟩,
        ⟨true, e.state.sp - 96#64, 8⟩, ⟨true, e.state.sp - 88#64, 8⟩,
        ⟨true, e.state.sp - 80#64, 8⟩, ⟨true, e.state.sp - 72#64, 8⟩,
        ⟨true, e.state.sp - 64#64, 8⟩, ⟨true, e.state.sp - 56#64, 8⟩,
        ⟨true, e.state.sp - 48#64, 8⟩, ⟨true, e.state.sp - 40#64, 8⟩,
        ⟨true, e.state.sp - 32#64, 8⟩, ⟨true, e.state.sp - 24#64, 8⟩,
        ⟨true, addr a.out, 8⟩, ⟨false, addr a.builderIndex, 8⟩] : List DataAccess) =
        [⟨true, e.state.sp - 112#64, 8⟩, ⟨true, e.state.sp - 104#64, 8⟩,
         ⟨true, e.state.sp - 96#64, 8⟩, ⟨true, e.state.sp - 88#64, 8⟩,
         ⟨true, e.state.sp - 80#64, 8⟩, ⟨true, e.state.sp - 72#64, 8⟩,
         ⟨true, e.state.sp - 64#64, 8⟩, ⟨true, e.state.sp - 56#64, 8⟩,
         ⟨true, e.state.sp - 48#64, 8⟩, ⟨true, e.state.sp - 40#64, 8⟩,
         ⟨true, e.state.sp - 32#64, 8⟩, ⟨true, e.state.sp - 24#64, 8⟩] ++
        [⟨true, addr a.out, 8⟩, ⟨false, addr a.builderIndex, 8⟩] := rfl
    rw [hsplit, List.filter_append, List.flatMap_append, List.filter_append]
    suffices hnil : ((([⟨true, e.state.sp - 112#64, 8⟩, ⟨true, e.state.sp - 104#64, 8⟩,
        ⟨true, e.state.sp - 96#64, 8⟩, ⟨true, e.state.sp - 88#64, 8⟩,
        ⟨true, e.state.sp - 80#64, 8⟩, ⟨true, e.state.sp - 72#64, 8⟩,
        ⟨true, e.state.sp - 64#64, 8⟩, ⟨true, e.state.sp - 56#64, 8⟩,
        ⟨true, e.state.sp - 48#64, 8⟩, ⟨true, e.state.sp - 40#64, 8⟩,
        ⟨true, e.state.sp - 32#64, 8⟩, ⟨true, e.state.sp - 24#64, 8⟩].filter
          fun a => a.write == b).flatMap DataAccess.addresses).filter
          fun p => !decide (stack e p) && !decide (image e p)) = [] by
      rw [hnil, List.nil_append]
    rw [List.filter_eq_nil_iff]
    intro p hp
    simp only [List.mem_flatMap, List.mem_filter] at hp
    rcases hp with ⟨da, ⟨hda, _⟩, hpa⟩
    simp [hpo_stk da hda p hpa]
  have hpo_calls : calls e po.evs14 = [] :=
    calls_eq_nil e po.evs14 (fun ev hev => (po.hnocall ev hev).1)
  have hL_calls : calls e evsL = [] :=
    calls_eq_nil e evsL (fun ev hev => (hLkp.hnocall ev hev).1)
  by_cases hge : buildersCount m a ≤ builderIndexVal m a
  · have hc_true : sL.pstate.c = true := by rw [hLkp.hc]; simp [hge]
    have hbcs_decs : ∃ (bcsIdx : Nat) (bcsOff : BitVec 64) (hbcs_lt : bcsIdx < (presetWords a.preset).size),
        bcsIdx = (match a.preset with | .mainnet => 22 | .minimal => 18) ∧
        bcsIdx ≠ callWordIdx a.preset ∧
        decode ((presetWords a.preset)[bcsIdx]'hbcs_lt) = some (iBcs bcsOff) ∧
        e.base + BitVec.ofNat 64 (4 * bcsIdx) + bcsOff =
          e.base + BitVec.ofNat 64 (4 * invTailIdx a.preset) := by
      clear hc_true hge po hagree_st hcan_off hcan_cnt hstart1 sL evsL hLkp hbcs1_eq hL_sp hL_run hL_mem hL_pc hpo_stk hpo_db hpo_calls hL_calls
      cases a.preset
      · exact ⟨22, 0xc8#64, by decide, rfl, by decide, dec_m22,
          by rw [BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)⟩
      · exact ⟨18, 0xb8#64, by decide, rfl, by decide, dec_n18,
          by rw [BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)⟩
    rcases hbcs_decs with ⟨bcsIdx, bcsOff, hbcs_lt, hbcs_eq, hbcs_ne, hdec_bcs, hbcs_targ⟩
    obtain ⟨f, evsInv, hwalkInv, hretInv, hf_x0, hf_mem, hlenInv, hallInv, pcsInv⟩ :=
      invalid_idx_run e a sL bcsIdx bcsOff cBase hProg hmk (hL_mem ▸ po.hload) hL_run hL_sp
        h112 hadm.spAligned hadm.stackBytes (by rw [hL_pc, hbcs_eq]) hbcs_lt hbcs_ne hdec_bcs
        hbcs_targ hc_true
        (fun off hoff => canRead_of_perm_mono (fun q => by rw [hL_mem]; exact po.hperm q)
          (fun q hq => by rw [hL_mem]; exact po.hlazy q hq) _ 8
          (canRead8_of_canRead1 _ _ fun j hj => (hadm.stackPerm _ (by
            have hsb : e.stackBytes = 112 := hadm.stackBytes
            unfold stack; rw [hsb, bv64_sub112_add_j_off_toNat e.state.sp h112 off j hoff hj]; omega)).1))
        (by rw [hL_mem]; exact po.hsaved29) (by rw [hL_mem]; exact po.hsaved30)
        (by rw [hL_mem]; exact po.hsaved19) (by rw [hL_mem]; exact po.hsaved20)
        (by rw [hL_mem]; exact po.hsaved21) (by rw [hL_mem]; exact po.hsaved22)
        (by rw [hL_mem]; exact po.hsaved23) (by rw [hL_mem]; exact po.hsaved24)
        (by rw [hL_mem]; exact po.hsaved25) (by rw [hL_mem]; exact po.hsaved26)
        (by rw [hL_mem]; exact po.hsaved27) (by rw [hL_mem]; exact po.hsaved28)
        (hLkp.hx18.trans po.hx18)
    have hf_mem' : f.mem = po.s14.mem := hf_mem.trans hL_mem
    have hholds : HoldsU64 f.mem.read8 a.out 0 := by
      refine ⟨by decide, ?_⟩
      rw [u64At_eq_of_agree (m2 := fun _ => 0#8) (fun j hj => by rw [hf_mem', po.hout0 j hj])]
      unfold u64At; rfl
    have hexp : expectedOutcome m a = .invalidIndex := by
      unfold expectedOutcome; simp [hge]
    have hres : spec.result m a (f.readReg64 (.gpr 0#5)).toNat f.mem.read8 := by
      dsimp only [spec, CanBuilderCoverBid.spec]; rw [result_eq_expectedOutcome, hexp]
      exact ⟨by rw [hf_x0]; decide, hholds⟩
    have hinv_stk : ∀ ev ∈ evsInv, ∀ acc ∈ ev.accesses, ∀ q ∈ acc.addresses, stack e q :=
      fun ev hev acc ha q hq => (hallInv ev hev).2.2 acc ha |>.2 q hq
    have hinv_calls : calls e evsInv = [] := calls_eq_nil e evsInv (fun ev hev => (hallInv ev hev).1)
    let evs := po.evs14 ++ (evsL ++ evsInv)
    refine ⟨f, evs, ?_, hretInv, hres, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact po.hwalk14 f _ (hLkp.hwalk f evsInv hwalkInv)
    · intro q hnw hns; rw [hf_mem']; exact po.hagree_nonstack q hns hnw
    · apply foldl_max_le _ evs 0 112 (by omega)
      intro ev hev; simp only [evs, List.mem_append] at hev
      rcases hev with h1 | h2 | h3
      · exact (po.hnocall ev h1).2
      · rw [(hLkp.hnocall ev h2).2, po.hsp]; exact bv64_sub_sub112_toNat e.state.sp
      · exact (hallInv ev h3).2.1
    · simp [evs, fullExpectedSteps, hge, po.hlen, hLkp.hlen, hlenInv]; omega
    · rw [dataBytes_append, dataBytes_append_stack e false evsL evsInv hinv_stk,
        hpo_db false, dataBytes_of_accesses_eq e false evsL _ hLkp.hacc]
      simp only [fullExpectedAccesses, hge, ↓reduceIte, List.append_nil,
        filterDataBytes, List.filter_append, List.flatMap_append]
    · rw [dataBytes_append, dataBytes_append_stack e true evsL evsInv hinv_stk,
        hpo_db true, dataBytes_of_accesses_eq e true evsL _ hLkp.hacc]
      simp only [fullExpectedAccesses, hge, ↓reduceIte, List.append_nil,
        filterDataBytes, List.filter_append, List.flatMap_append]
    · simp only [evs, calls_append, hpo_calls, hL_calls, hinv_calls, List.append_nil,
        fullExpectedCalls, hge, ↓reduceIte]
    · exact fun hi => False.elim (Nat.not_lt_of_ge hge hi)
    · refine ⟨cBase, [], hProg, hReach, fun hi => False.elim (Nat.not_lt_of_ge hge hi), ?_⟩
      change (po.evs14 ++ (evsL ++ evsInv)).map Event.pc = _
      rw [List.map_append, List.map_append, po.pcs, hLkp.pcs, pcsInv, expectedPCs, ite_eq_left hge, hbcs_eq]
      simp only [List.append_assoc]
      rfl
  · have hc_false : sL.pstate.c = false := by rw [hLkp.hc]; simp [hge]
    obtain ⟨fc, evsC, hPC⟩ := preCall_and_callee_run e m a sL cBase hadm htb hReach hCName hCLoad0 hCNotStk
      hProg hmk (hL_mem ▸ po.hload) hL_run hL_sp hL_pc hc_false
      (fun q => by rw [hL_mem]; exact po.hperm q)
      (fun q hq => by rw [hL_mem]; exact po.hlazy q hq)
      (fun q hns hnw => by rw [hL_mem]; exact po.hagree_nonstack q hns hnw)
      (fun j hj => by rw [hL_mem]; exact po.hout0 j hj)
      (by rw [hL_mem]; exact po.hsaved29) (by rw [hL_mem]; exact po.hsaved30)
      (by rw [hL_mem]; exact po.hsaved19) (by rw [hL_mem]; exact po.hsaved20)
      (by rw [hL_mem]; exact po.hsaved21) (by rw [hL_mem]; exact po.hsaved22)
      (by rw [hL_mem]; exact po.hsaved23) (by rw [hL_mem]; exact po.hsaved24)
      (by rw [hL_mem]; exact po.hsaved25) (by rw [hL_mem]; exact po.hsaved26)
      (by rw [hL_mem]; exact po.hsaved27) (by rw [hL_mem]; exact po.hsaved28)
      (hLkp.hx18.trans po.hx18) (hLkp.hx19.trans po.hx19) (hLkp.hx20.trans po.hx20)
      (hLkp.hx21.trans po.hx21) (hLkp.hx22.trans po.hx22) hent (po.extraArgs.trans hLkp.extraArgs)
    obtain ⟨f, evsPost, hwalkPost, hretPost, hresPost, hagreePost, hlenPost, hdbPostF, hdbPostT, hcallsPost, hlowPost, pcsPost⟩ :=
      postcall_run e m a fc cBase hadm hProg hmk hPC.hload hPC.hrun hPC.hsp hPC.hpc
        (fun q => (hPC.hperm q).trans (hL_mem ▸ po.hperm q))
        (fun q hq => hPC.hlazy q (hL_mem ▸ po.hlazy q hq))
        (hPC.hx18.trans (hLkp.hx18.trans po.hx18)) hPC.hx19 hPC.hx20 hPC.hx21 hPC.hx22
        hPC.hsaved29 hPC.hsaved30 hPC.hsaved19 hPC.hsaved20 hPC.hsaved21 hPC.hsaved22
        hPC.hsaved23 hPC.hsaved24 hPC.hsaved25 hPC.hsaved26 hPC.hsaved27 hPC.hsaved28
        hPC.hout0 hPC.hagree_nonstack
        (fun hn => ⟨(hPC.hnone hn).1, fun j hj => by rw [(hPC.hnone hn).2, hL_mem]; exact po.hout0 j hj⟩)
        (fun pend hp => by
          obtain ⟨hltp, hx0c, hmc⟩ := hPC.hsome pend hp
          refine ⟨hltp, hx0c, ?_⟩
          rw [hmc]
          have ⟨htmp_fit, _⟩ := tmpOut_fits e.state.sp h112
          have haddr_tmp : addr (e.state.sp - 16#64).toNat = e.state.sp - 16#64 := by
            unfold addr; bv_omega
          rw [← haddr_tmp]
          apply BitVec.eq_of_toNat_eq
          rw [read64_toNat_eq_u64At _ _ (fun _ => rfl), readLE_write64 _ _ _ htmp_fit,
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt hltp])
        hent hge
    let evs := po.evs14 ++ (evsL ++ (evsC ++ evsPost))
    refine ⟨f, evs, ?_, hretPost, hresPost, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact po.hwalk14 f _ (hLkp.hwalk f _ (hPC.hwalk f evsPost hwalkPost))
    · intro q hnw hns; exact hagreePost q hns hnw
    · apply foldl_max_le _ evs 0 112 (by omega)
      intro ev hev; simp only [evs, List.mem_append] at hev
      rcases hev with h1 | h2 | h3 | h4
      · exact (po.hnocall ev h1).2
      · rw [(hLkp.hnocall ev h2).2, po.hsp]; exact bv64_sub_sub112_toNat e.state.sp
      · exact hPC.hlow ev h3
      · exact hlowPost ev h4
    · simp [evs, fullExpectedSteps, hge, po.hlen, hLkp.hlen, hPC.hlen, hlenPost]; omega
    · rw [dataBytes_append, dataBytes_append, dataBytes_append,
        hpo_db false, dataBytes_of_accesses_eq e false evsL _ hLkp.hacc,
        dataBytes_of_accesses_eq e false evsC _ hPC.hacc, hdbPostF]
      simp only [fullExpectedAccesses, hge, ↓reduceIte,
        filterDataBytes, List.filter_append, List.flatMap_append, List.append_assoc]
    · rw [dataBytes_append, dataBytes_append, dataBytes_append,
        hpo_db true, dataBytes_of_accesses_eq e true evsL _ hLkp.hacc,
        dataBytes_of_accesses_eq e true evsC _ hPC.hacc, hdbPostT]
      simp only [fullExpectedAccesses, hge, ↓reduceIte,
        filterDataBytes, List.filter_append, List.flatMap_append, List.append_assoc]
    · simp only [evs, calls_append, hpo_calls, hL_calls, hPC.hcalls, hcallsPost,
        List.nil_append, List.append_nil, fullExpectedCalls, hge, ↓reduceIte]
    · intro _
      obtain ⟨beforeLeaf, leaf, shape, checked, _, _⟩ := hPC.fullLeaf
      refine ⟨po.evs14 ++ evsL ++ beforeLeaf, leaf, evsPost, fc, ?_, checked⟩
      simp only [evs, shape, List.append_assoc]
    · obtain ⟨beforeLeaf, leaf, shape, _, beforePCs, control⟩ := hPC.fullLeaf
      refine ⟨cBase, leaf.map Event.pc, hProg, hReach, fun _ => control, ?_⟩
      change (po.evs14 ++ (evsL ++ (evsC ++ evsPost))).map Event.pc = _
      rw [shape, expectedPCs, ite_eq_right hge]
      simp only [List.map_append, po.pcs, hLkp.pcs, beforePCs, pcsPost, List.append_assoc]

/-- The concrete BL segment satisfies the full pending-balance ABI. -/
theorem exec_checked_leaf (e : Env) (m : Lantern.Reference.Memory) (a : AbiArgs)
    (entry : abiEntry m a) (admitted : machine.admissible e m a.toArgs)
    (valid : builderIndexVal m a.toArgs < buildersCount m a.toArgs)
    {f : Arm64.State} {evs : List Event} (run : DWalk e.prog e.mkEvent 0 e.state f evs) :
    ∃ beforeLeaf leaf afterLeaf fc, evs = beforeLeaf ++ leaf ++ afterLeaf ∧ FullLeafChecked e m a.toArgs fc leaf := by
  obtain ⟨_, _, chosen, _, _, _, _, _, _, _, _, checked, _⟩ := eval_fn e m a.toArgs (abiEntry_footprint entry) admitted
  obtain ⟨_, rfl⟩ := DWalk.unique chosen.1 run
  exact checked valid

/-- Both actual ARM64 instruction streams preserve the modeled vector registers and FPSR. -/
theorem exec_preserves_floatingState (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (entry : spec.entry m a) (admitted : machine.admissible e m a)
    {f : Arm64.State} {run : Lantern.Contract.Run} (execution : machine.exec e f run) :
    floatingState f = floatingState e.state := by
  obtain ⟨_, _, proofWalk, _⟩ := eval_fn e m a entry admitted
  obtain ⟨_, observedWalk, _⟩ := execution
  obtain ⟨same, _⟩ := DWalk.unique proofWalk.1 observedWalk
  exact same ▸ proofWalk.2

theorem equal : spec.Equal .arm64 stepBound machine := by
  intro e m a hent hadm_all
  obtain ⟨f, evs, hwalk, hret, hres, hunch, hstk, hlen, hdbF, hdbT, hcalls, _, _⟩ := eval_fn e m a hent hadm_all
  refine ⟨⟨f, project e f evs, ⟨evs, hwalk.1, rfl⟩⟩, ?_⟩
  intro f' r' ⟨evs', hwalk', hr'⟩
  obtain ⟨rfl, rfl⟩ := DWalk.unique hwalk.1 hwalk'
  subst hr'
  have ⟨_hadm_fix, hadm_core⟩ := hadm_all.1
  have hacc_spec := fullExpectedAccesses_spec e m a hent hadm_core
  refine ⟨?_, hret⟩
  refine
    { result := hres
      writes := fun p hp => Or.inl (by dsimp only [project] at hp; rw [hdbT] at hp; exact (hacc_spec p).2 hp)
      reads := fun p hp => Or.inl (by dsimp only [project] at hp; rw [hdbF] at hp; exact (hacc_spec p).1 hp)
      unchanged := fun p hnw _ hns => hunch p hnw hns
      rollback := fun _ p hp => False.elim hp
      noFailedEffects := fun _ => rfl
      calls := fun c hc => by
        dsimp only [project] at hc
        rw [hcalls] at hc
        unfold fullExpectedCalls at hc
        split at hc
        · cases hc
        · simp only [List.mem_singleton] at hc; subst hc; simp [spec, CanBuilderCoverBid.spec]
      stack := by
        show stackUse e evs ≤ spec.stackBound .arm64 m a
        rw [show spec.stackBound .arm64 m a = 112 from rfl]
        exact hstk
      steps := by
        show evs.length ≤ stepBound m a
        rw [hlen]
        exact fullExpectedSteps_le_stepBound m a
      effects := rfl }

private theorem LeafControl.public {e₁ e₂ : Env} {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    {base : BitVec 64} {pcs₁ pcs₂ : List (BitVec 64)}
    (same : SamePublic e₁ e₂) (inputs : PublicInputsAgree m₁ m₂ a)
    (left : LeafControl e₁ m₁ a base pcs₁) (right : LeafControl e₂ m₂ a base pcs₂) : pcs₁ = pcs₂ := by
  rcases same with ⟨outerBase, _, _, _, _, outerSp, outerRegs⟩
  rcases left with ⟨l₁, _, _, ent₁, adm₁, base₁, text₁, start₁, stack₁, pc₁, sp₁, ret₁, regs₁, words₁, run₁, rfl⟩
  rcases right with ⟨l₂, _, _, ent₂, adm₂, base₂, text₂, start₂, stack₂, pc₂, sp₂, ret₂, regs₂, words₂, run₂, rfl⟩
  rw [← outerSp] at ent₂ adm₂ words₂
  have leafSame : SamePublic l₁ l₂ := by
    refine ⟨base₁.trans base₂.symm, text₁.trans text₂.symm, start₁.trans start₂.symm, stack₁.trans stack₂.symm,
      pc₁.trans pc₂.symm, by rw [sp₁, sp₂, outerSp], ?_⟩
    intro k hk
    rcases hk with small | rfl
    · by_cases arg : k < 3
      · exact (adm₁.1.2.argRegs k (by exact arg)).trans (adm₂.1.2.argRegs k (by exact arg)).symm
      · have low : 3 ≤ k := Nat.le_of_not_gt arg
        rw [regs₁ k low small, regs₂ k low small, outerRegs k (Or.inl small)]
    · rw [ret₁, ret₂, outerBase]
  exact Lantern.Proofs.ARM64.lantern_get_pending_balance_to_withdraw_for_builder.pcTrace_eq
    l₁ l₂ l₁.state.mem.read8 l₂.state.mem.read8 _ ent₁ ent₂ adm₁ adm₂ leafSame
    (leafPublicAcross words₁ words₂ (inputs.leaf _)) run₁ run₂

private theorem calleePlacementUnique {e₁ e₂ : Env} {p : Preset} {c₁ c₂ : BitVec 64}
    (sameBase : e₁.base = e₂.base) (sameProg : e₁.prog = e₂.prog) (loaded : e₁.prog.CodeLoaded e₁.state.mem)
    (first : e₁.prog = Arm64.Program.ofWords e₁.base (linkedWords p e₁.base c₁))
    (second : e₂.prog = Arm64.Program.ofWords e₂.base (linkedWords p e₂.base c₂))
    (reach₁ : CallReach (e₁.base + BitVec.ofNat 64 (4 * callWordIdx p)) c₁)
    (reach₂ : CallReach (e₂.base + BitVec.ofNat 64 (4 * callWordIdx p)) c₂) : c₁ = c₂ := by
  have call₁ := caller_fetchCall first loaded
  have loaded₂ : e₂.prog.CodeLoaded e₁.state.mem := sameProg ▸ loaded
  have call₂ := caller_fetchCall second loaded₂
  rw [← sameBase, ← sameProg, call₁] at call₂
  have displacement := Arm64.Instr.bl.inj (Option.some.inj call₂)
  unfold CallReach at reach₁ reach₂
  rw [← sameBase] at reach₂
  rw [← reach₁, ← reach₂, displacement]

/-- Equal public inputs yield equal retired PCs in the two real, linked executions. -/
theorem pcTrace_eq (e₁ e₂ : Env) (m₁ m₂ : Lantern.Reference.Memory) (a : Args)
    (entry₁ : spec.entry m₁ a) (entry₂ : spec.entry m₂ a)
    (adm₁ : machine.admissible e₁ m₁ a) (adm₂ : machine.admissible e₂ m₂ a)
    (same : SamePublic e₁ e₂) (sameProg : e₁.prog = e₂.prog) (inputs : PublicInputsAgree m₁ m₂ a)
    {f₁ f₂ : Arm64.State} {evs₁ evs₂ : List Event}
    (walk₁ : DWalk e₁.prog e₁.mkEvent 0 e₁.state f₁ evs₁)
    (walk₂ : DWalk e₂.prog e₂.mkEvent 0 e₂.state f₂ evs₂) :
    evs₁.map Event.pc = evs₂.map Event.pc := by
  obtain ⟨_, _, w₁, _, _, _, _, _, _, _, _, _, c₁, leaf₁, prog₁, reach₁, ctrl₁, pcs₁⟩ := eval_fn e₁ m₁ a entry₁ adm₁
  obtain ⟨_, _, w₂, _, _, _, _, _, _, _, _, _, c₂, leaf₂, prog₂, reach₂, ctrl₂, pcs₂⟩ := eval_fn e₂ m₂ a entry₂ adm₂
  obtain ⟨_, rfl⟩ := DWalk.unique walk₁ w₁.1
  obtain ⟨_, rfl⟩ := DWalk.unique walk₂ w₂.1
  have place := calleePlacementUnique same.1 sameProg adm₁.1.2.loaded prog₁ prog₂ reach₁ reach₂
  have index : builderIndexVal m₁ a = builderIndexVal m₂ a := (inputs.leaf 0).index
  have count := inputs.count
  rw [pcs₁, pcs₂, same.1]
  unfold expectedPCs
  by_cases invalid : buildersCount m₁ a ≤ builderIndexVal m₁ a
  · have invalid₂ : buildersCount m₂ a ≤ builderIndexVal m₂ a := by rwa [← index, ← count]
    rw [ite_eq_left invalid, ite_eq_left invalid₂]
  · have invalid₂ : ¬(buildersCount m₂ a ≤ builderIndexVal m₂ a) := by rwa [← index, ← count]
    have valid := Nat.lt_of_not_ge invalid
    have valid₂ := Nat.lt_of_not_ge invalid₂
    have right := ctrl₂ valid₂
    rw [← place] at right
    rw [ite_eq_right invalid, ite_eq_right invalid₂, LeafControl.public same inputs (ctrl₁ valid) right]
    have post : postPCs e₂.base m₁ a = postPCs e₂.base m₂ a := by
      unfold postPCs
      rw [pendingOutcome_public (inputs.leaf 0)]
      cases GetPendingBalanceToWithdrawForBuilder.twoPhaseOutcome m₂ (toCalleeArgs a 0) with
      | none => rfl
      | some pending => rw [inputs.balance valid]
    rw [post]

private theorem expectedSteps_out_irrel (m : Lantern.Reference.Memory) (a : Args) (o1 o2 : Nat) :
    CalleeTrace.expectedSteps m (toCalleeArgs a o1) =
      CalleeTrace.expectedSteps m (toCalleeArgs a o2) :=
  CalleeTrace.expectedSteps_out_irrel m (toCalleeArgs a o1) (toCalleeArgs a o2) rfl rfl rfl

theorem publicTrace : spec.PublicTrace machine := by
  intro (e₁ : Env) (e₂ : Env) m₁ m₂ a f₁ f₂ r₁ r₂ hent1 hent2 hadm1 hadm2 hpub hnonsec hex1 hex2
  obtain ⟨f1', evs1, hwalk1, _, _, _, _, hlen1, hdbF1, hdbT1, hcalls1, _, _⟩ := eval_fn e₁ m₁ a hent1 hadm1
  obtain ⟨f2', evs2, hwalk2, _, _, _, _, hlen2, hdbF2, hdbT2, hcalls2, _, _⟩ := eval_fn e₂ m₂ a hent2 hadm2
  rcases hex1 with ⟨evs1', hw1', rfl⟩
  rcases hex2 with ⟨evs2', hw2', rfl⟩
  obtain ⟨rfl, rfl⟩ := DWalk.unique hwalk1.1 hw1'
  obtain ⟨rfl, rfl⟩ := DWalk.unique hwalk2.1 hw2'
  rcases hpub with ⟨hbase, htext, _, hstackB, _, hsp, _⟩
  have inputs := publicInputsAgree hent1 (fun p hp => hnonsec p hp.inFootprint (fun h => h hp))
  have hbi : builderIndexVal m₁ a = builderIndexVal m₂ a := (inputs.leaf 0).index
  have hbo := inputs.offset
  have hbc := inputs.count
  have hbal := inputs.balance
  have hct_pub (out : Nat) := (CalleeTrace.full_publicInputs_eq (inputs.leaf out)).1
  have hct_steps := (CalleeTrace.full_publicInputs_eq (inputs.leaf 0)).2
  have htp_eq := pendingOutcome_public (inputs.leaf 0)
  have hfea : fullExpectedAccesses e₁.state.sp m₁ a = fullExpectedAccesses e₂.state.sp m₂ a := by
    unfold fullExpectedAccesses lookupAccesses
    by_cases hge : buildersCount m₁ a ≤ builderIndexVal m₁ a
    · have hge2 : buildersCount m₂ a ≤ builderIndexVal m₂ a := by rw [← hbi, ← hbc]; exact hge
      simp [hge, hge2]
    · have hge2 : ¬(buildersCount m₂ a ≤ builderIndexVal m₂ a) := by rw [← hbi, ← hbc]; exact hge
      simp only [hge, hge2, ↓reduceIte, ← hsp]
      have hpost : postcallAccesses e₁.state.sp m₁ a = postcallAccesses e₂.state.sp m₂ a := by
        unfold postcallAccesses lookupAccesses
        simp only [hge, hge2, ↓reduceIte, ← hsp, ← htp_eq]
        cases GetPendingBalanceToWithdrawForBuilder.twoPhaseOutcome m₁ (toCalleeArgs a 0) with
        | none => rfl
        | some pend =>
          have hba_eq : builderAddr m₁ a (builderIndexVal m₁ a) = builderAddr m₂ a (builderIndexVal m₂ a) := by
            simp [builderAddr, hbo, hbi]
          rw [hba_eq, hbal (Nat.lt_of_not_le hge)]
      have hct_eq := hct_pub (e₁.state.sp - 16#64).toNat
      have hrest :
          CalleeTrace.expectedAccesses m₁ (toCalleeArgs a (e₁.state.sp - 16#64).toNat) ++ postcallAccesses e₁.state.sp m₁ a =
          CalleeTrace.expectedAccesses m₂ (toCalleeArgs a (e₁.state.sp - 16#64).toNat) ++ postcallAccesses e₁.state.sp m₂ a := by
        rw [hct_eq, hpost, hsp]
      simp only [List.append_assoc, hrest]
  have hstk_iff : ∀ p, stack e₁ p ↔ stack e₂ p := fun p => by unfold stack; rw [hstackB, hsp]
  have himg_iff : ∀ p, image e₁ p ↔ image e₂ p := fun p => by unfold image Within; rw [hbase, htext]
  have hfilter_eq : ∀ b, filterDataBytes e₁ b (fullExpectedAccesses e₁.state.sp m₁ a) =
      filterDataBytes e₂ b (fullExpectedAccesses e₂.state.sp m₂ a) := fun b => by
    unfold filterDataBytes
    rw [hfea]
    apply List.filter_congr
    intro p _
    have h1 : decide (stack e₁ p) = decide (stack e₂ p) :=
      Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq]; exact hstk_iff p)
    have h2 : decide (image e₁ p) = decide (image e₂ p) :=
      Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq]; exact himg_iff p)
    rw [h1, h2]
  have hr1 : (project e₁ f1' evs1).reads = (project e₂ f2' evs2).reads := by
    show dataBytes e₁ false evs1 = dataBytes e₂ false evs2
    rw [hdbF1, hdbF2]; exact hfilter_eq false
  have hw1 : (project e₁ f1' evs1).writes = (project e₂ f2' evs2).writes := by
    show dataBytes e₁ true evs1 = dataBytes e₂ true evs2
    rw [hdbT1, hdbT2]; exact hfilter_eq true
  have hc1 : (project e₁ f1' evs1).calls = (project e₂ f2' evs2).calls := by
    show calls e₁ evs1 = calls e₂ evs2
    rw [hcalls1, hcalls2]
    unfold fullExpectedCalls
    rw [hbi, hbc]
  have hlen_eq : (project e₁ f1' evs1).steps = (project e₂ f2' evs2).steps := by
    show evs1.length = evs2.length
    rw [hlen1, hlen2]
    unfold fullExpectedSteps
    rw [hbi, hbc, hct_steps]
    by_cases hge : buildersCount m₂ a ≤ builderIndexVal m₂ a
    · simp [hge]
    · simp only [hge, ↓reduceIte]
      have hps_eq : postcallSteps m₁ a = postcallSteps m₂ a := by
        unfold postcallSteps
        rw [← htp_eq]
        cases GetPendingBalanceToWithdrawForBuilder.twoPhaseOutcome m₁ (toCalleeArgs a 0) with
        | none => rfl
        | some pend =>
          have hge1 : ¬(buildersCount m₁ a ≤ builderIndexVal m₁ a) := by rw [hbi, hbc]; exact hge
          have hbal1 := hbal (Nat.lt_of_not_le hge1)
          rw [hbi] at hbal1 ⊢
          rw [hbal1]
      rw [hps_eq]
  exact ⟨hr1, hw1, hc1, rfl, hlen_eq⟩

/-! ### Non-Vacuity Witness -/

private def nvBase  : BitVec 64 := 0x100000#64
private def nvCBase : BitVec 64 := 0x200000#64
private def nvSp    : BitVec 64 := 0x300000#64
private def nvState : Nat := 0x1000000
private def nvStateBytes : Nat := 0x300100
private def nvBIdx  : Nat := 0x2000000
private def nvBid   : Nat := 0x2001000
private def nvOut   : Nat := 0x2002000
private def nvArgs  : Args := ⟨.mainnet, nvState, nvBIdx, nvBid, nvOut⟩
private def nvAbiArgs : AbiArgs := ⟨nvArgs, nvStateBytes⟩
private def nvProg  : Arm64.Program := Arm64.Program.ofWords nvBase (linkedWords .mainnet nvBase nvCBase)
private def nvCProg : Arm64.Program := Arm64.Program.ofWords nvCBase (CalleeTrace.presetWords .mainnet).toList

private def nvBaseMem : Arm64.Memory where
  cells p :=
    if (nvState ≤ p.toNat ∧ p.toNat < nvState + nvStateBytes) ∨
       (nvBIdx ≤ p.toNat ∧ p.toNat < nvBIdx + 8) ∨
       (nvBid ≤ p.toNat ∧ p.toNat < nvBid + 8) ∨
       (nvOut ≤ p.toNat ∧ p.toNat < nvOut + 8) ∨
       (nvSp.toNat - 112 ≤ p.toNat ∧ p.toNat < nvSp.toNat) then
      some (some .rw,
        if p.toNat = nvState + 1 then 1#8
        else if p.toNat = nvState + 2 ∨ p.toNat = nvState + beaconStateMinBytes .mainnet + 2 then 0x30#8
        else 0#8)
    else if nvBase.toNat ≤ p.toNat ∧ p.toNat < nvBase.toNat + nvProg.code.length then
      some (some .rx, nvProg.code.getD (p.toNat - nvBase.toNat) 0#8)
    else if nvCBase.toNat ≤ p.toNat ∧ p.toNat < nvCBase.toNat + nvCProg.code.length then
      some (some .rx, nvCProg.code.getD (p.toNat - nvCBase.toNat) 0#8)
    else
      none

private def nvMem : Arm64.Memory :=
  (nvBaseMem.write64 (addr (nvState + buildersOffset .mainnet)) 0x300000#64).write64
    (addr (nvState + GetPendingBalanceToWithdrawForBuilder.builderPendingWithdrawalsOffset .mainnet)) 0x300000#64

private def nvRegs : Arm64.RegFile :=
  ((((Arm64.RegFile.empty.write 0#5 (addr nvArgs.state)).write 1#5 (addr nvArgs.builderIndex)).write
    2#5 (addr nvArgs.bidAmount)).write 3#5 (addr nvArgs.out)).write 30#5 0x600000#64

private def nvState0 : Arm64.State :=
  { mem := nvMem
    regs := nvRegs
    sp := nvSp
    pc := nvBase
    pstate := default
    status := .Running }

private def nvEnv : Contract.Env :=
  { state := nvState0
    prog := nvProg
    base := nvBase
    textBytes := 4 * (presetWords .mainnet).size
    calleeName := fun p =>
      if p = nvCBase then "lantern_get_pending_balance_to_withdraw_for_builder" else ""
    mkEvent := mkEvent
    stackBytes := 112
    entryOffset := 0 }

private theorem nvBaseMem_rw_at (p : BitVec 64)
    (hp : (nvState ≤ p.toNat ∧ p.toNat < nvState + nvStateBytes) ∨
          (nvBIdx ≤ p.toNat ∧ p.toNat < nvBIdx + 8) ∨
          (nvBid ≤ p.toNat ∧ p.toNat < nvBid + 8) ∨
          (nvOut ≤ p.toNat ∧ p.toNat < nvOut + 8) ∨
          (nvSp.toNat - 112 ≤ p.toNat ∧ p.toNat < nvSp.toNat)) :
    nvBaseMem.perm p = some .rw ∧ nvBaseMem.isLazyFree p = false := by
  dsimp only [Arm64.Memory.perm, Arm64.Memory.isLazyFree, nvBaseMem]
  simp only [hp, ↓reduceIte]
  exact ⟨rfl, rfl⟩

private theorem nvMem_u64At_buildersOff :
    buildersPartOffset nvMem.read8 nvArgs = 0x300000 := by
  have hfit : Fits (nvState + buildersOffset .mainnet) 8 := by unfold Fits nvState buildersOffset; decide
  have hdisj : ∀ j < 8, ∀ k < 8,
      addr (nvState + buildersOffset .mainnet) + BitVec.ofNat 64 j ≠
      addr (nvState + GetPendingBalanceToWithdrawForBuilder.builderPendingWithdrawalsOffset .mainnet) + BitVec.ofNat 64 k := by
    intro j hj k hk heq
    have h := congrArg BitVec.toNat heq
    simp only [addr, nvState, buildersOffset,
      GetPendingBalanceToWithdrawForBuilder.builderPendingWithdrawalsOffset,
      BitVec.toNat_add, BitVec.toNat_ofNat] at h
    omega
  unfold buildersPartOffset nvArgs
  have hagree : ∀ j < 8,
      nvMem.read8 (addr (nvState + buildersOffset .mainnet + j)) =
      (nvBaseMem.write64 (addr (nvState + buildersOffset .mainnet)) 0x300000#64).read8
        (addr (nvState + buildersOffset .mainnet + j)) := by
    intro j hj
    dsimp only [nvMem]
    rw [read8_write64_ne_of_forall _ _ _ _ (fun k hk => by
      rw [← addr_add_nat (nvState + buildersOffset .mainnet) j (by unfold Fits at hfit; omega)]
      exact hdisj j hj k hk)]
  rw [u64At_eq_of_agree hagree, readLE_write64 _ _ _ hfit]
  decide

private theorem nvMem_u64At_buildersCnt :
    buildersCount nvMem.read8 nvArgs = 0 := by
  have hfit : Fits (nvState + buildersCountOffset .mainnet) 8 := by
    unfold Fits nvState buildersCountOffset buildersOffset; decide
  unfold buildersCount
  have hagree : ∀ j < 8, nvMem.read8 (addr (nvState + buildersCountOffset .mainnet + j)) = 0#8 := by
    intro j hj
    have hlt : nvState + buildersCountOffset .mainnet + j < 2 ^ 64 := by unfold Fits at hfit; omega
    have h1 : ∀ k < 8, addr (nvState + buildersCountOffset .mainnet + j) ≠
        addr (nvState + GetPendingBalanceToWithdrawForBuilder.builderPendingWithdrawalsOffset .mainnet) + BitVec.ofNat 64 k := by
      intro k hk heq
      have h := congrArg BitVec.toNat heq
      simp only [addr, nvState, buildersCountOffset, buildersOffset,
        GetPendingBalanceToWithdrawForBuilder.builderPendingWithdrawalsOffset,
        BitVec.toNat_add, BitVec.toNat_ofNat] at h
      omega
    have h2 : ∀ k < 8, addr (nvState + buildersCountOffset .mainnet + j) ≠
        addr (nvState + buildersOffset .mainnet) + BitVec.ofNat 64 k := by
      intro k hk heq
      have h := congrArg BitVec.toNat heq
      simp only [addr, nvState, buildersCountOffset, buildersOffset,
        BitVec.toNat_add, BitVec.toNat_ofNat] at h
      omega
    dsimp only [nvMem]
    rw [read8_write64_ne_of_forall _ _ _ _ h1, read8_write64_ne_of_forall _ _ _ _ h2]
    have hqnat : (addr (nvState + buildersCountOffset .mainnet + j)).toNat = nvState + 0x29c500 + j := by
      simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
      rfl
    have hp : nvState ≤ (addr (nvState + buildersCountOffset .mainnet + j)).toNat ∧
        (addr (nvState + buildersCountOffset .mainnet + j)).toNat < nvState + nvStateBytes := by
      rw [hqnat]; unfold nvStateBytes; omega
    have hmin : beaconStateMinBytes .mainnet = 0x29d720 := by decide
    dsimp only [Arm64.Memory.read8, nvBaseMem]
    simp only [Or.inl hp, ↓reduceIte]
    simp only [↓reduceIte, hqnat, hmin, show nvState + 0x29c500 + j ≠ nvState + 1 by omega,
      show nvState + 0x29c500 + j ≠ nvState + 2 by omega,
      show nvState + 0x29c500 + j ≠ nvState + 0x29d720 + 2 by omega,
      or_false]
  dsimp only [nvArgs]
  rw [u64At_eq_of_agree (m2 := fun _ => 0#8) hagree]
  decide

private theorem nvMem_u64At_withdrawalsOff :
    withdrawalsPartOffset nvMem.read8 nvArgs = 0x300000 := by
  have hfit : Fits (nvState + GetPendingBalanceToWithdrawForBuilder.builderPendingWithdrawalsOffset .mainnet) 8 := by
    unfold Fits nvState GetPendingBalanceToWithdrawForBuilder.builderPendingWithdrawalsOffset; decide
  unfold withdrawalsPartOffset GetPendingBalanceToWithdrawForBuilder.partOffset
  exact readLE_write64 _ _ _ hfit

private theorem nvMem_u64At_withdrawalsCnt :
    withdrawalsPartCount nvMem.read8 nvArgs = 0 := by
  have hfit : Fits (nvState + GetPendingBalanceToWithdrawForBuilder.builderPendingWithdrawalsCountOffset .mainnet) 8 := by
    unfold Fits nvState GetPendingBalanceToWithdrawForBuilder.builderPendingWithdrawalsCountOffset
      GetPendingBalanceToWithdrawForBuilder.builderPendingWithdrawalsOffset; decide
  unfold withdrawalsPartCount GetPendingBalanceToWithdrawForBuilder.partCount
  have hagree : ∀ j < 8,
      nvMem.read8 (addr (nvState + GetPendingBalanceToWithdrawForBuilder.builderPendingWithdrawalsCountOffset .mainnet + j)) = 0#8 := by
    intro j hj
    have hlt : nvState + GetPendingBalanceToWithdrawForBuilder.builderPendingWithdrawalsCountOffset .mainnet + j < 2 ^ 64 := by
      unfold Fits at hfit; omega
    have h1 : ∀ k < 8, addr (nvState + GetPendingBalanceToWithdrawForBuilder.builderPendingWithdrawalsCountOffset .mainnet + j) ≠
        addr (nvState + GetPendingBalanceToWithdrawForBuilder.builderPendingWithdrawalsOffset .mainnet) + BitVec.ofNat 64 k := by
      intro k hk heq
      have h := congrArg BitVec.toNat heq
      simp only [addr, nvState, GetPendingBalanceToWithdrawForBuilder.builderPendingWithdrawalsCountOffset,
        GetPendingBalanceToWithdrawForBuilder.builderPendingWithdrawalsOffset, BitVec.toNat_add, BitVec.toNat_ofNat] at h
      omega
    have h2 : ∀ k < 8, addr (nvState + GetPendingBalanceToWithdrawForBuilder.builderPendingWithdrawalsCountOffset .mainnet + j) ≠
        addr (nvState + buildersOffset .mainnet) + BitVec.ofNat 64 k := by
      intro k hk heq
      have h := congrArg BitVec.toNat heq
      simp only [addr, nvState, GetPendingBalanceToWithdrawForBuilder.builderPendingWithdrawalsCountOffset,
        GetPendingBalanceToWithdrawForBuilder.builderPendingWithdrawalsOffset, buildersOffset, BitVec.toNat_add, BitVec.toNat_ofNat] at h
      omega
    dsimp only [nvMem]
    rw [read8_write64_ne_of_forall _ _ _ _ h1, read8_write64_ne_of_forall _ _ _ _ h2]
    have hqnat : (addr (nvState + GetPendingBalanceToWithdrawForBuilder.builderPendingWithdrawalsCountOffset .mainnet + j)).toNat = nvState + 0x29d718 + j := by
      simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
      rfl
    have hp : nvState ≤ (addr (nvState + GetPendingBalanceToWithdrawForBuilder.builderPendingWithdrawalsCountOffset .mainnet + j)).toNat ∧
        (addr (nvState + GetPendingBalanceToWithdrawForBuilder.builderPendingWithdrawalsCountOffset .mainnet + j)).toNat < nvState + nvStateBytes := by
      rw [hqnat]; unfold nvStateBytes; omega
    have hmin : beaconStateMinBytes .mainnet = 0x29d720 := by decide
    dsimp only [Arm64.Memory.read8, nvBaseMem]
    simp only [Or.inl hp, ↓reduceIte]
    simp only [↓reduceIte, hqnat, hmin, show nvState + 0x29d718 + j ≠ nvState + 1 by omega,
      show nvState + 0x29d718 + j ≠ nvState + 2 by omega,
      show nvState + 0x29d718 + j ≠ nvState + 0x29d720 + 2 by omega,
      or_false]
  dsimp only [withdrawalsPartCount, GetPendingBalanceToWithdrawForBuilder.partCount, toCalleeArgs, nvArgs]
  rw [u64At_eq_of_agree (m2 := fun _ => 0#8) hagree]
  decide

private theorem nvMem_entry : abiEntry nvMem.read8 nvAbiArgs := by
  unfold abiEntry StateLayout Fits Apart
  decide +kernel

private theorem nvProg_codeLoaded : nvProg.CodeLoaded nvMem := by
  rw [Arm64.Program.CodeLoaded]
  have hlen : nvProg.code.length = 320 := by
    simp [nvProg, ofWords_code_length, linkedWords_length]; decide
  have hpl : nvProg.base.toNat + nvProg.code.length ≤ 2 ^ 64 := by
    rw [show nvProg.base = nvBase from rfl, hlen]; decide
  have hdisj : ∀ i < nvProg.code.length,
      (∀ k < 8, nvProg.base + BitVec.ofNat 64 i ≠
        addr (nvState + GetPendingBalanceToWithdrawForBuilder.builderPendingWithdrawalsOffset .mainnet) + BitVec.ofNat 64 k) ∧
      (∀ k < 8, nvProg.base + BitVec.ofNat 64 i ≠
        addr (nvState + buildersOffset .mainnet) + BitVec.ofNat 64 k) ∧
      ¬((nvState ≤ (nvProg.base + BitVec.ofNat 64 i).toNat ∧
          (nvProg.base + BitVec.ofNat 64 i).toNat < nvState + nvStateBytes) ∨
        (nvBIdx ≤ (nvProg.base + BitVec.ofNat 64 i).toNat ∧
          (nvProg.base + BitVec.ofNat 64 i).toNat < nvBIdx + 8) ∨
        (nvBid ≤ (nvProg.base + BitVec.ofNat 64 i).toNat ∧
          (nvProg.base + BitVec.ofNat 64 i).toNat < nvBid + 8) ∨
        (nvOut ≤ (nvProg.base + BitVec.ofNat 64 i).toNat ∧
          (nvProg.base + BitVec.ofNat 64 i).toNat < nvOut + 8) ∨
        (nvSp.toNat - 112 ≤ (nvProg.base + BitVec.ofNat 64 i).toNat ∧
          (nvProg.base + BitVec.ofNat 64 i).toNat < nvSp.toNat)) := by
    intro i hi
    have hto : (nvProg.base + BitVec.ofNat 64 i).toNat = 0x100000 + i := by
      rw [show nvProg.base = nvBase from rfl, BitVec.toNat_add, BitVec.toNat_ofNat,
        show nvBase.toNat = 0x100000 from rfl, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    refine ⟨fun k hk heq => ?_, fun k hk heq => ?_, ?_⟩
    · have h := congrArg BitVec.toNat heq; rw [hto] at h
      simp only [addr, nvState, GetPendingBalanceToWithdrawForBuilder.builderPendingWithdrawalsOffset,
        BitVec.toNat_add, BitVec.toNat_ofNat] at h
      omega
    · have h := congrArg BitVec.toNat heq; rw [hto] at h
      simp only [addr, nvState, buildersOffset, BitVec.toNat_add, BitVec.toNat_ofNat] at h
      omega
    · rw [hto]
      simp only [nvSp, nvState, nvStateBytes, nvBIdx, nvBid, nvOut, BitVec.toNat_ofNat]
      omega
  refine ⟨by decide, hpl, fun i hi => ?_⟩
  have ⟨h1, h2, hnrw⟩ := hdisj i hi
  have hto : (nvProg.base + BitVec.ofNat 64 i).toNat = nvBase.toNat + i := by
    rw [show nvProg.base = nvBase from rfl, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by rw [hlen] at hi; simp [nvBase]; omega), Nat.mod_eq_of_lt (by omega)]
  have hin : nvBase.toNat ≤ (nvProg.base + BitVec.ofNat 64 i).toNat ∧
      (nvProg.base + BitVec.ofNat 64 i).toNat < nvBase.toNat + nvProg.code.length := by
    rw [hto]; omega
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [nvMem]
    rw [read8_write64_ne_of_forall _ _ _ _ h1, read8_write64_ne_of_forall _ _ _ _ h2]
    have hget : nvProg.code.getD ((nvProg.base + BitVec.ofNat 64 i).toNat - nvBase.toNat) 0#8 =
        nvProg.code[i]'hi := by
      rw [hto, Nat.add_sub_cancel_left]; simp [List.getD, hi]
    dsimp only [Arm64.Memory.read8, nvBaseMem]
    simp only [hnrw, hin, ↓reduceIte, hget]; rfl
  · dsimp only [nvMem]; rw [perm_write64, perm_write64]
    dsimp only [Arm64.Memory.perm, nvBaseMem]
    simp only [hnrw, hin, ↓reduceIte]; rfl
  · dsimp only [nvMem]
    exact isLazyFree_write64_false _ _ _ _ (isLazyFree_write64_false _ _ _ _ (by
      dsimp only [Arm64.Memory.isLazyFree, nvBaseMem]
      simp only [hnrw, hin, ↓reduceIte]; rfl))

private theorem nvCProg_codeLoaded : nvCProg.CodeLoaded nvMem := by
  rw [Arm64.Program.CodeLoaded]
  have hlen : nvCProg.code.length = 148 := by
    simp [nvCProg, ofWords_code_length]; decide
  have hlen1 : nvProg.code.length = 320 := by
    simp [nvProg, ofWords_code_length, linkedWords_length]; decide
  have hpl : nvCProg.base.toNat + nvCProg.code.length ≤ 2 ^ 64 := by
    rw [show nvCProg.base = nvCBase from rfl, hlen]; decide
  have hdisj : ∀ i < nvCProg.code.length,
      (∀ k < 8, nvCProg.base + BitVec.ofNat 64 i ≠
        addr (nvState + GetPendingBalanceToWithdrawForBuilder.builderPendingWithdrawalsOffset .mainnet) + BitVec.ofNat 64 k) ∧
      (∀ k < 8, nvCProg.base + BitVec.ofNat 64 i ≠
        addr (nvState + buildersOffset .mainnet) + BitVec.ofNat 64 k) ∧
      ¬((nvState ≤ (nvCProg.base + BitVec.ofNat 64 i).toNat ∧
          (nvCProg.base + BitVec.ofNat 64 i).toNat < nvState + nvStateBytes) ∨
        (nvBIdx ≤ (nvCProg.base + BitVec.ofNat 64 i).toNat ∧
          (nvCProg.base + BitVec.ofNat 64 i).toNat < nvBIdx + 8) ∨
        (nvBid ≤ (nvCProg.base + BitVec.ofNat 64 i).toNat ∧
          (nvCProg.base + BitVec.ofNat 64 i).toNat < nvBid + 8) ∨
        (nvOut ≤ (nvCProg.base + BitVec.ofNat 64 i).toNat ∧
          (nvCProg.base + BitVec.ofNat 64 i).toNat < nvOut + 8) ∨
        (nvSp.toNat - 112 ≤ (nvCProg.base + BitVec.ofNat 64 i).toNat ∧
          (nvCProg.base + BitVec.ofNat 64 i).toNat < nvSp.toNat)) ∧
      ¬(nvBase.toNat ≤ (nvCProg.base + BitVec.ofNat 64 i).toNat ∧
          (nvCProg.base + BitVec.ofNat 64 i).toNat < nvBase.toNat + nvProg.code.length) := by
    intro i hi
    have hto : (nvCProg.base + BitVec.ofNat 64 i).toNat = 0x200000 + i := by
      rw [show nvCProg.base = nvCBase from rfl, BitVec.toNat_add, BitVec.toNat_ofNat,
        show nvCBase.toNat = 0x200000 from rfl, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    refine ⟨fun k hk heq => ?_, fun k hk heq => ?_, ?_, ?_⟩
    · have h := congrArg BitVec.toNat heq; rw [hto] at h
      simp only [addr, nvState, GetPendingBalanceToWithdrawForBuilder.builderPendingWithdrawalsOffset,
        BitVec.toNat_add, BitVec.toNat_ofNat] at h
      omega
    · have h := congrArg BitVec.toNat heq; rw [hto] at h
      simp only [addr, nvState, buildersOffset, BitVec.toNat_add, BitVec.toNat_ofNat] at h
      omega
    · rw [hto]
      simp only [nvSp, nvState, nvStateBytes, nvBIdx, nvBid, nvOut, BitVec.toNat_ofNat]
      omega
    · rw [hto, hlen1]; simp only [nvBase, BitVec.toNat_ofNat]; omega
  refine ⟨by decide, hpl, fun i hi => ?_⟩
  have ⟨h1, h2, hnrw, hnb⟩ := hdisj i hi
  have hto : (nvCProg.base + BitVec.ofNat 64 i).toNat = nvCBase.toNat + i := by
    rw [show nvCProg.base = nvCBase from rfl, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by rw [hlen] at hi; simp [nvCBase]; omega), Nat.mod_eq_of_lt (by omega)]
  have hin : nvCBase.toNat ≤ (nvCProg.base + BitVec.ofNat 64 i).toNat ∧
      (nvCProg.base + BitVec.ofNat 64 i).toNat < nvCBase.toNat + nvCProg.code.length := by
    rw [hto]; omega
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [nvMem]
    rw [read8_write64_ne_of_forall _ _ _ _ h1, read8_write64_ne_of_forall _ _ _ _ h2]
    have hget : nvCProg.code.getD ((nvCProg.base + BitVec.ofNat 64 i).toNat - nvCBase.toNat) 0#8 =
        nvCProg.code[i]'hi := by
      rw [hto, Nat.add_sub_cancel_left]; simp [List.getD, hi]
    dsimp only [Arm64.Memory.read8, nvBaseMem]
    simp only [hnrw, hnb, hin, ↓reduceIte, hget]; rfl
  · dsimp only [nvMem]; rw [perm_write64, perm_write64]
    dsimp only [Arm64.Memory.perm, nvBaseMem]
    simp only [hnrw, hnb, hin, ↓reduceIte]; rfl
  · dsimp only [nvMem]
    exact isLazyFree_write64_false _ _ _ _ (isLazyFree_write64_false _ _ _ _ (by
      dsimp only [Arm64.Memory.isLazyFree, nvBaseMem]
      simp only [hnrw, hnb, hin, ↓reduceIte]; rfl))

theorem fullWitness : ∃ (e : Contract.Env) (m : Lantern.Reference.Memory) (a : AbiArgs),
    abiEntry m a ∧ machine.admissible e m a.toArgs ∧
    (∀ p, Within a.state a.stateBytes p → e.state.mem.canRead p 1 = true ∧ ¬stack e p) := by
  refine ⟨nvEnv, nvMem.read8, nvAbiArgs, nvMem_entry, ?_⟩
  have hmin : beaconStateMinBytes .mainnet ≤ nvStateBytes := by decide
  have hrw_perm : ∀ p,
      ((nvState ≤ p.toNat ∧ p.toNat < nvState + nvStateBytes) ∨
       (nvBIdx ≤ p.toNat ∧ p.toNat < nvBIdx + 8) ∨
       (nvBid ≤ p.toNat ∧ p.toNat < nvBid + 8) ∨
       (nvOut ≤ p.toNat ∧ p.toNat < nvOut + 8) ∨
       (nvSp.toNat - 112 ≤ p.toNat ∧ p.toNat < nvSp.toNat)) →
      nvEnv.state.mem.canRead p 1 = true ∧ nvEnv.state.mem.canWrite p 1 = true := by
    intro p hp
    have ⟨hpm, hlf⟩ := nvBaseMem_rw_at p hp
    have hpm' : nvMem.perm p = some .rw := by
      dsimp only [nvMem]; rw [perm_write64, perm_write64]; exact hpm
    have hlf' : nvMem.isLazyFree p = false := by
      dsimp only [nvMem]
      exact isLazyFree_write64_false _ _ _ _ (isLazyFree_write64_false _ _ _ _ hlf)
    simp only [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm,
      Arm64.Memory.allNoLazyFree, nvEnv, nvState0, hpm', hlf']
    decide
  refine ⟨⟨⟨⟨⟨none, .mainnet, some .gloas, 0⟩, by simp [variants], rfl, rfl, rfl⟩, ?_⟩,
      ⟨none, .mainnet, some .gloas, 0⟩, by simp [variants], rfl, rfl, rfl, rfl, nvCBase,
        rfl, ?_, rfl, nvCProg_codeLoaded, fun q hq => ?_⟩, ?_⟩
  · refine
      { loaded := nvProg_codeLoaded
        placed := by simp [nvEnv, nvBase]; decide
        running := rfl
        pc := rfl
        memory := fun _ => rfl
        argCount := by decide
        argRegs := fun i hi => by
          have hi4 : i < 4 := by simpa [argsList, CanBuilderCoverBid.argsList] using hi
          rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
          · dsimp only [nvEnv, nvState0, nvRegs, argsList, CanBuilderCoverBid.argsList,
              nvArgs, nvState, nvBIdx, nvBid, nvOut, argReg, addr, RegFile.read, RegFile.write]
            rfl
        argFit := fun x hx => by
          simp only [argsList, CanBuilderCoverBid.argsList, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl <;> decide
        spAligned := by decide
        stackBytes := rfl
        stackRoom := by decide
        stackApart := fun p hp => by
          unfold stack at hp; dsimp only [nvEnv, nvState0, nvSp] at hp
          have hp_stk : 0x300000 - 112 ≤ p.toNat ∧ p.toNat < 0x300000 := by
            simpa [BitVec.toNat_ofNat] using hp
          refine ⟨fun him => ?_, fun hr => ?_, fun hw => ?_⟩
          · unfold image Within at him
            dsimp only [nvEnv, nvBase] at him
            rw [show (presetWords .mainnet).size = 80 from rfl] at him
            simp [BitVec.toNat_ofNat] at him; omega
          · change CanBuilderCoverBid.readable nvMem.read8 nvArgs p at hr
            unfold CanBuilderCoverBid.readable at hr
            rw [nvMem_u64At_buildersOff, nvMem_u64At_buildersCnt,
                nvMem_u64At_withdrawalsOff, nvMem_u64At_withdrawalsCnt] at hr
            rcases hr with h | h | h | h | h <;>
            · unfold Within at h; dsimp [nvArgs, nvState, nvBIdx, nvBid] at h; omega
          · change nvOut ≤ p.toNat ∧ p.toNat < nvOut + 8 at hw
            unfold nvOut at hw; omega
        dataApart := fun p hp => by
          change nvOut ≤ p.toNat ∧ p.toNat < nvOut + 8 at hp
          unfold nvOut at hp
          unfold image Within; dsimp only [nvEnv, nvBase]
          rw [show (presetWords .mainnet).size = 80 from rfl]
          simp [BitVec.toNat_ofNat]; omega
        stackPerm := fun p hp => by
          apply hrw_perm; right; right; right; right
          unfold stack at hp; simpa [nvEnv, nvState0] using hp
        readPerm := fun p hp => by
          apply (hrw_perm p ?_).1
          change CanBuilderCoverBid.readable nvMem.read8 nvArgs p at hp
          unfold CanBuilderCoverBid.readable at hp
          rw [nvMem_u64At_buildersOff, nvMem_u64At_buildersCnt,
              nvMem_u64At_withdrawalsOff, nvMem_u64At_withdrawalsCnt] at hp
          rcases hp with h | h | h | h | h
          · apply Or.inl
            unfold Within at h
            change nvState ≤ p.toNat ∧ p.toNat < nvState + beaconStateMinBytes .mainnet at h
            exact ⟨h.1, Nat.lt_of_lt_of_le h.2 (Nat.add_le_add_left hmin _)⟩
          · exfalso; unfold Within at h; simp at h; omega
          · exfalso; unfold Within at h; simp at h; omega
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))
        writePerm := fun p hp => hrw_perm p (Or.inr (Or.inr (Or.inr (Or.inl hp)))) }
  · unfold CallReach callImm callWordIdx
    simp [nvCBase]; decide
  · unfold Within at hq; unfold stack; dsimp only [nvEnv, nvState0, nvSp, nvAbiArgs, nvArgs] at hq ⊢
    rw [show (CalleeTrace.presetWords .mainnet).size = 37 from rfl] at hq
    simp [nvCBase, BitVec.toNat_ofNat] at hq ⊢; omega

  · intro p hp
    change nvState ≤ p.toNat ∧ p.toNat < nvState + nvStateBytes at hp
    refine ⟨(hrw_perm p (Or.inl hp)).1, ?_⟩
    intro hs
    unfold stack at hs
    dsimp only [nvEnv, nvState0, nvSp] at hs
    unfold nvState at hp
    simp only [BitVec.toNat_ofNat] at hs
    omega

end Lantern.Proofs.ARM64.lantern_can_builder_cover_bid
