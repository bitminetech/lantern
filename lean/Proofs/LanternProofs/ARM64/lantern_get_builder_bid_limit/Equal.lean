import LanternReference.GetPendingBalanceToWithdrawForBuilder
import LanternReference.GetBuilderBidLimit
import LanternModels.ARM64.lantern_get_pending_balance_to_withdraw_for_builderImage
import LanternModels.ARM64.lantern_get_builder_bid_limitImage
import LanternProofs.ARM64.Contract
import LanternProofs.ARM64.Helpers
import LanternProofs.ARM64.lantern_get_pending_balance_to_withdraw_for_builder.Equal

/-!
ARM64 (`Armv8.0-A`, AAPCS64) formal verification (`equal`, `return_limit`, `publicTrace`, `controlTrace`, and
`nonVacuity`) for `lantern_get_builder_bid_limit` (`fork` object, `gloas` × `mainnet`/`minimal`),
composing `Lantern.ARM64.lantern_get_pending_balance_to_withdraw_for_builder.ABI.equal` across
the `bl` call at `+0x20` (word index `8`).
-/
namespace Lantern.ARM64.lantern_get_builder_bid_limit

open Arm64
open Lantern.Models
open Lantern.Models.ARM64
open Lantern.Models.ARM64.lantern_get_builder_bid_limit
open Lantern.Reference
open Lantern.Reference.GetBuilderBidLimit
open Lantern.Contract
open Lantern.Proofs.ARM64.Contract
open Lantern.Proofs.ARM64.Helpers
open Lantern.Proofs.ARM64.Helpers.Mem

abbrev spec := Lantern.Reference.GetBuilderBidLimit.spec
abbrev ABISpec := Lantern.Reference.GetBuilderBidLimit.ABI.spec
abbrev ABIEntry := Lantern.Reference.GetBuilderBidLimit.ABI.Entry

def argsList (a : Args) : List Nat :=
  Lantern.Reference.GetBuilderBidLimit.argsList a

def stepBound (m : Lantern.Reference.Memory) (a : Args) : Nat :=
  (match a.preset with | .mainnet => 33 | .minimal => 29) +
    Lantern.Proofs.ARM64.lantern_get_pending_balance_to_withdraw_for_builder.stepBound m (toPendingArgs a 0 0)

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

def presetWords : Preset → Array (BitVec 32)
  | .mainnet => words0
  | .minimal => words1

set_option maxRecDepth 2048 in
private theorem words0_size : words0.size = 33 := rfl
private theorem words1_size : words1.size = 29 := rfl
set_option maxRecDepth 2048 in
private theorem bytes0_size : bytes0.size = 132 := rfl
private theorem bytes1_size : bytes1.size = 116 := rfl

private theorem presetWords_size (p : Preset) :
    (presetWords p).size = match p with | .mainnet => 33 | .minimal => 29 := by
  cases p <;> rfl

def linkedArr (p : Preset) (base cBase : BitVec 64) : Array (BitVec 32) :=
  (presetWords p).set 8 (blWord (callImm (base + 32#64) cBase)) (by cases p <;> decide)

def linkedWords (p : Preset) (base cBase : BitVec 64) : List (BitVec 32) :=
  (linkedArr p base cBase).toList

private abbrev cPresetWords : Preset → Array (BitVec 32) :=
  Lantern.Proofs.ARM64.lantern_get_pending_balance_to_withdraw_for_builder.presetWords

private abbrev cMkEv :=
  Lantern.Proofs.ARM64.lantern_get_pending_balance_to_withdraw_for_builder.mkEv

def fixEnv (e : Env) : Prop :=
  ∃ v ∈ variants,
    e.textBytes = 4 * (presetWords v.preset).size ∧
    e.entryOffset = 0 ∧
    e.mkEvent = mkEvent

def HasCalleePreset (e : Env) (p : Preset) : Prop :=
  ∃ cBase : BitVec 64,
    e.prog = Arm64.Program.ofWords e.base (linkedWords p e.base cBase) ∧
    e.textBytes = 4 * (presetWords p).size ∧
    CallReach (e.base + 32#64) cBase ∧
    e.calleeName cBase = "lantern_get_pending_balance_to_withdraw_for_builder" ∧
    (Arm64.Program.ofWords cBase (cPresetWords p).toList).CodeLoaded e.state.mem ∧
    (∀ q, Within cBase.toNat (4 * (cPresetWords p).size) q → ¬stack e q)

abbrev floatingState :=
  Lantern.Proofs.ARM64.lantern_get_pending_balance_to_withdraw_for_builder.floatingState

private def scalarInstruction : Arm64.Instr → Bool
  | .ldr .. | .str .. | .moveWide .. | .addSubImm .. | .addSubShift ..
  | .b .. | .bCond .. | .cbz .. | .ret .. | .bl ..
  | .stp .. | .ldp .. | .logicalShift .. | .dataProc2 .. | .dataProc3 .. | .condSelect .. => true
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
    execDataProc2, execDataProc3, execCondSelect, floatingState_advancePC, floatingState_writeReg]
  all_goals
    repeat' first
      | rfl
      | (simp only [floatingState_setPState, floatingState_advancePC, floatingState_writeReg,
          floatingState_writeReg64, floatingState_setMem] <;> done)
      | split

private theorem floatingStep {prog : Arm64.Program} {i : Arm64.Instr} {s t : Arm64.State}
    (h : t = prog.evalInst i s) (scalar : scalarInstruction i = true := by rfl) :
    floatingState t = floatingState s :=
  h.symm ▸ exec_preserves_floating prog i s scalar

def machine : Lantern.Contract.Machine Args :=
  let base := Lantern.Proofs.ARM64.Contract.machine ABISpec argsList fixEnv
  { base with
    admissible := fun e m a => base.admissible e m a ∧ HasCalleePreset e a.preset
    returned := fun e f => Returned e f ∧ floatingState f = floatingState e.state
    samePublic := fun e e' => SamePublic e e' ∧ e.prog = e'.prog }

/-! ### Decoded Caller Instructions -/

@[reducible] private def i0 : Arm64.Instr := .stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp (-48#64))
@[reducible] private def i1 : Arm64.Instr := .addSubImm .W64 .ADD (.gpr 29#5) .sp 0#12 false
@[reducible] private def i2 : Arm64.Instr := .str .X64 (.gpr 0#5) (.Offset .sp 32#64)
@[reducible] private def iSaveOut : Arm64.Instr := .str .X64 (.gpr 2#5) (.Offset .sp 40#64)
@[reducible] private def iReadIndex : Arm64.Instr := .ldr .W64 .X64 false (.gpr 1#5) (.Offset (.gpr 1#5) 0#64)
@[reducible] private def i3 : Arm64.Instr := .str .X64 (.gpr 1#5) (.Offset .sp 16#64)
@[reducible] private def i4 : Arm64.Instr := .addSubImm .W64 .ADD (.gpr 1#5) .sp 16#12 false
@[reducible] private def i5 : Arm64.Instr := .addSubImm .W64 .ADD (.gpr 2#5) .sp 24#12 false
@[reducible] private def i7 (p : Preset) : Arm64.Instr :=
  .cbz .W64 true (.gpr 0#5) (match p with | .mainnet => 0x58#64 | .minimal => 0x48#64)

-- Mainnet offset loads (words0 8..15)
@[reducible] private def iLdrX9Sp  : Arm64.Instr := .ldr .W64 .X64 false (.gpr 9#5) (.Offset .sp 32#64)
@[reducible] private def iLdrX10Sp : Arm64.Instr := .ldr .W64 .X64 false (.gpr 10#5) (.Offset .sp 16#64)
@[reducible] private def imMovzB   : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 16#5) 0xc4f8#16 0
@[reducible] private def imMovk29  : Arm64.Instr := .moveWide .W64 .MOVK (.gpr 16#5) 0x0029#16 16
@[reducible] private def imLdrB    : Arm64.Instr := .ldr .W64 .X64 false (.gpr 11#5) (.RegOffset (.gpr 9#5) (.gpr 16#5) .UXTX 0)
@[reducible] private def imMovzCnt : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 16#5) 0xc500#16 0
@[reducible] private def imLdrCnt  : Arm64.Instr := .ldr .W64 .X64 false (.gpr 12#5) (.RegOffset (.gpr 9#5) (.gpr 16#5) .UXTX 0)

-- Minimal offset loads (words1 10..11)
@[reducible] private def inLdrB    : Arm64.Instr := .ldr .W64 .X64 false (.gpr 11#5) (.Offset (.gpr 9#5) 0x2978#64)
@[reducible] private def inLdrCnt  : Arm64.Instr := .ldr .W64 .X64 false (.gpr 12#5) (.Offset (.gpr 9#5) 0x2980#64)

-- Shared tail (mainnet 16..26, minimal 12..22)
@[reducible] private def itAddBase : Arm64.Instr := .addSubShift .W64 .ADD (.gpr 11#5) (.gpr 9#5) (.gpr 11#5) .LSL 0
@[reducible] private def itMov60   : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 12#5) 0x0060#16 0
@[reducible] private def itMadd    : Arm64.Instr := .dataProc3 .W64 .MADD (.gpr 11#5) (.gpr 10#5) (.gpr 12#5) (.gpr 11#5)
@[reducible] private def itLdrBal  : Arm64.Instr := .ldr .W64 .X64 false (.gpr 11#5) (.Offset (.gpr 11#5) 0x48#64)
@[reducible] private def itLdrPend : Arm64.Instr := .ldr .W64 .X64 false (.gpr 12#5) (.Offset .sp 24#64)
@[reducible] private def itSubs    : Arm64.Instr := .addSubShift .W64 .SUBS (.gpr 11#5) (.gpr 11#5) (.gpr 12#5) .LSL 0
@[reducible] private def itCsel    : Arm64.Instr := .condSelect .W64 .CSEL (.gpr 11#5) (.gpr 11#5) .xzr .CS
@[reducible] private def itMovLo   : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 12#5) 0xca00#16 0
@[reducible] private def itMovHi   : Arm64.Instr := .moveWide .W64 .MOVK (.gpr 12#5) 0x3b9a#16 16
@[reducible] private def itUdiv    : Arm64.Instr := .dataProc2 .W64 .UDIV (.gpr 1#5) (.gpr 11#5) (.gpr 12#5)
@[reducible] private def itLdrOut : Arm64.Instr := .ldr .W64 .X64 false (.gpr 9#5) (.Offset .sp 40#64)
@[reducible] private def itWriteOut : Arm64.Instr := .str .X64 (.gpr 1#5) (.Offset (.gpr 9#5) 0#64)
@[reducible] private def itMov0    : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 0#5) 0#16 0

-- Shared epilogue (mainnet 27..28, minimal 23..24)
@[reducible] private def irLdp     : Arm64.Instr := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp 48#64)
@[reducible] private def irRet     : Arm64.Instr := .ret (.gpr 30#5)

private theorem dec0 (p : Preset) : Arm64.decode ((presetWords p)[0]'(by cases p <;> decide)) = some i0 := by
  cases p <;> decide +revert
private theorem dec1 (p : Preset) : Arm64.decode ((presetWords p)[1]'(by cases p <;> decide)) = some i1 := by
  cases p <;> decide +revert
private theorem dec2 (p : Preset) : Arm64.decode ((presetWords p)[2]'(by cases p <;> decide)) = some i2 := by
  cases p <;> decide +revert
private theorem decSaveOut (p : Preset) :
    Arm64.decode ((presetWords p)[3]'(by cases p <;> decide)) = some iSaveOut := by
  cases p <;> decide +revert
private theorem decReadIndex (p : Preset) :
    Arm64.decode ((presetWords p)[4]'(by cases p <;> decide)) = some iReadIndex := by
  cases p <;> decide +revert

private theorem dec3 (p : Preset) : Arm64.decode ((presetWords p)[5]'(by cases p <;> decide)) = some i3 := by
  cases p <;> decide +revert
private theorem dec4 (p : Preset) : Arm64.decode ((presetWords p)[6]'(by cases p <;> decide)) = some i4 := by
  cases p <;> decide +revert
private theorem dec5 (p : Preset) : Arm64.decode ((presetWords p)[7]'(by cases p <;> decide)) = some i5 := by
  cases p <;> decide +revert
private theorem dec7 (p : Preset) : Arm64.decode ((presetWords p)[9]'(by cases p <;> decide)) = some (i7 p) := by
  cases p <;> decide +revert
private theorem dec8 (p : Preset) : Arm64.decode ((presetWords p)[10]'(by cases p <;> decide)) = some iLdrX9Sp := by
  cases p <;> decide +revert
private theorem dec9 (p : Preset) : Arm64.decode ((presetWords p)[11]'(by cases p <;> decide)) = some iLdrX10Sp := by
  cases p <;> decide +revert

private theorem dec_m10 : Arm64.decode words0[12] = some imMovzB   := by decide
private theorem dec_m11 : Arm64.decode words0[13] = some imMovk29  := by decide
private theorem dec_m12 : Arm64.decode words0[14] = some imLdrB    := by decide
private theorem dec_m13 : Arm64.decode words0[15] = some imMovzCnt := by decide
private theorem dec_m14 : Arm64.decode words0[16] = some imMovk29  := by decide
private theorem dec_m15 : Arm64.decode words0[17] = some imLdrCnt  := by decide

private theorem dec_n10 : Arm64.decode words1[12] = some inLdrB    := by decide
private theorem dec_n11 : Arm64.decode words1[13] = some inLdrCnt  := by decide

private def tailBase : Preset → Nat
  | .mainnet => 18
  | .minimal => 14

private def retBase : Preset → Nat
  | .mainnet => 31
  | .minimal => 27

private def tailInstr : Nat → Arm64.Instr
  | 0  => itAddBase
  | 1  => itMov60
  | 2  => itMadd
  | 3  => itLdrBal
  | 4  => itLdrPend
  | 5  => itSubs
  | 6  => itCsel
  | 7  => itMovLo
  | 8  => itMovHi
  | 9  => itUdiv
  | 10 => itLdrOut
  | 11 => itWriteOut
  | _  => itMov0

private def retInstr : Nat → Arm64.Instr
  | 0 => irLdp
  | _ => irRet

private theorem dec_tail (p : Preset) (j : Nat) (hj : j < 13) :
    Arm64.decode ((presetWords p)[tailBase p + j]'(by
      cases p <;> simp only [presetWords, tailBase, words0_size, words1_size] <;> omega)) =
      some (tailInstr j) := by
  have h : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    cases p <;> decide +revert

private theorem dec_ret (p : Preset) (j : Nat) (hj : j < 2) :
    Arm64.decode ((presetWords p)[retBase p + j]'(by
      cases p <;> simp only [presetWords, retBase, words0_size, words1_size] <;> omega)) =
      some (retInstr j) := by
  have h : j = 0 ∨ j = 1 := by omega
  rcases h with rfl | rfl <;> cases p <;> decide +revert

/-! ### Bitvector, Memory, Decode & Composition Helpers -/

private theorem bv64_sub48_add8 (sp : BitVec 64) : sp - 48#64 + 8#64 = sp - 40#64 := by bv_omega
private theorem bv64_sub48_add16 (sp : BitVec 64) : sp - 48#64 + 16#64 = sp - 32#64 := by bv_omega
private theorem bv64_sub48_add24 (sp : BitVec 64) : sp - 48#64 + 24#64 = sp - 24#64 := by bv_omega
private theorem bv64_sub48_add32 (sp : BitVec 64) : sp - 48#64 + 32#64 = sp - 16#64 := by bv_omega
private theorem bv64_sub48_add40 (sp : BitVec 64) : sp - 48#64 + 40#64 = sp - 8#64 := by bv_omega
private theorem bv64_sub48_add48 (sp : BitVec 64) : sp - 48#64 + 48#64 = sp := by bv_omega
private theorem bv64_sub48_toNat (sp : BitVec 64) (h : 48 ≤ sp.toNat) :
    (sp - 48#64).toNat = sp.toNat - 48 := by bv_omega
private theorem bv64_sub_toNat (sp : BitVec 64) (n : Nat) (hn : n ≤ 48) (h : 48 ≤ sp.toNat) :
    (sp - BitVec.ofNat 64 n).toNat = sp.toNat - n := by bv_omega
private theorem addr_sub32_eq (sp : BitVec 64) (h48 : 48 ≤ sp.toNat) :
    addr (sp.toNat - 32) = sp - 32#64 := by
  unfold addr; apply BitVec.eq_of_toNat_eq; have := sp.isLt
  rw [BitVec.toNat_ofNat, BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
private theorem addr_sub24_eq (sp : BitVec 64) (h48 : 48 ≤ sp.toNat) :
    addr (sp.toNat - 24) = sp - 24#64 := by
  unfold addr; apply BitVec.eq_of_toNat_eq; have := sp.isLt
  rw [BitVec.toNat_ofNat, BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega

private theorem bv64_sub48_aligned (sp : BitVec 64) (h48 : 48 ≤ sp.toNat) (hal : sp.toNat % 16 = 0) :
    ((sp - 48#64) &&& 15#64 == 0#64) = true := by
  apply beq_iff_eq.mpr; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (15#64 : BitVec 64).toNat = 2 ^ 4 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, bv64_sub48_toNat sp h48]
  change (sp.toNat - 48) % 16 = 0
  omega

private theorem bv64_add_add (base a b c : BitVec 64) (h : a + b = c) :
    base + a + b = base + c := by
  rw [BitVec.add_assoc, h]

private theorem pc_step (base : BitVec 64) (k : Nat) :
    base + BitVec.ofNat 64 (4 * k) + 4#64 = base + BitVec.ofNat 64 (4 * (k + 1)) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 1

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
  have h11 := blWord_mask_ne imm 0xffe0001f#32 0xd4000001#32 (by decide)
  have h12 := blWord_mask_ne imm 0xffe0001f#32 0xd4200000#32 (by decide)
  have h13 := blWord_mask_ne imm 0xfffff01f#32 0xd503201f#32 (by decide)
  have h14 : (blWord imm &&& 0xffff0000#32 == 0#32 && blWord imm != 0#32) = false := by
    rw [blWord_mask_ne imm 0xffff0000#32 0#32 (by decide), Bool.false_and]
  have h15 := blWord_mask_ne imm 0xffffffe0#32 0xd50b7420#32 (by decide)
  have h16 := blWord_mask_ne imm 0x1f000000#32 0x10000000#32 (by decide)
  have h17 := blWord_mask_ne imm 0x1f800000#32 0x11000000#32 (by decide)
  have hnop : (blWord imm == 0xd503201f#32) = false := by
    apply Bool.eq_false_iff.mpr; intro heq
    have h := blWord_mask_ne imm 0xffffffff#32 0xd503201f#32 (by decide)
    rw [beq_iff_eq.mp heq] at h
    exact Bool.false_ne_true (((by decide : (0xd503201f#32 &&& 0xffffffff#32 == 0xd503201f#32) = true).symm.trans h).symm)
  have hm1 := blWord_mask_ne imm 0x1f800000#32 0x12000000#32 (by decide)
  have hm2 := blWord_mask_ne imm 0x1f800000#32 0x12800000#32 (by decide)
  have hm3 := blWord_mask_ne imm 0x1f800000#32 0x13000000#32 (by decide)
  have hm4 := blWord_mask_ne imm 0x7f800000#32 0x13800000#32 (by decide)
  unfold decode
  simp only [htop, h11, h12, h13, h14, h15, h16, h17, hnop, hm1, hm2, hm3, hm4,
    Bool.false_eq_true, ↓reduceIte, hget31, hextr]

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
    rw [depthAfter_ret (0 + k) hisret, heval]
    simpa [Nat.zero_add] using hafter
  | d, s, t, _, k, hk, .step hrun hfetch hinner hrest, hafter => by
    have hfetch2 := (fetchMem_ofWords_eq base1 base2 w1 w2 s.mem s.pc).symm.trans hfetch
    have heval : ∀ instr, (Arm64.Program.ofWords base2 w2).evalInst instr s =
        (Arm64.Program.ofWords base1 w1).evalInst instr s := fun _ => rfl
    have hdep : ∀ (instr : Arm64.Instr), ¬(isReturn instr = true ∧ d = 0) →
        depthAfter instr (d + k) = depthAfter instr d + k := by
      intro instr hi
      unfold depthAfter
      by_cases hc : isCall instr = true
      · simp [hc]; omega
      · by_cases hr : isReturn instr = true
        · simp [hc, hr]
          have hd : 1 ≤ d := by
            rcases Nat.eq_zero_or_pos d with rfl | hd
            · exact absurd ⟨hr, rfl⟩ hi
            · exact hd
          omega
        · simp [hc, hr]
    refine .step hrun hfetch2 (fun ⟨_, h0⟩ => by omega) ?_
    rw [hdep _ hinner, heval]
    exact dwalk_compose_call hk hrest hafter

private theorem linkedArr_size (p : Preset) (base cBase : BitVec 64) :
    (linkedArr p base cBase).size = (presetWords p).size := by
  simp [linkedArr]

private theorem linkedArr_get_ne {p : Preset} {base cBase : BitVec 64} {k : Nat}
    (hk : k < (presetWords p).size) (hne : k ≠ 8) :
    (linkedArr p base cBase)[k]'(by rw [linkedArr_size]; exact hk) = (presetWords p)[k]'hk := by
  simp only [linkedArr]
  exact Array.getElem_set_ne (h' := by cases p <;> decide) (pj := hk) (h := hne.symm)

private theorem linkedArr_get_8 (p : Preset) (base cBase : BitVec 64) :
    (linkedArr p base cBase)[8]'(by rw [linkedArr_size]; cases p <;> decide) =
      blWord (callImm (base + 32#64) cBase) := by
  dsimp only [linkedArr]
  exact Array.getElem_set_self (by cases p <;> decide)

private theorem fetch_caller_ne {p : Preset} {base cBase : BitVec 64} {m : Arm64.Memory}
    (hload : (Arm64.Program.ofWords base (linkedWords p base cBase)).CodeLoaded m)
    {k : Nat} (hk : k < (presetWords p).size) (hne : k ≠ 8)
    {inst : Arm64.Instr} (hdec : Arm64.decode ((presetWords p)[k]'hk) = some inst) :
    (Arm64.Program.ofWords base (linkedWords p base cBase)).fetchMem m (base + BitVec.ofNat 64 (4 * k)) =
      some inst := by
  have hk' : k < (linkedArr p base cBase).size := by rw [linkedArr_size]; exact hk
  have h := fetch_word_at base (linkedArr p base cBase) m hload ⟨k, hk'⟩
  change (Arm64.Program.ofWords base (linkedWords p base cBase)).fetchMem m (base + BitVec.ofNat 64 (4 * k)) =
    Arm64.decode ((linkedArr p base cBase)[k]'hk') at h
  rw [h, linkedArr_get_ne hk hne, hdec]

private theorem fetch_caller_bl {p : Preset} {base cBase : BitVec 64} {m : Arm64.Memory}
    (hload : (Arm64.Program.ofWords base (linkedWords p base cBase)).CodeLoaded m) :
    (Arm64.Program.ofWords base (linkedWords p base cBase)).fetchMem m (base + 32#64) =
      some (.bl ((callImm (base + 32#64) cBase).signExtend 64 <<< 2)) := by
  have hk' : 8 < (linkedArr p base cBase).size := by rw [linkedArr_size]; cases p <;> decide
  have h := fetch_word_at base (linkedArr p base cBase) m hload ⟨8, hk'⟩
  change (Arm64.Program.ofWords base (linkedWords p base cBase)).fetchMem m (base + 32#64) =
    Arm64.decode ((linkedArr p base cBase)[8]'hk') at h
  rw [h, linkedArr_get_8, decode_blWord]

private theorem dwalk_step_nc_eq {prog : Arm64.Program} {mkEv : Arm64.Instr → Arm64.State → Event}
    {s s' f : Arm64.State} {i : Arm64.Instr} {evs : List Event}
    (hrun : s.status = .Running) (hf : prog.fetchMem s.mem s.pc = some i)
    (hnc : isCall i = false) (hnr : isReturn i = false)
    (hs' : s' = prog.evalInst i s)
    (rest : DWalk prog mkEv 0 s' f evs) :
    DWalk prog mkEv 0 s f (mkEv i s :: evs) := by
  have hd : depthAfter i 0 = 0 := by simp [depthAfter, hnc, hnr]
  exact .step hrun hf (fun h => by simp [hnr] at h) (by rw [hd, ← hs']; exact rest)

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

private theorem pack_extractLsb8 (v : BitVec 64) :
    v.extractLsb' 56 8 ++ v.extractLsb' 48 8 ++ v.extractLsb' 40 8 ++ v.extractLsb' 32 8 ++
    v.extractLsb' 24 8 ++ v.extractLsb' 16 8 ++ v.extractLsb' 8 8 ++ v.extractLsb' 0 8 = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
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
  have hne : ∀ k < 8, k ≠ j → a + BitVec.ofNat 64 j ≠ a + BitVec.ofNat 64 k := by
    intro k hk hkj heq; apply hkj; bv_omega
  simp only [Arm64.Memory.write64]
  have h07 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases h07 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [read8_write8_ne _ _ (hne 7 (by omega) (by omega)),
        read8_write8_ne _ _ (hne 6 (by omega) (by omega)),
        read8_write8_ne _ _ (hne 5 (by omega) (by omega)),
        read8_write8_ne _ _ (hne 4 (by omega) (by omega)),
        read8_write8_ne _ _ (hne 3 (by omega) (by omega)),
        read8_write8_ne _ _ (hne 2 (by omega) (by omega)),
        read8_write8_ne _ _ (hne 1 (by omega) (by omega)), BitVec.add_zero, read8_write8_eq]
  · rw [read8_write8_ne _ _ (hne 7 (by omega) (by omega)),
        read8_write8_ne _ _ (hne 6 (by omega) (by omega)),
        read8_write8_ne _ _ (hne 5 (by omega) (by omega)),
        read8_write8_ne _ _ (hne 4 (by omega) (by omega)),
        read8_write8_ne _ _ (hne 3 (by omega) (by omega)),
        read8_write8_ne _ _ (hne 2 (by omega) (by omega)), read8_write8_eq]
  · rw [read8_write8_ne _ _ (hne 7 (by omega) (by omega)),
        read8_write8_ne _ _ (hne 6 (by omega) (by omega)),
        read8_write8_ne _ _ (hne 5 (by omega) (by omega)),
        read8_write8_ne _ _ (hne 4 (by omega) (by omega)),
        read8_write8_ne _ _ (hne 3 (by omega) (by omega)), read8_write8_eq]
  · rw [read8_write8_ne _ _ (hne 7 (by omega) (by omega)),
        read8_write8_ne _ _ (hne 6 (by omega) (by omega)),
        read8_write8_ne _ _ (hne 5 (by omega) (by omega)),
        read8_write8_ne _ _ (hne 4 (by omega) (by omega)), read8_write8_eq]
  · rw [read8_write8_ne _ _ (hne 7 (by omega) (by omega)),
        read8_write8_ne _ _ (hne 6 (by omega) (by omega)),
        read8_write8_ne _ _ (hne 5 (by omega) (by omega)), read8_write8_eq]
  · rw [read8_write8_ne _ _ (hne 7 (by omega) (by omega)),
        read8_write8_ne _ _ (hne 6 (by omega) (by omega)), read8_write8_eq]
  · rw [read8_write8_ne _ _ (hne 7 (by omega) (by omega)), read8_write8_eq]
  · rw [read8_write8_eq]

private theorem read64_write64 (m : Arm64.Memory) (a v : BitVec 64) :
    (m.write64 a v).read64 a = v := by
  unfold Arm64.Memory.read64
  have h0 : (m.write64 a v).read8 (a + 0#64) = v.extractLsb' 0 8 := by simpa using read8_write64_byte_bv m a v 0 (by omega)
  rw [h0, read8_write64_byte_bv m a v 1 (by omega), read8_write64_byte_bv m a v 2 (by omega),
      read8_write64_byte_bv m a v 3 (by omega), read8_write64_byte_bv m a v 4 (by omega),
      read8_write64_byte_bv m a v 5 (by omega), read8_write64_byte_bv m a v 6 (by omega),
      read8_write64_byte_bv m a v 7 (by omega)]
  exact pack_extractLsb8 v

private theorem read64_write64_disjoint (m : Arm64.Memory) (a b v : BitVec 64)
    (hdisj : ∀ j < 8, ∀ k < 8, a + BitVec.ofNat 64 j ≠ b + BitVec.ofNat 64 k) :
    (m.write64 b v).read64 a = m.read64 a := by
  have h8 : ∀ j < 8, (m.write64 b v).read8 (a + BitVec.ofNat 64 j) = m.read8 (a + BitVec.ofNat 64 j) := by
    intro j hj
    simp only [Arm64.Memory.write64]
    rw [read8_write8_ne _ _ (hdisj j hj 7 (by omega)),
        read8_write8_ne _ _ (hdisj j hj 6 (by omega)),
        read8_write8_ne _ _ (hdisj j hj 5 (by omega)),
        read8_write8_ne _ _ (hdisj j hj 4 (by omega)),
        read8_write8_ne _ _ (hdisj j hj 3 (by omega)),
        read8_write8_ne _ _ (hdisj j hj 2 (by omega)),
        read8_write8_ne _ _ (hdisj j hj 1 (by omega)),
        read8_write8_ne _ _ (by simpa using hdisj j hj 0 (by omega))]
  unfold Arm64.Memory.read64
  have h0 : (m.write64 b v).read8 (a + 0#64) = m.read8 (a + 0#64) := by simpa using h8 0 (by omega)
  rw [h0, h8 1 (by omega), h8 2 (by omega), h8 3 (by omega),
      h8 4 (by omega), h8 5 (by omega), h8 6 (by omega), h8 7 (by omega)]

private theorem bv64_sub_slot_disj (sp : BitVec 64) (h48 : 48 ≤ sp.toNat) (d1 d2 : Nat)
    (hd1 : d1 ≤ 48) (hd2 : d2 ≤ 48) (h8_1 : 8 ≤ d1) (h8_2 : 8 ≤ d2)
    (hdiff : d1 + 8 ≤ d2 ∨ d2 + 8 ≤ d1) :
    ∀ j < 8, ∀ k < 8, (sp - BitVec.ofNat 64 d1) + BitVec.ofNat 64 j ≠
      (sp - BitVec.ofNat 64 d2) + BitVec.ofNat 64 k := by
  intro j hj k hk heq
  have ht := congrArg BitVec.toNat heq
  have hs1 := bv64_sub_toNat sp d1 hd1 h48
  have hs2 := bv64_sub_toNat sp d2 hd2 h48
  have ha1 : ((sp - BitVec.ofNat 64 d1) + BitVec.ofNat 64 j).toNat = sp.toNat - d1 + j := by
    rw [BitVec.toNat_add, hs1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by have := sp.isLt; omega)]
  have ha2 : ((sp - BitVec.ofNat 64 d2) + BitVec.ofNat 64 k).toNat = sp.toNat - d2 + k := by
    rw [BitVec.toNat_add, hs2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by have := sp.isLt; omega)]
  rw [ha1, ha2] at ht
  omega

private theorem canRead8_of_within (m : Arm64.Memory) (base len : Nat)
    (hread : ∀ p, Within base len p → m.canRead p 1 = true)
    (a : Nat) (hfit : Fits a 8) (hw : ∀ j < 8, Within base len (addr (a + j))) :
    m.canRead (addr a) 8 = true :=
  canRead8_of_canRead1 m (addr a) fun j hj => by
    rw [addr_add_nat a j (by unfold Fits at hfit; omega)]
    exact hread _ (hw j hj)

private theorem canWrite8_of_within (m : Arm64.Memory) (base len : Nat)
    (hwrite : ∀ p, Within base len p → m.canRead p 1 = true ∧ m.canWrite p 1 = true)
    (a : Nat) (hfit : Fits a 8) (hw : ∀ j < 8, Within base len (addr (a + j))) :
    m.canWrite (addr a) 8 = true :=
  canWrite8_of_canWrite1 m (addr a) fun j hj => by
    rw [addr_add_nat a j (by unfold Fits at hfit; omega)]
    exact (hwrite _ (hw j hj)).2

private theorem canRead8_of_stack (m : Arm64.Memory) (sp0 : BitVec 64) (h48 : 48 ≤ sp0.toNat)
    (hst : ∀ p, sp0.toNat - 48 ≤ p.toNat ∧ p.toNat < sp0.toNat → m.canRead p 1 = true ∧ m.canWrite p 1 = true)
    (off : Nat) (hoff : off + 8 ≤ 48) :
    m.canRead (sp0 - 48#64 + BitVec.ofNat 64 off) 8 = true :=
  canRead8_of_canRead1 m (sp0 - 48#64 + BitVec.ofNat 64 off) fun j hj => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    apply (hst _ _).1
    have hsum : off + j < 48 := by omega
    rw [BitVec.toNat_add, bv64_sub48_toNat sp0 h48, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off + j < 2 ^ 64),
      Nat.mod_eq_of_lt (by have := sp0.isLt; omega)]
    omega

private theorem canWrite8_of_stack (m : Arm64.Memory) (sp0 : BitVec 64) (h48 : 48 ≤ sp0.toNat)
    (hst : ∀ p, sp0.toNat - 48 ≤ p.toNat ∧ p.toNat < sp0.toNat → m.canRead p 1 = true ∧ m.canWrite p 1 = true)
    (off : Nat) (hoff : off + 8 ≤ 48) :
    m.canWrite (sp0 - 48#64 + BitVec.ofNat 64 off) 8 = true :=
  canWrite8_of_canWrite1 m (sp0 - 48#64 + BitVec.ofNat 64 off) fun j hj => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    apply (hst _ _).2
    have hsum : off + j < 48 := by omega
    rw [BitVec.toNat_add, bv64_sub48_toNat sp0 h48, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off + j < 2 ^ 64),
      Nat.mod_eq_of_lt (by have := sp0.isLt; omega)]
    omega

private theorem read64_of_holdsU64 (mem : Arm64.Memory) (a v : Nat)
    (_hfit : Fits a 8) (hlt : v < 2 ^ 64) (hhold : HoldsU64 (fun p => mem.read8 p) a v) :
    mem.read64 (addr a) = BitVec.ofNat 64 v := by
  apply BitVec.eq_of_toNat_eq
  rw [read64_toNat_eq_u64At mem (fun p => mem.read8 p) (fun _ => rfl) a,
    hhold.2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

private theorem addWithCarry64_sub_sum (x y : BitVec 64) :
    ((1#65 + ((~~~y).setWidth 65 + x.setWidth 65))).toNat = 2 ^ 64 - y.toNat + x.toNat := by
  have hx := x.isLt; have hy := y.isLt
  have h1 : (1#65 : BitVec 65).toNat = 1 := rfl
  have hnot : (~~~y).toNat = 2 ^ 64 - 1 - y.toNat := BitVec.toNat_not
  have hny65 : ((~~~y).setWidth 65).toNat = 2 ^ 64 - 1 - y.toNat := by
    rw [BitVec.toNat_setWidth, hnot]; exact Nat.mod_eq_of_lt (by omega)
  have hx65 : (x.setWidth 65).toNat = x.toNat := by
    rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by omega)
  have hsum : ((~~~y).setWidth 65 + x.setWidth 65).toNat = 2 ^ 64 - 1 - y.toNat + x.toNat := by
    rw [BitVec.toNat_add, hny65, hx65]; exact Nat.mod_eq_of_lt (by omega)
  rw [BitVec.toNat_add, h1, hsum, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem addWithCarry64_sub_res (x y : BitVec 64) :
    (AddWithCarry64 x (~~~y) true).1 = x - y := by
  unfold AddWithCarry64; dsimp only
  apply BitVec.eq_of_toNat_eq
  change ((1#65 + ((~~~y).setWidth 65 + x.setWidth 65)).truncate 64).toNat = (x - y).toNat
  rw [BitVec.truncate, BitVec.toNat_setWidth, addWithCarry64_sub_sum x y, BitVec.toNat_sub]

private theorem addWithCarry64_sub_c (x y : BitVec 64) :
    (AddWithCarry64 x (~~~y) true).2.c = decide (y.toNat ≤ x.toNat) := by
  unfold AddWithCarry64; dsimp only
  change (1#65 + ((~~~y).setWidth 65 + x.setWidth 65)).msb = decide (y.toNat ≤ x.toNat)
  have hx := x.isLt; have hy := y.isLt
  rw [BitVec.msb_eq_decide, addWithCarry64_sub_sum x y]
  by_cases hle : y.toNat ≤ x.toNat <;> simp [hle] <;> omega

/-! ### Generic Instruction Step Lemmas -/

private theorem checkAddrSPAligned_sp_off (s : Arm64.State) (off : BitVec 64)
    (h : s.spAligned = true) : checkAddrSPAligned s (.Offset .sp off) = true := h

private theorem checkAddrSPAligned_sp_pre (s : Arm64.State) (off : BitVec 64)
    (h : s.spAligned = true) : checkAddrSPAligned s (.PreIndex .sp off) = true := h

private theorem checkAddrSPAligned_sp_post (s : Arm64.State) (off : BitVec 64)
    (h : s.spAligned = true) : checkAddrSPAligned s (.PostIndex .sp off) = true := h

private theorem step_stp_pre_sp {prog : Arm64.Program} {s s' : Arm64.State}
    {rt1 rt2 : BitVec 5} {off : BitVec 64}
    (hs' : s' = prog.evalInst (.stp .W64 (.gpr rt1) (.gpr rt2) (.PreIndex .sp off)) s)
    (hSp : s.spAligned = true)
    (hCw1 : s.mem.canWrite (s.sp + off) 8 = true)
    (hCw2 : s.mem.canWrite (s.sp + off + 8#64) 8 = true) :
    s'.status = s.status ∧
    s'.pc = s.pc + 4#64 ∧
    s'.sp = s.sp + off ∧
    s'.mem = (s.mem.write64 (s.sp + off) (s.readReg64 (.gpr rt1))).write64
      (s.sp + off + 8#64) (s.readReg64 (.gpr rt2)) ∧
    s'.pstate = s.pstate ∧
    (∀ j : BitVec 5, s'.readReg64 (.gpr j) = s.readReg64 (.gpr j)) := by
  subst hs'
  dsimp only [Arm64.Program.evalInst, execInstWithSvc, execStp]
  rw [checkAddrSPAligned_sp_pre s off hSp]
  dsimp only [evalAddrMode, State.readReg64, MemWidth.bytes]
  simp only [hCw1, hCw2, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩

private theorem step_ldp_post_sp {prog : Arm64.Program} {s s' : Arm64.State}
    {rt1 rt2 : BitVec 5} {off : BitVec 64}
    (hs' : s' = prog.evalInst (.ldp .W64 false (.gpr rt1) (.gpr rt2) (.PostIndex .sp off)) s)
    (hSp : s.spAligned = true)
    (hCr1 : s.mem.canRead s.sp 8 = true)
    (hCr2 : s.mem.canRead (s.sp + 8#64) 8 = true)
    (hne : rt1 ≠ rt2) :
    s'.status = s.status ∧
    s'.pc = s.pc + 4#64 ∧
    s'.sp = s.sp + off ∧
    s'.mem = s.mem ∧
    s'.pstate = s.pstate ∧
    (rt1 ≠ 31#5 → s'.readReg64 (.gpr rt1) = s.mem.read64 s.sp) ∧
    (rt2 ≠ 31#5 → s'.readReg64 (.gpr rt2) = s.mem.read64 (s.sp + 8#64)) ∧
    (∀ j : BitVec 5, j ≠ rt1 → j ≠ rt2 → s'.readReg64 (.gpr j) = s.readReg64 (.gpr j)) := by
  subst hs'
  dsimp only [Arm64.Program.evalInst, execInstWithSvc, execLdp]
  rw [checkAddrSPAligned_sp_post s off hSp]
  dsimp only [evalAddrMode, State.readReg64, MemWidth.bytes]
  simp only [hCr1, hCr2, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  refine ⟨rfl, rfl, rfl, rfl, rfl, fun h1 => ?_, fun h2 => ?_, fun j hj1 hj2 => ?_⟩
  · change (((s.writeReg64 .sp (s.sp + off)).writeReg64 (.gpr rt1) (s.mem.read64 s.sp)).writeReg64
      (.gpr rt2) (s.mem.read64 (s.sp + 8#64))).readReg64 (.gpr rt1) = s.mem.read64 s.sp
    rw [writeReg64_readReg64_diff _ _ _ _ hne]
    exact writeReg64_readReg64_same _ rt1 h1 _
  · change (((s.writeReg64 .sp (s.sp + off)).writeReg64 (.gpr rt1) (s.mem.read64 s.sp)).writeReg64
      (.gpr rt2) (s.mem.read64 (s.sp + 8#64))).readReg64 (.gpr rt2) = s.mem.read64 (s.sp + 8#64)
    exact writeReg64_readReg64_same _ rt2 h2 _
  · change (((s.writeReg64 .sp (s.sp + off)).writeReg64 (.gpr rt1) _).writeReg64
      (.gpr rt2) _).readReg64 (.gpr j) = s.readReg64 (.gpr j)
    rw [writeReg64_readReg64_diff _ _ _ _ hj2, writeReg64_readReg64_diff _ _ _ _ hj1]
    rfl

private theorem step_add_sp_gpr {prog : Arm64.Program} {s s' : Arm64.State}
    {rd : BitVec 5} {imm12 : BitVec 12}
    (hs' : s' = prog.evalInst (.addSubImm .W64 .ADD (.gpr rd) .sp imm12 false) s) :
    s'.status = s.status ∧
    s'.pc = s.pc + 4#64 ∧
    s'.sp = s.sp ∧
    s'.mem = s.mem ∧
    s'.pstate = s.pstate ∧
    (rd ≠ 31#5 → s'.readReg64 (.gpr rd) = s.sp + imm12.setWidth 64) ∧
    (∀ j : BitVec 5, j ≠ rd → s'.readReg64 (.gpr j) = s.readReg64 (.gpr j)) := by
  subst hs'
  have heq : prog.evalInst (.addSubImm .W64 .ADD (.gpr rd) .sp imm12 false) s =
      (s.writeReg64 (.gpr rd) (s.sp + imm12.setWidth 64)).advancePC := by
    simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execAddSubImm, evalAddSub,
      Bool.false_eq_true, ite_false, BitVec.zeroExtend, addWithCarry64_false_res,
      Arm64.State.readReg, Arm64.State.readReg64, Arm64.State.writeReg]
  rw [heq]
  refine ⟨rfl, rfl, rfl, rfl, rfl, fun hrd => ?_, fun j hj => writeReg64_readReg64_diff _ _ _ _ hj⟩
  exact writeReg64_readReg64_same _ _ hrd _

private theorem step_str_sp_off {prog : Arm64.Program} {s s' : Arm64.State}
    {rt : BitVec 5} {off : BitVec 64}
    (hs' : s' = prog.evalInst (.str .X64 (.gpr rt) (.Offset .sp off)) s)
    (hSp : s.spAligned = true)
    (hCw : s.mem.canWrite (s.sp + off) 8 = true) :
    s'.status = s.status ∧
    s'.pc = s.pc + 4#64 ∧
    s'.sp = s.sp ∧
    s'.mem = s.mem.write64 (s.sp + off) (s.readReg64 (.gpr rt)) ∧
    s'.pstate = s.pstate ∧
    (∀ j : BitVec 5, s'.readReg64 (.gpr j) = s.readReg64 (.gpr j)) := by
  subst hs'
  dsimp only [Arm64.Program.evalInst, execInstWithSvc, execStr]
  rw [checkAddrSPAligned_sp_off s off hSp]
  dsimp only [evalAddrMode, State.readReg64, MemWidth.bytes]
  simp only [hCw, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩

private theorem step_ldr_sp_off {prog : Arm64.Program} {s s' : Arm64.State}
    {rt : BitVec 5} {off : BitVec 64}
    (hs' : s' = prog.evalInst (.ldr .W64 .X64 false (.gpr rt) (.Offset .sp off)) s)
    (hSp : s.spAligned = true)
    (hCr : s.mem.canRead (s.sp + off) 8 = true) :
    s'.status = s.status ∧
    s'.pc = s.pc + 4#64 ∧
    s'.sp = s.sp ∧
    s'.mem = s.mem ∧
    s'.pstate = s.pstate ∧
    (rt ≠ 31#5 → s'.readReg64 (.gpr rt) = s.mem.read64 (s.sp + off)) ∧
    (∀ j : BitVec 5, j ≠ rt → s'.readReg64 (.gpr j) = s.readReg64 (.gpr j)) := by
  subst hs'
  dsimp only [Arm64.Program.evalInst, execInstWithSvc, execLdr]
  rw [checkAddrSPAligned_sp_off s off hSp]
  dsimp only [evalAddrMode, State.readReg64, MemWidth.bytes]
  simp only [hCr, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  refine ⟨rfl, rfl, rfl, rfl, rfl, fun hrt => ?_, fun j hj => writeReg64_readReg64_diff _ _ _ _ hj⟩
  change (s.writeReg64 (.gpr rt) (s.mem.readSized .X64 false (s.sp + off))).readReg64 (.gpr rt) = s.mem.read64 (s.sp + off)
  exact writeReg64_readReg64_same _ rt hrt _

private theorem step_bl {prog : Arm64.Program} {s s' : Arm64.State} {off : BitVec 64}
    (hs' : s' = prog.evalInst (.bl off) s) :
    s'.status = s.status ∧
    s'.pc = s.pc + off ∧
    s'.sp = s.sp ∧
    s'.mem = s.mem ∧
    s'.pstate = s.pstate ∧
    s'.readReg64 (.gpr 30#5) = s.pc + 4#64 ∧
    (∀ j : BitVec 5, j ≠ 30#5 → s'.readReg64 (.gpr j) = s.readReg64 (.gpr j)) := by
  subst hs'
  dsimp only [Arm64.Program.evalInst, execInstWithSvc]
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, fun j hj => writeReg64_readReg64_diff _ _ _ _ hj⟩
  exact writeReg64_readReg64_same _ 30#5 (by decide) _

private theorem step_cbnz (prog : Arm64.Program) (rt : BitVec 5) (off : BitVec 64) (s : Arm64.State) :
    let s' := prog.evalInst (.cbz .W64 true (.gpr rt) off) s
    s'.pc = (if (s.readReg64 (.gpr rt) == 0#64) = false then s.pc + off else s.pc + 4#64) ∧
    s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧ s'.pstate = s.pstate ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  by_cases hnz : (s.readReg64 (.gpr rt) == 0#64) = false
  · have heq : prog.evalInst (.cbz .W64 true (.gpr rt) off) s = s.setPC (s.pc + off) := by
      simp [Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.State.readReg, hnz]
    rw [heq]; simp only [hnz]
    exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
  · have hz : (s.readReg64 (.gpr rt) == 0#64) = true := by
      cases hc : s.readReg64 (.gpr rt) == 0#64 <;> simp_all
    have heq : prog.evalInst (.cbz .W64 true (.gpr rt) off) s = s.advancePC := by
      simp [Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.State.readReg, hz]
    rw [heq]; simp only [hnz]
    exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩

private theorem step_movz (prog : Arm64.Program) (s : Arm64.State)
    (rd : BitVec 5) (hrd : rd ≠ 31#5) (imm : BitVec 16) :
    let s' := prog.evalInst (.moveWide .W64 .MOVZ (.gpr rd) imm 0) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate = s.pstate ∧ s'.readReg64 (.gpr rd) = imm.setWidth 64 ∧
    (∀ k : BitVec 5, k ≠ rd → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have heq : prog.evalInst (.moveWide .W64 .MOVZ (.gpr rd) imm 0) s =
      (s.writeReg64 (.gpr rd) (imm.setWidth 64)).advancePC := by
    simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execMoveWide,
      Arm64.State.writeReg, BitVec.shiftLeft_zero]
  rw [heq]
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ hrd _

private theorem step_movk16 (prog : Arm64.Program) (s : Arm64.State)
    (rd : BitVec 5) (hrd : rd ≠ 31#5) (imm : BitVec 16) :
    let s' := prog.evalInst (.moveWide .W64 .MOVK (.gpr rd) imm 16) s
    let oldVal := s.readReg64 (.gpr rd)
    let newVal := (oldVal &&& ~~~(0xffff#64 <<< 16)) ||| ((imm.setWidth 64) <<< 16)
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate = s.pstate ∧ s'.readReg64 (.gpr rd) = newVal ∧
    (∀ k : BitVec 5, k ≠ rd → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have heq : prog.evalInst (.moveWide .W64 .MOVK (.gpr rd) imm 16) s =
      (s.writeReg64 (.gpr rd)
        ((s.readReg64 (.gpr rd) &&& ~~~(0xffff#64 <<< 16)) ||| ((imm.setWidth 64) <<< 16))).advancePC := by
    simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execMoveWide,
      Arm64.State.writeReg, Arm64.State.readReg]
  rw [heq]
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ hrd _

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
  simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execLdr, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, hmode, MemWidth.bytes, Arm64.Memory.readSized,
    hcan, Bool.not_true, Bool.false_eq_true, ite_false, Arm64.State.writeReg, Arm64.State.advancePC]
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ hrt _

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
  simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execLdr, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, hmode, MemWidth.bytes, Arm64.Memory.readSized,
    hcan, Bool.not_true, Bool.false_eq_true, ite_false, Arm64.State.writeReg, Arm64.State.advancePC]
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ hrt _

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

private theorem step_madd (prog : Arm64.Program) (s : Arm64.State)
    (rd rn rm ra : BitVec 5) (hrd : rd ≠ 31#5) :
    let s' := prog.evalInst (.dataProc3 .W64 .MADD (.gpr rd) (.gpr rn) (.gpr rm) (.gpr ra)) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate = s.pstate ∧
    s'.readReg64 (.gpr rd) = s.readReg64 (.gpr ra) + s.readReg64 (.gpr rn) * s.readReg64 (.gpr rm) ∧
    (∀ k : BitVec 5, k ≠ rd → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have heval : prog.evalInst (.dataProc3 .W64 .MADD (.gpr rd) (.gpr rn) (.gpr rm) (.gpr ra)) s =
      (s.writeReg64 (.gpr rd)
        (s.readReg64 (.gpr ra) + s.readReg64 (.gpr rn) * s.readReg64 (.gpr rm))).advancePC := by
    unfold Arm64.Program.evalInst Arm64.execInstWithSvc Arm64.execDataProc3
    simp [Arm64.State.writeReg]
  rw [heval]
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ hrd _

private theorem step_subs_reg (prog : Arm64.Program) (s : Arm64.State)
    (rd : BitVec 5) (hrd : rd ≠ 31#5) (rn rm : BitVec 5) :
    let s' := prog.evalInst (.addSubShift .W64 .SUBS (.gpr rd) (.gpr rn) (.gpr rm) .LSL 0) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr rd) = s.readReg64 (.gpr rn) - s.readReg64 (.gpr rm) ∧
    s'.pstate.c = decide ((s.readReg64 (.gpr rm)).toNat ≤ (s.readReg64 (.gpr rn)).toNat) ∧
    (∀ k : BitVec 5, k ≠ rd → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have heq : prog.evalInst (.addSubShift .W64 .SUBS (.gpr rd) (.gpr rn) (.gpr rm) .LSL 0) s =
      ((s.writeReg64 (.gpr rd) (s.readReg64 (.gpr rn) - s.readReg64 (.gpr rm))).setPState
        (AddWithCarry64 (s.readReg64 (.gpr rn)) (~~~(s.readReg64 (.gpr rm))) true).2).advancePC := by
    simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execAddSubShift, evalAddSub,
      shiftVal, shift64, Nat.zero_mod, BitVec.shiftLeft_zero, ite_true,
      addWithCarry64_sub_res, Arm64.State.readReg, Arm64.State.writeReg]
  rw [heq]
  refine ⟨rfl, rfl, rfl, rfl, ?_, addWithCarry64_sub_c _ _, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ hrd _

private theorem step_csel_hs_xzr_x11 (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst itCsel s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr 11#5) = (if s.pstate.c then s.readReg64 (.gpr 11#5) else 0#64) ∧
    (∀ k : BitVec 5, k ≠ 11#5 → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have heval : prog.evalInst itCsel s =
      (s.writeReg64 (.gpr 11#5) (if s.pstate.c then s.readReg64 (.gpr 11#5) else 0#64)).advancePC := by
    unfold Arm64.Program.evalInst Arm64.execInstWithSvc itCsel Arm64.execCondSelect
    simp [ConditionHolds, Arm64.State.writeReg, Arm64.State.readReg]
    by_cases hc : s.pstate.c = true <;> simp [hc, Arm64.State.readReg64]
  rw [heval]
  refine ⟨rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ (by decide) _

private theorem step_udiv (prog : Arm64.Program) (rd rn rm : BitVec 5)
    (s : Arm64.State) (hrd : rd ≠ 31#5) (hne : s.readReg64 (.gpr rm) ≠ 0#64) :
    let s' := prog.evalInst (.dataProc2 .W64 .UDIV (.gpr rd) (.gpr rn) (.gpr rm)) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate = s.pstate ∧
    s'.readReg64 (.gpr rd) = BitVec.ofNat 64 ((s.readReg64 (.gpr rn)).toNat / (s.readReg64 (.gpr rm)).toNat) ∧
    (∀ k : BitVec 5, k ≠ rd → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have hb : (s.readReg64 (.gpr rm) == 0#64) = false := by simp [hne]
  have hdiv : s.readReg64 (.gpr rn) / s.readReg64 (.gpr rm) =
      BitVec.ofNat 64 ((s.readReg64 (.gpr rn)).toNat / (s.readReg64 (.gpr rm)).toNat) := by
    apply BitVec.eq_of_toNat_eq
    have hlt := (s.readReg64 (.gpr rn)).isLt
    have hle : (s.readReg64 (.gpr rn)).toNat / (s.readReg64 (.gpr rm)).toNat ≤ (s.readReg64 (.gpr rn)).toNat :=
      Nat.div_le_self _ _
    rw [BitVec.toNat_udiv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execDataProc2,
    Arm64.State.readReg, hb, Bool.false_eq_true, ↓reduceIte, hdiv,
    Arm64.State.writeReg, Arm64.State.advancePC]
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ hrd _

private theorem step_ret (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst irRet s
    s'.pc = s.readReg64 (.gpr 30#5) ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.State.setPC]
  refine ⟨trivial, trivial, trivial, trivial, fun _ => rfl⟩

/-! ### Callee Composition (`callee_trace_info`) -/

private abbrev CMemory := Lantern.Reference.Memory
private abbrev CArgs := Lantern.Reference.GetPendingBalanceToWithdrawForBuilder.Args

private abbrev cWords0 : Array (BitVec 32) :=
  Lantern.Models.ARM64.lantern_get_pending_balance_to_withdraw_for_builder.words0
private abbrev cWords1 : Array (BitVec 32) :=
  Lantern.Models.ARM64.lantern_get_pending_balance_to_withdraw_for_builder.words1

private theorem cWords0_size : cWords0.size = 37 := rfl
private theorem cWords1_size : cWords1.size = 32 := rfl

@[reducible] private def cLdrBIdx    : Arm64.Instr := .ldr .W64 .X64 false (.gpr 1#5) (.Offset (.gpr 1#5) 0#64)
@[reducible] private def cMovZeroAcc : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 3#5) 0#16 0
@[reducible] private def cAddWdrBase : Arm64.Instr := .addSubShift .W64 .ADD (.gpr 4#5) (.gpr 0#5) (.gpr 4#5) .LSL 0

@[reducible] private def cmMovzOff   : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 16#5) 0xd710#16 0
@[reducible] private def cmMovk29    : Arm64.Instr := .moveWide .W64 .MOVK (.gpr 16#5) 0x0029#16 16
@[reducible] private def cmLdrOff    : Arm64.Instr := .ldr .W64 .X64 false (.gpr 4#5) (.RegOffset (.gpr 0#5) (.gpr 16#5) .UXTX 0)
@[reducible] private def cmMovzCnt   : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 16#5) 0xd718#16 0
@[reducible] private def cmLdrCnt    : Arm64.Instr := .ldr .W64 .X64 false (.gpr 5#5) (.RegOffset (.gpr 0#5) (.gpr 16#5) .UXTX 0)

@[reducible] private def cnLdrOff    : Arm64.Instr := .ldr .W64 .X64 false (.gpr 4#5) (.Offset (.gpr 0#5) 0x2d18#64)
@[reducible] private def cnLdrCnt    : Arm64.Instr := .ldr .W64 .X64 false (.gpr 5#5) (.Offset (.gpr 0#5) 0x2d20#64)

@[reducible] private def cL1Cbz      : Arm64.Instr := .cbz .W64 false (.gpr 5#5) 0x28#64
@[reducible] private def cL1LdrIdx   : Arm64.Instr := .ldr .W64 .X64 false (.gpr 6#5) (.Offset (.gpr 4#5) 0x20#64)
@[reducible] private def cCmpIdx     : Arm64.Instr := .addSubShift .W64 .SUBS .xzr (.gpr 6#5) (.gpr 1#5) .LSL 0
@[reducible] private def cBneNext    : Arm64.Instr := .bCond .NE 0x10#64
@[reducible] private def cL1LdrAmt   : Arm64.Instr := .ldr .W64 .X64 false (.gpr 6#5) (.Offset (.gpr 4#5) 0x18#64)
@[reducible] private def cAddsAcc    : Arm64.Instr := .addSubShift .W64 .ADDS (.gpr 3#5) (.gpr 3#5) (.gpr 6#5) .LSL 0
@[reducible] private def cL1BhsOv (p : Preset) : Arm64.Instr :=
  .bCond .CS (match p with | .mainnet => 0x50#64 | .minimal => 0x4c#64)
@[reducible] private def cL1AddPtr   : Arm64.Instr := .addSubImm .W64 .ADD (.gpr 4#5) (.gpr 4#5) 0x028#12 false
@[reducible] private def cL1SubCnt   : Arm64.Instr := .addSubImm .W64 .SUB (.gpr 5#5) (.gpr 5#5) 0x001#12 false
@[reducible] private def cL1LoopB    : Arm64.Instr := .b 0xffffffffffffffdc#64

@[reducible] private def cmMovzPay   : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 16#5) 0xc910#16 0
@[reducible] private def cnMovzPay   : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 16#5) 0x2998#16 0
@[reducible] private def cAddPayBase : Arm64.Instr := .addSubShift .W64 .ADD (.gpr 4#5) (.gpr 0#5) (.gpr 16#5) .LSL 0
@[reducible] private def cMovPayCnt (p : Preset) : Arm64.Instr :=
  .moveWide .W64 .MOVZ (.gpr 5#5) (match p with | .mainnet => 0x0040#16 | .minimal => 0x0010#16) 0

@[reducible] private def cL2LdrIdx   : Arm64.Instr := .ldr .W64 .X64 false (.gpr 6#5) (.Offset (.gpr 4#5) 0x28#64)
@[reducible] private def cL2LdrAmt   : Arm64.Instr := .ldr .W64 .X64 false (.gpr 6#5) (.Offset (.gpr 4#5) 0x20#64)
@[reducible] private def cL2BhsOv    : Arm64.Instr := .bCond .CS 0x1c#64
@[reducible] private def cL2AddPtr   : Arm64.Instr := .addSubImm .W64 .ADD (.gpr 4#5) (.gpr 4#5) 0x038#12 false
@[reducible] private def cL2SubsCnt  : Arm64.Instr := .addSubImm .W64 .SUBS (.gpr 5#5) (.gpr 5#5) 0x001#12 false
@[reducible] private def cL2BneLoop  : Arm64.Instr := .bCond .NE 0xffffffffffffffe0#64

@[reducible] private def cStrOut     : Arm64.Instr := .str .X64 (.gpr 3#5) (.Offset (.gpr 2#5) 0#64)
@[reducible] private def cRetMov0    : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 0#5) 0#16 0
@[reducible] private def cRet        : Arm64.Instr := .ret (.gpr 30#5)
@[reducible] private def cRetMov4    : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 0#5) 4#16 0

private def cLoop1Base : Preset → Nat
  | .mainnet => 9
  | .minimal => 5

private def cMidBase : Preset → Nat
  | .mainnet => 19
  | .minimal => 15

private def cLoop2Base : Preset → Nat
  | .mainnet => 23
  | .minimal => 18

private def cTailOkBase : Preset → Nat
  | .mainnet => 32
  | .minimal => 27

private def cTailOvBase : Preset → Nat
  | .mainnet => 35
  | .minimal => 30

private def cLoop1Instr (p : Preset) : Nat → Arm64.Instr
  | 0 => cL1Cbz
  | 1 => cL1LdrIdx
  | 2 => cCmpIdx
  | 3 => cBneNext
  | 4 => cL1LdrAmt
  | 5 => cAddsAcc
  | 6 => cL1BhsOv p
  | 7 => cL1AddPtr
  | 8 => cL1SubCnt
  | _ => cL1LoopB

private def cLoop2Instr : Nat → Arm64.Instr
  | 0 => cL2LdrIdx
  | 1 => cCmpIdx
  | 2 => cBneNext
  | 3 => cL2LdrAmt
  | 4 => cAddsAcc
  | 5 => cL2BhsOv
  | 6 => cL2AddPtr
  | 7 => cL2SubsCnt
  | _ => cL2BneLoop

private def cTailOkInstr : Nat → Arm64.Instr
  | 0 => cStrOut
  | 1 => cRetMov0
  | _ => cRet

private def cTailOvInstr : Nat → Arm64.Instr
  | 0 => cRetMov4
  | _ => cRet

private theorem cDec_m0 : Arm64.decode cWords0[0] = some cLdrBIdx    := by decide
private theorem cDec_m1 : Arm64.decode cWords0[1] = some cMovZeroAcc := by decide
private theorem cDec_m2 : Arm64.decode cWords0[2] = some cmMovzOff   := by decide
private theorem cDec_m3 : Arm64.decode cWords0[3] = some cmMovk29    := by decide
private theorem cDec_m4 : Arm64.decode cWords0[4] = some cmLdrOff    := by decide
private theorem cDec_m5 : Arm64.decode cWords0[5] = some cmMovzCnt   := by decide
private theorem cDec_m6 : Arm64.decode cWords0[6] = some cmMovk29    := by decide
private theorem cDec_m7 : Arm64.decode cWords0[7] = some cmLdrCnt    := by decide
private theorem cDec_m8 : Arm64.decode cWords0[8] = some cAddWdrBase := by decide

private theorem cDec_n0 : Arm64.decode cWords1[0] = some cLdrBIdx    := by decide
private theorem cDec_n1 : Arm64.decode cWords1[1] = some cMovZeroAcc := by decide
private theorem cDec_n2 : Arm64.decode cWords1[2] = some cnLdrOff    := by decide
private theorem cDec_n3 : Arm64.decode cWords1[3] = some cnLdrCnt    := by decide
private theorem cDec_n4 : Arm64.decode cWords1[4] = some cAddWdrBase := by decide

private theorem cDec_mid_m0 : Arm64.decode cWords0[19] = some cmMovzPay := by decide
private theorem cDec_mid_m1 : Arm64.decode cWords0[20] = some cmMovk29 := by decide
private theorem cDec_mid_m2 : Arm64.decode cWords0[21] = some cAddPayBase := by decide
private theorem cDec_mid_m3 : Arm64.decode cWords0[22] = some (cMovPayCnt .mainnet) := by decide

private theorem cDec_mid_n0 : Arm64.decode cWords1[15] = some cnMovzPay := by decide
private theorem cDec_mid_n1 : Arm64.decode cWords1[16] = some cAddPayBase := by decide
private theorem cDec_mid_n2 : Arm64.decode cWords1[17] = some (cMovPayCnt .minimal) := by decide

private theorem cDec_loop1 (p : Preset) (j : Nat) (hj : j < 10) :
    Arm64.decode ((cPresetWords p)[cLoop1Base p + j]'(by
      cases p <;> simp only [cPresetWords,
        Lantern.Proofs.ARM64.lantern_get_pending_balance_to_withdraw_for_builder.presetWords,
        cLoop1Base, cWords0_size, cWords1_size] <;> omega)) =
      some (cLoop1Instr p j) := by
  have h : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    cases p <;> decide +revert

private theorem cDec_loop2 (p : Preset) (j : Nat) (hj : j < 9) :
    Arm64.decode ((cPresetWords p)[cLoop2Base p + j]'(by
      cases p <;> simp only [cPresetWords,
        Lantern.Proofs.ARM64.lantern_get_pending_balance_to_withdraw_for_builder.presetWords,
        cLoop2Base, cWords0_size, cWords1_size] <;> omega)) =
      some (cLoop2Instr j) := by
  have h : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    cases p <;> decide +revert

private theorem cDec_tail_ok (p : Preset) (j : Nat) (hj : j < 3) :
    Arm64.decode ((cPresetWords p)[cTailOkBase p + j]'(by
      cases p <;> simp only [cPresetWords,
        Lantern.Proofs.ARM64.lantern_get_pending_balance_to_withdraw_for_builder.presetWords,
        cTailOkBase, cWords0_size, cWords1_size] <;> omega)) =
      some (cTailOkInstr j) := by
  have h : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases h with rfl | rfl | rfl <;> cases p <;> decide +revert

private theorem cDec_tail_ov (p : Preset) (j : Nat) (hj : j < 2) :
    Arm64.decode ((cPresetWords p)[cTailOvBase p + j]'(by
      cases p <;> simp only [cPresetWords,
        Lantern.Proofs.ARM64.lantern_get_pending_balance_to_withdraw_for_builder.presetWords,
        cTailOvBase, cWords0_size, cWords1_size] <;> omega)) =
      some (cTailOvInstr j) := by
  have h : j = 0 ∨ j = 1 := by omega
  rcases h with rfl | rfl <;> cases p <;> decide +revert

private theorem cFetch_at {base : BitVec 64} {p : Preset} {m : Arm64.Memory}
    (hload : (Arm64.Program.ofWords base (cPresetWords p).toList).CodeLoaded m)
    (k : Nat) (hk : k < (cPresetWords p).size) :
    (Arm64.Program.ofWords base (cPresetWords p).toList).fetchMem m (base + BitVec.ofNat 64 (4 * k)) =
      Arm64.decode ((cPresetWords p)[k]'hk) :=
  fetch_word_at base (cPresetWords p) m hload ⟨k, hk⟩

private theorem cFetch_loop1 {base : BitVec 64} {p : Preset} {m : Arm64.Memory}
    (hload : (Arm64.Program.ofWords base (cPresetWords p).toList).CodeLoaded m)
    {j : Nat} (hj : j < 10) :
    (Arm64.Program.ofWords base (cPresetWords p).toList).fetchMem m
        (base + BitVec.ofNat 64 (4 * (cLoop1Base p + j))) =
      some (cLoop1Instr p j) := by
  have hsz : cLoop1Base p + j < (cPresetWords p).size := by
    cases p <;> simp only [cPresetWords,
      Lantern.Proofs.ARM64.lantern_get_pending_balance_to_withdraw_for_builder.presetWords,
      cLoop1Base, cWords0_size, cWords1_size] <;> omega
  rw [fetch_word_at base (cPresetWords p) m hload ⟨cLoop1Base p + j, hsz⟩]
  exact cDec_loop1 p j hj

private theorem cFetch_loop2 {base : BitVec 64} {p : Preset} {m : Arm64.Memory}
    (hload : (Arm64.Program.ofWords base (cPresetWords p).toList).CodeLoaded m)
    {j : Nat} (hj : j < 9) :
    (Arm64.Program.ofWords base (cPresetWords p).toList).fetchMem m
        (base + BitVec.ofNat 64 (4 * (cLoop2Base p + j))) =
      some (cLoop2Instr j) := by
  have hsz : cLoop2Base p + j < (cPresetWords p).size := by
    cases p <;> simp only [cPresetWords,
      Lantern.Proofs.ARM64.lantern_get_pending_balance_to_withdraw_for_builder.presetWords,
      cLoop2Base, cWords0_size, cWords1_size] <;> omega
  rw [fetch_word_at base (cPresetWords p) m hload ⟨cLoop2Base p + j, hsz⟩]
  exact cDec_loop2 p j hj

private theorem cFetch_tail_ok {base : BitVec 64} {p : Preset} {m : Arm64.Memory}
    (hload : (Arm64.Program.ofWords base (cPresetWords p).toList).CodeLoaded m)
    {j : Nat} (hj : j < 3) :
    (Arm64.Program.ofWords base (cPresetWords p).toList).fetchMem m
        (base + BitVec.ofNat 64 (4 * (cTailOkBase p + j))) =
      some (cTailOkInstr j) := by
  have hsz : cTailOkBase p + j < (cPresetWords p).size := by
    cases p <;> simp only [cPresetWords,
      Lantern.Proofs.ARM64.lantern_get_pending_balance_to_withdraw_for_builder.presetWords,
      cTailOkBase, cWords0_size, cWords1_size] <;> omega
  rw [fetch_word_at base (cPresetWords p) m hload ⟨cTailOkBase p + j, hsz⟩]
  exact cDec_tail_ok p j hj

private theorem cFetch_tail_ov {base : BitVec 64} {p : Preset} {m : Arm64.Memory}
    (hload : (Arm64.Program.ofWords base (cPresetWords p).toList).CodeLoaded m)
    {j : Nat} (hj : j < 2) :
    (Arm64.Program.ofWords base (cPresetWords p).toList).fetchMem m
        (base + BitVec.ofNat 64 (4 * (cTailOvBase p + j))) =
      some (cTailOvInstr j) := by
  have hsz : cTailOvBase p + j < (cPresetWords p).size := by
    cases p <;> simp only [cPresetWords,
      Lantern.Proofs.ARM64.lantern_get_pending_balance_to_withdraw_for_builder.presetWords,
      cTailOvBase, cWords0_size, cWords1_size] <;> omega
  rw [fetch_word_at base (cPresetWords p) m hload ⟨cTailOvBase p + j, hsz⟩]
  exact cDec_tail_ov p j hj

private theorem cPc_step (base : BitVec 64) (k : Nat) :
    base + BitVec.ofNat 64 (4 * k) + 4#64 = base + BitVec.ofNat 64 (4 * (k + 1)) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 1

private theorem cPc_l1_cbz_mid (base : BitVec 64) (p : Preset) :
    base + BitVec.ofNat 64 (4 * (cLoop1Base p + 0)) + 0x28#64 =
      base + BitVec.ofNat 64 (4 * cMidBase p) := by
  cases p <;> simp only [cLoop1Base, cMidBase] <;> bv_omega

private theorem cPc_l1_bne_next (base : BitVec 64) (p : Preset) :
    base + BitVec.ofNat 64 (4 * (cLoop1Base p + 3)) + 0x10#64 =
      base + BitVec.ofNat 64 (4 * (cLoop1Base p + 7)) := by
  cases p <;> simp only [cLoop1Base] <;> bv_omega

private theorem cPc_l1_bhs_ov (base : BitVec 64) (p : Preset) :
    base + BitVec.ofNat 64 (4 * (cLoop1Base p + 6)) +
      (match p with | .mainnet => 0x50#64 | .minimal => 0x4c#64) =
      base + BitVec.ofNat 64 (4 * (cTailOvBase p + 0)) := by
  cases p <;> simp only [cLoop1Base, cTailOvBase] <;> bv_omega

private theorem cPc_l1_back (base : BitVec 64) (p : Preset) :
    base + BitVec.ofNat 64 (4 * (cLoop1Base p + 9)) + 0xffffffffffffffdc#64 =
      base + BitVec.ofNat 64 (4 * (cLoop1Base p + 0)) := by
  cases p <;> simp only [cLoop1Base] <;> bv_omega

private theorem cPc_l2_bne_next (base : BitVec 64) (p : Preset) :
    base + BitVec.ofNat 64 (4 * (cLoop2Base p + 2)) + 0x10#64 =
      base + BitVec.ofNat 64 (4 * (cLoop2Base p + 6)) := by
  cases p <;> simp only [cLoop2Base] <;> bv_omega

private theorem cPc_l2_bhs_ov (base : BitVec 64) (p : Preset) :
    base + BitVec.ofNat 64 (4 * (cLoop2Base p + 5)) + 0x1c#64 =
      base + BitVec.ofNat 64 (4 * (cTailOvBase p + 0)) := by
  cases p <;> simp only [cLoop2Base, cTailOvBase] <;> bv_omega

private theorem cPc_l2_back (base : BitVec 64) (p : Preset) :
    base + BitVec.ofNat 64 (4 * (cLoop2Base p + 8)) + 0xffffffffffffffe0#64 =
      base + BitVec.ofNat 64 (4 * (cLoop2Base p + 0)) := by
  cases p <;> simp only [cLoop2Base] <;> bv_omega

private theorem cPc_l2_done (base : BitVec 64) (p : Preset) :
    base + BitVec.ofNat 64 (4 * (cLoop2Base p + 8)) + 4#64 =
      base + BitVec.ofNat 64 (4 * (cTailOkBase p + 0)) := by
  cases p <;> simp only [cLoop2Base, cTailOkBase] <;> bv_omega

private theorem subs_z_iff (x y : BitVec 64) :
    (AddWithCarry64 x (~~~y) true).2.z = decide (x = y) := by
  have h1 : (AddWithCarry64 x (~~~y) true).1 = x - y := addWithCarry64_sub_res x y
  have h2 : (AddWithCarry64 x (~~~y) true).2.z = ((AddWithCarry64 x (~~~y) true).1 == 0#64) := rfl
  rw [h2, h1]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  exact ⟨fun h => by rw [← BitVec.sub_add_cancel x y, h, BitVec.zero_add], fun h => by rw [h, BitVec.sub_self]⟩

private theorem addWithCarry64_sub1_res (x : BitVec 64) :
    (AddWithCarry64 x (~~~1#64) true).1 = x - 1#64 :=
  addWithCarry64_sub_res x 1#64

private theorem addWithCarry64_false_res (x y : BitVec 64) :
    (AddWithCarry64 x y false).1 = x + y := by
  unfold AddWithCarry64; dsimp only
  apply BitVec.eq_of_toNat_eq
  have hx := x.isLt; have hy := y.isLt
  simp only [Bool.false_eq_true, ite_false, BitVec.toNat_setWidth, BitVec.toNat_add,
    show (0#65 : BitVec 65).toNat = 0 from rfl]
  omega

private theorem addWithCarry64_false_c (x y : BitVec 64) :
    (AddWithCarry64 x y false).2.c = decide (2 ^ 64 ≤ x.toNat + y.toNat) := by
  unfold AddWithCarry64; dsimp only
  have hx := x.isLt; have hy := y.isLt
  rw [BitVec.msb_eq_decide]
  simp only [Bool.false_eq_true, ite_false, BitVec.toNat_add, BitVec.toNat_setWidth,
    show (0#65 : BitVec 65).toNat = 0 from rfl, Nat.zero_add]
  simp only [Nat.mod_eq_of_lt (by omega : y.toNat < 2 ^ 65),
    Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ 65),
    Nat.mod_eq_of_lt (by omega : y.toNat + x.toNat < 2 ^ 65)]
  by_cases hle : 2 ^ 64 ≤ x.toNat + y.toNat <;> simp [hle] <;> omega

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
      shiftVal, shift64, Nat.zero_mod, BitVec.shiftLeft_zero, Bool.false_eq_true, ite_false,
      ite_true, addWithCarry64_false_res, Arm64.State.readReg, Arm64.State.writeReg]
  rw [heq]
  refine ⟨rfl, rfl, rfl, rfl, addWithCarry64_false_c _ _, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ hrd _

private theorem step_add_imm (prog : Arm64.Program) (s : Arm64.State)
    (rd rn : BitVec 5) (hrd : rd ≠ 31#5) (imm : BitVec 12) :
    let s' := prog.evalInst (.addSubImm .W64 .ADD (.gpr rd) (.gpr rn) imm false) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate = s.pstate ∧ s'.readReg64 (.gpr rd) = s.readReg64 (.gpr rn) + imm.setWidth 64 ∧
    (∀ k : BitVec 5, k ≠ rd → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have heq : prog.evalInst (.addSubImm .W64 .ADD (.gpr rd) (.gpr rn) imm false) s =
      (s.writeReg64 (.gpr rd) (s.readReg64 (.gpr rn) + imm.setWidth 64)).advancePC := by
    simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execAddSubImm, evalAddSub,
      Bool.false_eq_true, ite_false, BitVec.zeroExtend, addWithCarry64_false_res,
      Arm64.State.readReg, Arm64.State.writeReg]
  rw [heq]
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ hrd _

private theorem step_sub_imm1 (prog : Arm64.Program) (s : Arm64.State)
    (rd rn : BitVec 5) (hrd : rd ≠ 31#5) :
    let s' := prog.evalInst (.addSubImm .W64 .SUB (.gpr rd) (.gpr rn) 1#12 false) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate = s.pstate ∧ s'.readReg64 (.gpr rd) = s.readReg64 (.gpr rn) - 1#64 ∧
    (∀ k : BitVec 5, k ≠ rd → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have heq : prog.evalInst (.addSubImm .W64 .SUB (.gpr rd) (.gpr rn) 1#12 false) s =
      (s.writeReg64 (.gpr rd) (s.readReg64 (.gpr rn) - 1#64)).advancePC := by
    simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execAddSubImm, evalAddSub,
      Bool.false_eq_true, ite_false, ite_true, BitVec.zeroExtend, Arm64.State.readReg, Arm64.State.writeReg,
      show (1#12 : BitVec 12).setWidth 64 = 1#64 from rfl, addWithCarry64_sub1_res]
  rw [heq]
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ hrd _

private theorem step_subs_imm1 (prog : Arm64.Program) (s : Arm64.State)
    (rd rn : BitVec 5) (hrd : rd ≠ 31#5) :
    let s' := prog.evalInst (.addSubImm .W64 .SUBS (.gpr rd) (.gpr rn) 1#12 false) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate.z = decide (s.readReg64 (.gpr rn) = 1#64) ∧
    s'.readReg64 (.gpr rd) = s.readReg64 (.gpr rn) - 1#64 ∧
    (∀ k : BitVec 5, k ≠ rd → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have heq : prog.evalInst (.addSubImm .W64 .SUBS (.gpr rd) (.gpr rn) 1#12 false) s =
      ((s.writeReg64 (.gpr rd) (s.readReg64 (.gpr rn) - 1#64)).setPState
        (AddWithCarry64 (s.readReg64 (.gpr rn)) (~~~1#64) true).2).advancePC := by
    simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execAddSubImm, evalAddSub,
      Bool.false_eq_true, ite_false, ite_true, BitVec.zeroExtend, Arm64.State.readReg, Arm64.State.writeReg,
      show (1#12 : BitVec 12).setWidth 64 = 1#64 from rfl, addWithCarry64_sub1_res]
  rw [heq]
  refine ⟨rfl, rfl, rfl, rfl, subs_z_iff _ _, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ hrd _

private theorem step_cmp_subs (prog : Arm64.Program) (s : Arm64.State) (rn rm : BitVec 5) :
    let s' := prog.evalInst (.addSubShift .W64 .SUBS .xzr (.gpr rn) (.gpr rm) .LSL 0) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate.z = decide (s.readReg64 (.gpr rn) = s.readReg64 (.gpr rm)) ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have heq : prog.evalInst (.addSubShift .W64 .SUBS .xzr (.gpr rn) (.gpr rm) .LSL 0) s =
      (s.setPState (AddWithCarry64 (s.readReg64 (.gpr rn)) (~~~(s.readReg64 (.gpr rm))) true).2).advancePC := by
    simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execAddSubShift, evalAddSub,
      shiftVal, shift64, Nat.zero_mod, BitVec.shiftLeft_zero, ite_true,
      Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.writeReg64]
  rw [heq]
  refine ⟨rfl, rfl, rfl, rfl, subs_z_iff _ _, fun _ => rfl⟩

private theorem step_bcond_ne (prog : Arm64.Program) (s : Arm64.State) (off : BitVec 64) :
    let s' := prog.evalInst (.bCond .NE off) s
    s'.pc = (if !s.pstate.z then s.pc + off else s.pc + 4#64) ∧
    s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate = s.pstate ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  by_cases hne : (!s.pstate.z) = true
  · have heq : prog.evalInst (.bCond .NE off) s = s.setPC (s.pc + off) := by
      simp [Arm64.Program.evalInst, Arm64.execInstWithSvc, ConditionHolds, hne]
    rw [heq]; simp only [hne, reduceIte]
    exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
  · have hnef : (!s.pstate.z) = false := Bool.eq_false_iff.mpr hne
    have heq : prog.evalInst (.bCond .NE off) s = s.advancePC := by
      simp [Arm64.Program.evalInst, Arm64.execInstWithSvc, ConditionHolds, hnef]
    rw [heq]; simp only [hnef, Bool.false_eq_true, reduceIte]
    exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩

private theorem step_bcond_cs (prog : Arm64.Program) (s : Arm64.State) (off : BitVec 64) :
    let s' := prog.evalInst (.bCond .CS off) s
    s'.pc = (if s.pstate.c then s.pc + off else s.pc + 4#64) ∧
    s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate = s.pstate ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  by_cases hc : s.pstate.c = true
  · have heq : prog.evalInst (.bCond .CS off) s = s.setPC (s.pc + off) := by
      simp [Arm64.Program.evalInst, Arm64.execInstWithSvc, ConditionHolds, hc]
    rw [heq]; simp only [hc, reduceIte]
    exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
  · have hcf : s.pstate.c = false := Bool.eq_false_iff.mpr hc
    have heq : prog.evalInst (.bCond .CS off) s = s.advancePC := by
      simp [Arm64.Program.evalInst, Arm64.execInstWithSvc, ConditionHolds, hcf]
    rw [heq]; simp only [hcf, Bool.false_eq_true, reduceIte]
    exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩

private theorem step_cbz (prog : Arm64.Program) (s : Arm64.State)
    (rt : BitVec 5) (off : BitVec 64) :
    let s' := prog.evalInst (.cbz .W64 false (.gpr rt) off) s
    s'.pc = (if s.readReg64 (.gpr rt) == 0#64 then s.pc + off else s.pc + 4#64) ∧
    s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate = s.pstate ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  by_cases hz : (s.readReg64 (.gpr rt) == 0#64) = true
  · have heq : prog.evalInst (.cbz .W64 false (.gpr rt) off) s = s.setPC (s.pc + off) := by
      simp [Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.State.readReg, hz]
    rw [heq]; simp only [hz, reduceIte]
    exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
  · have heq : prog.evalInst (.cbz .W64 false (.gpr rt) off) s = s.advancePC := by
      simp [Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.State.readReg, hz]
    rw [heq]; simp only [hz, Bool.false_eq_true, reduceIte]
    exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩

private theorem step_b (prog : Arm64.Program) (s : Arm64.State) (off : BitVec 64) :
    let s' := prog.evalInst (.b off) s
    s'.pc = s.pc + off ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate = s.pstate ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have heq : prog.evalInst (.b off) s = s.setPC (s.pc + off) := by
    simp [Arm64.Program.evalInst, Arm64.execInstWithSvc]
  rw [heq]
  exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩

private theorem step_str_off (prog : Arm64.Program) (s : Arm64.State)
    (rt rn : BitVec 5) (off ea v : BitVec 64)
    (hea : s.readReg64 (.gpr rn) + off = ea)
    (hrt : s.readReg64 (.gpr rt) = v)
    (hcan : s.mem.canWrite ea 8 = true) :
    let s' := prog.evalInst (.str .X64 (.gpr rt) (.Offset (.gpr rn) off)) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem.write64 ea v ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have hmode : evalAddrMode s (.Offset (.gpr rn) off) = (ea, none) := by
    dsimp only [evalAddrMode]; rw [hea]
  simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execStr, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, hmode, MemWidth.bytes, Arm64.Memory.writeSized,
    hcan, hrt, Bool.not_true, Bool.false_eq_true, ite_false, Arm64.State.advancePC,
    Arm64.State.setMem]
  refine ⟨trivial, trivial, trivial, trivial, fun _ => rfl⟩

private theorem gpr_preserved_ne {k : Nat} (hk1 : 19 ≤ k) (hk2 : k ≤ 29)
    (r : BitVec 5) (hr : r.toNat < 19) : BitVec.ofNat 5 k ≠ r := by
  intro h
  have ht := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht
  omega

private theorem codeLoaded_write64_outside {prog : Arm64.Program} {base : BitVec 64} {mem : Arm64.Memory}
    {len : Nat} (hcl : prog.CodeLoaded mem) (hbase : prog.base = base) (hlen : prog.code.length = len)
    (a : Nat) (v : BitVec 64) (hfit : Fits a 8)
    (hapart : ∀ p, Within a 8 p → ¬Within base.toNat len p) :
    prog.CodeLoaded (mem.write64 (addr a) v) := by
  unfold Arm64.Program.CodeLoaded at hcl ⊢
  rcases hcl with ⟨hb, hn, hbytes⟩
  refine ⟨hb, hn, fun i hi => ?_⟩
  have hnot : ¬Within a 8 (prog.base + BitVec.ofNat 64 i) := by
    intro hw
    apply hapart _ hw
    unfold Within
    have hlen_lt : prog.base.toNat + i < 2 ^ 64 := by omega
    rw [← hbase, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
      Nat.mod_eq_of_lt hlen_lt]
    rw [hlen] at hi
    exact ⟨Nat.le_add_right _ _, by omega⟩
  obtain ⟨hr, hp, hl⟩ := hbytes i hi
  exact ⟨by rw [read8_write64_outside mem a hfit v _ hnot, hr],
    by rw [perm_write64, hp],
    isLazyFree_write64_false _ _ _ _ hl⟩

private theorem cState_off_fits (p : Preset) :
    GetPendingBalanceToWithdrawForBuilder.builderPendingWithdrawalsOffset p + 8 ≤
      GetPendingBalanceToWithdrawForBuilder.beaconStateMinBytes p := by
  cases p <;> decide

private theorem cState_cnt_fits (p : Preset) :
    GetPendingBalanceToWithdrawForBuilder.builderPendingWithdrawalsCountOffset p + 8 ≤
      GetPendingBalanceToWithdrawForBuilder.beaconStateMinBytes p := by
  cases p <;> decide

private theorem cPayments_end_le (p : Preset) :
    GetPendingBalanceToWithdrawForBuilder.builderPendingPaymentsOffset p +
      GetPendingBalanceToWithdrawForBuilder.paymentMemBytes *
        GetPendingBalanceToWithdrawForBuilder.paymentsCount p ≤
      GetPendingBalanceToWithdrawForBuilder.beaconStateMinBytes p := by
  cases p <;> decide

private theorem cWithin_state_field (ca : CArgs)
    (hfit : Fits ca.state (GetPendingBalanceToWithdrawForBuilder.beaconStateMinBytes ca.preset))
    (off : Nat) (hoff : off + 8 ≤ GetPendingBalanceToWithdrawForBuilder.beaconStateMinBytes ca.preset)
    (j : Nat) (hj : j < 8) :
    Within ca.state (GetPendingBalanceToWithdrawForBuilder.beaconStateMinBytes ca.preset)
      (addr (ca.state + off + j)) := by
  unfold Fits at hfit
  have hlt : ca.state + off + j < 2 ^ 64 := by omega
  simp only [Within, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  omega

private theorem cFits_withdrawal_field (m : CMemory) (ca : CArgs)
    (hpart : Fits (ca.state + GetPendingBalanceToWithdrawForBuilder.partOffset m ca)
      (GetPendingBalanceToWithdrawForBuilder.withdrawalMemBytes *
        GetPendingBalanceToWithdrawForBuilder.partCount m ca))
    {idx off : Nat} (hidx : idx < GetPendingBalanceToWithdrawForBuilder.partCount m ca)
    (hoff : off + 8 ≤ GetPendingBalanceToWithdrawForBuilder.withdrawalMemBytes) :
    Fits (GetPendingBalanceToWithdrawForBuilder.withdrawalAddr m ca idx + off) 8 := by
  unfold Fits at hpart ⊢
  have hmul : GetPendingBalanceToWithdrawForBuilder.withdrawalMemBytes * idx +
      GetPendingBalanceToWithdrawForBuilder.withdrawalMemBytes ≤
      GetPendingBalanceToWithdrawForBuilder.withdrawalMemBytes *
        GetPendingBalanceToWithdrawForBuilder.partCount m ca := by
    calc GetPendingBalanceToWithdrawForBuilder.withdrawalMemBytes * idx +
          GetPendingBalanceToWithdrawForBuilder.withdrawalMemBytes
        = GetPendingBalanceToWithdrawForBuilder.withdrawalMemBytes * idx +
          GetPendingBalanceToWithdrawForBuilder.withdrawalMemBytes * 1 := by rw [Nat.mul_one]
      _ = GetPendingBalanceToWithdrawForBuilder.withdrawalMemBytes * (idx + 1) := by rw [← Nat.mul_add]
      _ ≤ GetPendingBalanceToWithdrawForBuilder.withdrawalMemBytes *
            GetPendingBalanceToWithdrawForBuilder.partCount m ca := Nat.mul_le_mul_left _ hidx
  unfold GetPendingBalanceToWithdrawForBuilder.withdrawalAddr
  omega

private theorem cWithin_withdrawal_field (m : CMemory) (ca : CArgs)
    (hpart : Fits (ca.state + GetPendingBalanceToWithdrawForBuilder.partOffset m ca)
      (GetPendingBalanceToWithdrawForBuilder.withdrawalMemBytes *
        GetPendingBalanceToWithdrawForBuilder.partCount m ca))
    {idx : Nat} (hidx : idx < GetPendingBalanceToWithdrawForBuilder.partCount m ca)
    (off : Nat) (hoff : off + 8 ≤ GetPendingBalanceToWithdrawForBuilder.withdrawalMemBytes)
    (j : Nat) (hj : j < 8) :
    Within (ca.state + GetPendingBalanceToWithdrawForBuilder.partOffset m ca)
      (GetPendingBalanceToWithdrawForBuilder.withdrawalMemBytes *
        GetPendingBalanceToWithdrawForBuilder.partCount m ca)
      (addr (GetPendingBalanceToWithdrawForBuilder.withdrawalAddr m ca idx + off + j)) := by
  have hfit' := cFits_withdrawal_field m ca hpart hidx hoff
  unfold Fits at hfit' hpart
  have hmul : GetPendingBalanceToWithdrawForBuilder.withdrawalMemBytes * idx +
      GetPendingBalanceToWithdrawForBuilder.withdrawalMemBytes ≤
      GetPendingBalanceToWithdrawForBuilder.withdrawalMemBytes *
        GetPendingBalanceToWithdrawForBuilder.partCount m ca := by
    calc GetPendingBalanceToWithdrawForBuilder.withdrawalMemBytes * idx +
          GetPendingBalanceToWithdrawForBuilder.withdrawalMemBytes
        = GetPendingBalanceToWithdrawForBuilder.withdrawalMemBytes * idx +
          GetPendingBalanceToWithdrawForBuilder.withdrawalMemBytes * 1 := by rw [Nat.mul_one]
      _ = GetPendingBalanceToWithdrawForBuilder.withdrawalMemBytes * (idx + 1) := by rw [← Nat.mul_add]
      _ ≤ GetPendingBalanceToWithdrawForBuilder.withdrawalMemBytes *
            GetPendingBalanceToWithdrawForBuilder.partCount m ca := Nat.mul_le_mul_left _ hidx
  have hlt : GetPendingBalanceToWithdrawForBuilder.withdrawalAddr m ca idx + off + j < 2 ^ 64 := by omega
  simp only [Within, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  unfold GetPendingBalanceToWithdrawForBuilder.withdrawalAddr at hlt ⊢
  omega

private theorem cFits_payment_field (ca : CArgs)
    (hfit : Fits ca.state (GetPendingBalanceToWithdrawForBuilder.beaconStateMinBytes ca.preset))
    {idx off : Nat} (hidx : idx < GetPendingBalanceToWithdrawForBuilder.paymentsCount ca.preset)
    (hoff : off + 8 ≤ GetPendingBalanceToWithdrawForBuilder.paymentMemBytes) :
    Fits (GetPendingBalanceToWithdrawForBuilder.paymentAddr ca idx + off) 8 := by
  unfold Fits at hfit ⊢
  have hend := cPayments_end_le ca.preset
  have hmul : GetPendingBalanceToWithdrawForBuilder.paymentMemBytes * idx +
      GetPendingBalanceToWithdrawForBuilder.paymentMemBytes ≤
      GetPendingBalanceToWithdrawForBuilder.paymentMemBytes *
        GetPendingBalanceToWithdrawForBuilder.paymentsCount ca.preset := by
    calc GetPendingBalanceToWithdrawForBuilder.paymentMemBytes * idx +
          GetPendingBalanceToWithdrawForBuilder.paymentMemBytes
        = GetPendingBalanceToWithdrawForBuilder.paymentMemBytes * idx +
          GetPendingBalanceToWithdrawForBuilder.paymentMemBytes * 1 := by rw [Nat.mul_one]
      _ = GetPendingBalanceToWithdrawForBuilder.paymentMemBytes * (idx + 1) := by rw [← Nat.mul_add]
      _ ≤ GetPendingBalanceToWithdrawForBuilder.paymentMemBytes *
            GetPendingBalanceToWithdrawForBuilder.paymentsCount ca.preset := Nat.mul_le_mul_left _ hidx
  unfold GetPendingBalanceToWithdrawForBuilder.paymentAddr
  omega

private theorem cWithin_payment_field (ca : CArgs)
    (hfit : Fits ca.state (GetPendingBalanceToWithdrawForBuilder.beaconStateMinBytes ca.preset))
    {idx : Nat} (hidx : idx < GetPendingBalanceToWithdrawForBuilder.paymentsCount ca.preset)
    (off : Nat) (hoff : off + 8 ≤ GetPendingBalanceToWithdrawForBuilder.paymentMemBytes)
    (j : Nat) (hj : j < 8) :
    Within ca.state (GetPendingBalanceToWithdrawForBuilder.beaconStateMinBytes ca.preset)
      (addr (GetPendingBalanceToWithdrawForBuilder.paymentAddr ca idx + off + j)) := by
  have hfit' := cFits_payment_field ca hfit hidx hoff
  unfold Fits at hfit' hfit
  have hend := cPayments_end_le ca.preset
  have hmul : GetPendingBalanceToWithdrawForBuilder.paymentMemBytes * idx +
      GetPendingBalanceToWithdrawForBuilder.paymentMemBytes ≤
      GetPendingBalanceToWithdrawForBuilder.paymentMemBytes *
        GetPendingBalanceToWithdrawForBuilder.paymentsCount ca.preset := by
    calc GetPendingBalanceToWithdrawForBuilder.paymentMemBytes * idx +
          GetPendingBalanceToWithdrawForBuilder.paymentMemBytes
        = GetPendingBalanceToWithdrawForBuilder.paymentMemBytes * idx +
          GetPendingBalanceToWithdrawForBuilder.paymentMemBytes * 1 := by rw [Nat.mul_one]
      _ = GetPendingBalanceToWithdrawForBuilder.paymentMemBytes * (idx + 1) := by rw [← Nat.mul_add]
      _ ≤ GetPendingBalanceToWithdrawForBuilder.paymentMemBytes *
            GetPendingBalanceToWithdrawForBuilder.paymentsCount ca.preset := Nat.mul_le_mul_left _ hidx
  have hlt : GetPendingBalanceToWithdrawForBuilder.paymentAddr ca idx + off + j < 2 ^ 64 := by omega
  simp only [Within, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  unfold GetPendingBalanceToWithdrawForBuilder.paymentAddr at hlt ⊢
  omega

private def cLoop1Accesses (m : CMemory) (ca : CArgs) : Nat → Nat → Nat → List DataAccess
  | _, _, 0 => []
  | acc, idx, rem + 1 =>
    let rdIdx : DataAccess :=
      ⟨false, addr (GetPendingBalanceToWithdrawForBuilder.withdrawalAddr m ca idx +
        GetPendingBalanceToWithdrawForBuilder.withdrawalBuilderIndexOffset), 8⟩
    if GetPendingBalanceToWithdrawForBuilder.withdrawalBuilderIndex m ca idx =
        GetPendingBalanceToWithdrawForBuilder.builderIndexVal m ca then
      let rdAmt : DataAccess :=
        ⟨false, addr (GetPendingBalanceToWithdrawForBuilder.withdrawalAddr m ca idx +
          GetPendingBalanceToWithdrawForBuilder.withdrawalAmountOffset), 8⟩
      if acc + GetPendingBalanceToWithdrawForBuilder.withdrawalAmount m ca idx < 2 ^ 64 then
        rdIdx :: rdAmt :: cLoop1Accesses m ca (acc + GetPendingBalanceToWithdrawForBuilder.withdrawalAmount m ca idx) (idx + 1) rem
      else
        [rdIdx, rdAmt]
    else
      rdIdx :: cLoop1Accesses m ca acc (idx + 1) rem

private def cLoop2Accesses (m : CMemory) (ca : CArgs) : Nat → Nat → Nat → List DataAccess
  | _, idx, 0 =>
    let rdIdx : DataAccess :=
      ⟨false, addr (GetPendingBalanceToWithdrawForBuilder.paymentAddr ca idx +
        GetPendingBalanceToWithdrawForBuilder.paymentBuilderIndexOffset), 8⟩
    if GetPendingBalanceToWithdrawForBuilder.paymentBuilderIndex m ca idx =
        GetPendingBalanceToWithdrawForBuilder.builderIndexVal m ca then
      [rdIdx, ⟨false, addr (GetPendingBalanceToWithdrawForBuilder.paymentAddr ca idx +
        GetPendingBalanceToWithdrawForBuilder.paymentAmountOffset), 8⟩]
    else
      [rdIdx]
  | acc, idx, rem' + 1 =>
    let rdIdx : DataAccess :=
      ⟨false, addr (GetPendingBalanceToWithdrawForBuilder.paymentAddr ca idx +
        GetPendingBalanceToWithdrawForBuilder.paymentBuilderIndexOffset), 8⟩
    if GetPendingBalanceToWithdrawForBuilder.paymentBuilderIndex m ca idx =
        GetPendingBalanceToWithdrawForBuilder.builderIndexVal m ca then
      let rdAmt : DataAccess :=
        ⟨false, addr (GetPendingBalanceToWithdrawForBuilder.paymentAddr ca idx +
          GetPendingBalanceToWithdrawForBuilder.paymentAmountOffset), 8⟩
      if acc + GetPendingBalanceToWithdrawForBuilder.paymentAmount m ca idx < 2 ^ 64 then
        rdIdx :: rdAmt :: cLoop2Accesses m ca (acc + GetPendingBalanceToWithdrawForBuilder.paymentAmount m ca idx) (idx + 1) rem'
      else
        [rdIdx, rdAmt]
    else
      rdIdx :: cLoop2Accesses m ca acc (idx + 1) rem'

private def cExpectedAccesses (m : CMemory) (ca : CArgs) : List DataAccess :=
  [⟨false, addr ca.builderIndex, 8⟩,
   ⟨false, addr (ca.state + GetPendingBalanceToWithdrawForBuilder.builderPendingWithdrawalsOffset ca.preset), 8⟩,
   ⟨false, addr (ca.state + GetPendingBalanceToWithdrawForBuilder.builderPendingWithdrawalsCountOffset ca.preset), 8⟩] ++
    cLoop1Accesses m ca 0 0 (GetPendingBalanceToWithdrawForBuilder.partCount m ca) ++
    match GetPendingBalanceToWithdrawForBuilder.withdrawalsLoopOutcome m ca 0 0
        (GetPendingBalanceToWithdrawForBuilder.partCount m ca) with
    | none => []
    | some acc1 =>
      cLoop2Accesses m ca acc1 0 (GetPendingBalanceToWithdrawForBuilder.paymentsCount ca.preset - 1) ++
        match GetPendingBalanceToWithdrawForBuilder.paymentsLoopOutcome m ca acc1 0
            (GetPendingBalanceToWithdrawForBuilder.paymentsCount ca.preset) with
        | some _ => [⟨true, addr ca.out, 8⟩]
        | none => []

private def cLoop1Steps (m : CMemory) (ca : CArgs) : Nat → Nat → Nat → Nat
  | _, _, 0 => 1
  | acc, idx, rem + 1 =>
    if GetPendingBalanceToWithdrawForBuilder.withdrawalBuilderIndex m ca idx =
        GetPendingBalanceToWithdrawForBuilder.builderIndexVal m ca then
      if acc + GetPendingBalanceToWithdrawForBuilder.withdrawalAmount m ca idx < 2 ^ 64 then
        10 + cLoop1Steps m ca (acc + GetPendingBalanceToWithdrawForBuilder.withdrawalAmount m ca idx) (idx + 1) rem
      else 7
    else
      7 + cLoop1Steps m ca acc (idx + 1) rem

private def cLoop2Steps (m : CMemory) (ca : CArgs) : Nat → Nat → Nat → Nat
  | acc, idx, 0 =>
    if GetPendingBalanceToWithdrawForBuilder.paymentBuilderIndex m ca idx =
        GetPendingBalanceToWithdrawForBuilder.builderIndexVal m ca then
      if acc + GetPendingBalanceToWithdrawForBuilder.paymentAmount m ca idx < 2 ^ 64 then 9 else 6
    else 6
  | acc, idx, rem' + 1 =>
    if GetPendingBalanceToWithdrawForBuilder.paymentBuilderIndex m ca idx =
        GetPendingBalanceToWithdrawForBuilder.builderIndexVal m ca then
      if acc + GetPendingBalanceToWithdrawForBuilder.paymentAmount m ca idx < 2 ^ 64 then
        9 + cLoop2Steps m ca (acc + GetPendingBalanceToWithdrawForBuilder.paymentAmount m ca idx) (idx + 1) rem'
      else 6
    else
      6 + cLoop2Steps m ca acc (idx + 1) rem'

private def cProSteps : Preset → Nat
  | .mainnet => 9
  | .minimal => 5

private def cMidSteps : Preset → Nat
  | .mainnet => 4
  | .minimal => 3

private def cExpectedSteps (m : CMemory) (ca : CArgs) : Nat :=
  cProSteps ca.preset +
    cLoop1Steps m ca 0 0 (GetPendingBalanceToWithdrawForBuilder.partCount m ca) +
    match GetPendingBalanceToWithdrawForBuilder.withdrawalsLoopOutcome m ca 0 0
        (GetPendingBalanceToWithdrawForBuilder.partCount m ca) with
    | none => 2
    | some acc1 =>
      cMidSteps ca.preset +
        cLoop2Steps m ca acc1 0 (GetPendingBalanceToWithdrawForBuilder.paymentsCount ca.preset - 1) +
        match GetPendingBalanceToWithdrawForBuilder.paymentsLoopOutcome m ca acc1 0
            (GetPendingBalanceToWithdrawForBuilder.paymentsCount ca.preset) with
        | some _ => 3
        | none => 2

private theorem read64_eq_ofNat_u64At (mem : Arm64.Memory) (m : Lantern.Reference.Memory)
    (hm : ∀ p, mem.read8 p = m p) (a : Nat) :
    mem.read64 (addr a) = BitVec.ofNat 64 (u64At m a) := by
  apply BitVec.eq_of_toNat_eq
  rw [read64_toNat_eq_u64At mem m hm a, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u64At_lt m a)]

private theorem mkEvent_ldr_off (s : Arm64.State) (rt rn : BitVec 5) (off ea : BitVec 64)
    (hea : s.readReg64 (.gpr rn) + off = ea) :
    mkEvent (.ldr .W64 .X64 false (.gpr rt) (.Offset (.gpr rn) off)) s =
      ⟨s.pc, s.sp, [⟨false, ea, 8⟩], none⟩ := by
  dsimp only [mkEvent, dataAccesses, evalAddrMode, MemWidth.bytes]
  rw [hea]

private theorem mkEvent_ldr_reg (s : Arm64.State) (rt rn rm : BitVec 5) (ea : BitVec 64)
    (hea : s.readReg64 (.gpr rn) + s.readReg64 (.gpr rm) = ea) :
    mkEvent (.ldr .W64 .X64 false (.gpr rt) (.RegOffset (.gpr rn) (.gpr rm) .UXTX 0)) s =
      ⟨s.pc, s.sp, [⟨false, ea, 8⟩], none⟩ := by
  dsimp only [mkEvent, dataAccesses, evalAddrMode, extendVal, MemWidth.bytes]
  rw [BitVec.shiftLeft_zero, hea]

private theorem mkEvent_str_off (s : Arm64.State) (rt rn : BitVec 5) (off ea : BitVec 64)
    (hea : s.readReg64 (.gpr rn) + off = ea) :
    mkEvent (.str .X64 (.gpr rt) (.Offset (.gpr rn) off)) s =
      ⟨s.pc, s.sp, [⟨true, ea, 8⟩], none⟩ := by
  dsimp only [mkEvent, dataAccesses, evalAddrMode, MemWidth.bytes]
  rw [hea]

private theorem cTail_ok_eval (cBase : BitVec 64) (_m : CMemory) (ca : CArgs)
    (hfit_out : Fits ca.out 8)
    (hdisjOut : ∀ p, Within ca.out 8 p → ¬Within cBase.toNat (4 * (cPresetWords ca.preset).size) p)
    (total : Nat) (_htot : total < 2 ^ 64)
    (s : Arm64.State) (hrun : s.status = .Running)
    (hpc : s.pc = cBase + BitVec.ofNat 64 (4 * cTailOkBase ca.preset))
    (hload : (Arm64.Program.ofWords cBase (cPresetWords ca.preset).toList).CodeLoaded s.mem)
    (hcanW_out : s.mem.canWrite (addr ca.out) 8 = true)
    (hx2 : s.readReg64 (.gpr 2#5) = addr ca.out)
    (hx3 : s.readReg64 (.gpr 3#5) = BitVec.ofNat 64 total)
    (retPc : BitVec 64) (hx30 : s.readReg64 (.gpr 30#5) = retPc) :
    let cProg := Arm64.Program.ofWords cBase (cPresetWords ca.preset).toList
    ∃ f evs,
      DWalk cProg mkEvent 0 s f evs ∧
      f.pc = retPc ∧ f.sp = s.sp ∧ f.status = .Running ∧
      (∀ k, 19 ≤ k → k ≤ 29 → f.readReg64 (argReg k) = s.readReg64 (argReg k)) ∧
      f.readReg64 (argReg 18) = s.readReg64 (argReg 18) ∧
      f.readReg64 (argReg 0) = 0#64 ∧
      f.mem = s.mem.write64 (addr ca.out) (BitVec.ofNat 64 total) ∧
      evs.flatMap Event.accesses = [⟨true, addr ca.out, 8⟩] ∧
      evs.length = 3 ∧
      (∀ ev ∈ evs, ev.low = s.sp ∧ ev.target = none) := by
  let cProg := Arm64.Program.ofWords cBase (cPresetWords ca.preset).toList
  have hf0 : cProg.fetchMem s.mem s.pc = some cStrOut := by
    rw [hpc]; simpa [cProg, cTailOkInstr] using cFetch_tail_ok hload (j := 0) (by decide)
  have hst0 := step_str_off cProg s 3#5 2#5 0#64 (addr ca.out) (BitVec.ofNat 64 total)
    (by rw [hx2, BitVec.add_zero]) hx3 hcanW_out
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = cProg.evalInst cStrOut s := ⟨_, rfl⟩
  have hs1_pc : s1.pc = cBase + BitVec.ofNat 64 (4 * (cTailOkBase ca.preset + 1)) := by
    rw [hs1, hst0.1, hpc]; exact cPc_step cBase (cTailOkBase ca.preset)
  have hs1_mem : s1.mem = s.mem.write64 (addr ca.out) (BitVec.ofNat 64 total) := by
    rw [hs1, hst0.2.1]
  have hs1_run : s1.status = .Running := by rw [hs1, hst0.2.2.1]; exact hrun
  have hs1_sp : s1.sp = s.sp := by rw [hs1, hst0.2.2.2.1]
  have hs1_regs : ∀ k, s1.readReg64 (.gpr k) = s.readReg64 (.gpr k) := fun k => by rw [hs1, hst0.2.2.2.2]
  have hclen : cProg.code.length = 4 * (cPresetWords ca.preset).size :=
    (ofWords_code_length cBase (cPresetWords ca.preset).toList).trans (by cases ca.preset <;> rfl)
  have hload1 : cProg.CodeLoaded s1.mem := by
    rw [hs1_mem]
    exact codeLoaded_write64_outside hload rfl hclen ca.out (BitVec.ofNat 64 total) hfit_out hdisjOut
  have hf1 : cProg.fetchMem s1.mem s1.pc = some cRetMov0 := by
    rw [hs1_pc]; simpa [cProg, cTailOkInstr] using cFetch_tail_ok hload1 (j := 1) (by decide)
  have hst1 := step_movz cProg s1 0#5 (by decide) 0#16
  obtain ⟨s2, hs2⟩ : ∃ s2, s2 = cProg.evalInst cRetMov0 s1 := ⟨_, rfl⟩
  have hs2_pc : s2.pc = cBase + BitVec.ofNat 64 (4 * (cTailOkBase ca.preset + 2)) := by
    rw [hs2, hst1.1, hs1_pc]; exact cPc_step cBase (cTailOkBase ca.preset + 1)
  have hs2_mem : s2.mem = s1.mem := by rw [hs2, hst1.2.1]
  have hs2_run : s2.status = .Running := by rw [hs2, hst1.2.2.1]; exact hs1_run
  have hs2_sp : s2.sp = s.sp := by rw [hs2, hst1.2.2.2.1]; exact hs1_sp
  have hs2_x0 : s2.readReg64 (.gpr 0#5) = 0#64 := by rw [hs2, hst1.2.2.2.2.2.1]; rfl
  have hs2_other : ∀ k, k ≠ 0#5 → s2.readReg64 (.gpr k) = s.readReg64 (.gpr k) := fun k hk => by
    rw [hs2, hst1.2.2.2.2.2.2 _ hk, hs1_regs]
  have hload2 : cProg.CodeLoaded s2.mem := hs2_mem ▸ hload1
  have hf2 : cProg.fetchMem s2.mem s2.pc = some cRet := by
    rw [hs2_pc]; simpa [cProg, cTailOkInstr] using cFetch_tail_ok hload2 (j := 2) (by decide)
  have hst2 := step_ret cProg s2
  obtain ⟨s3, hs3⟩ : ∃ s3, s3 = cProg.evalInst cRet s2 := ⟨_, rfl⟩
  have hs3_pc : s3.pc = retPc := by rw [hs3, hst2.1, hs2_other 30#5 (by decide), hx30]
  have hs3_mem : s3.mem = s.mem.write64 (addr ca.out) (BitVec.ofNat 64 total) := by
    rw [hs3, hst2.2.1, hs2_mem, hs1_mem]
  have hs3_run : s3.status = .Running := by rw [hs3, hst2.2.2.1]; exact hs2_run
  have hs3_sp : s3.sp = s.sp := by rw [hs3, hst2.2.2.2.1]; exact hs2_sp
  have hs3_regs : ∀ k, s3.readReg64 (.gpr k) = s2.readReg64 (.gpr k) := fun k => by rw [hs3, hst2.2.2.2.2]
  have hev0 : mkEvent cStrOut s = ⟨s.pc, s.sp, [⟨true, addr ca.out, 8⟩], none⟩ :=
    mkEvent_str_off s 3#5 2#5 0#64 (addr ca.out) (by rw [hx2, BitVec.add_zero])
  have hev1 : mkEvent cRetMov0 s1 = ⟨s1.pc, s.sp, [], none⟩ := by
    dsimp only [mkEvent, dataAccesses]; rw [hs1_sp]
  have hev2 : mkEvent cRet s2 = ⟨s2.pc, s.sp, [], none⟩ := by
    dsimp only [mkEvent, dataAccesses]; rw [hs2_sp]
  have hw2 : DWalk cProg mkEvent 0 s2 s3 [mkEvent cRet s2] :=
    hs3 ▸ .last hs2_run hf2 rfl (hs3 ▸ hs3_run)
  have hw1 : DWalk cProg mkEvent 0 s1 s3 (mkEvent cRetMov0 s1 :: [mkEvent cRet s2]) :=
    dwalk_step_nc_eq hs1_run hf1 rfl rfl hs2 hw2
  have hw0 : DWalk cProg mkEvent 0 s s3 (mkEvent cStrOut s :: mkEvent cRetMov0 s1 :: [mkEvent cRet s2]) :=
    dwalk_step_nc_eq hrun hf0 rfl rfl hs1 hw1
  refine ⟨s3, _, hw0, hs3_pc, hs3_sp, hs3_run, ?_, ?_, ?_, hs3_mem, ?_, rfl, ?_⟩
  · intro k hk1 hk2
    change s3.readReg64 (.gpr (BitVec.ofNat 5 k)) = s.readReg64 (.gpr (BitVec.ofNat 5 k))
    rw [hs3_regs, hs2_other _ (gpr_preserved_ne hk1 hk2 0#5 (by decide))]
  · change s3.readReg64 (.gpr 18#5) = s.readReg64 (.gpr 18#5)
    rw [hs3_regs, hs2_other _ (by decide)]
  · change s3.readReg64 (.gpr 0#5) = 0#64
    rw [hs3_regs, hs2_x0]
  · rw [hev0, hev1, hev2]; simp
  · intro ev hev
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl
    · exact ⟨by rw [hev0], by rw [hev0]⟩
    · exact ⟨by rw [hev1], by rw [hev1]⟩
    · exact ⟨by rw [hev2], by rw [hev2]⟩

private theorem cTail_ov_eval (cBase : BitVec 64) (p : Preset)
    (s : Arm64.State) (hrun : s.status = .Running)
    (hpc : s.pc = cBase + BitVec.ofNat 64 (4 * cTailOvBase p))
    (hload : (Arm64.Program.ofWords cBase (cPresetWords p).toList).CodeLoaded s.mem)
    (retPc : BitVec 64) (hx30 : s.readReg64 (.gpr 30#5) = retPc) :
    let cProg := Arm64.Program.ofWords cBase (cPresetWords p).toList
    ∃ f evs,
      DWalk cProg mkEvent 0 s f evs ∧
      f.pc = retPc ∧ f.sp = s.sp ∧ f.status = .Running ∧
      (∀ k, 19 ≤ k → k ≤ 29 → f.readReg64 (argReg k) = s.readReg64 (argReg k)) ∧
      f.readReg64 (argReg 18) = s.readReg64 (argReg 18) ∧
      f.readReg64 (argReg 0) = 4#64 ∧
      f.mem = s.mem ∧
      evs.flatMap Event.accesses = [] ∧
      evs.length = 2 ∧
      (∀ ev ∈ evs, ev.low = s.sp ∧ ev.target = none) := by
  let cProg := Arm64.Program.ofWords cBase (cPresetWords p).toList
  have hf0 : cProg.fetchMem s.mem s.pc = some cRetMov4 := by
    rw [hpc]; simpa [cProg, cTailOvInstr] using cFetch_tail_ov hload (j := 0) (by decide)
  have hst0 := step_movz cProg s 0#5 (by decide) 4#16
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = cProg.evalInst cRetMov4 s := ⟨_, rfl⟩
  have hs1_pc : s1.pc = cBase + BitVec.ofNat 64 (4 * (cTailOvBase p + 1)) := by
    rw [hs1, hst0.1, hpc]; exact cPc_step cBase (cTailOvBase p)
  have hs1_mem : s1.mem = s.mem := by rw [hs1, hst0.2.1]
  have hs1_run : s1.status = .Running := by rw [hs1, hst0.2.2.1]; exact hrun
  have hs1_sp : s1.sp = s.sp := by rw [hs1, hst0.2.2.2.1]
  have hs1_x0 : s1.readReg64 (.gpr 0#5) = 4#64 := by rw [hs1, hst0.2.2.2.2.2.1]; rfl
  have hs1_other : ∀ k, k ≠ 0#5 → s1.readReg64 (.gpr k) = s.readReg64 (.gpr k) := fun k hk => by
    rw [hs1, hst0.2.2.2.2.2.2 _ hk]
  have hf1 : cProg.fetchMem s1.mem s1.pc = some cRet := by
    rw [hs1_mem, hs1_pc]; simpa [cProg, cTailOvInstr] using cFetch_tail_ov hload (j := 1) (by decide)
  have hst1 := step_ret cProg s1
  obtain ⟨s2, hs2⟩ : ∃ s2, s2 = cProg.evalInst cRet s1 := ⟨_, rfl⟩
  have hs2_pc : s2.pc = retPc := by rw [hs2, hst1.1, hs1_other 30#5 (by decide), hx30]
  have hs2_mem : s2.mem = s.mem := by rw [hs2, hst1.2.1, hs1_mem]
  have hs2_run : s2.status = .Running := by rw [hs2, hst1.2.2.1]; exact hs1_run
  have hs2_sp : s2.sp = s.sp := by rw [hs2, hst1.2.2.2.1]; exact hs1_sp
  have hs2_regs : ∀ k, s2.readReg64 (.gpr k) = s1.readReg64 (.gpr k) := fun k => by rw [hs2, hst1.2.2.2.2]
  have hev0 : mkEvent cRetMov4 s = ⟨s.pc, s.sp, [], none⟩ := rfl
  have hev1 : mkEvent cRet s1 = ⟨s1.pc, s.sp, [], none⟩ := by
    dsimp only [mkEvent, dataAccesses]; rw [hs1_sp]
  have hw1 : DWalk cProg mkEvent 0 s1 s2 [mkEvent cRet s1] :=
    hs2 ▸ .last hs1_run hf1 rfl (hs2 ▸ hs2_run)
  have hw0 : DWalk cProg mkEvent 0 s s2 (mkEvent cRetMov4 s :: [mkEvent cRet s1]) :=
    dwalk_step_nc_eq hrun hf0 rfl rfl hs1 hw1
  refine ⟨s2, _, hw0, hs2_pc, hs2_sp, hs2_run, ?_, ?_, ?_, hs2_mem, ?_, rfl, ?_⟩
  · intro k hk1 hk2
    change s2.readReg64 (.gpr (BitVec.ofNat 5 k)) = s.readReg64 (.gpr (BitVec.ofNat 5 k))
    rw [hs2_regs, hs1_other _ (gpr_preserved_ne hk1 hk2 0#5 (by decide))]
  · change s2.readReg64 (.gpr 18#5) = s.readReg64 (.gpr 18#5)
    rw [hs2_regs, hs1_other _ (by decide)]
  · change s2.readReg64 (.gpr 0#5) = 4#64
    rw [hs2_regs, hs1_x0]
  · rw [hev0, hev1]; simp
  · intro ev hev
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl
    · exact ⟨by rw [hev0], by rw [hev0]⟩
    · exact ⟨by rw [hev1], by rw [hev1]⟩

private theorem paymentAddr_succ (ca : CArgs) (idx : Nat) :
    addr (GetPendingBalanceToWithdrawForBuilder.paymentAddr ca idx) +
      BitVec.ofNat 64 GetPendingBalanceToWithdrawForBuilder.paymentMemBytes =
      addr (GetPendingBalanceToWithdrawForBuilder.paymentAddr ca (idx + 1)) := by
  unfold addr GetPendingBalanceToWithdrawForBuilder.paymentAddr
  rw [← BitVec.ofNat_add, Nat.mul_add, Nat.mul_one, Nat.add_assoc]

private theorem withdrawalAddr_succ (m : CMemory) (ca : CArgs) (idx : Nat) :
    addr (GetPendingBalanceToWithdrawForBuilder.withdrawalAddr m ca idx) +
      BitVec.ofNat 64 GetPendingBalanceToWithdrawForBuilder.withdrawalMemBytes =
      addr (GetPendingBalanceToWithdrawForBuilder.withdrawalAddr m ca (idx + 1)) := by
  unfold addr GetPendingBalanceToWithdrawForBuilder.withdrawalAddr
  rw [← BitVec.ofNat_add, Nat.mul_add, Nat.mul_one, Nat.add_assoc]

private theorem cLoop2_zero (cBase : BitVec 64) (m : CMemory) (ca : CArgs)
    (hfit_st : Fits ca.state (GetPendingBalanceToWithdrawForBuilder.beaconStateMinBytes ca.preset))
    (hfit_out : Fits ca.out 8)
    (hdisjOut : ∀ p, Within ca.out 8 p → ¬Within cBase.toNat (4 * (cPresetWords ca.preset).size) p)
    (mem0 : Arm64.Memory)
    (hload : (Arm64.Program.ofWords cBase (cPresetWords ca.preset).toList).CodeLoaded mem0)
    (hm_all : ∀ p, mem0.read8 p = m p)
    (hcanR_st : ∀ p, Within ca.state (GetPendingBalanceToWithdrawForBuilder.beaconStateMinBytes ca.preset) p →
      mem0.canRead p 1 = true)
    (hcanW_out : mem0.canWrite (addr ca.out) 8 = true)
    (retPc : BitVec 64) :
    ∀ idx acc,
      idx + (0 + 1) ≤ GetPendingBalanceToWithdrawForBuilder.paymentsCount ca.preset →
      acc < 2 ^ 64 →
      ∀ s : Arm64.State,
        s.status = .Running →
        s.pc = cBase + BitVec.ofNat 64 (4 * cLoop2Base ca.preset) →
        s.mem = mem0 →
        s.readReg64 (.gpr 1#5) = BitVec.ofNat 64 (GetPendingBalanceToWithdrawForBuilder.builderIndexVal m ca) →
        s.readReg64 (.gpr 2#5) = addr ca.out →
        s.readReg64 (.gpr 3#5) = BitVec.ofNat 64 acc →
        s.readReg64 (.gpr 4#5) = addr (GetPendingBalanceToWithdrawForBuilder.paymentAddr ca idx) →
        s.readReg64 (.gpr 5#5) = BitVec.ofNat 64 (0 + 1) →
        s.readReg64 (.gpr 30#5) = retPc →
        let cProg := Arm64.Program.ofWords cBase (cPresetWords ca.preset).toList
        ∃ f evs,
          DWalk cProg mkEvent 0 s f evs ∧
          f.pc = retPc ∧ f.sp = s.sp ∧ f.status = .Running ∧
          (∀ k, 19 ≤ k → k ≤ 29 → f.readReg64 (argReg k) = s.readReg64 (argReg k)) ∧
          f.readReg64 (argReg 18) = s.readReg64 (argReg 18) ∧
          evs.flatMap Event.accesses =
            cLoop2Accesses m ca acc idx 0 ++
              (match GetPendingBalanceToWithdrawForBuilder.paymentsLoopOutcome m ca acc idx (0 + 1) with
               | some _ => [⟨true, addr ca.out, 8⟩]
               | none => []) ∧
          evs.length =
            cLoop2Steps m ca acc idx 0 +
              (match GetPendingBalanceToWithdrawForBuilder.paymentsLoopOutcome m ca acc idx (0 + 1) with
               | some _ => 3
               | none => 2) ∧
          (∀ ev ∈ evs, ev.low = s.sp ∧ ev.target = none) ∧
          match GetPendingBalanceToWithdrawForBuilder.paymentsLoopOutcome m ca acc idx (0 + 1) with
          | some total =>
            total < 2 ^ 64 ∧
            f.readReg64 (argReg 0) = 0#64 ∧
            f.mem = mem0.write64 (addr ca.out) (BitVec.ofNat 64 total)
          | none =>
            f.readReg64 (argReg 0) = 4#64 ∧
            f.mem = mem0 := by
  let cProg := Arm64.Program.ofWords cBase (cPresetWords ca.preset).toList
  intro idx acc hbound hacc_lt s hrun hpc hmem hx1 hx2 hx3 hx4 hx5 hx30
  have hidx_lt : idx < GetPendingBalanceToWithdrawForBuilder.paymentsCount ca.preset := by omega
  have hpc_lt : GetPendingBalanceToWithdrawForBuilder.paymentsCount ca.preset ≤ 64 := by
    cases ca.preset <;> decide
  -- 0: ldr x6, [x4, #0x28]
  have hf0 : cProg.fetchMem s.mem s.pc = some cL2LdrIdx := by
    rw [hmem, hpc]; simpa [cProg, cLoop2Instr] using cFetch_loop2 hload (j := 0) (by decide)
  have hfit_pidx := cFits_payment_field ca hfit_st (off := GetPendingBalanceToWithdrawForBuilder.paymentBuilderIndexOffset) hidx_lt (by decide)
  have hcanR_pidx : s.mem.canRead (addr (GetPendingBalanceToWithdrawForBuilder.paymentAddr ca idx +
      GetPendingBalanceToWithdrawForBuilder.paymentBuilderIndexOffset)) 8 = true := by
    rw [hmem]
    exact canRead8_of_within mem0 _ _ hcanR_st _ hfit_pidx fun j hj =>
      cWithin_payment_field ca hfit_st hidx_lt _ (by decide) j hj
  have hea0 : s.readReg64 (.gpr 4#5) + 0x28#64 =
      addr (GetPendingBalanceToWithdrawForBuilder.paymentAddr ca idx +
        GetPendingBalanceToWithdrawForBuilder.paymentBuilderIndexOffset) := by
    rw [hx4]; unfold addr; rw [← BitVec.ofNat_add]; rfl
  have hread0 : s.mem.read64 (addr (GetPendingBalanceToWithdrawForBuilder.paymentAddr ca idx +
      GetPendingBalanceToWithdrawForBuilder.paymentBuilderIndexOffset)) =
      BitVec.ofNat 64 (GetPendingBalanceToWithdrawForBuilder.paymentBuilderIndex m ca idx) := by
    rw [hmem]; exact read64_eq_ofNat_u64At mem0 m hm_all _
  have hst0 := step_ldr_off cProg s 6#5 4#5 (by decide) 0x28#64 _ hea0 hcanR_pidx
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = cProg.evalInst cL2LdrIdx s := ⟨_, rfl⟩
  have hs1_pc : s1.pc = cBase + BitVec.ofNat 64 (4 * (cLoop2Base ca.preset + 1)) := by
    rw [hs1, hst0.1, hpc]; exact cPc_step cBase (cLoop2Base ca.preset + 0)
  have hs1_mem : s1.mem = mem0 := by rw [hs1, hst0.2.1, hmem]
  have hs1_run : s1.status = .Running := by rw [hs1, hst0.2.2.1]; exact hrun
  have hs1_sp : s1.sp = s.sp := by rw [hs1, hst0.2.2.2.1]
  have hs1_x6 : s1.readReg64 (.gpr 6#5) =
      BitVec.ofNat 64 (GetPendingBalanceToWithdrawForBuilder.paymentBuilderIndex m ca idx) := by
    rw [hs1, hst0.2.2.2.2.2.1, hread0]
  have hs1_other : ∀ k, k ≠ 6#5 → s1.readReg64 (.gpr k) = s.readReg64 (.gpr k) := fun k hk => by
    rw [hs1, hst0.2.2.2.2.2.2 _ hk]
  have hev0 : mkEvent cL2LdrIdx s =
      ⟨s.pc, s.sp, [⟨false, addr (GetPendingBalanceToWithdrawForBuilder.paymentAddr ca idx +
        GetPendingBalanceToWithdrawForBuilder.paymentBuilderIndexOffset), 8⟩], none⟩ :=
    mkEvent_ldr_off s 6#5 4#5 0x28#64 _ hea0
  -- 1: cmp x6, x1
  have hf1 : cProg.fetchMem s1.mem s1.pc = some cCmpIdx := by
    rw [hs1_mem, hs1_pc]; simpa [cProg, cLoop2Instr] using cFetch_loop2 hload (j := 1) (by decide)
  have hst1 := step_cmp_subs cProg s1 6#5 1#5
  obtain ⟨s2, hs2⟩ : ∃ s2, s2 = cProg.evalInst cCmpIdx s1 := ⟨_, rfl⟩
  have hs2_pc : s2.pc = cBase + BitVec.ofNat 64 (4 * (cLoop2Base ca.preset + 2)) := by
    rw [hs2, hst1.1, hs1_pc]; exact cPc_step cBase (cLoop2Base ca.preset + 1)
  have hs2_mem : s2.mem = mem0 := by rw [hs2, hst1.2.1, hs1_mem]
  have hs2_run : s2.status = .Running := by rw [hs2, hst1.2.2.1]; exact hs1_run
  have hs2_sp : s2.sp = s.sp := by rw [hs2, hst1.2.2.2.1]; exact hs1_sp
  have hbi_lt : GetPendingBalanceToWithdrawForBuilder.paymentBuilderIndex m ca idx < 2 ^ 64 := u64At_lt m _
  have hbval_lt : GetPendingBalanceToWithdrawForBuilder.builderIndexVal m ca < 2 ^ 64 := u64At_lt m _
  have hs2_z : s2.pstate.z = decide (GetPendingBalanceToWithdrawForBuilder.paymentBuilderIndex m ca idx =
      GetPendingBalanceToWithdrawForBuilder.builderIndexVal m ca) := by
    rw [hs2, hst1.2.2.2.2.1, hs1_x6, hs1_other 1#5 (by decide), hx1]
    apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
    exact ⟨fun h => by
        have ht := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hbi_lt, Nat.mod_eq_of_lt hbval_lt] at ht
        exact ht,
      fun h => congrArg (BitVec.ofNat 64) h⟩
  have hs2_regs : ∀ k, s2.readReg64 (.gpr k) = s1.readReg64 (.gpr k) := fun k => by rw [hs2, hst1.2.2.2.2.2]
  have hev1 : mkEvent cCmpIdx s1 = ⟨s1.pc, s.sp, [], none⟩ := by
    dsimp only [mkEvent, dataAccesses]; rw [hs1_sp]
  -- 2: b.ne +0x10
  have hf2 : cProg.fetchMem s2.mem s2.pc = some cBneNext := by
    rw [hs2_mem, hs2_pc]; simpa [cProg, cLoop2Instr] using cFetch_loop2 hload (j := 2) (by decide)
  have hst2 := step_bcond_ne cProg s2 0x10#64
  obtain ⟨s3, hs3⟩ : ∃ s3, s3 = cProg.evalInst cBneNext s2 := ⟨_, rfl⟩
  have hs3_mem : s3.mem = mem0 := by rw [hs3, hst2.2.1, hs2_mem]
  have hs3_run : s3.status = .Running := by rw [hs3, hst2.2.2.1]; exact hs2_run
  have hs3_sp : s3.sp = s.sp := by rw [hs3, hst2.2.2.2.1]; exact hs2_sp
  have hs3_regs : ∀ k, s3.readReg64 (.gpr k) = s1.readReg64 (.gpr k) := fun k => by
    rw [hs3, hst2.2.2.2.2.2, hs2_regs]
  have hev2 : mkEvent cBneNext s2 = ⟨s2.pc, s.sp, [], none⟩ := by
    dsimp only [mkEvent, dataAccesses]; rw [hs2_sp]
  by_cases hmatch : GetPendingBalanceToWithdrawForBuilder.paymentBuilderIndex m ca idx =
      GetPendingBalanceToWithdrawForBuilder.builderIndexVal m ca
  · have hz_t : s2.pstate.z = true := by rw [hs2_z]; simp [hmatch]
    have hs3_pc : s3.pc = cBase + BitVec.ofNat 64 (4 * (cLoop2Base ca.preset + 3)) := by
      rw [hs3, hst2.1, hz_t]; simp only [Bool.not_true]
      rw [hs2_pc]; exact cPc_step cBase (cLoop2Base ca.preset + 2)
    -- 3: ldr x6, [x4, #0x20]
    have hf3 : cProg.fetchMem s3.mem s3.pc = some cL2LdrAmt := by
      rw [hs3_mem, hs3_pc]; simpa [cProg, cLoop2Instr] using cFetch_loop2 hload (j := 3) (by decide)
    have hfit_pamt := cFits_payment_field ca hfit_st (off := GetPendingBalanceToWithdrawForBuilder.paymentAmountOffset) hidx_lt (by decide)
    have hcanR_pamt : s3.mem.canRead (addr (GetPendingBalanceToWithdrawForBuilder.paymentAddr ca idx +
        GetPendingBalanceToWithdrawForBuilder.paymentAmountOffset)) 8 = true := by
      rw [hs3_mem]
      exact canRead8_of_within mem0 _ _ hcanR_st _ hfit_pamt fun j hj =>
        cWithin_payment_field ca hfit_st hidx_lt _ (by decide) j hj
    have hea3 : s3.readReg64 (.gpr 4#5) + 0x20#64 =
        addr (GetPendingBalanceToWithdrawForBuilder.paymentAddr ca idx +
          GetPendingBalanceToWithdrawForBuilder.paymentAmountOffset) := by
      rw [hs3_regs, hs1_other 4#5 (by decide), hx4]; unfold addr; rw [← BitVec.ofNat_add]; rfl
    have hread3 : s3.mem.read64 (addr (GetPendingBalanceToWithdrawForBuilder.paymentAddr ca idx +
        GetPendingBalanceToWithdrawForBuilder.paymentAmountOffset)) =
        BitVec.ofNat 64 (GetPendingBalanceToWithdrawForBuilder.paymentAmount m ca idx) := by
      rw [hs3_mem]; exact read64_eq_ofNat_u64At mem0 m hm_all _
    have hst3 := step_ldr_off cProg s3 6#5 4#5 (by decide) 0x20#64 _ hea3 hcanR_pamt
    obtain ⟨s4, hs4⟩ : ∃ s4, s4 = cProg.evalInst cL2LdrAmt s3 := ⟨_, rfl⟩
    have hs4_pc : s4.pc = cBase + BitVec.ofNat 64 (4 * (cLoop2Base ca.preset + 4)) := by
      rw [hs4, hst3.1, hs3_pc]; exact cPc_step cBase (cLoop2Base ca.preset + 3)
    have hs4_mem : s4.mem = mem0 := by rw [hs4, hst3.2.1, hs3_mem]
    have hs4_run : s4.status = .Running := by rw [hs4, hst3.2.2.1]; exact hs3_run
    have hs4_sp : s4.sp = s.sp := by rw [hs4, hst3.2.2.2.1]; exact hs3_sp
    have hs4_x6 : s4.readReg64 (.gpr 6#5) =
        BitVec.ofNat 64 (GetPendingBalanceToWithdrawForBuilder.paymentAmount m ca idx) := by
      rw [hs4, hst3.2.2.2.2.2.1, hread3]
    have hs4_other : ∀ k, k ≠ 6#5 → s4.readReg64 (.gpr k) = s.readReg64 (.gpr k) := fun k hk => by
      rw [hs4, hst3.2.2.2.2.2.2 _ hk, hs3_regs, hs1_other _ hk]
    have hev3 : mkEvent cL2LdrAmt s3 =
        ⟨s3.pc, s.sp, [⟨false, addr (GetPendingBalanceToWithdrawForBuilder.paymentAddr ca idx +
          GetPendingBalanceToWithdrawForBuilder.paymentAmountOffset), 8⟩], none⟩ := by
      rw [← hs3_sp]; exact mkEvent_ldr_off s3 6#5 4#5 0x20#64 _ hea3
    -- 4: adds x3, x3, x6
    have hf4 : cProg.fetchMem s4.mem s4.pc = some cAddsAcc := by
      rw [hs4_mem, hs4_pc]; simpa [cProg, cLoop2Instr] using cFetch_loop2 hload (j := 4) (by decide)
    have hst4 := step_adds_shift cProg s4 3#5 3#5 6#5 (by decide)
    obtain ⟨s5, hs5⟩ : ∃ s5, s5 = cProg.evalInst cAddsAcc s4 := ⟨_, rfl⟩
    have hs5_pc : s5.pc = cBase + BitVec.ofNat 64 (4 * (cLoop2Base ca.preset + 5)) := by
      rw [hs5, hst4.1, hs4_pc]; exact cPc_step cBase (cLoop2Base ca.preset + 4)
    have hs5_mem : s5.mem = mem0 := by rw [hs5, hst4.2.1, hs4_mem]
    have hs5_run : s5.status = .Running := by rw [hs5, hst4.2.2.1]; exact hs4_run
    have hs5_sp : s5.sp = s.sp := by rw [hs5, hst4.2.2.2.1]; exact hs4_sp
    have hamt_lt : GetPendingBalanceToWithdrawForBuilder.paymentAmount m ca idx < 2 ^ 64 := u64At_lt m _
    have hs5_c : s5.pstate.c = decide (2 ^ 64 ≤ acc + GetPendingBalanceToWithdrawForBuilder.paymentAmount m ca idx) := by
      rw [hs5, hst4.2.2.2.2.1, hs4_other 3#5 (by decide), hx3, hs4_x6, BitVec.toNat_ofNat,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt hacc_lt, Nat.mod_eq_of_lt hamt_lt]
    have hs5_x3 : s5.readReg64 (.gpr 3#5) =
        BitVec.ofNat 64 (acc + GetPendingBalanceToWithdrawForBuilder.paymentAmount m ca idx) := by
      rw [hs5, hst4.2.2.2.2.2.1, hs4_other 3#5 (by decide), hx3, hs4_x6, ← BitVec.ofNat_add]
    have hs5_other : ∀ k, k ≠ 3#5 → k ≠ 6#5 → s5.readReg64 (.gpr k) = s.readReg64 (.gpr k) :=
      fun k hk3 hk6 => by rw [hs5, hst4.2.2.2.2.2.2 _ hk3, hs4_other _ hk6]
    have hev4 : mkEvent cAddsAcc s4 = ⟨s4.pc, s.sp, [], none⟩ := by
      dsimp only [mkEvent, dataAccesses]; rw [hs4_sp]
    -- 5: b.cs +0x1c
    have hf5 : cProg.fetchMem s5.mem s5.pc = some cL2BhsOv := by
      rw [hs5_mem, hs5_pc]; simpa [cProg, cLoop2Instr] using cFetch_loop2 hload (j := 5) (by decide)
    have hst5 := step_bcond_cs cProg s5 0x1c#64
    obtain ⟨s6, hs6⟩ : ∃ s6, s6 = cProg.evalInst cL2BhsOv s5 := ⟨_, rfl⟩
    have hs6_mem : s6.mem = mem0 := by rw [hs6, hst5.2.1, hs5_mem]
    have hs6_run : s6.status = .Running := by rw [hs6, hst5.2.2.1]; exact hs5_run
    have hs6_sp : s6.sp = s.sp := by rw [hs6, hst5.2.2.2.1]; exact hs5_sp
    have hs6_regs : ∀ k, s6.readReg64 (.gpr k) = s5.readReg64 (.gpr k) := fun k => by rw [hs6, hst5.2.2.2.2.2]
    have hev5 : mkEvent cL2BhsOv s5 = ⟨s5.pc, s.sp, [], none⟩ := by
      dsimp only [mkEvent, dataAccesses]; rw [hs5_sp]
    by_cases hov : acc + GetPendingBalanceToWithdrawForBuilder.paymentAmount m ca idx < 2 ^ 64
    · have hc_f : s5.pstate.c = false := by rw [hs5_c]; exact decide_eq_false (by omega)
      have hs6_pc : s6.pc = cBase + BitVec.ofNat 64 (4 * (cLoop2Base ca.preset + 6)) := by
        rw [hs6, hst5.1, hc_f]; simp only [Bool.false_eq_true, ite_false]
        rw [hs5_pc]; exact cPc_step cBase (cLoop2Base ca.preset + 5)
      -- 6: add x4, x4, #0x38
      have hf6 : cProg.fetchMem s6.mem s6.pc = some cL2AddPtr := by
        rw [hs6_mem, hs6_pc]; simpa [cProg, cLoop2Instr] using cFetch_loop2 hload (j := 6) (by decide)
      have hst6 := step_add_imm cProg s6 4#5 4#5 (by decide) 0x038#12
      obtain ⟨s7, hs7⟩ : ∃ s7, s7 = cProg.evalInst cL2AddPtr s6 := ⟨_, rfl⟩
      have hs7_pc : s7.pc = cBase + BitVec.ofNat 64 (4 * (cLoop2Base ca.preset + 7)) := by
        rw [hs7, hst6.1, hs6_pc]; exact cPc_step cBase (cLoop2Base ca.preset + 6)
      have hs7_mem : s7.mem = mem0 := by rw [hs7, hst6.2.1, hs6_mem]
      have hs7_run : s7.status = .Running := by rw [hs7, hst6.2.2.1]; exact hs6_run
      have hs7_sp : s7.sp = s.sp := by rw [hs7, hst6.2.2.2.1]; exact hs6_sp
      have hs7_other : ∀ k, k ≠ 4#5 → s7.readReg64 (.gpr k) = s6.readReg64 (.gpr k) := fun k hk => by
        rw [hs7, hst6.2.2.2.2.2.2 _ hk]
      have hev6 : mkEvent cL2AddPtr s6 = ⟨s6.pc, s.sp, [], none⟩ := by
        dsimp only [mkEvent, dataAccesses]; rw [hs6_sp]
      -- 7: subs x5, x5, #1
      have hf7 : cProg.fetchMem s7.mem s7.pc = some cL2SubsCnt := by
        rw [hs7_mem, hs7_pc]; simpa [cProg, cLoop2Instr] using cFetch_loop2 hload (j := 7) (by decide)
      have hst7 := step_subs_imm1 cProg s7 5#5 5#5 (by decide)
      obtain ⟨s8, hs8⟩ : ∃ s8, s8 = cProg.evalInst cL2SubsCnt s7 := ⟨_, rfl⟩
      have hs8_pc : s8.pc = cBase + BitVec.ofNat 64 (4 * (cLoop2Base ca.preset + 8)) := by
        rw [hs8, hst7.1, hs7_pc]; exact cPc_step cBase (cLoop2Base ca.preset + 7)
      have hs8_mem : s8.mem = mem0 := by rw [hs8, hst7.2.1, hs7_mem]
      have hs8_run : s8.status = .Running := by rw [hs8, hst7.2.2.1]; exact hs7_run
      have hs8_sp : s8.sp = s.sp := by rw [hs8, hst7.2.2.2.1]; exact hs7_sp
      have hs8_z : s8.pstate.z = true := by
        rw [hs8, hst7.2.2.2.2.1, hs7_other 5#5 (by decide), hs6_regs, hs5_other 5#5 (by decide) (by decide), hx5]
        rfl
      have hs8_other : ∀ k, k ≠ 5#5 → k ≠ 4#5 → s8.readReg64 (.gpr k) = s6.readReg64 (.gpr k) :=
        fun k hk5 hk4 => by rw [hs8, hst7.2.2.2.2.2.2 _ hk5, hs7_other _ hk4]
      have hev7 : mkEvent cL2SubsCnt s7 = ⟨s7.pc, s.sp, [], none⟩ := by
        dsimp only [mkEvent, dataAccesses]; rw [hs7_sp]
      -- 8: b.ne -0x20 (not taken -> cTailOkBase)
      have hf8 : cProg.fetchMem s8.mem s8.pc = some cL2BneLoop := by
        rw [hs8_mem, hs8_pc]; simpa [cProg, cLoop2Instr] using cFetch_loop2 hload (j := 8) (by decide)
      have hst8 := step_bcond_ne cProg s8 0xffffffffffffffe0#64
      obtain ⟨s9, hs9⟩ : ∃ s9, s9 = cProg.evalInst cL2BneLoop s8 := ⟨_, rfl⟩
      have hs9_pc : s9.pc = cBase + BitVec.ofNat 64 (4 * cTailOkBase ca.preset) := by
        rw [hs9, hst8.1, hs8_z]; simp only [Bool.not_true]
        rw [hs8_pc]; exact cPc_l2_done cBase ca.preset
      have hs9_mem : s9.mem = mem0 := by rw [hs9, hst8.2.1, hs8_mem]
      have hs9_run : s9.status = .Running := by rw [hs9, hst8.2.2.1]; exact hs8_run
      have hs9_sp : s9.sp = s.sp := by rw [hs9, hst8.2.2.2.1]; exact hs8_sp
      have hs9_regs : ∀ k, s9.readReg64 (.gpr k) = s8.readReg64 (.gpr k) := fun k => by rw [hs9, hst8.2.2.2.2.2]
      have hev8 : mkEvent cL2BneLoop s8 = ⟨s8.pc, s.sp, [], none⟩ := by
        dsimp only [mkEvent, dataAccesses]; rw [hs8_sp]
      obtain ⟨f, restEvs, hw_tail, hf_pc, hf_sp, hf_run, hf_sav, hf_18, hf_0, hf_mem, hacc_tail, hlen_tail, hev_tail⟩ :=
        cTail_ok_eval cBase m ca hfit_out hdisjOut
          (acc + GetPendingBalanceToWithdrawForBuilder.paymentAmount m ca idx) hov s9
          hs9_run hs9_pc (hs9_mem ▸ hload) (hs9_mem ▸ hcanW_out)
          (by rw [hs9_regs, hs8_other 2#5 (by decide) (by decide), hs6_regs, hs5_other 2#5 (by decide) (by decide), hx2])
          (by rw [hs9_regs, hs8_other 3#5 (by decide) (by decide), hs6_regs, hs5_x3])
          retPc (by rw [hs9_regs, hs8_other 30#5 (by decide) (by decide), hs6_regs, hs5_other 30#5 (by decide) (by decide), hx30])
      have hw0 : DWalk cProg mkEvent 0 s f
          (mkEvent cL2LdrIdx s :: mkEvent cCmpIdx s1 :: mkEvent cBneNext s2 :: mkEvent cL2LdrAmt s3 ::
           mkEvent cAddsAcc s4 :: mkEvent cL2BhsOv s5 :: mkEvent cL2AddPtr s6 :: mkEvent cL2SubsCnt s7 ::
           mkEvent cL2BneLoop s8 :: restEvs) :=
        dwalk_step_nc_eq hrun hf0 rfl rfl hs1 <|
        dwalk_step_nc_eq hs1_run hf1 rfl rfl hs2 <|
        dwalk_step_nc_eq hs2_run hf2 rfl rfl hs3 <|
        dwalk_step_nc_eq hs3_run hf3 rfl rfl hs4 <|
        dwalk_step_nc_eq hs4_run hf4 rfl rfl hs5 <|
        dwalk_step_nc_eq hs5_run hf5 rfl rfl hs6 <|
        dwalk_step_nc_eq hs6_run hf6 rfl rfl hs7 <|
        dwalk_step_nc_eq hs7_run hf7 rfl rfl hs8 <|
        dwalk_step_nc_eq hs8_run hf8 rfl rfl hs9 hw_tail
      have hout_eq : GetPendingBalanceToWithdrawForBuilder.paymentsLoopOutcome m ca acc idx 1 =
          some (acc + GetPendingBalanceToWithdrawForBuilder.paymentAmount m ca idx) := by
        simp [GetPendingBalanceToWithdrawForBuilder.paymentsLoopOutcome, hmatch, hov]
      refine ⟨f, _, hw0, hf_pc, hf_sp.trans hs9_sp, hf_run, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro k hk1 hk2
        rw [hf_sav k hk1 hk2]
        change s9.readReg64 (.gpr (BitVec.ofNat 5 k)) = s.readReg64 (.gpr (BitVec.ofNat 5 k))
        rw [hs9_regs,
          hs8_other _ (gpr_preserved_ne hk1 hk2 5#5 (by decide)) (gpr_preserved_ne hk1 hk2 4#5 (by decide)),
          hs6_regs, hs5_other _ (gpr_preserved_ne hk1 hk2 3#5 (by decide)) (gpr_preserved_ne hk1 hk2 6#5 (by decide))]
      · rw [hf_18]
        change s9.readReg64 (.gpr 18#5) = s.readReg64 (.gpr 18#5)
        rw [hs9_regs, hs8_other _ (by decide) (by decide), hs6_regs, hs5_other _ (by decide) (by decide)]
      · rw [hout_eq]; dsimp only [cLoop2Accesses]
        simp only [hmatch, ite_true]
        rw [List.flatMap_cons, List.flatMap_cons, List.flatMap_cons, List.flatMap_cons, List.flatMap_cons,
          List.flatMap_cons, List.flatMap_cons, List.flatMap_cons, List.flatMap_cons,
          hev0, hev1, hev2, hev3, hev4, hev5, hev6, hev7, hev8, hacc_tail]; simp only [List.nil_append, List.cons_append]
      · rw [hout_eq]; dsimp only [cLoop2Steps]
        simp only [hmatch, ite_true, hov]
        repeat' rw [List.length_cons]
        rw [hlen_tail]; try ac_rfl
      · intro ev hev
        simp only [List.mem_cons] at hev
        rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hrest
        · exact ⟨by rw [hev0], by rw [hev0]⟩
        · exact ⟨by rw [hev1], by rw [hev1]⟩
        · exact ⟨by rw [hev2], by rw [hev2]⟩
        · exact ⟨by rw [hev3], by rw [hev3]⟩
        · exact ⟨by rw [hev4], by rw [hev4]⟩
        · exact ⟨by rw [hev5], by rw [hev5]⟩
        · exact ⟨by rw [hev6], by rw [hev6]⟩
        · exact ⟨by rw [hev7], by rw [hev7]⟩
        · exact ⟨by rw [hev8], by rw [hev8]⟩
        · obtain ⟨hl, ht⟩ := hev_tail ev hrest
          exact ⟨hl.trans hs9_sp, ht⟩
      · rw [hout_eq]; dsimp only
        exact ⟨hov, hf_0, by rw [hf_mem, hs9_mem]⟩
    · have hc_t : s5.pstate.c = true := by rw [hs5_c]; exact decide_eq_true (by omega)
      have hs6_pc : s6.pc = cBase + BitVec.ofNat 64 (4 * cTailOvBase ca.preset) := by
        rw [hs6, hst5.1, hc_t]; simp only [ite_true]; rw [hs5_pc]; exact cPc_l2_bhs_ov cBase ca.preset
      obtain ⟨f, restEvs, hw_tail, hf_pc, hf_sp, hf_run, hf_sav, hf_18, hf_0, hf_mem, hacc_tail, hlen_tail, hev_tail⟩ :=
        cTail_ov_eval cBase ca.preset s6 hs6_run hs6_pc (hs6_mem ▸ hload) retPc
          (by rw [hs6_regs, hs5_other 30#5 (by decide) (by decide), hx30])
      have hw0 : DWalk cProg mkEvent 0 s f
          (mkEvent cL2LdrIdx s :: mkEvent cCmpIdx s1 :: mkEvent cBneNext s2 :: mkEvent cL2LdrAmt s3 ::
           mkEvent cAddsAcc s4 :: mkEvent cL2BhsOv s5 :: restEvs) :=
        dwalk_step_nc_eq hrun hf0 rfl rfl hs1 <|
        dwalk_step_nc_eq hs1_run hf1 rfl rfl hs2 <|
        dwalk_step_nc_eq hs2_run hf2 rfl rfl hs3 <|
        dwalk_step_nc_eq hs3_run hf3 rfl rfl hs4 <|
        dwalk_step_nc_eq hs4_run hf4 rfl rfl hs5 <|
        dwalk_step_nc_eq hs5_run hf5 rfl rfl hs6 hw_tail
      have hout_eq : GetPendingBalanceToWithdrawForBuilder.paymentsLoopOutcome m ca acc idx 1 = none := by
        simp [GetPendingBalanceToWithdrawForBuilder.paymentsLoopOutcome, hmatch, hov]
      refine ⟨f, _, hw0, hf_pc, hf_sp.trans hs6_sp, hf_run, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro k hk1 hk2
        rw [hf_sav k hk1 hk2]
        change s6.readReg64 (.gpr (BitVec.ofNat 5 k)) = s.readReg64 (.gpr (BitVec.ofNat 5 k))
        rw [hs6_regs,
          hs5_other _ (gpr_preserved_ne hk1 hk2 3#5 (by decide)) (gpr_preserved_ne hk1 hk2 6#5 (by decide))]
      · rw [hf_18]
        change s6.readReg64 (.gpr 18#5) = s.readReg64 (.gpr 18#5)
        rw [hs6_regs, hs5_other _ (by decide) (by decide)]
      · rw [hout_eq]; dsimp only [cLoop2Accesses]
        simp only [hmatch, ite_true]
        rw [List.flatMap_cons, List.flatMap_cons, List.flatMap_cons, List.flatMap_cons, List.flatMap_cons,
          List.flatMap_cons, hev0, hev1, hev2, hev3, hev4, hev5, hacc_tail]
        simp only [List.nil_append, List.append_nil, List.cons_append]
      · rw [hout_eq]; dsimp only [cLoop2Steps]
        simp only [hmatch, ite_true, hov, ite_false]
        repeat' rw [List.length_cons]
        rw [hlen_tail]
      · intro ev hev
        simp only [List.mem_cons] at hev
        rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | hrest
        · exact ⟨by rw [hev0], by rw [hev0]⟩
        · exact ⟨by rw [hev1], by rw [hev1]⟩
        · exact ⟨by rw [hev2], by rw [hev2]⟩
        · exact ⟨by rw [hev3], by rw [hev3]⟩
        · exact ⟨by rw [hev4], by rw [hev4]⟩
        · exact ⟨by rw [hev5], by rw [hev5]⟩
        · obtain ⟨hl, ht⟩ := hev_tail ev hrest
          exact ⟨hl.trans hs6_sp, ht⟩
      · rw [hout_eq]; exact ⟨hf_0, hf_mem.trans hs6_mem⟩
  · have hz_f : s2.pstate.z = false := by rw [hs2_z]; simp [hmatch]
    have hs3_pc : s3.pc = cBase + BitVec.ofNat 64 (4 * (cLoop2Base ca.preset + 6)) := by
      rw [hs3, hst2.1, hz_f]; simp only [Bool.not_false, ite_true]; rw [hs2_pc]; exact cPc_l2_bne_next cBase ca.preset
    -- 6: add x4, x4, #0x38
    have hf6 : cProg.fetchMem s3.mem s3.pc = some cL2AddPtr := by
      rw [hs3_mem, hs3_pc]; simpa [cProg, cLoop2Instr] using cFetch_loop2 hload (j := 6) (by decide)
    have hst6 := step_add_imm cProg s3 4#5 4#5 (by decide) 0x038#12
    obtain ⟨s7, hs7⟩ : ∃ s7, s7 = cProg.evalInst cL2AddPtr s3 := ⟨_, rfl⟩
    have hs7_pc : s7.pc = cBase + BitVec.ofNat 64 (4 * (cLoop2Base ca.preset + 7)) := by
      rw [hs7, hst6.1, hs3_pc]; exact cPc_step cBase (cLoop2Base ca.preset + 6)
    have hs7_mem : s7.mem = mem0 := by rw [hs7, hst6.2.1, hs3_mem]
    have hs7_run : s7.status = .Running := by rw [hs7, hst6.2.2.1]; exact hs3_run
    have hs7_sp : s7.sp = s.sp := by rw [hs7, hst6.2.2.2.1]; exact hs3_sp
    have hs7_other' : ∀ k, k ≠ 4#5 → k ≠ 6#5 → s7.readReg64 (.gpr k) = s.readReg64 (.gpr k) :=
      fun k hk4 hk6 => by rw [hs7, hst6.2.2.2.2.2.2 _ hk4, hs3_regs, hs1_other _ hk6]
    have hev6 : mkEvent cL2AddPtr s3 = ⟨s3.pc, s.sp, [], none⟩ := by
      dsimp only [mkEvent, dataAccesses]; rw [hs3_sp]
    -- 7: subs x5, x5, #1
    have hf7 : cProg.fetchMem s7.mem s7.pc = some cL2SubsCnt := by
      rw [hs7_mem, hs7_pc]; simpa [cProg, cLoop2Instr] using cFetch_loop2 hload (j := 7) (by decide)
    have hst7 := step_subs_imm1 cProg s7 5#5 5#5 (by decide)
    obtain ⟨s8, hs8⟩ : ∃ s8, s8 = cProg.evalInst cL2SubsCnt s7 := ⟨_, rfl⟩
    have hs8_pc : s8.pc = cBase + BitVec.ofNat 64 (4 * (cLoop2Base ca.preset + 8)) := by
      rw [hs8, hst7.1, hs7_pc]; exact cPc_step cBase (cLoop2Base ca.preset + 7)
    have hs8_mem : s8.mem = mem0 := by rw [hs8, hst7.2.1, hs7_mem]
    have hs8_run : s8.status = .Running := by rw [hs8, hst7.2.2.1]; exact hs7_run
    have hs8_sp : s8.sp = s.sp := by rw [hs8, hst7.2.2.2.1]; exact hs7_sp
    have hs8_z : s8.pstate.z = true := by
      rw [hs8, hst7.2.2.2.2.1, hs7_other' 5#5 (by decide) (by decide), hx5]; rfl
    have hs8_other : ∀ k, k ≠ 5#5 → k ≠ 4#5 → k ≠ 6#5 → s8.readReg64 (.gpr k) = s.readReg64 (.gpr k) :=
      fun k hk5 hk4 hk6 => by rw [hs8, hst7.2.2.2.2.2.2 _ hk5, hs7_other' _ hk4 hk6]
    have hev7 : mkEvent cL2SubsCnt s7 = ⟨s7.pc, s.sp, [], none⟩ := by
      dsimp only [mkEvent, dataAccesses]; rw [hs7_sp]
    -- 8: b.ne -0x20
    have hf8 : cProg.fetchMem s8.mem s8.pc = some cL2BneLoop := by
      rw [hs8_mem, hs8_pc]; simpa [cProg, cLoop2Instr] using cFetch_loop2 hload (j := 8) (by decide)
    have hst8 := step_bcond_ne cProg s8 0xffffffffffffffe0#64
    obtain ⟨s9, hs9⟩ : ∃ s9, s9 = cProg.evalInst cL2BneLoop s8 := ⟨_, rfl⟩
    have hs9_pc : s9.pc = cBase + BitVec.ofNat 64 (4 * cTailOkBase ca.preset) := by
      rw [hs9, hst8.1, hs8_z]; simp only [Bool.not_true]
      rw [hs8_pc]; exact cPc_l2_done cBase ca.preset
    have hs9_mem : s9.mem = mem0 := by rw [hs9, hst8.2.1, hs8_mem]
    have hs9_run : s9.status = .Running := by rw [hs9, hst8.2.2.1]; exact hs8_run
    have hs9_sp : s9.sp = s.sp := by rw [hs9, hst8.2.2.2.1]; exact hs8_sp
    have hs9_regs : ∀ k, s9.readReg64 (.gpr k) = s8.readReg64 (.gpr k) := fun k => by rw [hs9, hst8.2.2.2.2.2]
    have hev8 : mkEvent cL2BneLoop s8 = ⟨s8.pc, s.sp, [], none⟩ := by
      dsimp only [mkEvent, dataAccesses]; rw [hs8_sp]
    obtain ⟨f, restEvs, hw_tail, hf_pc, hf_sp, hf_run, hf_sav, hf_18, hf_0, hf_mem, hacc_tail, hlen_tail, hev_tail⟩ :=
      cTail_ok_eval cBase m ca hfit_out hdisjOut acc hacc_lt s9
        hs9_run hs9_pc (hs9_mem ▸ hload) (hs9_mem ▸ hcanW_out)
        (by rw [hs9_regs, hs8_other 2#5 (by decide) (by decide) (by decide), hx2])
        (by rw [hs9_regs, hs8_other 3#5 (by decide) (by decide) (by decide), hx3])
        retPc (by rw [hs9_regs, hs8_other 30#5 (by decide) (by decide) (by decide), hx30])
    have hw0 : DWalk cProg mkEvent 0 s f
        (mkEvent cL2LdrIdx s :: mkEvent cCmpIdx s1 :: mkEvent cBneNext s2 ::
         mkEvent cL2AddPtr s3 :: mkEvent cL2SubsCnt s7 :: mkEvent cL2BneLoop s8 :: restEvs) :=
      dwalk_step_nc_eq hrun hf0 rfl rfl hs1 <|
      dwalk_step_nc_eq hs1_run hf1 rfl rfl hs2 <|
      dwalk_step_nc_eq hs2_run hf2 rfl rfl hs3 <|
      dwalk_step_nc_eq hs3_run hf6 rfl rfl hs7 <|
      dwalk_step_nc_eq hs7_run hf7 rfl rfl hs8 <|
      dwalk_step_nc_eq hs8_run hf8 rfl rfl hs9 hw_tail
    have hout_eq : GetPendingBalanceToWithdrawForBuilder.paymentsLoopOutcome m ca acc idx 1 = some acc := by
      simp [GetPendingBalanceToWithdrawForBuilder.paymentsLoopOutcome, hmatch]
    refine ⟨f, _, hw0, hf_pc, hf_sp.trans hs9_sp, hf_run, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k hk1 hk2
      rw [hf_sav k hk1 hk2]
      change s9.readReg64 (.gpr (BitVec.ofNat 5 k)) = s.readReg64 (.gpr (BitVec.ofNat 5 k))
      rw [hs9_regs,
        hs8_other _ (gpr_preserved_ne hk1 hk2 5#5 (by decide)) (gpr_preserved_ne hk1 hk2 4#5 (by decide))
          (gpr_preserved_ne hk1 hk2 6#5 (by decide))]
    · rw [hf_18]
      change s9.readReg64 (.gpr 18#5) = s.readReg64 (.gpr 18#5)
      rw [hs9_regs, hs8_other _ (by decide) (by decide) (by decide)]
    · rw [hout_eq]; dsimp only [cLoop2Accesses]
      simp only [hmatch, ite_false]
      rw [List.flatMap_cons, List.flatMap_cons, List.flatMap_cons, List.flatMap_cons, List.flatMap_cons,
        List.flatMap_cons, hev0, hev1, hev2, hev6, hev7, hev8, hacc_tail]; simp only [List.nil_append, List.cons_append]
    · rw [hout_eq]; dsimp only [cLoop2Steps]
      simp only [hmatch, ite_false]
      repeat' rw [List.length_cons]
      rw [hlen_tail]; try ac_rfl
    · intro ev hev
      simp only [List.mem_cons] at hev
      rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | hrest
      · exact ⟨by rw [hev0], by rw [hev0]⟩
      · exact ⟨by rw [hev1], by rw [hev1]⟩
      · exact ⟨by rw [hev2], by rw [hev2]⟩
      · exact ⟨by rw [hev6], by rw [hev6]⟩
      · exact ⟨by rw [hev7], by rw [hev7]⟩
      · exact ⟨by rw [hev8], by rw [hev8]⟩
      · obtain ⟨hl, ht⟩ := hev_tail ev hrest
        exact ⟨hl.trans hs9_sp, ht⟩
    · rw [hout_eq]; dsimp only
      exact ⟨hacc_lt, hf_0, by rw [hf_mem, hs9_mem]⟩

private theorem cLoop2_succ_match (cBase : BitVec 64) (m : CMemory) (ca : CArgs)
    (hfit_st : Fits ca.state (GetPendingBalanceToWithdrawForBuilder.beaconStateMinBytes ca.preset))
    (_hfit_out : Fits ca.out 8)
    (_hdisjOut : ∀ p, Within ca.out 8 p → ¬Within cBase.toNat (4 * (cPresetWords ca.preset).size) p)
    (mem0 : Arm64.Memory)
    (hload : (Arm64.Program.ofWords cBase (cPresetWords ca.preset).toList).CodeLoaded mem0)
    (hm_all : ∀ p, mem0.read8 p = m p)
    (hcanR_st : ∀ p, Within ca.state (GetPendingBalanceToWithdrawForBuilder.beaconStateMinBytes ca.preset) p →
      mem0.canRead p 1 = true)
    (_hcanW_out : mem0.canWrite (addr ca.out) 8 = true)
    (retPc : BitVec 64)
    (rem' : Nat)
    (ih : ∀ idx acc,
      idx + (rem' + 1) ≤ GetPendingBalanceToWithdrawForBuilder.paymentsCount ca.preset →
      acc < 2 ^ 64 →
      ∀ s : Arm64.State,
        s.status = .Running →
        s.pc = cBase + BitVec.ofNat 64 (4 * cLoop2Base ca.preset) →
        s.mem = mem0 →
        s.readReg64 (.gpr 1#5) = BitVec.ofNat 64 (GetPendingBalanceToWithdrawForBuilder.builderIndexVal m ca) →
        s.readReg64 (.gpr 2#5) = addr ca.out →
        s.readReg64 (.gpr 3#5) = BitVec.ofNat 64 acc →
        s.readReg64 (.gpr 4#5) = addr (GetPendingBalanceToWithdrawForBuilder.paymentAddr ca idx) →
        s.readReg64 (.gpr 5#5) = BitVec.ofNat 64 (rem' + 1) →
        s.readReg64 (.gpr 30#5) = retPc →
        let cProg := Arm64.Program.ofWords cBase (cPresetWords ca.preset).toList
        ∃ f evs,
          DWalk cProg mkEvent 0 s f evs ∧
          f.pc = retPc ∧ f.sp = s.sp ∧ f.status = .Running ∧
          (∀ k, 19 ≤ k → k ≤ 29 → f.readReg64 (argReg k) = s.readReg64 (argReg k)) ∧
          f.readReg64 (argReg 18) = s.readReg64 (argReg 18) ∧
          evs.flatMap Event.accesses =
            cLoop2Accesses m ca acc idx rem' ++
              (match GetPendingBalanceToWithdrawForBuilder.paymentsLoopOutcome m ca acc idx (rem' + 1) with
               | some _ => [⟨true, addr ca.out, 8⟩]
               | none => []) ∧
          evs.length =
            cLoop2Steps m ca acc idx rem' +
              (match GetPendingBalanceToWithdrawForBuilder.paymentsLoopOutcome m ca acc idx (rem' + 1) with
               | some _ => 3
               | none => 2) ∧
          (∀ ev ∈ evs, ev.low = s.sp ∧ ev.target = none) ∧
          match GetPendingBalanceToWithdrawForBuilder.paymentsLoopOutcome m ca acc idx (rem' + 1) with
          | some total =>
            total < 2 ^ 64 ∧
            f.readReg64 (argReg 0) = 0#64 ∧
            f.mem = mem0.write64 (addr ca.out) (BitVec.ofNat 64 total)
          | none =>
            f.readReg64 (argReg 0) = 4#64 ∧
            f.mem = mem0) :
    ∀ idx acc,
      idx + (rem' + 2) ≤ GetPendingBalanceToWithdrawForBuilder.paymentsCount ca.preset →
      acc < 2 ^ 64 →
      ∀ s : Arm64.State,
        s.status = .Running →
        s.pc = cBase + BitVec.ofNat 64 (4 * cLoop2Base ca.preset) →
        s.mem = mem0 →
        s.readReg64 (.gpr 1#5) = BitVec.ofNat 64 (GetPendingBalanceToWithdrawForBuilder.builderIndexVal m ca) →
        s.readReg64 (.gpr 2#5) = addr ca.out →
        s.readReg64 (.gpr 3#5) = BitVec.ofNat 64 acc →
        s.readReg64 (.gpr 4#5) = addr (GetPendingBalanceToWithdrawForBuilder.paymentAddr ca idx) →
        s.readReg64 (.gpr 5#5) = BitVec.ofNat 64 (rem' + 2) →
        s.readReg64 (.gpr 30#5) = retPc →
        GetPendingBalanceToWithdrawForBuilder.paymentBuilderIndex m ca idx =
          GetPendingBalanceToWithdrawForBuilder.builderIndexVal m ca →
        let cProg := Arm64.Program.ofWords cBase (cPresetWords ca.preset).toList
        ∃ f evs,
          DWalk cProg mkEvent 0 s f evs ∧
          f.pc = retPc ∧ f.sp = s.sp ∧ f.status = .Running ∧
          (∀ k, 19 ≤ k → k ≤ 29 → f.readReg64 (argReg k) = s.readReg64 (argReg k)) ∧
          f.readReg64 (argReg 18) = s.readReg64 (argReg 18) ∧
          evs.flatMap Event.accesses =
            cLoop2Accesses m ca acc idx (rem' + 1) ++
              (match GetPendingBalanceToWithdrawForBuilder.paymentsLoopOutcome m ca acc idx (rem' + 2) with
               | some _ => [⟨true, addr ca.out, 8⟩]
               | none => []) ∧
          evs.length =
            cLoop2Steps m ca acc idx (rem' + 1) +
              (match GetPendingBalanceToWithdrawForBuilder.paymentsLoopOutcome m ca acc idx (rem' + 2) with
               | some _ => 3
               | none => 2) ∧
          (∀ ev ∈ evs, ev.low = s.sp ∧ ev.target = none) ∧
          match GetPendingBalanceToWithdrawForBuilder.paymentsLoopOutcome m ca acc idx (rem' + 2) with
          | some total =>
            total < 2 ^ 64 ∧
            f.readReg64 (argReg 0) = 0#64 ∧
            f.mem = mem0.write64 (addr ca.out) (BitVec.ofNat 64 total)
          | none =>
            f.readReg64 (argReg 0) = 4#64 ∧
            f.mem = mem0 := by
  let cProg := Arm64.Program.ofWords cBase (cPresetWords ca.preset).toList
  intro idx acc hbound hacc_lt s hrun hpc hmem hx1 hx2 hx3 hx4 hx5 hx30 hmatch
  have hidx_lt : idx < GetPendingBalanceToWithdrawForBuilder.paymentsCount ca.preset := by omega
  have hpc_lt : GetPendingBalanceToWithdrawForBuilder.paymentsCount ca.preset ≤ 64 := by
    cases ca.preset <;> decide
  have hf0 : cProg.fetchMem s.mem s.pc = some cL2LdrIdx := by
    rw [hmem, hpc]; simpa [cProg, cLoop2Instr] using cFetch_loop2 hload (j := 0) (by decide)
  have hfit_pidx := cFits_payment_field ca hfit_st (off := GetPendingBalanceToWithdrawForBuilder.paymentBuilderIndexOffset) hidx_lt (by decide)
  have hcanR_pidx : s.mem.canRead (addr (GetPendingBalanceToWithdrawForBuilder.paymentAddr ca idx +
      GetPendingBalanceToWithdrawForBuilder.paymentBuilderIndexOffset)) 8 = true := by
    rw [hmem]
    exact canRead8_of_within mem0 _ _ hcanR_st _ hfit_pidx fun j hj =>
      cWithin_payment_field ca hfit_st hidx_lt _ (by decide) j hj
  have hea0 : s.readReg64 (.gpr 4#5) + 0x28#64 =
      addr (GetPendingBalanceToWithdrawForBuilder.paymentAddr ca idx +
        GetPendingBalanceToWithdrawForBuilder.paymentBuilderIndexOffset) := by
    rw [hx4]; unfold addr; rw [← BitVec.ofNat_add]; rfl
  have hread0 : s.mem.read64 (addr (GetPendingBalanceToWithdrawForBuilder.paymentAddr ca idx +
      GetPendingBalanceToWithdrawForBuilder.paymentBuilderIndexOffset)) =
      BitVec.ofNat 64 (GetPendingBalanceToWithdrawForBuilder.paymentBuilderIndex m ca idx) := by
    rw [hmem]; exact read64_eq_ofNat_u64At mem0 m hm_all _
  have hst0 := step_ldr_off cProg s 6#5 4#5 (by decide) 0x28#64 _ hea0 hcanR_pidx
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = cProg.evalInst cL2LdrIdx s := ⟨_, rfl⟩
  have hs1_pc : s1.pc = cBase + BitVec.ofNat 64 (4 * (cLoop2Base ca.preset + 1)) := by
    rw [hs1, hst0.1, hpc]; exact cPc_step cBase (cLoop2Base ca.preset + 0)
  have hs1_mem : s1.mem = mem0 := by rw [hs1, hst0.2.1, hmem]
  have hs1_run : s1.status = .Running := by rw [hs1, hst0.2.2.1]; exact hrun
  have hs1_sp : s1.sp = s.sp := by rw [hs1, hst0.2.2.2.1]
  have hs1_x6 : s1.readReg64 (.gpr 6#5) =
      BitVec.ofNat 64 (GetPendingBalanceToWithdrawForBuilder.paymentBuilderIndex m ca idx) := by
    rw [hs1, hst0.2.2.2.2.2.1, hread0]
  have hs1_other : ∀ k, k ≠ 6#5 → s1.readReg64 (.gpr k) = s.readReg64 (.gpr k) := fun k hk => by
    rw [hs1, hst0.2.2.2.2.2.2 _ hk]
  have hev0 : mkEvent cL2LdrIdx s =
      ⟨s.pc, s.sp, [⟨false, addr (GetPendingBalanceToWithdrawForBuilder.paymentAddr ca idx +
        GetPendingBalanceToWithdrawForBuilder.paymentBuilderIndexOffset), 8⟩], none⟩ :=
    mkEvent_ldr_off s 6#5 4#5 0x28#64 _ hea0
  have hf1 : cProg.fetchMem s1.mem s1.pc = some cCmpIdx := by
    rw [hs1_mem, hs1_pc]; simpa [cProg, cLoop2Instr] using cFetch_loop2 hload (j := 1) (by decide)
  have hst1 := step_cmp_subs cProg s1 6#5 1#5
  obtain ⟨s2, hs2⟩ : ∃ s2, s2 = cProg.evalInst cCmpIdx s1 := ⟨_, rfl⟩
  have hs2_pc : s2.pc = cBase + BitVec.ofNat 64 (4 * (cLoop2Base ca.preset + 2)) := by
    rw [hs2, hst1.1, hs1_pc]; exact cPc_step cBase (cLoop2Base ca.preset + 1)
  have hs2_mem : s2.mem = mem0 := by rw [hs2, hst1.2.1, hs1_mem]
  have hs2_run : s2.status = .Running := by rw [hs2, hst1.2.2.1]; exact hs1_run
  have hs2_sp : s2.sp = s.sp := by rw [hs2, hst1.2.2.2.1]; exact hs1_sp
  have hbi_lt : GetPendingBalanceToWithdrawForBuilder.paymentBuilderIndex m ca idx < 2 ^ 64 := u64At_lt m _
  have hbval_lt : GetPendingBalanceToWithdrawForBuilder.builderIndexVal m ca < 2 ^ 64 := u64At_lt m _
  have hs2_z : s2.pstate.z = decide (GetPendingBalanceToWithdrawForBuilder.paymentBuilderIndex m ca idx =
      GetPendingBalanceToWithdrawForBuilder.builderIndexVal m ca) := by
    rw [hs2, hst1.2.2.2.2.1, hs1_x6, hs1_other 1#5 (by decide), hx1]
    apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
    exact ⟨fun h => by
        have ht := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hbi_lt, Nat.mod_eq_of_lt hbval_lt] at ht
        exact ht,
      fun h => congrArg (BitVec.ofNat 64) h⟩
  have hs2_regs : ∀ k, s2.readReg64 (.gpr k) = s1.readReg64 (.gpr k) := fun k => by rw [hs2, hst1.2.2.2.2.2]
  have hev1 : mkEvent cCmpIdx s1 = ⟨s1.pc, s.sp, [], none⟩ := by
    dsimp only [mkEvent, dataAccesses]; rw [hs1_sp]
  have hf2 : cProg.fetchMem s2.mem s2.pc = some cBneNext := by
    rw [hs2_mem, hs2_pc]; simpa [cProg, cLoop2Instr] using cFetch_loop2 hload (j := 2) (by decide)
  have hst2 := step_bcond_ne cProg s2 0x10#64
  obtain ⟨s3, hs3⟩ : ∃ s3, s3 = cProg.evalInst cBneNext s2 := ⟨_, rfl⟩
  have hs3_mem : s3.mem = mem0 := by rw [hs3, hst2.2.1, hs2_mem]
  have hs3_run : s3.status = .Running := by rw [hs3, hst2.2.2.1]; exact hs2_run
  have hs3_sp : s3.sp = s.sp := by rw [hs3, hst2.2.2.2.1]; exact hs2_sp
  have hs3_regs : ∀ k, s3.readReg64 (.gpr k) = s1.readReg64 (.gpr k) := fun k => by
    rw [hs3, hst2.2.2.2.2.2, hs2_regs]
  have hev2 : mkEvent cBneNext s2 = ⟨s2.pc, s.sp, [], none⟩ := by
    dsimp only [mkEvent, dataAccesses]; rw [hs2_sp]
  have hz_t : s2.pstate.z = true := by rw [hs2_z]; simp [hmatch]
  have hs3_pc : s3.pc = cBase + BitVec.ofNat 64 (4 * (cLoop2Base ca.preset + 3)) := by
    rw [hs3, hst2.1, hz_t]; simp only [Bool.not_true]
    rw [hs2_pc]; exact cPc_step cBase (cLoop2Base ca.preset + 2)
  have hf3 : cProg.fetchMem s3.mem s3.pc = some cL2LdrAmt := by
    rw [hs3_mem, hs3_pc]; simpa [cProg, cLoop2Instr] using cFetch_loop2 hload (j := 3) (by decide)
  have hfit_pamt := cFits_payment_field ca hfit_st (off := GetPendingBalanceToWithdrawForBuilder.paymentAmountOffset) hidx_lt (by decide)
  have hcanR_pamt : s3.mem.canRead (addr (GetPendingBalanceToWithdrawForBuilder.paymentAddr ca idx +
      GetPendingBalanceToWithdrawForBuilder.paymentAmountOffset)) 8 = true := by
    rw [hs3_mem]
    exact canRead8_of_within mem0 _ _ hcanR_st _ hfit_pamt fun j hj =>
      cWithin_payment_field ca hfit_st hidx_lt _ (by decide) j hj
  have hea3 : s3.readReg64 (.gpr 4#5) + 0x20#64 =
      addr (GetPendingBalanceToWithdrawForBuilder.paymentAddr ca idx +
        GetPendingBalanceToWithdrawForBuilder.paymentAmountOffset) := by
    rw [hs3_regs, hs1_other 4#5 (by decide), hx4]; unfold addr; rw [← BitVec.ofNat_add]; rfl
  have hread3 : s3.mem.read64 (addr (GetPendingBalanceToWithdrawForBuilder.paymentAddr ca idx +
      GetPendingBalanceToWithdrawForBuilder.paymentAmountOffset)) =
      BitVec.ofNat 64 (GetPendingBalanceToWithdrawForBuilder.paymentAmount m ca idx) := by
    rw [hs3_mem]; exact read64_eq_ofNat_u64At mem0 m hm_all _
  have hst3 := step_ldr_off cProg s3 6#5 4#5 (by decide) 0x20#64 _ hea3 hcanR_pamt
  obtain ⟨s4, hs4⟩ : ∃ s4, s4 = cProg.evalInst cL2LdrAmt s3 := ⟨_, rfl⟩
  have hs4_pc : s4.pc = cBase + BitVec.ofNat 64 (4 * (cLoop2Base ca.preset + 4)) := by
    rw [hs4, hst3.1, hs3_pc]; exact cPc_step cBase (cLoop2Base ca.preset + 3)
  have hs4_mem : s4.mem = mem0 := by rw [hs4, hst3.2.1, hs3_mem]
  have hs4_run : s4.status = .Running := by rw [hs4, hst3.2.2.1]; exact hs3_run
  have hs4_sp : s4.sp = s.sp := by rw [hs4, hst3.2.2.2.1]; exact hs3_sp
  have hs4_x6 : s4.readReg64 (.gpr 6#5) =
      BitVec.ofNat 64 (GetPendingBalanceToWithdrawForBuilder.paymentAmount m ca idx) := by
    rw [hs4, hst3.2.2.2.2.2.1, hread3]
  have hs4_other : ∀ k, k ≠ 6#5 → s4.readReg64 (.gpr k) = s.readReg64 (.gpr k) := fun k hk => by
    rw [hs4, hst3.2.2.2.2.2.2 _ hk, hs3_regs, hs1_other _ hk]
  have hev3 : mkEvent cL2LdrAmt s3 =
      ⟨s3.pc, s.sp, [⟨false, addr (GetPendingBalanceToWithdrawForBuilder.paymentAddr ca idx +
        GetPendingBalanceToWithdrawForBuilder.paymentAmountOffset), 8⟩], none⟩ := by
    rw [← hs3_sp]; exact mkEvent_ldr_off s3 6#5 4#5 0x20#64 _ hea3
  have hf4 : cProg.fetchMem s4.mem s4.pc = some cAddsAcc := by
    rw [hs4_mem, hs4_pc]; simpa [cProg, cLoop2Instr] using cFetch_loop2 hload (j := 4) (by decide)
  have hst4 := step_adds_shift cProg s4 3#5 3#5 6#5 (by decide)
  obtain ⟨s5, hs5⟩ : ∃ s5, s5 = cProg.evalInst cAddsAcc s4 := ⟨_, rfl⟩
  have hs5_pc : s5.pc = cBase + BitVec.ofNat 64 (4 * (cLoop2Base ca.preset + 5)) := by
    rw [hs5, hst4.1, hs4_pc]; exact cPc_step cBase (cLoop2Base ca.preset + 4)
  have hs5_mem : s5.mem = mem0 := by rw [hs5, hst4.2.1, hs4_mem]
  have hs5_run : s5.status = .Running := by rw [hs5, hst4.2.2.1]; exact hs4_run
  have hs5_sp : s5.sp = s.sp := by rw [hs5, hst4.2.2.2.1]; exact hs4_sp
  have hamt_lt : GetPendingBalanceToWithdrawForBuilder.paymentAmount m ca idx < 2 ^ 64 := u64At_lt m _
  have hs5_c : s5.pstate.c = decide (2 ^ 64 ≤ acc + GetPendingBalanceToWithdrawForBuilder.paymentAmount m ca idx) := by
    rw [hs5, hst4.2.2.2.2.1, hs4_other 3#5 (by decide), hx3, hs4_x6, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hacc_lt, Nat.mod_eq_of_lt hamt_lt]
  have hs5_x3 : s5.readReg64 (.gpr 3#5) =
      BitVec.ofNat 64 (acc + GetPendingBalanceToWithdrawForBuilder.paymentAmount m ca idx) := by
    rw [hs5, hst4.2.2.2.2.2.1, hs4_other 3#5 (by decide), hx3, hs4_x6, ← BitVec.ofNat_add]
  have hs5_other : ∀ k, k ≠ 3#5 → k ≠ 6#5 → s5.readReg64 (.gpr k) = s.readReg64 (.gpr k) :=
    fun k hk3 hk6 => by rw [hs5, hst4.2.2.2.2.2.2 _ hk3, hs4_other _ hk6]
  have hev4 : mkEvent cAddsAcc s4 = ⟨s4.pc, s.sp, [], none⟩ := by
    dsimp only [mkEvent, dataAccesses]; rw [hs4_sp]
  have hf5 : cProg.fetchMem s5.mem s5.pc = some cL2BhsOv := by
    rw [hs5_mem, hs5_pc]; simpa [cProg, cLoop2Instr] using cFetch_loop2 hload (j := 5) (by decide)
  have hst5 := step_bcond_cs cProg s5 0x1c#64
  obtain ⟨s6, hs6⟩ : ∃ s6, s6 = cProg.evalInst cL2BhsOv s5 := ⟨_, rfl⟩
  have hs6_mem : s6.mem = mem0 := by rw [hs6, hst5.2.1, hs5_mem]
  have hs6_run : s6.status = .Running := by rw [hs6, hst5.2.2.1]; exact hs5_run
  have hs6_sp : s6.sp = s.sp := by rw [hs6, hst5.2.2.2.1]; exact hs5_sp
  have hs6_regs : ∀ k, s6.readReg64 (.gpr k) = s5.readReg64 (.gpr k) := fun k => by rw [hs6, hst5.2.2.2.2.2]
  have hev5 : mkEvent cL2BhsOv s5 = ⟨s5.pc, s.sp, [], none⟩ := by
    dsimp only [mkEvent, dataAccesses]; rw [hs5_sp]
  by_cases hov : acc + GetPendingBalanceToWithdrawForBuilder.paymentAmount m ca idx < 2 ^ 64
  · have hc_f : s5.pstate.c = false := by rw [hs5_c]; exact decide_eq_false (by omega)
    have hs6_pc : s6.pc = cBase + BitVec.ofNat 64 (4 * (cLoop2Base ca.preset + 6)) := by
      rw [hs6, hst5.1, hc_f]; simp only [Bool.false_eq_true, ite_false]
      rw [hs5_pc]; exact cPc_step cBase (cLoop2Base ca.preset + 5)
    have hf6 : cProg.fetchMem s6.mem s6.pc = some cL2AddPtr := by
      rw [hs6_mem, hs6_pc]; simpa [cProg, cLoop2Instr] using cFetch_loop2 hload (j := 6) (by decide)
    have hst6 := step_add_imm cProg s6 4#5 4#5 (by decide) 0x038#12
    obtain ⟨s7, hs7⟩ : ∃ s7, s7 = cProg.evalInst cL2AddPtr s6 := ⟨_, rfl⟩
    have hs7_pc : s7.pc = cBase + BitVec.ofNat 64 (4 * (cLoop2Base ca.preset + 7)) := by
      rw [hs7, hst6.1, hs6_pc]; exact cPc_step cBase (cLoop2Base ca.preset + 6)
    have hs7_mem : s7.mem = mem0 := by rw [hs7, hst6.2.1, hs6_mem]
    have hs7_run : s7.status = .Running := by rw [hs7, hst6.2.2.1]; exact hs6_run
    have hs7_sp : s7.sp = s.sp := by rw [hs7, hst6.2.2.2.1]; exact hs6_sp
    have hs7_x4 : s7.readReg64 (.gpr 4#5) =
        addr (GetPendingBalanceToWithdrawForBuilder.paymentAddr ca (idx + 1)) := by
      have h38 : (0x038#12 : BitVec 12).setWidth 64 =
          BitVec.ofNat 64 GetPendingBalanceToWithdrawForBuilder.paymentMemBytes := rfl
      rw [hs7, hst6.2.2.2.2.2.1, hs6_regs, hs5_other 4#5 (by decide) (by decide), hx4, h38]
      exact paymentAddr_succ ca idx
    have hs7_other : ∀ k, k ≠ 4#5 → s7.readReg64 (.gpr k) = s6.readReg64 (.gpr k) := fun k hk => by
      rw [hs7, hst6.2.2.2.2.2.2 _ hk]
    have hev6 : mkEvent cL2AddPtr s6 = ⟨s6.pc, s.sp, [], none⟩ := by
      dsimp only [mkEvent, dataAccesses]; rw [hs6_sp]
    have hf7 : cProg.fetchMem s7.mem s7.pc = some cL2SubsCnt := by
      rw [hs7_mem, hs7_pc]; simpa [cProg, cLoop2Instr] using cFetch_loop2 hload (j := 7) (by decide)
    have hst7 := step_subs_imm1 cProg s7 5#5 5#5 (by decide)
    obtain ⟨s8, hs8⟩ : ∃ s8, s8 = cProg.evalInst cL2SubsCnt s7 := ⟨_, rfl⟩
    have hs8_pc : s8.pc = cBase + BitVec.ofNat 64 (4 * (cLoop2Base ca.preset + 8)) := by
      rw [hs8, hst7.1, hs7_pc]; exact cPc_step cBase (cLoop2Base ca.preset + 7)
    have hs8_mem : s8.mem = mem0 := by rw [hs8, hst7.2.1, hs7_mem]
    have hs8_run : s8.status = .Running := by rw [hs8, hst7.2.2.1]; exact hs7_run
    have hs8_sp : s8.sp = s.sp := by rw [hs8, hst7.2.2.2.1]; exact hs7_sp
    have hs8_x5 : s8.readReg64 (.gpr 5#5) = BitVec.ofNat 64 (rem' + 1) := by
      rw [hs8, hst7.2.2.2.2.2.1, hs7_other 5#5 (by decide), hs6_regs,
        hs5_other 5#5 (by decide) (by decide), hx5, show rem' + 2 = (rem' + 1) + 1 from rfl, BitVec.ofNat_add]
      exact BitVec.add_sub_cancel _ _
    have hs8_z : s8.pstate.z = false := by
      rw [hs8, hst7.2.2.2.2.1, hs7_other 5#5 (by decide), hs6_regs,
        hs5_other 5#5 (by decide) (by decide), hx5]
      apply Bool.eq_false_iff.mpr; intro hd
      have heq := of_decide_eq_true hd
      have ht := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)] at ht
      omega
    have hs8_other : ∀ k, k ≠ 5#5 → k ≠ 4#5 → s8.readReg64 (.gpr k) = s6.readReg64 (.gpr k) :=
      fun k hk5 hk4 => by rw [hs8, hst7.2.2.2.2.2.2 _ hk5, hs7_other _ hk4]
    have hev7 : mkEvent cL2SubsCnt s7 = ⟨s7.pc, s.sp, [], none⟩ := by
      dsimp only [mkEvent, dataAccesses]; rw [hs7_sp]
    have hf8 : cProg.fetchMem s8.mem s8.pc = some cL2BneLoop := by
      rw [hs8_mem, hs8_pc]; simpa [cProg, cLoop2Instr] using cFetch_loop2 hload (j := 8) (by decide)
    have hst8 := step_bcond_ne cProg s8 0xffffffffffffffe0#64
    obtain ⟨s9, hs9⟩ : ∃ s9, s9 = cProg.evalInst cL2BneLoop s8 := ⟨_, rfl⟩
    have hs9_pc : s9.pc = cBase + BitVec.ofNat 64 (4 * cLoop2Base ca.preset) := by
      rw [hs9, hst8.1, hs8_z]; simp only [Bool.not_false, ite_true]
      rw [hs8_pc]; exact cPc_l2_back cBase ca.preset
    have hs9_mem : s9.mem = mem0 := by rw [hs9, hst8.2.1, hs8_mem]
    have hs9_run : s9.status = .Running := by rw [hs9, hst8.2.2.1]; exact hs8_run
    have hs9_sp : s9.sp = s.sp := by rw [hs9, hst8.2.2.2.1]; exact hs8_sp
    have hs9_regs : ∀ k, s9.readReg64 (.gpr k) = s8.readReg64 (.gpr k) := fun k => by rw [hs9, hst8.2.2.2.2.2]
    have hev8 : mkEvent cL2BneLoop s8 = ⟨s8.pc, s.sp, [], none⟩ := by
      dsimp only [mkEvent, dataAccesses]; rw [hs8_sp]
    obtain ⟨f, restEvs, hw_rec, hf_pc, hf_sp, hf_run, hf_sav, hf_18, hacc_rec, hlen_rec, hev_rec, hout_rec⟩ :=
      ih (idx + 1) (acc + GetPendingBalanceToWithdrawForBuilder.paymentAmount m ca idx) (by omega) hov s9
        hs9_run hs9_pc hs9_mem
        (by rw [hs9_regs, hs8_other 1#5 (by decide) (by decide), hs6_regs, hs5_other 1#5 (by decide) (by decide), hx1])
        (by rw [hs9_regs, hs8_other 2#5 (by decide) (by decide), hs6_regs, hs5_other 2#5 (by decide) (by decide), hx2])
        (by rw [hs9_regs, hs8_other 3#5 (by decide) (by decide), hs6_regs, hs5_x3])
        (by rw [hs9_regs, hs8, hst7.2.2.2.2.2.2 _ (by decide), hs7_x4])
        (by rw [hs9_regs, hs8_x5])
        (by rw [hs9_regs, hs8_other 30#5 (by decide) (by decide), hs6_regs, hs5_other 30#5 (by decide) (by decide), hx30])
    have hw0 : DWalk cProg mkEvent 0 s f
        (mkEvent cL2LdrIdx s :: mkEvent cCmpIdx s1 :: mkEvent cBneNext s2 :: mkEvent cL2LdrAmt s3 ::
         mkEvent cAddsAcc s4 :: mkEvent cL2BhsOv s5 :: mkEvent cL2AddPtr s6 :: mkEvent cL2SubsCnt s7 ::
         mkEvent cL2BneLoop s8 :: restEvs) :=
      dwalk_step_nc_eq hrun hf0 rfl rfl hs1 <|
      dwalk_step_nc_eq hs1_run hf1 rfl rfl hs2 <|
      dwalk_step_nc_eq hs2_run hf2 rfl rfl hs3 <|
      dwalk_step_nc_eq hs3_run hf3 rfl rfl hs4 <|
      dwalk_step_nc_eq hs4_run hf4 rfl rfl hs5 <|
      dwalk_step_nc_eq hs5_run hf5 rfl rfl hs6 <|
      dwalk_step_nc_eq hs6_run hf6 rfl rfl hs7 <|
      dwalk_step_nc_eq hs7_run hf7 rfl rfl hs8 <|
      dwalk_step_nc_eq hs8_run hf8 rfl rfl hs9 hw_rec
    have hout_step : GetPendingBalanceToWithdrawForBuilder.paymentsLoopOutcome m ca acc idx (rem' + 2) =
        GetPendingBalanceToWithdrawForBuilder.paymentsLoopOutcome m ca
          (acc + GetPendingBalanceToWithdrawForBuilder.paymentAmount m ca idx) (idx + 1) (rem' + 1) := by
      simp [GetPendingBalanceToWithdrawForBuilder.paymentsLoopOutcome, hmatch, hov]
    refine ⟨f, _, hw0, hf_pc, hf_sp.trans hs9_sp, hf_run, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k hk1 hk2
      rw [hf_sav k hk1 hk2]
      change s9.readReg64 (.gpr (BitVec.ofNat 5 k)) = s.readReg64 (.gpr (BitVec.ofNat 5 k))
      rw [hs9_regs,
        hs8_other _ (gpr_preserved_ne hk1 hk2 5#5 (by decide)) (gpr_preserved_ne hk1 hk2 4#5 (by decide)),
        hs6_regs, hs5_other _ (gpr_preserved_ne hk1 hk2 3#5 (by decide)) (gpr_preserved_ne hk1 hk2 6#5 (by decide))]
    · rw [hf_18]
      change s9.readReg64 (.gpr 18#5) = s.readReg64 (.gpr 18#5)
      rw [hs9_regs, hs8_other _ (by decide) (by decide), hs6_regs, hs5_other _ (by decide) (by decide)]
    · rw [hout_step]; dsimp only [cLoop2Accesses]
      simp only [hmatch, ite_true, hov]
      rw [List.flatMap_cons, List.flatMap_cons, List.flatMap_cons, List.flatMap_cons, List.flatMap_cons,
        List.flatMap_cons, List.flatMap_cons, List.flatMap_cons, List.flatMap_cons,
        hev0, hev1, hev2, hev3, hev4, hev5, hev6, hev7, hev8, hacc_rec]
      simp only [List.nil_append, List.cons_append]
    · rw [hout_step]; dsimp only [cLoop2Steps]
      simp only [hmatch, ite_true, hov]
      repeat' rw [List.length_cons]
      rw [hlen_rec]
      have hadd : ∀ x y : Nat, x + y + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 = 9 + x + y := fun _ _ => by omega
      exact hadd _ _
    · intro ev hev
      simp only [List.mem_cons] at hev
      rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hrest
      · exact ⟨by rw [hev0], by rw [hev0]⟩
      · exact ⟨by rw [hev1], by rw [hev1]⟩
      · exact ⟨by rw [hev2], by rw [hev2]⟩
      · exact ⟨by rw [hev3], by rw [hev3]⟩
      · exact ⟨by rw [hev4], by rw [hev4]⟩
      · exact ⟨by rw [hev5], by rw [hev5]⟩
      · exact ⟨by rw [hev6], by rw [hev6]⟩
      · exact ⟨by rw [hev7], by rw [hev7]⟩
      · exact ⟨by rw [hev8], by rw [hev8]⟩
      · obtain ⟨hl, ht⟩ := hev_rec ev hrest
        exact ⟨hl.trans hs9_sp, ht⟩
    · rw [hout_step]; exact hout_rec
  · have hc_t : s5.pstate.c = true := by rw [hs5_c]; exact decide_eq_true (by omega)
    have hs6_pc : s6.pc = cBase + BitVec.ofNat 64 (4 * cTailOvBase ca.preset) := by
      rw [hs6, hst5.1, hc_t]; simp only [ite_true]; rw [hs5_pc]; exact cPc_l2_bhs_ov cBase ca.preset
    obtain ⟨f, restEvs, hw_tail, hf_pc, hf_sp, hf_run, hf_sav, hf_18, hf_0, hf_mem, hacc_tail, hlen_tail, hev_tail⟩ :=
      cTail_ov_eval cBase ca.preset s6 hs6_run hs6_pc (hs6_mem ▸ hload) retPc
        (by rw [hs6_regs, hs5_other 30#5 (by decide) (by decide), hx30])
    have hw0 : DWalk cProg mkEvent 0 s f
        (mkEvent cL2LdrIdx s :: mkEvent cCmpIdx s1 :: mkEvent cBneNext s2 :: mkEvent cL2LdrAmt s3 ::
         mkEvent cAddsAcc s4 :: mkEvent cL2BhsOv s5 :: restEvs) :=
      dwalk_step_nc_eq hrun hf0 rfl rfl hs1 <|
      dwalk_step_nc_eq hs1_run hf1 rfl rfl hs2 <|
      dwalk_step_nc_eq hs2_run hf2 rfl rfl hs3 <|
      dwalk_step_nc_eq hs3_run hf3 rfl rfl hs4 <|
      dwalk_step_nc_eq hs4_run hf4 rfl rfl hs5 <|
      dwalk_step_nc_eq hs5_run hf5 rfl rfl hs6 hw_tail
    have hout_eq : GetPendingBalanceToWithdrawForBuilder.paymentsLoopOutcome m ca acc idx (rem' + 2) = none := by
      simp [GetPendingBalanceToWithdrawForBuilder.paymentsLoopOutcome, hmatch, hov]
    refine ⟨f, _, hw0, hf_pc, hf_sp.trans hs6_sp, hf_run, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k hk1 hk2
      rw [hf_sav k hk1 hk2]
      change s6.readReg64 (.gpr (BitVec.ofNat 5 k)) = s.readReg64 (.gpr (BitVec.ofNat 5 k))
      rw [hs6_regs,
        hs5_other _ (gpr_preserved_ne hk1 hk2 3#5 (by decide)) (gpr_preserved_ne hk1 hk2 6#5 (by decide))]
    · rw [hf_18]
      change s6.readReg64 (.gpr 18#5) = s.readReg64 (.gpr 18#5)
      rw [hs6_regs, hs5_other _ (by decide) (by decide)]
    · rw [hout_eq]; dsimp only [cLoop2Accesses]
      simp only [hmatch, ite_true, hov, ite_false]
      rw [List.flatMap_cons, List.flatMap_cons, List.flatMap_cons, List.flatMap_cons, List.flatMap_cons,
        List.flatMap_cons, hev0, hev1, hev2, hev3, hev4, hev5, hacc_tail]
      simp only [List.nil_append, List.append_nil, List.cons_append]
    · rw [hout_eq]; dsimp only [cLoop2Steps]
      simp only [hmatch, ite_true, hov, ite_false]
      repeat' rw [List.length_cons]
      rw [hlen_tail]
    · intro ev hev
      simp only [List.mem_cons] at hev
      rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | hrest
      · exact ⟨by rw [hev0], by rw [hev0]⟩
      · exact ⟨by rw [hev1], by rw [hev1]⟩
      · exact ⟨by rw [hev2], by rw [hev2]⟩
      · exact ⟨by rw [hev3], by rw [hev3]⟩
      · exact ⟨by rw [hev4], by rw [hev4]⟩
      · exact ⟨by rw [hev5], by rw [hev5]⟩
      · obtain ⟨hl, ht⟩ := hev_tail ev hrest
        exact ⟨hl.trans hs6_sp, ht⟩
    · rw [hout_eq]; exact ⟨hf_0, hf_mem.trans hs6_mem⟩

private theorem cLoop2_succ_nomatch (cBase : BitVec 64) (m : CMemory) (ca : CArgs)
    (hfit_st : Fits ca.state (GetPendingBalanceToWithdrawForBuilder.beaconStateMinBytes ca.preset))
    (_hfit_out : Fits ca.out 8)
    (_hdisjOut : ∀ p, Within ca.out 8 p → ¬Within cBase.toNat (4 * (cPresetWords ca.preset).size) p)
    (mem0 : Arm64.Memory)
    (hload : (Arm64.Program.ofWords cBase (cPresetWords ca.preset).toList).CodeLoaded mem0)
    (hm_all : ∀ p, mem0.read8 p = m p)
    (hcanR_st : ∀ p, Within ca.state (GetPendingBalanceToWithdrawForBuilder.beaconStateMinBytes ca.preset) p →
      mem0.canRead p 1 = true)
    (_hcanW_out : mem0.canWrite (addr ca.out) 8 = true)
    (retPc : BitVec 64)
    (rem' : Nat)
    (ih : ∀ idx acc,
      idx + (rem' + 1) ≤ GetPendingBalanceToWithdrawForBuilder.paymentsCount ca.preset →
      acc < 2 ^ 64 →
      ∀ s : Arm64.State,
        s.status = .Running →
        s.pc = cBase + BitVec.ofNat 64 (4 * cLoop2Base ca.preset) →
        s.mem = mem0 →
        s.readReg64 (.gpr 1#5) = BitVec.ofNat 64 (GetPendingBalanceToWithdrawForBuilder.builderIndexVal m ca) →
        s.readReg64 (.gpr 2#5) = addr ca.out →
        s.readReg64 (.gpr 3#5) = BitVec.ofNat 64 acc →
        s.readReg64 (.gpr 4#5) = addr (GetPendingBalanceToWithdrawForBuilder.paymentAddr ca idx) →
        s.readReg64 (.gpr 5#5) = BitVec.ofNat 64 (rem' + 1) →
        s.readReg64 (.gpr 30#5) = retPc →
        let cProg := Arm64.Program.ofWords cBase (cPresetWords ca.preset).toList
        ∃ f evs,
          DWalk cProg mkEvent 0 s f evs ∧
          f.pc = retPc ∧ f.sp = s.sp ∧ f.status = .Running ∧
          (∀ k, 19 ≤ k → k ≤ 29 → f.readReg64 (argReg k) = s.readReg64 (argReg k)) ∧
          f.readReg64 (argReg 18) = s.readReg64 (argReg 18) ∧
          evs.flatMap Event.accesses =
            cLoop2Accesses m ca acc idx rem' ++
              (match GetPendingBalanceToWithdrawForBuilder.paymentsLoopOutcome m ca acc idx (rem' + 1) with
               | some _ => [⟨true, addr ca.out, 8⟩]
               | none => []) ∧
          evs.length =
            cLoop2Steps m ca acc idx rem' +
              (match GetPendingBalanceToWithdrawForBuilder.paymentsLoopOutcome m ca acc idx (rem' + 1) with
               | some _ => 3
               | none => 2) ∧
          (∀ ev ∈ evs, ev.low = s.sp ∧ ev.target = none) ∧
          match GetPendingBalanceToWithdrawForBuilder.paymentsLoopOutcome m ca acc idx (rem' + 1) with
          | some total =>
            total < 2 ^ 64 ∧
            f.readReg64 (argReg 0) = 0#64 ∧
            f.mem = mem0.write64 (addr ca.out) (BitVec.ofNat 64 total)
          | none =>
            f.readReg64 (argReg 0) = 4#64 ∧
            f.mem = mem0) :
    ∀ idx acc,
      idx + (rem' + 2) ≤ GetPendingBalanceToWithdrawForBuilder.paymentsCount ca.preset →
      acc < 2 ^ 64 →
      ∀ s : Arm64.State,
        s.status = .Running →
        s.pc = cBase + BitVec.ofNat 64 (4 * cLoop2Base ca.preset) →
        s.mem = mem0 →
        s.readReg64 (.gpr 1#5) = BitVec.ofNat 64 (GetPendingBalanceToWithdrawForBuilder.builderIndexVal m ca) →
        s.readReg64 (.gpr 2#5) = addr ca.out →
        s.readReg64 (.gpr 3#5) = BitVec.ofNat 64 acc →
        s.readReg64 (.gpr 4#5) = addr (GetPendingBalanceToWithdrawForBuilder.paymentAddr ca idx) →
        s.readReg64 (.gpr 5#5) = BitVec.ofNat 64 (rem' + 2) →
        s.readReg64 (.gpr 30#5) = retPc →
        GetPendingBalanceToWithdrawForBuilder.paymentBuilderIndex m ca idx ≠
          GetPendingBalanceToWithdrawForBuilder.builderIndexVal m ca →
        let cProg := Arm64.Program.ofWords cBase (cPresetWords ca.preset).toList
        ∃ f evs,
          DWalk cProg mkEvent 0 s f evs ∧
          f.pc = retPc ∧ f.sp = s.sp ∧ f.status = .Running ∧
          (∀ k, 19 ≤ k → k ≤ 29 → f.readReg64 (argReg k) = s.readReg64 (argReg k)) ∧
          f.readReg64 (argReg 18) = s.readReg64 (argReg 18) ∧
          evs.flatMap Event.accesses =
            cLoop2Accesses m ca acc idx (rem' + 1) ++
              (match GetPendingBalanceToWithdrawForBuilder.paymentsLoopOutcome m ca acc idx (rem' + 2) with
               | some _ => [⟨true, addr ca.out, 8⟩]
               | none => []) ∧
          evs.length =
            cLoop2Steps m ca acc idx (rem' + 1) +
              (match GetPendingBalanceToWithdrawForBuilder.paymentsLoopOutcome m ca acc idx (rem' + 2) with
               | some _ => 3
               | none => 2) ∧
          (∀ ev ∈ evs, ev.low = s.sp ∧ ev.target = none) ∧
          match GetPendingBalanceToWithdrawForBuilder.paymentsLoopOutcome m ca acc idx (rem' + 2) with
          | some total =>
            total < 2 ^ 64 ∧
            f.readReg64 (argReg 0) = 0#64 ∧
            f.mem = mem0.write64 (addr ca.out) (BitVec.ofNat 64 total)
          | none =>
            f.readReg64 (argReg 0) = 4#64 ∧
            f.mem = mem0 := by
  let cProg := Arm64.Program.ofWords cBase (cPresetWords ca.preset).toList
  intro idx acc hbound hacc_lt s hrun hpc hmem hx1 hx2 hx3 hx4 hx5 hx30 hmatch
  have hidx_lt : idx < GetPendingBalanceToWithdrawForBuilder.paymentsCount ca.preset := by omega
  have hpc_lt : GetPendingBalanceToWithdrawForBuilder.paymentsCount ca.preset ≤ 64 := by
    cases ca.preset <;> decide
  have hf0 : cProg.fetchMem s.mem s.pc = some cL2LdrIdx := by
    rw [hmem, hpc]; simpa [cProg, cLoop2Instr] using cFetch_loop2 hload (j := 0) (by decide)
  have hfit_pidx := cFits_payment_field ca hfit_st (off := GetPendingBalanceToWithdrawForBuilder.paymentBuilderIndexOffset) hidx_lt (by decide)
  have hcanR_pidx : s.mem.canRead (addr (GetPendingBalanceToWithdrawForBuilder.paymentAddr ca idx +
      GetPendingBalanceToWithdrawForBuilder.paymentBuilderIndexOffset)) 8 = true := by
    rw [hmem]
    exact canRead8_of_within mem0 _ _ hcanR_st _ hfit_pidx fun j hj =>
      cWithin_payment_field ca hfit_st hidx_lt _ (by decide) j hj
  have hea0 : s.readReg64 (.gpr 4#5) + 0x28#64 =
      addr (GetPendingBalanceToWithdrawForBuilder.paymentAddr ca idx +
        GetPendingBalanceToWithdrawForBuilder.paymentBuilderIndexOffset) := by
    rw [hx4]; unfold addr; rw [← BitVec.ofNat_add]; rfl
  have hread0 : s.mem.read64 (addr (GetPendingBalanceToWithdrawForBuilder.paymentAddr ca idx +
      GetPendingBalanceToWithdrawForBuilder.paymentBuilderIndexOffset)) =
      BitVec.ofNat 64 (GetPendingBalanceToWithdrawForBuilder.paymentBuilderIndex m ca idx) := by
    rw [hmem]; exact read64_eq_ofNat_u64At mem0 m hm_all _
  have hst0 := step_ldr_off cProg s 6#5 4#5 (by decide) 0x28#64 _ hea0 hcanR_pidx
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = cProg.evalInst cL2LdrIdx s := ⟨_, rfl⟩
  have hs1_pc : s1.pc = cBase + BitVec.ofNat 64 (4 * (cLoop2Base ca.preset + 1)) := by
    rw [hs1, hst0.1, hpc]; exact cPc_step cBase (cLoop2Base ca.preset + 0)
  have hs1_mem : s1.mem = mem0 := by rw [hs1, hst0.2.1, hmem]
  have hs1_run : s1.status = .Running := by rw [hs1, hst0.2.2.1]; exact hrun
  have hs1_sp : s1.sp = s.sp := by rw [hs1, hst0.2.2.2.1]
  have hs1_x6 : s1.readReg64 (.gpr 6#5) =
      BitVec.ofNat 64 (GetPendingBalanceToWithdrawForBuilder.paymentBuilderIndex m ca idx) := by
    rw [hs1, hst0.2.2.2.2.2.1, hread0]
  have hs1_other : ∀ k, k ≠ 6#5 → s1.readReg64 (.gpr k) = s.readReg64 (.gpr k) := fun k hk => by
    rw [hs1, hst0.2.2.2.2.2.2 _ hk]
  have hev0 : mkEvent cL2LdrIdx s =
      ⟨s.pc, s.sp, [⟨false, addr (GetPendingBalanceToWithdrawForBuilder.paymentAddr ca idx +
        GetPendingBalanceToWithdrawForBuilder.paymentBuilderIndexOffset), 8⟩], none⟩ :=
    mkEvent_ldr_off s 6#5 4#5 0x28#64 _ hea0
  have hf1 : cProg.fetchMem s1.mem s1.pc = some cCmpIdx := by
    rw [hs1_mem, hs1_pc]; simpa [cProg, cLoop2Instr] using cFetch_loop2 hload (j := 1) (by decide)
  have hst1 := step_cmp_subs cProg s1 6#5 1#5
  obtain ⟨s2, hs2⟩ : ∃ s2, s2 = cProg.evalInst cCmpIdx s1 := ⟨_, rfl⟩
  have hs2_pc : s2.pc = cBase + BitVec.ofNat 64 (4 * (cLoop2Base ca.preset + 2)) := by
    rw [hs2, hst1.1, hs1_pc]; exact cPc_step cBase (cLoop2Base ca.preset + 1)
  have hs2_mem : s2.mem = mem0 := by rw [hs2, hst1.2.1, hs1_mem]
  have hs2_run : s2.status = .Running := by rw [hs2, hst1.2.2.1]; exact hs1_run
  have hs2_sp : s2.sp = s.sp := by rw [hs2, hst1.2.2.2.1]; exact hs1_sp
  have hbi_lt : GetPendingBalanceToWithdrawForBuilder.paymentBuilderIndex m ca idx < 2 ^ 64 := u64At_lt m _
  have hbval_lt : GetPendingBalanceToWithdrawForBuilder.builderIndexVal m ca < 2 ^ 64 := u64At_lt m _
  have hs2_z : s2.pstate.z = decide (GetPendingBalanceToWithdrawForBuilder.paymentBuilderIndex m ca idx =
      GetPendingBalanceToWithdrawForBuilder.builderIndexVal m ca) := by
    rw [hs2, hst1.2.2.2.2.1, hs1_x6, hs1_other 1#5 (by decide), hx1]
    apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
    exact ⟨fun h => by
        have ht := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hbi_lt, Nat.mod_eq_of_lt hbval_lt] at ht
        exact ht,
      fun h => congrArg (BitVec.ofNat 64) h⟩
  have hs2_regs : ∀ k, s2.readReg64 (.gpr k) = s1.readReg64 (.gpr k) := fun k => by rw [hs2, hst1.2.2.2.2.2]
  have hev1 : mkEvent cCmpIdx s1 = ⟨s1.pc, s.sp, [], none⟩ := by
    dsimp only [mkEvent, dataAccesses]; rw [hs1_sp]
  have hf2 : cProg.fetchMem s2.mem s2.pc = some cBneNext := by
    rw [hs2_mem, hs2_pc]; simpa [cProg, cLoop2Instr] using cFetch_loop2 hload (j := 2) (by decide)
  have hst2 := step_bcond_ne cProg s2 0x10#64
  obtain ⟨s3, hs3⟩ : ∃ s3, s3 = cProg.evalInst cBneNext s2 := ⟨_, rfl⟩
  have hs3_mem : s3.mem = mem0 := by rw [hs3, hst2.2.1, hs2_mem]
  have hs3_run : s3.status = .Running := by rw [hs3, hst2.2.2.1]; exact hs2_run
  have hs3_sp : s3.sp = s.sp := by rw [hs3, hst2.2.2.2.1]; exact hs2_sp
  have hs3_regs : ∀ k, s3.readReg64 (.gpr k) = s1.readReg64 (.gpr k) := fun k => by
    rw [hs3, hst2.2.2.2.2.2, hs2_regs]
  have hev2 : mkEvent cBneNext s2 = ⟨s2.pc, s.sp, [], none⟩ := by
    dsimp only [mkEvent, dataAccesses]; rw [hs2_sp]
  have hz_f : s2.pstate.z = false := by rw [hs2_z]; simp [hmatch]
  have hs3_pc : s3.pc = cBase + BitVec.ofNat 64 (4 * (cLoop2Base ca.preset + 6)) := by
    rw [hs3, hst2.1, hz_f]; simp only [Bool.not_false, ite_true]; rw [hs2_pc]; exact cPc_l2_bne_next cBase ca.preset
  have hf6 : cProg.fetchMem s3.mem s3.pc = some cL2AddPtr := by
    rw [hs3_mem, hs3_pc]; simpa [cProg, cLoop2Instr] using cFetch_loop2 hload (j := 6) (by decide)
  have hst6 := step_add_imm cProg s3 4#5 4#5 (by decide) 0x038#12
  obtain ⟨s7, hs7⟩ : ∃ s7, s7 = cProg.evalInst cL2AddPtr s3 := ⟨_, rfl⟩
  have hs7_pc : s7.pc = cBase + BitVec.ofNat 64 (4 * (cLoop2Base ca.preset + 7)) := by
    rw [hs7, hst6.1, hs3_pc]; exact cPc_step cBase (cLoop2Base ca.preset + 6)
  have hs7_mem : s7.mem = mem0 := by rw [hs7, hst6.2.1, hs3_mem]
  have hs7_run : s7.status = .Running := by rw [hs7, hst6.2.2.1]; exact hs3_run
  have hs7_sp : s7.sp = s.sp := by rw [hs7, hst6.2.2.2.1]; exact hs3_sp
  have hs7_x4 : s7.readReg64 (.gpr 4#5) =
      addr (GetPendingBalanceToWithdrawForBuilder.paymentAddr ca (idx + 1)) := by
    have h38 : (0x038#12 : BitVec 12).setWidth 64 =
        BitVec.ofNat 64 GetPendingBalanceToWithdrawForBuilder.paymentMemBytes := rfl
    rw [hs7, hst6.2.2.2.2.2.1, hs3_regs, hs1_other 4#5 (by decide), hx4, h38]
    exact paymentAddr_succ ca idx
  have hs7_other : ∀ k, k ≠ 4#5 → k ≠ 6#5 → s7.readReg64 (.gpr k) = s.readReg64 (.gpr k) :=
    fun k hk4 hk6 => by rw [hs7, hst6.2.2.2.2.2.2 _ hk4, hs3_regs, hs1_other _ hk6]
  have hev6 : mkEvent cL2AddPtr s3 = ⟨s3.pc, s.sp, [], none⟩ := by
    dsimp only [mkEvent, dataAccesses]; rw [hs3_sp]
  have hf7 : cProg.fetchMem s7.mem s7.pc = some cL2SubsCnt := by
    rw [hs7_mem, hs7_pc]; simpa [cProg, cLoop2Instr] using cFetch_loop2 hload (j := 7) (by decide)
  have hst7 := step_subs_imm1 cProg s7 5#5 5#5 (by decide)
  obtain ⟨s8, hs8⟩ : ∃ s8, s8 = cProg.evalInst cL2SubsCnt s7 := ⟨_, rfl⟩
  have hs8_pc : s8.pc = cBase + BitVec.ofNat 64 (4 * (cLoop2Base ca.preset + 8)) := by
    rw [hs8, hst7.1, hs7_pc]; exact cPc_step cBase (cLoop2Base ca.preset + 7)
  have hs8_mem : s8.mem = mem0 := by rw [hs8, hst7.2.1, hs7_mem]
  have hs8_run : s8.status = .Running := by rw [hs8, hst7.2.2.1]; exact hs7_run
  have hs8_sp : s8.sp = s.sp := by rw [hs8, hst7.2.2.2.1]; exact hs7_sp
  have hs8_x5 : s8.readReg64 (.gpr 5#5) = BitVec.ofNat 64 (rem' + 1) := by
    rw [hs8, hst7.2.2.2.2.2.1, hs7_other 5#5 (by decide) (by decide), hx5, show rem' + 2 = (rem' + 1) + 1 from rfl, BitVec.ofNat_add]
    exact BitVec.add_sub_cancel _ _
  have hs8_z : s8.pstate.z = false := by
    rw [hs8, hst7.2.2.2.2.1, hs7_other 5#5 (by decide) (by decide), hx5]
    apply Bool.eq_false_iff.mpr; intro hd
    have heq := of_decide_eq_true hd
    have ht := congrArg BitVec.toNat heq
    rw [BitVec.toNat_ofNat, show (1#64 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega)] at ht
    omega
  have hs8_other : ∀ k, k ≠ 5#5 → k ≠ 4#5 → k ≠ 6#5 → s8.readReg64 (.gpr k) = s.readReg64 (.gpr k) :=
    fun k hk5 hk4 hk6 => by rw [hs8, hst7.2.2.2.2.2.2 _ hk5, hs7_other _ hk4 hk6]
  have hev7 : mkEvent cL2SubsCnt s7 = ⟨s7.pc, s.sp, [], none⟩ := by
    dsimp only [mkEvent, dataAccesses]; rw [hs7_sp]
  have hf8 : cProg.fetchMem s8.mem s8.pc = some cL2BneLoop := by
    rw [hs8_mem, hs8_pc]; simpa [cProg, cLoop2Instr] using cFetch_loop2 hload (j := 8) (by decide)
  have hst8 := step_bcond_ne cProg s8 0xffffffffffffffe0#64
  obtain ⟨s9, hs9⟩ : ∃ s9, s9 = cProg.evalInst cL2BneLoop s8 := ⟨_, rfl⟩
  have hs9_pc : s9.pc = cBase + BitVec.ofNat 64 (4 * cLoop2Base ca.preset) := by
    rw [hs9, hst8.1, hs8_z]; simp only [Bool.not_false, ite_true]
    rw [hs8_pc]; exact cPc_l2_back cBase ca.preset
  have hs9_mem : s9.mem = mem0 := by rw [hs9, hst8.2.1, hs8_mem]
  have hs9_run : s9.status = .Running := by rw [hs9, hst8.2.2.1]; exact hs8_run
  have hs9_sp : s9.sp = s.sp := by rw [hs9, hst8.2.2.2.1]; exact hs8_sp
  have hs9_regs : ∀ k, s9.readReg64 (.gpr k) = s8.readReg64 (.gpr k) := fun k => by rw [hs9, hst8.2.2.2.2.2]
  have hev8 : mkEvent cL2BneLoop s8 = ⟨s8.pc, s.sp, [], none⟩ := by
    dsimp only [mkEvent, dataAccesses]; rw [hs8_sp]
  obtain ⟨f, restEvs, hw_rec, hf_pc, hf_sp, hf_run, hf_sav, hf_18, hacc_rec, hlen_rec, hev_rec, hout_rec⟩ :=
    ih (idx + 1) acc (by omega) hacc_lt s9
      hs9_run hs9_pc hs9_mem
      (by rw [hs9_regs, hs8_other 1#5 (by decide) (by decide) (by decide), hx1])
      (by rw [hs9_regs, hs8_other 2#5 (by decide) (by decide) (by decide), hx2])
      (by rw [hs9_regs, hs8_other 3#5 (by decide) (by decide) (by decide), hx3])
      (by rw [hs9_regs, hs8, hst7.2.2.2.2.2.2 _ (by decide), hs7_x4])
      (by rw [hs9_regs, hs8_x5])
      (by rw [hs9_regs, hs8_other 30#5 (by decide) (by decide) (by decide), hx30])
  have hw0 : DWalk cProg mkEvent 0 s f
      (mkEvent cL2LdrIdx s :: mkEvent cCmpIdx s1 :: mkEvent cBneNext s2 ::
       mkEvent cL2AddPtr s3 :: mkEvent cL2SubsCnt s7 :: mkEvent cL2BneLoop s8 :: restEvs) :=
    dwalk_step_nc_eq hrun hf0 rfl rfl hs1 <|
    dwalk_step_nc_eq hs1_run hf1 rfl rfl hs2 <|
    dwalk_step_nc_eq hs2_run hf2 rfl rfl hs3 <|
    dwalk_step_nc_eq hs3_run hf6 rfl rfl hs7 <|
    dwalk_step_nc_eq hs7_run hf7 rfl rfl hs8 <|
    dwalk_step_nc_eq hs8_run hf8 rfl rfl hs9 hw_rec
  have hout_step : GetPendingBalanceToWithdrawForBuilder.paymentsLoopOutcome m ca acc idx (rem' + 2) =
      GetPendingBalanceToWithdrawForBuilder.paymentsLoopOutcome m ca acc (idx + 1) (rem' + 1) := by
    simp [GetPendingBalanceToWithdrawForBuilder.paymentsLoopOutcome, hmatch]
  refine ⟨f, _, hw0, hf_pc, hf_sp.trans hs9_sp, hf_run, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk1 hk2
    rw [hf_sav k hk1 hk2]
    change s9.readReg64 (.gpr (BitVec.ofNat 5 k)) = s.readReg64 (.gpr (BitVec.ofNat 5 k))
    rw [hs9_regs,
      hs8_other _ (gpr_preserved_ne hk1 hk2 5#5 (by decide)) (gpr_preserved_ne hk1 hk2 4#5 (by decide))
        (gpr_preserved_ne hk1 hk2 6#5 (by decide))]
  · rw [hf_18]
    change s9.readReg64 (.gpr 18#5) = s.readReg64 (.gpr 18#5)
    rw [hs9_regs, hs8_other _ (by decide) (by decide) (by decide)]
  · rw [hout_step]; dsimp only [cLoop2Accesses]
    simp only [hmatch, ite_false]
    rw [List.flatMap_cons, List.flatMap_cons, List.flatMap_cons, List.flatMap_cons, List.flatMap_cons,
      List.flatMap_cons, hev0, hev1, hev2, hev6, hev7, hev8, hacc_rec]
    simp only [List.nil_append, List.cons_append]
  · rw [hout_step]; dsimp only [cLoop2Steps]
    simp only [hmatch, ite_false]
    repeat' rw [List.length_cons]
    rw [hlen_rec]
    have hadd : ∀ x y : Nat, x + y + 1 + 1 + 1 + 1 + 1 + 1 = 6 + x + y := fun _ _ => by omega
    exact hadd _ _
  · intro ev hev
    simp only [List.mem_cons] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | hrest
    · exact ⟨by rw [hev0], by rw [hev0]⟩
    · exact ⟨by rw [hev1], by rw [hev1]⟩
    · exact ⟨by rw [hev2], by rw [hev2]⟩
    · exact ⟨by rw [hev6], by rw [hev6]⟩
    · exact ⟨by rw [hev7], by rw [hev7]⟩
    · exact ⟨by rw [hev8], by rw [hev8]⟩
    · obtain ⟨hl, ht⟩ := hev_rec ev hrest
      exact ⟨hl.trans hs9_sp, ht⟩
  · rw [hout_step]; exact hout_rec



private theorem cLoop2_succ (cBase : BitVec 64) (m : CMemory) (ca : CArgs)
    (hfit_st : Fits ca.state (GetPendingBalanceToWithdrawForBuilder.beaconStateMinBytes ca.preset))
    (hfit_out : Fits ca.out 8)
    (hdisjOut : ∀ p, Within ca.out 8 p → ¬Within cBase.toNat (4 * (cPresetWords ca.preset).size) p)
    (mem0 : Arm64.Memory)
    (hload : (Arm64.Program.ofWords cBase (cPresetWords ca.preset).toList).CodeLoaded mem0)
    (hm_all : ∀ p, mem0.read8 p = m p)
    (hcanR_st : ∀ p, Within ca.state (GetPendingBalanceToWithdrawForBuilder.beaconStateMinBytes ca.preset) p →
      mem0.canRead p 1 = true)
    (hcanW_out : mem0.canWrite (addr ca.out) 8 = true)
    (retPc : BitVec 64)
    (rem' : Nat)
    (ih : ∀ idx acc,
      idx + (rem' + 1) ≤ GetPendingBalanceToWithdrawForBuilder.paymentsCount ca.preset →
      acc < 2 ^ 64 →
      ∀ s : Arm64.State,
        s.status = .Running →
        s.pc = cBase + BitVec.ofNat 64 (4 * cLoop2Base ca.preset) →
        s.mem = mem0 →
        s.readReg64 (.gpr 1#5) = BitVec.ofNat 64 (GetPendingBalanceToWithdrawForBuilder.builderIndexVal m ca) →
        s.readReg64 (.gpr 2#5) = addr ca.out →
        s.readReg64 (.gpr 3#5) = BitVec.ofNat 64 acc →
        s.readReg64 (.gpr 4#5) = addr (GetPendingBalanceToWithdrawForBuilder.paymentAddr ca idx) →
        s.readReg64 (.gpr 5#5) = BitVec.ofNat 64 (rem' + 1) →
        s.readReg64 (.gpr 30#5) = retPc →
        let cProg := Arm64.Program.ofWords cBase (cPresetWords ca.preset).toList
        ∃ f evs,
          DWalk cProg mkEvent 0 s f evs ∧
          f.pc = retPc ∧ f.sp = s.sp ∧ f.status = .Running ∧
          (∀ k, 19 ≤ k → k ≤ 29 → f.readReg64 (argReg k) = s.readReg64 (argReg k)) ∧
          f.readReg64 (argReg 18) = s.readReg64 (argReg 18) ∧
          evs.flatMap Event.accesses =
            cLoop2Accesses m ca acc idx rem' ++
              (match GetPendingBalanceToWithdrawForBuilder.paymentsLoopOutcome m ca acc idx (rem' + 1) with
               | some _ => [⟨true, addr ca.out, 8⟩]
               | none => []) ∧
          evs.length =
            cLoop2Steps m ca acc idx rem' +
              (match GetPendingBalanceToWithdrawForBuilder.paymentsLoopOutcome m ca acc idx (rem' + 1) with
               | some _ => 3
               | none => 2) ∧
          (∀ ev ∈ evs, ev.low = s.sp ∧ ev.target = none) ∧
          match GetPendingBalanceToWithdrawForBuilder.paymentsLoopOutcome m ca acc idx (rem' + 1) with
          | some total =>
            total < 2 ^ 64 ∧
            f.readReg64 (argReg 0) = 0#64 ∧
            f.mem = mem0.write64 (addr ca.out) (BitVec.ofNat 64 total)
          | none =>
            f.readReg64 (argReg 0) = 4#64 ∧
            f.mem = mem0) :
    ∀ idx acc,
      idx + (rem' + 2) ≤ GetPendingBalanceToWithdrawForBuilder.paymentsCount ca.preset →
      acc < 2 ^ 64 →
      ∀ s : Arm64.State,
        s.status = .Running →
        s.pc = cBase + BitVec.ofNat 64 (4 * cLoop2Base ca.preset) →
        s.mem = mem0 →
        s.readReg64 (.gpr 1#5) = BitVec.ofNat 64 (GetPendingBalanceToWithdrawForBuilder.builderIndexVal m ca) →
        s.readReg64 (.gpr 2#5) = addr ca.out →
        s.readReg64 (.gpr 3#5) = BitVec.ofNat 64 acc →
        s.readReg64 (.gpr 4#5) = addr (GetPendingBalanceToWithdrawForBuilder.paymentAddr ca idx) →
        s.readReg64 (.gpr 5#5) = BitVec.ofNat 64 (rem' + 2) →
        s.readReg64 (.gpr 30#5) = retPc →
        let cProg := Arm64.Program.ofWords cBase (cPresetWords ca.preset).toList
        ∃ f evs,
          DWalk cProg mkEvent 0 s f evs ∧
          f.pc = retPc ∧ f.sp = s.sp ∧ f.status = .Running ∧
          (∀ k, 19 ≤ k → k ≤ 29 → f.readReg64 (argReg k) = s.readReg64 (argReg k)) ∧
          f.readReg64 (argReg 18) = s.readReg64 (argReg 18) ∧
          evs.flatMap Event.accesses =
            cLoop2Accesses m ca acc idx (rem' + 1) ++
              (match GetPendingBalanceToWithdrawForBuilder.paymentsLoopOutcome m ca acc idx (rem' + 2) with
               | some _ => [⟨true, addr ca.out, 8⟩]
               | none => []) ∧
          evs.length =
            cLoop2Steps m ca acc idx (rem' + 1) +
              (match GetPendingBalanceToWithdrawForBuilder.paymentsLoopOutcome m ca acc idx (rem' + 2) with
               | some _ => 3
               | none => 2) ∧
          (∀ ev ∈ evs, ev.low = s.sp ∧ ev.target = none) ∧
          match GetPendingBalanceToWithdrawForBuilder.paymentsLoopOutcome m ca acc idx (rem' + 2) with
          | some total =>
            total < 2 ^ 64 ∧
            f.readReg64 (argReg 0) = 0#64 ∧
            f.mem = mem0.write64 (addr ca.out) (BitVec.ofNat 64 total)
          | none =>
            f.readReg64 (argReg 0) = 4#64 ∧
            f.mem = mem0 := by
  intro idx acc hbound hacc_lt s hrun hpc hmem hx1 hx2 hx3 hx4 hx5 hx30
  by_cases hmatch : GetPendingBalanceToWithdrawForBuilder.paymentBuilderIndex m ca idx =
      GetPendingBalanceToWithdrawForBuilder.builderIndexVal m ca
  · exact cLoop2_succ_match cBase m ca hfit_st hfit_out hdisjOut mem0 hload hm_all hcanR_st hcanW_out
      retPc rem' ih idx acc hbound hacc_lt s hrun hpc hmem hx1 hx2 hx3 hx4 hx5 hx30 hmatch
  · exact cLoop2_succ_nomatch cBase m ca hfit_st hfit_out hdisjOut mem0 hload hm_all hcanR_st hcanW_out
      retPc rem' ih idx acc hbound hacc_lt s hrun hpc hmem hx1 hx2 hx3 hx4 hx5 hx30 hmatch

private theorem cLoop2_eval (cBase : BitVec 64) (m : CMemory) (ca : CArgs)
    (hfit_st : Fits ca.state (GetPendingBalanceToWithdrawForBuilder.beaconStateMinBytes ca.preset))
    (hfit_out : Fits ca.out 8)
    (hdisjOut : ∀ p, Within ca.out 8 p → ¬Within cBase.toNat (4 * (cPresetWords ca.preset).size) p)
    (mem0 : Arm64.Memory)
    (hload : (Arm64.Program.ofWords cBase (cPresetWords ca.preset).toList).CodeLoaded mem0)
    (hm_all : ∀ p, mem0.read8 p = m p)
    (hcanR_st : ∀ p, Within ca.state (GetPendingBalanceToWithdrawForBuilder.beaconStateMinBytes ca.preset) p →
      mem0.canRead p 1 = true)
    (hcanW_out : mem0.canWrite (addr ca.out) 8 = true)
    (retPc : BitVec 64) :
    ∀ rem idx acc,
      idx + (rem + 1) ≤ GetPendingBalanceToWithdrawForBuilder.paymentsCount ca.preset →
      acc < 2 ^ 64 →
      ∀ s : Arm64.State,
        s.status = .Running →
        s.pc = cBase + BitVec.ofNat 64 (4 * cLoop2Base ca.preset) →
        s.mem = mem0 →
        s.readReg64 (.gpr 1#5) = BitVec.ofNat 64 (GetPendingBalanceToWithdrawForBuilder.builderIndexVal m ca) →
        s.readReg64 (.gpr 2#5) = addr ca.out →
        s.readReg64 (.gpr 3#5) = BitVec.ofNat 64 acc →
        s.readReg64 (.gpr 4#5) = addr (GetPendingBalanceToWithdrawForBuilder.paymentAddr ca idx) →
        s.readReg64 (.gpr 5#5) = BitVec.ofNat 64 (rem + 1) →
        s.readReg64 (.gpr 30#5) = retPc →
        let cProg := Arm64.Program.ofWords cBase (cPresetWords ca.preset).toList
        ∃ f evs,
          DWalk cProg mkEvent 0 s f evs ∧
          f.pc = retPc ∧ f.sp = s.sp ∧ f.status = .Running ∧
          (∀ k, 19 ≤ k → k ≤ 29 → f.readReg64 (argReg k) = s.readReg64 (argReg k)) ∧
          f.readReg64 (argReg 18) = s.readReg64 (argReg 18) ∧
          evs.flatMap Event.accesses =
            cLoop2Accesses m ca acc idx rem ++
              (match GetPendingBalanceToWithdrawForBuilder.paymentsLoopOutcome m ca acc idx (rem + 1) with
               | some _ => [⟨true, addr ca.out, 8⟩]
               | none => []) ∧
          evs.length =
            cLoop2Steps m ca acc idx rem +
              (match GetPendingBalanceToWithdrawForBuilder.paymentsLoopOutcome m ca acc idx (rem + 1) with
               | some _ => 3
               | none => 2) ∧
          (∀ ev ∈ evs, ev.low = s.sp ∧ ev.target = none) ∧
          match GetPendingBalanceToWithdrawForBuilder.paymentsLoopOutcome m ca acc idx (rem + 1) with
          | some total =>
            total < 2 ^ 64 ∧
            f.readReg64 (argReg 0) = 0#64 ∧
            f.mem = mem0.write64 (addr ca.out) (BitVec.ofNat 64 total)
          | none =>
            f.readReg64 (argReg 0) = 4#64 ∧
            f.mem = mem0 := by
  intro rem
  induction rem with
  | zero => exact cLoop2_zero cBase m ca hfit_st hfit_out hdisjOut mem0 hload hm_all hcanR_st hcanW_out retPc
  | succ rem' ih =>
    intro idx acc hbound hacc_lt s hrun hpc hmem hx1 hx2 hx3 hx4 hx5 hx30
    rw [show rem' + 1 + 1 = rem' + 2 from rfl] at hbound hx5 ⊢
    exact cLoop2_succ cBase m ca hfit_st hfit_out hdisjOut mem0 hload hm_all hcanR_st hcanW_out retPc rem'
      ih idx acc hbound hacc_lt s hrun hpc hmem hx1 hx2 hx3 hx4 hx5 hx30

private theorem cMid_mainnet (cBase : BitVec 64) (m : CMemory) (ca : CArgs)
    (hfit_st : Fits ca.state (GetPendingBalanceToWithdrawForBuilder.beaconStateMinBytes ca.preset))
    (hfit_out : Fits ca.out 8)
    (hdisjOut : ∀ p, Within ca.out 8 p → ¬Within cBase.toNat (4 * (cPresetWords ca.preset).size) p)
    (mem0 : Arm64.Memory)
    (hload : (Arm64.Program.ofWords cBase (cPresetWords ca.preset).toList).CodeLoaded mem0)
    (hm_all : ∀ p, mem0.read8 p = m p)
    (hcanR_st : ∀ p, Within ca.state (GetPendingBalanceToWithdrawForBuilder.beaconStateMinBytes ca.preset) p →
      mem0.canRead p 1 = true)
    (hcanW_out : mem0.canWrite (addr ca.out) 8 = true)
    (retPc : BitVec 64)
    (acc1 : Nat) (hacc1_lt : acc1 < 2 ^ 64)
    (s : Arm64.State) (hrun : s.status = .Running)
    (hpc : s.pc = cBase + BitVec.ofNat 64 (4 * cMidBase ca.preset))
    (hmem : s.mem = mem0)
    (hx0 : s.readReg64 (.gpr 0#5) = addr ca.state)
    (hx1 : s.readReg64 (.gpr 1#5) = BitVec.ofNat 64 (GetPendingBalanceToWithdrawForBuilder.builderIndexVal m ca))
    (hx2 : s.readReg64 (.gpr 2#5) = addr ca.out)
    (hx3 : s.readReg64 (.gpr 3#5) = BitVec.ofNat 64 acc1)
    (hx30 : s.readReg64 (.gpr 30#5) = retPc)
    (hp : ca.preset = .mainnet) :
    let cProg := Arm64.Program.ofWords cBase (cPresetWords ca.preset).toList
    ∃ f evs,
      DWalk cProg mkEvent 0 s f evs ∧
      f.pc = retPc ∧ f.sp = s.sp ∧ f.status = .Running ∧
      (∀ k, 19 ≤ k → k ≤ 29 → f.readReg64 (argReg k) = s.readReg64 (argReg k)) ∧
      f.readReg64 (argReg 18) = s.readReg64 (argReg 18) ∧
      evs.flatMap Event.accesses =
        cLoop2Accesses m ca acc1 0 (GetPendingBalanceToWithdrawForBuilder.paymentsCount ca.preset - 1) ++
          (match GetPendingBalanceToWithdrawForBuilder.paymentsLoopOutcome m ca acc1 0
              (GetPendingBalanceToWithdrawForBuilder.paymentsCount ca.preset) with
           | some _ => [⟨true, addr ca.out, 8⟩]
           | none => []) ∧
      evs.length =
        cMidSteps ca.preset +
          cLoop2Steps m ca acc1 0 (GetPendingBalanceToWithdrawForBuilder.paymentsCount ca.preset - 1) +
          (match GetPendingBalanceToWithdrawForBuilder.paymentsLoopOutcome m ca acc1 0
              (GetPendingBalanceToWithdrawForBuilder.paymentsCount ca.preset) with
           | some _ => 3
           | none => 2) ∧
      (∀ ev ∈ evs, ev.low = s.sp ∧ ev.target = none) ∧
      match GetPendingBalanceToWithdrawForBuilder.paymentsLoopOutcome m ca acc1 0
          (GetPendingBalanceToWithdrawForBuilder.paymentsCount ca.preset) with
      | some total =>
        total < 2 ^ 64 ∧
        f.readReg64 (argReg 0) = 0#64 ∧
        f.mem = mem0.write64 (addr ca.out) (BitVec.ofNat 64 total)
      | none =>
        f.readReg64 (argReg 0) = 4#64 ∧
        f.mem = mem0 := by
  let cProg := Arm64.Program.ofWords cBase (cPresetWords ca.preset).toList
  have hpc_ge : 1 ≤ GetPendingBalanceToWithdrawForBuilder.paymentsCount ca.preset := by
    cases ca.preset <;> decide
  have hpc_eq : GetPendingBalanceToWithdrawForBuilder.paymentsCount ca.preset - 1 + 1 =
      GetPendingBalanceToWithdrawForBuilder.paymentsCount ca.preset := Nat.sub_add_cancel hpc_ge
  have hp_keep := hp
  cases hp : ca.preset
  · -- Mainnet mid (4 instructions: 19..22)
    have himg : cProg = Arm64.Program.ofWords cBase (cPresetWords .mainnet).toList := by simp [cProg, hp]
    have hload' : (Arm64.Program.ofWords cBase (cPresetWords .mainnet).toList).CodeLoaded mem0 := hp ▸ hload
    have hpc' : s.pc = cBase + BitVec.ofNat 64 (4 * 19) := by rw [hpc, hp]; rfl
    have hf0 : cProg.fetchMem s.mem s.pc = some cmMovzPay := by
      rw [hmem, hpc', himg, cFetch_at hload' 19 (by decide)]; exact cDec_mid_m0
    have hst0 := step_movz cProg s 16#5 (by decide) 0xc910#16
    obtain ⟨s1, hs1⟩ : ∃ s1, s1 = cProg.evalInst cmMovzPay s := ⟨_, rfl⟩
    have hs1_pc : s1.pc = cBase + BitVec.ofNat 64 (4 * 20) := by rw [hs1, hst0.1, hpc']; exact cPc_step cBase 19
    have hs1_mem : s1.mem = mem0 := by rw [hs1, hst0.2.1, hmem]
    have hs1_run : s1.status = .Running := by rw [hs1, hst0.2.2.1]; exact hrun
    have hs1_sp : s1.sp = s.sp := by rw [hs1, hst0.2.2.2.1]
    have hs1_x16 : s1.readReg64 (.gpr 16#5) = 0xc910#64 := by rw [hs1, hst0.2.2.2.2.2.1]; rfl
    have hs1_other : ∀ k, k ≠ 16#5 → s1.readReg64 (.gpr k) = s.readReg64 (.gpr k) := fun k hk => by
      rw [hs1, hst0.2.2.2.2.2.2 _ hk]
    have hf1 : cProg.fetchMem s1.mem s1.pc = some cmMovk29 := by
      rw [hs1_mem, hs1_pc, himg, cFetch_at hload' 20 (by decide)]; exact cDec_mid_m1
    have hst1 := step_movk16 cProg s1 16#5 (by decide) 0x0029#16
    obtain ⟨s2, hs2⟩ : ∃ s2, s2 = cProg.evalInst cmMovk29 s1 := ⟨_, rfl⟩
    have hs2_pc : s2.pc = cBase + BitVec.ofNat 64 (4 * 21) := by rw [hs2, hst1.1, hs1_pc]; exact cPc_step cBase 20
    have hs2_mem : s2.mem = mem0 := by rw [hs2, hst1.2.1, hs1_mem]
    have hs2_run : s2.status = .Running := by rw [hs2, hst1.2.2.1]; exact hs1_run
    have hs2_sp : s2.sp = s.sp := by rw [hs2, hst1.2.2.2.1]; exact hs1_sp
    have hs2_x16 : s2.readReg64 (.gpr 16#5) = 0x0029c910#64 := by
      rw [hs2, hst1.2.2.2.2.2.1, hs1_x16]; decide
    have hs2_other : ∀ k, k ≠ 16#5 → s2.readReg64 (.gpr k) = s.readReg64 (.gpr k) := fun k hk => by
      rw [hs2, hst1.2.2.2.2.2.2 _ hk, hs1_other _ hk]
    have hf2 : cProg.fetchMem s2.mem s2.pc = some cAddPayBase := by
      rw [hs2_mem, hs2_pc, himg, cFetch_at hload' 21 (by decide)]; exact cDec_mid_m2
    have hst2 := step_add_shift cProg s2 4#5 0#5 16#5 (by decide)
    obtain ⟨s3, hs3⟩ : ∃ s3, s3 = cProg.evalInst cAddPayBase s2 := ⟨_, rfl⟩
    have hs3_pc : s3.pc = cBase + BitVec.ofNat 64 (4 * 22) := by rw [hs3, hst2.1, hs2_pc]; exact cPc_step cBase 21
    have hs3_mem : s3.mem = mem0 := by rw [hs3, hst2.2.1, hs2_mem]
    have hs3_run : s3.status = .Running := by rw [hs3, hst2.2.2.1]; exact hs2_run
    have hs3_sp : s3.sp = s.sp := by rw [hs3, hst2.2.2.2.1]; exact hs2_sp
    have hs3_x4 : s3.readReg64 (.gpr 4#5) =
        addr (GetPendingBalanceToWithdrawForBuilder.paymentAddr ca 0) := by
      rw [hs3, hst2.2.2.2.2.2.1, hs2_other 0#5 (by decide), hx0, hs2_x16]
      unfold addr GetPendingBalanceToWithdrawForBuilder.paymentAddr
      rw [hp, ← BitVec.ofNat_add]
      congr 1
    have hs3_other : ∀ k, k ≠ 4#5 → k ≠ 16#5 → s3.readReg64 (.gpr k) = s.readReg64 (.gpr k) :=
      fun k hk4 hk16 => by rw [hs3, hst2.2.2.2.2.2.2 _ hk4, hs2_other _ hk16]
    have hf3 : cProg.fetchMem s3.mem s3.pc = some (cMovPayCnt .mainnet) := by
      rw [hs3_mem, hs3_pc, himg, cFetch_at hload' 22 (by decide)]; exact cDec_mid_m3
    have hst3 := step_movz cProg s3 5#5 (by decide) 0x0040#16
    obtain ⟨s4, hs4⟩ : ∃ s4, s4 = cProg.evalInst (cMovPayCnt .mainnet) s3 := ⟨_, rfl⟩
    have hs4_pc : s4.pc = cBase + BitVec.ofNat 64 (4 * cLoop2Base ca.preset) := by
      rw [hs4, hst3.1, hs3_pc, hp]; change cBase + BitVec.ofNat 64 (4 * 22) + 4#64 = cBase + BitVec.ofNat 64 (4 * 23)
      exact cPc_step cBase 22
    have hs4_mem : s4.mem = mem0 := by rw [hs4, hst3.2.1, hs3_mem]
    have hs4_run : s4.status = .Running := by rw [hs4, hst3.2.2.1]; exact hs3_run
    have hs4_sp : s4.sp = s.sp := by rw [hs4, hst3.2.2.2.1]; exact hs3_sp
    have hs4_x5 : s4.readReg64 (.gpr 5#5) =
        BitVec.ofNat 64 ((GetPendingBalanceToWithdrawForBuilder.paymentsCount ca.preset - 1) + 1) := by
      rw [hs4, hst3.2.2.2.2.2.1, hp]; decide
    have hs4_other : ∀ k, k ≠ 5#5 → k ≠ 4#5 → k ≠ 16#5 → s4.readReg64 (.gpr k) = s.readReg64 (.gpr k) :=
      fun k hk5 hk4 hk16 => by rw [hs4, hst3.2.2.2.2.2.2 _ hk5, hs3_other _ hk4 hk16]
    obtain ⟨f, restEvs, hw_l2, hf_pc, hf_sp, hf_run, hf_sav, hf_18, hacc_l2, hlen_l2, hev_l2, hout_l2⟩ :=
      cLoop2_eval cBase m ca hfit_st hfit_out hdisjOut mem0 hload hm_all hcanR_st hcanW_out retPc
        (GetPendingBalanceToWithdrawForBuilder.paymentsCount ca.preset - 1) 0 acc1 (by omega) hacc1_lt
        s4 hs4_run hs4_pc hs4_mem
        (by rw [hs4_other 1#5 (by decide) (by decide) (by decide), hx1])
        (by rw [hs4_other 2#5 (by decide) (by decide) (by decide), hx2])
        (by rw [hs4_other 3#5 (by decide) (by decide) (by decide), hx3])
        (by rw [hs4, hst3.2.2.2.2.2.2 _ (by decide), hs3_x4])
        hs4_x5
        (by rw [hs4_other 30#5 (by decide) (by decide) (by decide), hx30])
    have hev0 : mkEvent cmMovzPay s = ⟨s.pc, s.sp, [], none⟩ := rfl
    have hev1 : mkEvent cmMovk29 s1 = ⟨s1.pc, s.sp, [], none⟩ := by dsimp only [mkEvent, dataAccesses]; rw [hs1_sp]
    have hev2 : mkEvent cAddPayBase s2 = ⟨s2.pc, s.sp, [], none⟩ := by dsimp only [mkEvent, dataAccesses]; rw [hs2_sp]
    have hev3 : mkEvent (cMovPayCnt .mainnet) s3 = ⟨s3.pc, s.sp, [], none⟩ := by
      dsimp only [mkEvent, dataAccesses]; rw [hs3_sp]
    have hw0 : DWalk cProg mkEvent 0 s f
        (mkEvent cmMovzPay s :: mkEvent cmMovk29 s1 :: mkEvent cAddPayBase s2 ::
         mkEvent (cMovPayCnt .mainnet) s3 :: restEvs) :=
      dwalk_step_nc_eq hrun hf0 rfl rfl hs1 <|
      dwalk_step_nc_eq hs1_run hf1 rfl rfl hs2 <|
      dwalk_step_nc_eq hs2_run hf2 rfl rfl hs3 <|
      dwalk_step_nc_eq hs3_run hf3 rfl rfl hs4 hw_l2
    rw [hp] at hpc_eq hacc_l2 hlen_l2 hout_l2
    have hw0' : DWalk (Arm64.Program.ofWords cBase (cPresetWords .mainnet).toList) mkEvent 0 s f _ := himg ▸ hw0
    refine ⟨f, _, hw0', hf_pc, hf_sp.trans hs4_sp, hf_run, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k hk1 hk2
      rw [hf_sav k hk1 hk2]
      change s4.readReg64 (.gpr (BitVec.ofNat 5 k)) = s.readReg64 (.gpr (BitVec.ofNat 5 k))
      exact hs4_other _ (gpr_preserved_ne hk1 hk2 5#5 (by decide))
        (gpr_preserved_ne hk1 hk2 4#5 (by decide)) (gpr_preserved_ne hk1 hk2 16#5 (by decide))
    · rw [hf_18]
      change s4.readReg64 (.gpr 18#5) = s.readReg64 (.gpr 18#5)
      exact hs4_other _ (by decide) (by decide) (by decide)
    · rw [List.flatMap_cons, List.flatMap_cons, List.flatMap_cons, List.flatMap_cons,
        hev0, hev1, hev2, hev3, hacc_l2, hpc_eq]
      simp only [List.nil_append]
    · rw [List.length_cons, List.length_cons, List.length_cons, List.length_cons, hlen_l2, hpc_eq]
      dsimp only [cMidSteps]
      have hadd : ∀ x y : Nat, x + y + 1 + 1 + 1 + 1 = 4 + x + y := fun _ _ => by omega
      exact hadd _ _
    · intro ev hev
      simp only [List.mem_cons] at hev
      rcases hev with rfl | rfl | rfl | rfl | hrest
      · exact ⟨by rw [hev0], by rw [hev0]⟩
      · exact ⟨by rw [hev1], by rw [hev1]⟩
      · exact ⟨by rw [hev2], by rw [hev2]⟩
      · exact ⟨by rw [hev3], by rw [hev3]⟩
      · obtain ⟨hl, ht⟩ := hev_l2 ev hrest; exact ⟨hl.trans hs4_sp, ht⟩
    · rw [hpc_eq] at hout_l2; exact hout_l2
  · rw [hp_keep] at hp; cases hp

private theorem cMid_minimal (cBase : BitVec 64) (m : CMemory) (ca : CArgs)
    (hfit_st : Fits ca.state (GetPendingBalanceToWithdrawForBuilder.beaconStateMinBytes ca.preset))
    (hfit_out : Fits ca.out 8)
    (hdisjOut : ∀ p, Within ca.out 8 p → ¬Within cBase.toNat (4 * (cPresetWords ca.preset).size) p)
    (mem0 : Arm64.Memory)
    (hload : (Arm64.Program.ofWords cBase (cPresetWords ca.preset).toList).CodeLoaded mem0)
    (hm_all : ∀ p, mem0.read8 p = m p)
    (hcanR_st : ∀ p, Within ca.state (GetPendingBalanceToWithdrawForBuilder.beaconStateMinBytes ca.preset) p →
      mem0.canRead p 1 = true)
    (hcanW_out : mem0.canWrite (addr ca.out) 8 = true)
    (retPc : BitVec 64)
    (acc1 : Nat) (hacc1_lt : acc1 < 2 ^ 64)
    (s : Arm64.State) (hrun : s.status = .Running)
    (hpc : s.pc = cBase + BitVec.ofNat 64 (4 * cMidBase ca.preset))
    (hmem : s.mem = mem0)
    (hx0 : s.readReg64 (.gpr 0#5) = addr ca.state)
    (hx1 : s.readReg64 (.gpr 1#5) = BitVec.ofNat 64 (GetPendingBalanceToWithdrawForBuilder.builderIndexVal m ca))
    (hx2 : s.readReg64 (.gpr 2#5) = addr ca.out)
    (hx3 : s.readReg64 (.gpr 3#5) = BitVec.ofNat 64 acc1)
    (hx30 : s.readReg64 (.gpr 30#5) = retPc)
    (hp : ca.preset = .minimal) :
    let cProg := Arm64.Program.ofWords cBase (cPresetWords ca.preset).toList
    ∃ f evs,
      DWalk cProg mkEvent 0 s f evs ∧
      f.pc = retPc ∧ f.sp = s.sp ∧ f.status = .Running ∧
      (∀ k, 19 ≤ k → k ≤ 29 → f.readReg64 (argReg k) = s.readReg64 (argReg k)) ∧
      f.readReg64 (argReg 18) = s.readReg64 (argReg 18) ∧
      evs.flatMap Event.accesses =
        cLoop2Accesses m ca acc1 0 (GetPendingBalanceToWithdrawForBuilder.paymentsCount ca.preset - 1) ++
          (match GetPendingBalanceToWithdrawForBuilder.paymentsLoopOutcome m ca acc1 0
              (GetPendingBalanceToWithdrawForBuilder.paymentsCount ca.preset) with
           | some _ => [⟨true, addr ca.out, 8⟩]
           | none => []) ∧
      evs.length =
        cMidSteps ca.preset +
          cLoop2Steps m ca acc1 0 (GetPendingBalanceToWithdrawForBuilder.paymentsCount ca.preset - 1) +
          (match GetPendingBalanceToWithdrawForBuilder.paymentsLoopOutcome m ca acc1 0
              (GetPendingBalanceToWithdrawForBuilder.paymentsCount ca.preset) with
           | some _ => 3
           | none => 2) ∧
      (∀ ev ∈ evs, ev.low = s.sp ∧ ev.target = none) ∧
      match GetPendingBalanceToWithdrawForBuilder.paymentsLoopOutcome m ca acc1 0
          (GetPendingBalanceToWithdrawForBuilder.paymentsCount ca.preset) with
      | some total =>
        total < 2 ^ 64 ∧
        f.readReg64 (argReg 0) = 0#64 ∧
        f.mem = mem0.write64 (addr ca.out) (BitVec.ofNat 64 total)
      | none =>
        f.readReg64 (argReg 0) = 4#64 ∧
        f.mem = mem0 := by
  let cProg := Arm64.Program.ofWords cBase (cPresetWords ca.preset).toList
  have hpc_ge : 1 ≤ GetPendingBalanceToWithdrawForBuilder.paymentsCount ca.preset := by
    cases ca.preset <;> decide
  have hpc_eq : GetPendingBalanceToWithdrawForBuilder.paymentsCount ca.preset - 1 + 1 =
      GetPendingBalanceToWithdrawForBuilder.paymentsCount ca.preset := Nat.sub_add_cancel hpc_ge
  have hp_keep := hp
  cases hp : ca.preset
  · rw [hp_keep] at hp; cases hp
  · -- Minimal mid (3 instructions: 15..17)
    have himg : cProg = Arm64.Program.ofWords cBase (cPresetWords .minimal).toList := by simp [cProg, hp]
    have hload' : (Arm64.Program.ofWords cBase (cPresetWords .minimal).toList).CodeLoaded mem0 := hp ▸ hload
    have hpc' : s.pc = cBase + BitVec.ofNat 64 (4 * 15) := by rw [hpc, hp]; rfl
    have hf0 : cProg.fetchMem s.mem s.pc = some cnMovzPay := by
      rw [hmem, hpc', himg, cFetch_at hload' 15 (by decide)]; exact cDec_mid_n0
    have hst0 := step_movz cProg s 16#5 (by decide) 0x2998#16
    obtain ⟨s1, hs1⟩ : ∃ s1, s1 = cProg.evalInst cnMovzPay s := ⟨_, rfl⟩
    have hs1_pc : s1.pc = cBase + BitVec.ofNat 64 (4 * 16) := by rw [hs1, hst0.1, hpc']; exact cPc_step cBase 15
    have hs1_mem : s1.mem = mem0 := by rw [hs1, hst0.2.1, hmem]
    have hs1_run : s1.status = .Running := by rw [hs1, hst0.2.2.1]; exact hrun
    have hs1_sp : s1.sp = s.sp := by rw [hs1, hst0.2.2.2.1]
    have hs1_x16 : s1.readReg64 (.gpr 16#5) = 0x2998#64 := by rw [hs1, hst0.2.2.2.2.2.1]; rfl
    have hs1_other : ∀ k, k ≠ 16#5 → s1.readReg64 (.gpr k) = s.readReg64 (.gpr k) := fun k hk => by
      rw [hs1, hst0.2.2.2.2.2.2 _ hk]
    have hf1 : cProg.fetchMem s1.mem s1.pc = some cAddPayBase := by
      rw [hs1_mem, hs1_pc, himg, cFetch_at hload' 16 (by decide)]; exact cDec_mid_n1
    have hst1 := step_add_shift cProg s1 4#5 0#5 16#5 (by decide)
    obtain ⟨s2, hs2⟩ : ∃ s2, s2 = cProg.evalInst cAddPayBase s1 := ⟨_, rfl⟩
    have hs2_pc : s2.pc = cBase + BitVec.ofNat 64 (4 * 17) := by rw [hs2, hst1.1, hs1_pc]; exact cPc_step cBase 16
    have hs2_mem : s2.mem = mem0 := by rw [hs2, hst1.2.1, hs1_mem]
    have hs2_run : s2.status = .Running := by rw [hs2, hst1.2.2.1]; exact hs1_run
    have hs2_sp : s2.sp = s.sp := by rw [hs2, hst1.2.2.2.1]; exact hs1_sp
    have hs2_x4 : s2.readReg64 (.gpr 4#5) =
        addr (GetPendingBalanceToWithdrawForBuilder.paymentAddr ca 0) := by
      rw [hs2, hst1.2.2.2.2.2.1, hs1_other 0#5 (by decide), hx0, hs1_x16]
      unfold addr GetPendingBalanceToWithdrawForBuilder.paymentAddr
      rw [hp, ← BitVec.ofNat_add]
      congr 1
    have hs2_other : ∀ k, k ≠ 4#5 → k ≠ 16#5 → s2.readReg64 (.gpr k) = s.readReg64 (.gpr k) :=
      fun k hk4 hk16 => by rw [hs2, hst1.2.2.2.2.2.2 _ hk4, hs1_other _ hk16]
    have hf2 : cProg.fetchMem s2.mem s2.pc = some (cMovPayCnt .minimal) := by
      rw [hs2_mem, hs2_pc, himg, cFetch_at hload' 17 (by decide)]; exact cDec_mid_n2
    have hst2 := step_movz cProg s2 5#5 (by decide) 0x0010#16
    obtain ⟨s3, hs3⟩ : ∃ s3, s3 = cProg.evalInst (cMovPayCnt .minimal) s2 := ⟨_, rfl⟩
    have hs3_pc : s3.pc = cBase + BitVec.ofNat 64 (4 * cLoop2Base ca.preset) := by
      rw [hs3, hst2.1, hs2_pc, hp]; change cBase + BitVec.ofNat 64 (4 * 17) + 4#64 = cBase + BitVec.ofNat 64 (4 * 18)
      exact cPc_step cBase 17
    have hs3_mem : s3.mem = mem0 := by rw [hs3, hst2.2.1, hs2_mem]
    have hs3_run : s3.status = .Running := by rw [hs3, hst2.2.2.1]; exact hs2_run
    have hs3_sp : s3.sp = s.sp := by rw [hs3, hst2.2.2.2.1]; exact hs2_sp
    have hs3_x5 : s3.readReg64 (.gpr 5#5) =
        BitVec.ofNat 64 ((GetPendingBalanceToWithdrawForBuilder.paymentsCount ca.preset - 1) + 1) := by
      rw [hs3, hst2.2.2.2.2.2.1, hp]; decide
    have hs3_other : ∀ k, k ≠ 5#5 → k ≠ 4#5 → k ≠ 16#5 → s3.readReg64 (.gpr k) = s.readReg64 (.gpr k) :=
      fun k hk5 hk4 hk16 => by rw [hs3, hst2.2.2.2.2.2.2 _ hk5, hs2_other _ hk4 hk16]
    obtain ⟨f, restEvs, hw_l2, hf_pc, hf_sp, hf_run, hf_sav, hf_18, hacc_l2, hlen_l2, hev_l2, hout_l2⟩ :=
      cLoop2_eval cBase m ca hfit_st hfit_out hdisjOut mem0 hload hm_all hcanR_st hcanW_out retPc
        (GetPendingBalanceToWithdrawForBuilder.paymentsCount ca.preset - 1) 0 acc1 (by omega) hacc1_lt
        s3 hs3_run hs3_pc hs3_mem
        (by rw [hs3_other 1#5 (by decide) (by decide) (by decide), hx1])
        (by rw [hs3_other 2#5 (by decide) (by decide) (by decide), hx2])
        (by rw [hs3_other 3#5 (by decide) (by decide) (by decide), hx3])
        (by rw [hs3, hst2.2.2.2.2.2.2 _ (by decide), hs2_x4])
        hs3_x5
        (by rw [hs3_other 30#5 (by decide) (by decide) (by decide), hx30])
    have hev0 : mkEvent cnMovzPay s = ⟨s.pc, s.sp, [], none⟩ := rfl
    have hev1 : mkEvent cAddPayBase s1 = ⟨s1.pc, s.sp, [], none⟩ := by dsimp only [mkEvent, dataAccesses]; rw [hs1_sp]
    have hev2 : mkEvent (cMovPayCnt .minimal) s2 = ⟨s2.pc, s.sp, [], none⟩ := by
      dsimp only [mkEvent, dataAccesses]; rw [hs2_sp]
    have hw0 : DWalk cProg mkEvent 0 s f
        (mkEvent cnMovzPay s :: mkEvent cAddPayBase s1 :: mkEvent (cMovPayCnt .minimal) s2 :: restEvs) :=
      dwalk_step_nc_eq hrun hf0 rfl rfl hs1 <|
      dwalk_step_nc_eq hs1_run hf1 rfl rfl hs2 <|
      dwalk_step_nc_eq hs2_run hf2 rfl rfl hs3 hw_l2
    rw [hp] at hpc_eq hacc_l2 hlen_l2 hout_l2
    have hw0' : DWalk (Arm64.Program.ofWords cBase (cPresetWords .minimal).toList) mkEvent 0 s f _ := himg ▸ hw0
    refine ⟨f, _, hw0', hf_pc, hf_sp.trans hs3_sp, hf_run, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k hk1 hk2
      rw [hf_sav k hk1 hk2]
      change s3.readReg64 (.gpr (BitVec.ofNat 5 k)) = s.readReg64 (.gpr (BitVec.ofNat 5 k))
      exact hs3_other _ (gpr_preserved_ne hk1 hk2 5#5 (by decide))
        (gpr_preserved_ne hk1 hk2 4#5 (by decide)) (gpr_preserved_ne hk1 hk2 16#5 (by decide))
    · rw [hf_18]
      change s3.readReg64 (.gpr 18#5) = s.readReg64 (.gpr 18#5)
      exact hs3_other _ (by decide) (by decide) (by decide)
    · rw [List.flatMap_cons, List.flatMap_cons, List.flatMap_cons, hev0, hev1, hev2, hacc_l2, hpc_eq]
      simp only [List.nil_append]
    · rw [List.length_cons, List.length_cons, List.length_cons, hlen_l2, hpc_eq]
      dsimp only [cMidSteps]
      have hadd : ∀ x y : Nat, x + y + 1 + 1 + 1 = 3 + x + y := fun _ _ => by omega
      exact hadd _ _
    · intro ev hev
      simp only [List.mem_cons] at hev
      rcases hev with rfl | rfl | rfl | hrest
      · exact ⟨by rw [hev0], by rw [hev0]⟩
      · exact ⟨by rw [hev1], by rw [hev1]⟩
      · exact ⟨by rw [hev2], by rw [hev2]⟩
      · obtain ⟨hl, ht⟩ := hev_l2 ev hrest; exact ⟨hl.trans hs3_sp, ht⟩
    · rw [hpc_eq] at hout_l2; exact hout_l2


private theorem cMid_eval (cBase : BitVec 64) (m : CMemory) (ca : CArgs)
    (hfit_st : Fits ca.state (GetPendingBalanceToWithdrawForBuilder.beaconStateMinBytes ca.preset))
    (hfit_out : Fits ca.out 8)
    (hdisjOut : ∀ p, Within ca.out 8 p → ¬Within cBase.toNat (4 * (cPresetWords ca.preset).size) p)
    (mem0 : Arm64.Memory)
    (hload : (Arm64.Program.ofWords cBase (cPresetWords ca.preset).toList).CodeLoaded mem0)
    (hm_all : ∀ p, mem0.read8 p = m p)
    (hcanR_st : ∀ p, Within ca.state (GetPendingBalanceToWithdrawForBuilder.beaconStateMinBytes ca.preset) p →
      mem0.canRead p 1 = true)
    (hcanW_out : mem0.canWrite (addr ca.out) 8 = true)
    (retPc : BitVec 64)
    (acc1 : Nat) (hacc1_lt : acc1 < 2 ^ 64)
    (s : Arm64.State) (hrun : s.status = .Running)
    (hpc : s.pc = cBase + BitVec.ofNat 64 (4 * cMidBase ca.preset))
    (hmem : s.mem = mem0)
    (hx0 : s.readReg64 (.gpr 0#5) = addr ca.state)
    (hx1 : s.readReg64 (.gpr 1#5) = BitVec.ofNat 64 (GetPendingBalanceToWithdrawForBuilder.builderIndexVal m ca))
    (hx2 : s.readReg64 (.gpr 2#5) = addr ca.out)
    (hx3 : s.readReg64 (.gpr 3#5) = BitVec.ofNat 64 acc1)
    (hx30 : s.readReg64 (.gpr 30#5) = retPc) :
    let cProg := Arm64.Program.ofWords cBase (cPresetWords ca.preset).toList
    ∃ f evs,
      DWalk cProg mkEvent 0 s f evs ∧
      f.pc = retPc ∧ f.sp = s.sp ∧ f.status = .Running ∧
      (∀ k, 19 ≤ k → k ≤ 29 → f.readReg64 (argReg k) = s.readReg64 (argReg k)) ∧
      f.readReg64 (argReg 18) = s.readReg64 (argReg 18) ∧
      evs.flatMap Event.accesses =
        cLoop2Accesses m ca acc1 0 (GetPendingBalanceToWithdrawForBuilder.paymentsCount ca.preset - 1) ++
          (match GetPendingBalanceToWithdrawForBuilder.paymentsLoopOutcome m ca acc1 0
              (GetPendingBalanceToWithdrawForBuilder.paymentsCount ca.preset) with
           | some _ => [⟨true, addr ca.out, 8⟩]
           | none => []) ∧
      evs.length =
        cMidSteps ca.preset +
          cLoop2Steps m ca acc1 0 (GetPendingBalanceToWithdrawForBuilder.paymentsCount ca.preset - 1) +
          (match GetPendingBalanceToWithdrawForBuilder.paymentsLoopOutcome m ca acc1 0
              (GetPendingBalanceToWithdrawForBuilder.paymentsCount ca.preset) with
           | some _ => 3
           | none => 2) ∧
      (∀ ev ∈ evs, ev.low = s.sp ∧ ev.target = none) ∧
      match GetPendingBalanceToWithdrawForBuilder.paymentsLoopOutcome m ca acc1 0
          (GetPendingBalanceToWithdrawForBuilder.paymentsCount ca.preset) with
      | some total =>
        total < 2 ^ 64 ∧
        f.readReg64 (argReg 0) = 0#64 ∧
        f.mem = mem0.write64 (addr ca.out) (BitVec.ofNat 64 total)
      | none =>
        f.readReg64 (argReg 0) = 4#64 ∧
        f.mem = mem0 := by
  let cProg := Arm64.Program.ofWords cBase (cPresetWords ca.preset).toList
  have hpc_ge : 1 ≤ GetPendingBalanceToWithdrawForBuilder.paymentsCount ca.preset := by
    cases ca.preset <;> decide
  have hpc_eq : GetPendingBalanceToWithdrawForBuilder.paymentsCount ca.preset - 1 + 1 =
      GetPendingBalanceToWithdrawForBuilder.paymentsCount ca.preset := Nat.sub_add_cancel hpc_ge
  cases hp : ca.preset
  · rw [← hp]; exact cMid_mainnet cBase m ca hfit_st hfit_out hdisjOut mem0 hload hm_all hcanR_st hcanW_out retPc acc1 hacc1_lt s hrun hpc hmem hx0 hx1 hx2 hx3 hx30 hp
  · rw [← hp]; exact cMid_minimal cBase m ca hfit_st hfit_out hdisjOut mem0 hload hm_all hcanR_st hcanW_out retPc acc1 hacc1_lt s hrun hpc hmem hx0 hx1 hx2 hx3 hx30 hp

private theorem cLoop1_eval (cBase : BitVec 64) (m : CMemory) (ca : CArgs)
    (hfit_st : Fits ca.state (GetPendingBalanceToWithdrawForBuilder.beaconStateMinBytes ca.preset))
    (hfit_w : Fits (ca.state + GetPendingBalanceToWithdrawForBuilder.partOffset m ca)
      (GetPendingBalanceToWithdrawForBuilder.withdrawalMemBytes * GetPendingBalanceToWithdrawForBuilder.partCount m ca))
    (hfit_out : Fits ca.out 8)
    (hdisjOut : ∀ p, Within ca.out 8 p → ¬Within cBase.toNat (4 * (cPresetWords ca.preset).size) p)
    (mem0 : Arm64.Memory)
    (hload : (Arm64.Program.ofWords cBase (cPresetWords ca.preset).toList).CodeLoaded mem0)
    (hm_all : ∀ p, mem0.read8 p = m p)
    (hcanR_st : ∀ p, Within ca.state (GetPendingBalanceToWithdrawForBuilder.beaconStateMinBytes ca.preset) p →
      mem0.canRead p 1 = true)
    (hcanR_w : ∀ p, Within (ca.state + GetPendingBalanceToWithdrawForBuilder.partOffset m ca)
      (GetPendingBalanceToWithdrawForBuilder.withdrawalMemBytes * GetPendingBalanceToWithdrawForBuilder.partCount m ca) p →
      mem0.canRead p 1 = true)
    (hcanW_out : mem0.canWrite (addr ca.out) 8 = true)
    (retPc : BitVec 64) :
    ∀ rem idx acc,
      idx + rem = GetPendingBalanceToWithdrawForBuilder.partCount m ca →
      acc < 2 ^ 64 →
      ∀ s : Arm64.State,
        s.status = .Running →
        s.pc = cBase + BitVec.ofNat 64 (4 * cLoop1Base ca.preset) →
        s.mem = mem0 →
        s.readReg64 (.gpr 0#5) = addr ca.state →
        s.readReg64 (.gpr 1#5) = BitVec.ofNat 64 (GetPendingBalanceToWithdrawForBuilder.builderIndexVal m ca) →
        s.readReg64 (.gpr 2#5) = addr ca.out →
        s.readReg64 (.gpr 3#5) = BitVec.ofNat 64 acc →
        s.readReg64 (.gpr 4#5) = addr (GetPendingBalanceToWithdrawForBuilder.withdrawalAddr m ca idx) →
        s.readReg64 (.gpr 5#5) = BitVec.ofNat 64 rem →
        s.readReg64 (.gpr 30#5) = retPc →
        let cProg := Arm64.Program.ofWords cBase (cPresetWords ca.preset).toList
        ∃ f evs,
          DWalk cProg mkEvent 0 s f evs ∧
          f.pc = retPc ∧ f.sp = s.sp ∧ f.status = .Running ∧
          (∀ k, 19 ≤ k → k ≤ 29 → f.readReg64 (argReg k) = s.readReg64 (argReg k)) ∧
          f.readReg64 (argReg 18) = s.readReg64 (argReg 18) ∧
          evs.flatMap Event.accesses =
            cLoop1Accesses m ca acc idx rem ++
              (match GetPendingBalanceToWithdrawForBuilder.withdrawalsLoopOutcome m ca acc idx rem with
               | none => []
               | some acc1 =>
                 cLoop2Accesses m ca acc1 0 (GetPendingBalanceToWithdrawForBuilder.paymentsCount ca.preset - 1) ++
                   match GetPendingBalanceToWithdrawForBuilder.paymentsLoopOutcome m ca acc1 0
                       (GetPendingBalanceToWithdrawForBuilder.paymentsCount ca.preset) with
                   | some _ => [⟨true, addr ca.out, 8⟩]
                   | none => []) ∧
          evs.length =
            cLoop1Steps m ca acc idx rem +
              (match GetPendingBalanceToWithdrawForBuilder.withdrawalsLoopOutcome m ca acc idx rem with
               | none => 2
               | some acc1 =>
                 cMidSteps ca.preset +
                   cLoop2Steps m ca acc1 0 (GetPendingBalanceToWithdrawForBuilder.paymentsCount ca.preset - 1) +
                   match GetPendingBalanceToWithdrawForBuilder.paymentsLoopOutcome m ca acc1 0
                       (GetPendingBalanceToWithdrawForBuilder.paymentsCount ca.preset) with
                   | some _ => 3
                   | none => 2) ∧
          (∀ ev ∈ evs, ev.low = s.sp ∧ ev.target = none) ∧
          match (match GetPendingBalanceToWithdrawForBuilder.withdrawalsLoopOutcome m ca acc idx rem with
                 | some acc1 => GetPendingBalanceToWithdrawForBuilder.paymentsLoopOutcome m ca acc1 0
                     (GetPendingBalanceToWithdrawForBuilder.paymentsCount ca.preset)
                 | none => none) with
          | some total =>
            total < 2 ^ 64 ∧
            f.readReg64 (argReg 0) = 0#64 ∧
            f.mem = mem0.write64 (addr ca.out) (BitVec.ofNat 64 total)
          | none =>
            f.readReg64 (argReg 0) = 4#64 ∧
            f.mem = mem0 := by
  let cProg := Arm64.Program.ofWords cBase (cPresetWords ca.preset).toList
  intro rem
  induction rem with
  | zero =>
    intro idx acc _hbound hacc_lt s hrun hpc hmem hx0 hx1 hx2 hx3 hx4 hx5 hx30
    have hf0 : cProg.fetchMem s.mem s.pc = some cL1Cbz := by
      rw [hmem, hpc]; simpa [cProg, cLoop1Instr] using cFetch_loop1 hload (j := 0) (by decide)
    have hst0 := step_cbz cProg s 5#5 0x28#64
    obtain ⟨s1, hs1⟩ : ∃ s1, s1 = cProg.evalInst cL1Cbz s := ⟨_, rfl⟩
    have hz_t : (s.readReg64 (.gpr 5#5) == 0#64) = true := by rw [hx5]; rfl
    have hs1_pc : s1.pc = cBase + BitVec.ofNat 64 (4 * cMidBase ca.preset) := by
      rw [hs1, hst0.1, hz_t]; simp only [ite_true]; rw [hpc]; exact cPc_l1_cbz_mid cBase ca.preset
    have hs1_mem : s1.mem = mem0 := by rw [hs1, hst0.2.1, hmem]
    have hs1_run : s1.status = .Running := by rw [hs1, hst0.2.2.1]; exact hrun
    have hs1_sp : s1.sp = s.sp := by rw [hs1, hst0.2.2.2.1]
    have hs1_regs : ∀ k, s1.readReg64 (.gpr k) = s.readReg64 (.gpr k) := fun k => by rw [hs1, hst0.2.2.2.2.2]
    have hev0 : mkEvent cL1Cbz s = ⟨s.pc, s.sp, [], none⟩ := rfl
    obtain ⟨f, restEvs, hw_mid, hf_pc, hf_sp, hf_run, hf_sav, hf_18, hacc_mid, hlen_mid, hev_mid, hout_mid⟩ :=
      cMid_eval cBase m ca hfit_st hfit_out hdisjOut mem0 hload hm_all hcanR_st hcanW_out retPc acc hacc_lt
        s1 hs1_run hs1_pc hs1_mem (by rw [hs1_regs, hx0]) (by rw [hs1_regs, hx1])
        (by rw [hs1_regs, hx2]) (by rw [hs1_regs, hx3]) (by rw [hs1_regs, hx30])
    have hw0 : DWalk cProg mkEvent 0 s f (mkEvent cL1Cbz s :: restEvs) :=
      dwalk_step_nc_eq hrun hf0 rfl rfl hs1 hw_mid
    have hwo_eq : GetPendingBalanceToWithdrawForBuilder.withdrawalsLoopOutcome m ca acc idx 0 = some acc := rfl
    refine ⟨f, _, hw0, hf_pc, hf_sp.trans hs1_sp, hf_run, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k hk1 hk2
      rw [hf_sav k hk1 hk2]
      change s1.readReg64 (.gpr (BitVec.ofNat 5 k)) = s.readReg64 (.gpr (BitVec.ofNat 5 k))
      rw [hs1_regs]
    · rw [hf_18]; change s1.readReg64 (.gpr 18#5) = s.readReg64 (.gpr 18#5); rw [hs1_regs]
    · rw [hwo_eq]; dsimp only [cLoop1Accesses]
      rw [List.flatMap_cons, hev0, List.nil_append, hacc_mid, List.nil_append]
    · rw [hwo_eq]; dsimp only [cLoop1Steps]
      rw [List.length_cons, hlen_mid, Nat.add_comm]; try ac_rfl
    · intro ev hev
      simp only [List.mem_cons] at hev
      rcases hev with rfl | hrest
      · exact ⟨by rw [hev0], by rw [hev0]⟩
      · obtain ⟨hl, ht⟩ := hev_mid ev hrest; exact ⟨hl.trans hs1_sp, ht⟩
    · rw [hwo_eq]; exact hout_mid
  | succ rem ih =>
    intro idx acc hbound hacc_lt s hrun hpc hmem hx0 hx1 hx2 hx3 hx4 hx5 hx30
    have hidx_lt : idx < GetPendingBalanceToWithdrawForBuilder.partCount m ca := by omega
    have hrem_lt : rem + 1 < 2 ^ 64 := by
      have hcnt := u64At_lt m (ca.state + GetPendingBalanceToWithdrawForBuilder.builderPendingWithdrawalsCountOffset ca.preset)
      change GetPendingBalanceToWithdrawForBuilder.partCount m ca < 2 ^ 64 at hcnt
      omega
    -- 0: cbz x5, +0x28 (not taken)
    have hf0 : cProg.fetchMem s.mem s.pc = some cL1Cbz := by
      rw [hmem, hpc]; simpa [cProg, cLoop1Instr] using cFetch_loop1 hload (j := 0) (by decide)
    have hst0 := step_cbz cProg s 5#5 0x28#64
    obtain ⟨s1, hs1⟩ : ∃ s1, s1 = cProg.evalInst cL1Cbz s := ⟨_, rfl⟩
    have hz_f : (s.readReg64 (.gpr 5#5) == 0#64) = false := by
      apply Bool.eq_false_iff.mpr; intro heq
      have h5 : s.readReg64 (.gpr 5#5) = 0#64 := beq_iff_eq.mp heq
      rw [hx5] at h5
      have ht := congrArg BitVec.toNat h5
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrem_lt, show (0#64 : BitVec 64).toNat = 0 from rfl] at ht
      omega
    have hs1_pc : s1.pc = cBase + BitVec.ofNat 64 (4 * (cLoop1Base ca.preset + 1)) := by
      rw [hs1, hst0.1, hz_f]; simp only [Bool.false_eq_true, ite_false]
      rw [hpc]; exact cPc_step cBase (cLoop1Base ca.preset + 0)
    have hs1_mem : s1.mem = mem0 := by rw [hs1, hst0.2.1, hmem]
    have hs1_run : s1.status = .Running := by rw [hs1, hst0.2.2.1]; exact hrun
    have hs1_sp : s1.sp = s.sp := by rw [hs1, hst0.2.2.2.1]
    have hs1_regs : ∀ k, s1.readReg64 (.gpr k) = s.readReg64 (.gpr k) := fun k => by rw [hs1, hst0.2.2.2.2.2]
    have hev0 : mkEvent cL1Cbz s = ⟨s.pc, s.sp, [], none⟩ := rfl
    -- 1: ldr x6, [x4, #0x20]
    have hf1 : cProg.fetchMem s1.mem s1.pc = some cL1LdrIdx := by
      rw [hs1_mem, hs1_pc]; simpa [cProg, cLoop1Instr] using cFetch_loop1 hload (j := 1) (by decide)
    have hfit_widx := cFits_withdrawal_field m ca hfit_w (off := GetPendingBalanceToWithdrawForBuilder.withdrawalBuilderIndexOffset) hidx_lt (by decide)
    have hcanR_widx : s1.mem.canRead (addr (GetPendingBalanceToWithdrawForBuilder.withdrawalAddr m ca idx +
        GetPendingBalanceToWithdrawForBuilder.withdrawalBuilderIndexOffset)) 8 = true := by
      rw [hs1_mem]
      exact canRead8_of_within mem0 _ _ hcanR_w _ hfit_widx fun j hj =>
        cWithin_withdrawal_field m ca hfit_w hidx_lt _ (by decide) j hj
    have hea1 : s1.readReg64 (.gpr 4#5) + 0x20#64 =
        addr (GetPendingBalanceToWithdrawForBuilder.withdrawalAddr m ca idx +
          GetPendingBalanceToWithdrawForBuilder.withdrawalBuilderIndexOffset) := by
      rw [hs1_regs, hx4]; unfold addr; rw [← BitVec.ofNat_add]; rfl
    have hread1 : s1.mem.read64 (addr (GetPendingBalanceToWithdrawForBuilder.withdrawalAddr m ca idx +
        GetPendingBalanceToWithdrawForBuilder.withdrawalBuilderIndexOffset)) =
        BitVec.ofNat 64 (GetPendingBalanceToWithdrawForBuilder.withdrawalBuilderIndex m ca idx) := by
      rw [hs1_mem]; exact read64_eq_ofNat_u64At mem0 m hm_all _
    have hst1 := step_ldr_off cProg s1 6#5 4#5 (by decide) 0x20#64 _ hea1 hcanR_widx
    obtain ⟨s2, hs2⟩ : ∃ s2, s2 = cProg.evalInst cL1LdrIdx s1 := ⟨_, rfl⟩
    have hs2_pc : s2.pc = cBase + BitVec.ofNat 64 (4 * (cLoop1Base ca.preset + 2)) := by
      rw [hs2, hst1.1, hs1_pc]; exact cPc_step cBase (cLoop1Base ca.preset + 1)
    have hs2_mem : s2.mem = mem0 := by rw [hs2, hst1.2.1, hs1_mem]
    have hs2_run : s2.status = .Running := by rw [hs2, hst1.2.2.1]; exact hs1_run
    have hs2_sp : s2.sp = s.sp := by rw [hs2, hst1.2.2.2.1]; exact hs1_sp
    have hs2_x6 : s2.readReg64 (.gpr 6#5) =
        BitVec.ofNat 64 (GetPendingBalanceToWithdrawForBuilder.withdrawalBuilderIndex m ca idx) := by
      rw [hs2, hst1.2.2.2.2.2.1, hread1]
    have hs2_other : ∀ k, k ≠ 6#5 → s2.readReg64 (.gpr k) = s.readReg64 (.gpr k) := fun k hk => by
      rw [hs2, hst1.2.2.2.2.2.2 _ hk, hs1_regs]
    have hev1 : mkEvent cL1LdrIdx s1 =
        ⟨s1.pc, s.sp, [⟨false, addr (GetPendingBalanceToWithdrawForBuilder.withdrawalAddr m ca idx +
          GetPendingBalanceToWithdrawForBuilder.withdrawalBuilderIndexOffset), 8⟩], none⟩ := by
      rw [← hs1_sp]; exact mkEvent_ldr_off s1 6#5 4#5 0x20#64 _ hea1
    -- 2: cmp x6, x1
    have hf2 : cProg.fetchMem s2.mem s2.pc = some cCmpIdx := by
      rw [hs2_mem, hs2_pc]; simpa [cProg, cLoop1Instr] using cFetch_loop1 hload (j := 2) (by decide)
    have hst2 := step_cmp_subs cProg s2 6#5 1#5
    obtain ⟨s3, hs3⟩ : ∃ s3, s3 = cProg.evalInst cCmpIdx s2 := ⟨_, rfl⟩
    have hs3_pc : s3.pc = cBase + BitVec.ofNat 64 (4 * (cLoop1Base ca.preset + 3)) := by
      rw [hs3, hst2.1, hs2_pc]; exact cPc_step cBase (cLoop1Base ca.preset + 2)
    have hs3_mem : s3.mem = mem0 := by rw [hs3, hst2.2.1, hs2_mem]
    have hs3_run : s3.status = .Running := by rw [hs3, hst2.2.2.1]; exact hs2_run
    have hs3_sp : s3.sp = s.sp := by rw [hs3, hst2.2.2.2.1]; exact hs2_sp
    have hwi_lt : GetPendingBalanceToWithdrawForBuilder.withdrawalBuilderIndex m ca idx < 2 ^ 64 := u64At_lt m _
    have hbval_lt : GetPendingBalanceToWithdrawForBuilder.builderIndexVal m ca < 2 ^ 64 := u64At_lt m _
    have hs3_z : s3.pstate.z = decide (GetPendingBalanceToWithdrawForBuilder.withdrawalBuilderIndex m ca idx =
        GetPendingBalanceToWithdrawForBuilder.builderIndexVal m ca) := by
      rw [hs3, hst2.2.2.2.2.1, hs2_x6, hs2_other 1#5 (by decide), hx1]
      apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
      exact ⟨fun h => by
          have ht := congrArg BitVec.toNat h
          rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt hwi_lt, Nat.mod_eq_of_lt hbval_lt] at ht
          exact ht,
        fun h => congrArg (BitVec.ofNat 64) h⟩
    have hs3_regs : ∀ k, s3.readReg64 (.gpr k) = s2.readReg64 (.gpr k) := fun k => by rw [hs3, hst2.2.2.2.2.2]
    have hev2 : mkEvent cCmpIdx s2 = ⟨s2.pc, s.sp, [], none⟩ := by
      dsimp only [mkEvent, dataAccesses]; rw [hs2_sp]
    -- 3: b.ne +0x10
    have hf3 : cProg.fetchMem s3.mem s3.pc = some cBneNext := by
      rw [hs3_mem, hs3_pc]; simpa [cProg, cLoop1Instr] using cFetch_loop1 hload (j := 3) (by decide)
    have hst3 := step_bcond_ne cProg s3 0x10#64
    obtain ⟨s4, hs4⟩ : ∃ s4, s4 = cProg.evalInst cBneNext s3 := ⟨_, rfl⟩
    have hs4_mem : s4.mem = mem0 := by rw [hs4, hst3.2.1, hs3_mem]
    have hs4_run : s4.status = .Running := by rw [hs4, hst3.2.2.1]; exact hs3_run
    have hs4_sp : s4.sp = s.sp := by rw [hs4, hst3.2.2.2.1]; exact hs3_sp
    have hs4_regs : ∀ k, s4.readReg64 (.gpr k) = s2.readReg64 (.gpr k) := fun k => by
      rw [hs4, hst3.2.2.2.2.2, hs3_regs]
    have hev3 : mkEvent cBneNext s3 = ⟨s3.pc, s.sp, [], none⟩ := by
      dsimp only [mkEvent, dataAccesses]; rw [hs3_sp]
    by_cases hmatch : GetPendingBalanceToWithdrawForBuilder.withdrawalBuilderIndex m ca idx =
        GetPendingBalanceToWithdrawForBuilder.builderIndexVal m ca
    · have hz_t : s3.pstate.z = true := by rw [hs3_z]; simp [hmatch]
      have hs4_pc : s4.pc = cBase + BitVec.ofNat 64 (4 * (cLoop1Base ca.preset + 4)) := by
        rw [hs4, hst3.1, hz_t]; simp only [Bool.not_true]
        rw [hs3_pc]; exact cPc_step cBase (cLoop1Base ca.preset + 3)
      -- 4: ldr x6, [x4, #0x18]
      have hf4 : cProg.fetchMem s4.mem s4.pc = some cL1LdrAmt := by
        rw [hs4_mem, hs4_pc]; simpa [cProg, cLoop1Instr] using cFetch_loop1 hload (j := 4) (by decide)
      have hfit_wamt := cFits_withdrawal_field m ca hfit_w (off := GetPendingBalanceToWithdrawForBuilder.withdrawalAmountOffset) hidx_lt (by decide)
      have hcanR_wamt : s4.mem.canRead (addr (GetPendingBalanceToWithdrawForBuilder.withdrawalAddr m ca idx +
          GetPendingBalanceToWithdrawForBuilder.withdrawalAmountOffset)) 8 = true := by
        rw [hs4_mem]
        exact canRead8_of_within mem0 _ _ hcanR_w _ hfit_wamt fun j hj =>
          cWithin_withdrawal_field m ca hfit_w hidx_lt _ (by decide) j hj
      have hea4 : s4.readReg64 (.gpr 4#5) + 0x18#64 =
          addr (GetPendingBalanceToWithdrawForBuilder.withdrawalAddr m ca idx +
            GetPendingBalanceToWithdrawForBuilder.withdrawalAmountOffset) := by
        rw [hs4_regs, hs2_other 4#5 (by decide), hx4]; unfold addr; rw [← BitVec.ofNat_add]; rfl
      have hread4 : s4.mem.read64 (addr (GetPendingBalanceToWithdrawForBuilder.withdrawalAddr m ca idx +
          GetPendingBalanceToWithdrawForBuilder.withdrawalAmountOffset)) =
          BitVec.ofNat 64 (GetPendingBalanceToWithdrawForBuilder.withdrawalAmount m ca idx) := by
        rw [hs4_mem]; exact read64_eq_ofNat_u64At mem0 m hm_all _
      have hst4 := step_ldr_off cProg s4 6#5 4#5 (by decide) 0x18#64 _ hea4 hcanR_wamt
      obtain ⟨s5, hs5⟩ : ∃ s5, s5 = cProg.evalInst cL1LdrAmt s4 := ⟨_, rfl⟩
      have hs5_pc : s5.pc = cBase + BitVec.ofNat 64 (4 * (cLoop1Base ca.preset + 5)) := by
        rw [hs5, hst4.1, hs4_pc]; exact cPc_step cBase (cLoop1Base ca.preset + 4)
      have hs5_mem : s5.mem = mem0 := by rw [hs5, hst4.2.1, hs4_mem]
      have hs5_run : s5.status = .Running := by rw [hs5, hst4.2.2.1]; exact hs4_run
      have hs5_sp : s5.sp = s.sp := by rw [hs5, hst4.2.2.2.1]; exact hs4_sp
      have hs5_x6 : s5.readReg64 (.gpr 6#5) =
          BitVec.ofNat 64 (GetPendingBalanceToWithdrawForBuilder.withdrawalAmount m ca idx) := by
        rw [hs5, hst4.2.2.2.2.2.1, hread4]
      have hs5_other : ∀ k, k ≠ 6#5 → s5.readReg64 (.gpr k) = s.readReg64 (.gpr k) := fun k hk => by
        rw [hs5, hst4.2.2.2.2.2.2 _ hk, hs4_regs, hs2_other _ hk]
      have hev4 : mkEvent cL1LdrAmt s4 =
          ⟨s4.pc, s.sp, [⟨false, addr (GetPendingBalanceToWithdrawForBuilder.withdrawalAddr m ca idx +
            GetPendingBalanceToWithdrawForBuilder.withdrawalAmountOffset), 8⟩], none⟩ := by
        rw [← hs4_sp]; exact mkEvent_ldr_off s4 6#5 4#5 0x18#64 _ hea4
      -- 5: adds x3, x3, x6
      have hf5 : cProg.fetchMem s5.mem s5.pc = some cAddsAcc := by
        rw [hs5_mem, hs5_pc]; simpa [cProg, cLoop1Instr] using cFetch_loop1 hload (j := 5) (by decide)
      have hst5 := step_adds_shift cProg s5 3#5 3#5 6#5 (by decide)
      obtain ⟨s6, hs6⟩ : ∃ s6, s6 = cProg.evalInst cAddsAcc s5 := ⟨_, rfl⟩
      have hs6_pc : s6.pc = cBase + BitVec.ofNat 64 (4 * (cLoop1Base ca.preset + 6)) := by
        rw [hs6, hst5.1, hs5_pc]; exact cPc_step cBase (cLoop1Base ca.preset + 5)
      have hs6_mem : s6.mem = mem0 := by rw [hs6, hst5.2.1, hs5_mem]
      have hs6_run : s6.status = .Running := by rw [hs6, hst5.2.2.1]; exact hs5_run
      have hs6_sp : s6.sp = s.sp := by rw [hs6, hst5.2.2.2.1]; exact hs5_sp
      have hamt_lt : GetPendingBalanceToWithdrawForBuilder.withdrawalAmount m ca idx < 2 ^ 64 := u64At_lt m _
      have hs6_c : s6.pstate.c = decide (2 ^ 64 ≤ acc + GetPendingBalanceToWithdrawForBuilder.withdrawalAmount m ca idx) := by
        rw [hs6, hst5.2.2.2.2.1, hs5_other 3#5 (by decide), hx3, hs5_x6, BitVec.toNat_ofNat,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt hacc_lt, Nat.mod_eq_of_lt hamt_lt]
      have hs6_x3 : s6.readReg64 (.gpr 3#5) =
          BitVec.ofNat 64 (acc + GetPendingBalanceToWithdrawForBuilder.withdrawalAmount m ca idx) := by
        rw [hs6, hst5.2.2.2.2.2.1, hs5_other 3#5 (by decide), hx3, hs5_x6, ← BitVec.ofNat_add]
      have hs6_other : ∀ k, k ≠ 3#5 → k ≠ 6#5 → s6.readReg64 (.gpr k) = s.readReg64 (.gpr k) :=
        fun k hk3 hk6 => by rw [hs6, hst5.2.2.2.2.2.2 _ hk3, hs5_other _ hk6]
      have hev5 : mkEvent cAddsAcc s5 = ⟨s5.pc, s.sp, [], none⟩ := by
        dsimp only [mkEvent, dataAccesses]; rw [hs5_sp]
      -- 6: b.cs tailOv
      have hf6 : cProg.fetchMem s6.mem s6.pc = some (cL1BhsOv ca.preset) := by
        rw [hs6_mem, hs6_pc]; simpa [cProg, cLoop1Instr] using cFetch_loop1 hload (j := 6) (by decide)
      have hst6 := step_bcond_cs cProg s6 (match ca.preset with | .mainnet => 0x50#64 | .minimal => 0x4c#64)
      obtain ⟨s7, hs7⟩ : ∃ s7, s7 = cProg.evalInst (cL1BhsOv ca.preset) s6 := ⟨_, rfl⟩
      have hs7_mem : s7.mem = mem0 := by rw [hs7, hst6.2.1, hs6_mem]
      have hs7_run : s7.status = .Running := by rw [hs7, hst6.2.2.1]; exact hs6_run
      have hs7_sp : s7.sp = s.sp := by rw [hs7, hst6.2.2.2.1]; exact hs6_sp
      have hs7_regs : ∀ k, s7.readReg64 (.gpr k) = s6.readReg64 (.gpr k) := fun k => by rw [hs7, hst6.2.2.2.2.2]
      have hev6 : mkEvent (cL1BhsOv ca.preset) s6 = ⟨s6.pc, s.sp, [], none⟩ := by
        dsimp only [mkEvent, dataAccesses]; rw [hs6_sp]
      by_cases hov : acc + GetPendingBalanceToWithdrawForBuilder.withdrawalAmount m ca idx < 2 ^ 64
      · have hc_f : s6.pstate.c = false := by rw [hs6_c]; exact decide_eq_false (by omega)
        have hs7_pc : s7.pc = cBase + BitVec.ofNat 64 (4 * (cLoop1Base ca.preset + 7)) := by
          rw [hs7, hst6.1, hc_f]; simp only [Bool.false_eq_true, ite_false]
          rw [hs6_pc]; exact cPc_step cBase (cLoop1Base ca.preset + 6)
        -- 7: add x4, x4, #0x28
        have hf7 : cProg.fetchMem s7.mem s7.pc = some cL1AddPtr := by
          rw [hs7_mem, hs7_pc]; simpa [cProg, cLoop1Instr] using cFetch_loop1 hload (j := 7) (by decide)
        have hst7 := step_add_imm cProg s7 4#5 4#5 (by decide) 0x028#12
        obtain ⟨s8, hs8⟩ : ∃ s8, s8 = cProg.evalInst cL1AddPtr s7 := ⟨_, rfl⟩
        have hs8_pc : s8.pc = cBase + BitVec.ofNat 64 (4 * (cLoop1Base ca.preset + 8)) := by
          rw [hs8, hst7.1, hs7_pc]; exact cPc_step cBase (cLoop1Base ca.preset + 7)
        have hs8_mem : s8.mem = mem0 := by rw [hs8, hst7.2.1, hs7_mem]
        have hs8_run : s8.status = .Running := by rw [hs8, hst7.2.2.1]; exact hs7_run
        have hs8_sp : s8.sp = s.sp := by rw [hs8, hst7.2.2.2.1]; exact hs7_sp
        have hs8_x4 : s8.readReg64 (.gpr 4#5) =
            addr (GetPendingBalanceToWithdrawForBuilder.withdrawalAddr m ca (idx + 1)) := by
          have h28 : (0x028#12 : BitVec 12).setWidth 64 =
              BitVec.ofNat 64 GetPendingBalanceToWithdrawForBuilder.withdrawalMemBytes := rfl
          rw [hs8, hst7.2.2.2.2.2.1, hs7_regs, hs6_other 4#5 (by decide) (by decide), hx4, h28]
          exact withdrawalAddr_succ m ca idx
        have hs8_other : ∀ k, k ≠ 4#5 → s8.readReg64 (.gpr k) = s7.readReg64 (.gpr k) := fun k hk => by
          rw [hs8, hst7.2.2.2.2.2.2 _ hk]
        have hev7 : mkEvent cL1AddPtr s7 = ⟨s7.pc, s.sp, [], none⟩ := by
          dsimp only [mkEvent, dataAccesses]; rw [hs7_sp]
        -- 8: sub x5, x5, #1
        have hf8 : cProg.fetchMem s8.mem s8.pc = some cL1SubCnt := by
          rw [hs8_mem, hs8_pc]; simpa [cProg, cLoop1Instr] using cFetch_loop1 hload (j := 8) (by decide)
        have hst8 := step_sub_imm1 cProg s8 5#5 5#5 (by decide)
        obtain ⟨s9, hs9⟩ : ∃ s9, s9 = cProg.evalInst cL1SubCnt s8 := ⟨_, rfl⟩
        have hs9_pc : s9.pc = cBase + BitVec.ofNat 64 (4 * (cLoop1Base ca.preset + 9)) := by
          rw [hs9, hst8.1, hs8_pc]; exact cPc_step cBase (cLoop1Base ca.preset + 8)
        have hs9_mem : s9.mem = mem0 := by rw [hs9, hst8.2.1, hs8_mem]
        have hs9_run : s9.status = .Running := by rw [hs9, hst8.2.2.1]; exact hs8_run
        have hs9_sp : s9.sp = s.sp := by rw [hs9, hst8.2.2.2.1]; exact hs8_sp
        have hs9_x5 : s9.readReg64 (.gpr 5#5) = BitVec.ofNat 64 rem := by
          rw [hs9, hst8.2.2.2.2.2.1, hs8_other 5#5 (by decide), hs7_regs,
            hs6_other 5#5 (by decide) (by decide), hx5, BitVec.ofNat_add]
          exact BitVec.add_sub_cancel _ _
        have hs9_other : ∀ k, k ≠ 5#5 → k ≠ 4#5 → s9.readReg64 (.gpr k) = s6.readReg64 (.gpr k) :=
          fun k hk5 hk4 => by rw [hs9, hst8.2.2.2.2.2.2 _ hk5, hs8_other _ hk4, hs7_regs]
        have hev8 : mkEvent cL1SubCnt s8 = ⟨s8.pc, s.sp, [], none⟩ := by
          dsimp only [mkEvent, dataAccesses]; rw [hs8_sp]
        -- 9: b -0x24
        have hf9 : cProg.fetchMem s9.mem s9.pc = some cL1LoopB := by
          rw [hs9_mem, hs9_pc]; simpa [cProg, cLoop1Instr] using cFetch_loop1 hload (j := 9) (by decide)
        have hst9 := step_b cProg s9 0xffffffffffffffdc#64
        obtain ⟨s10, hs10⟩ : ∃ s10, s10 = cProg.evalInst cL1LoopB s9 := ⟨_, rfl⟩
        have hs10_pc : s10.pc = cBase + BitVec.ofNat 64 (4 * cLoop1Base ca.preset) := by
          rw [hs10, hst9.1, hs9_pc]; exact cPc_l1_back cBase ca.preset
        have hs10_mem : s10.mem = mem0 := by rw [hs10, hst9.2.1, hs9_mem]
        have hs10_run : s10.status = .Running := by rw [hs10, hst9.2.2.1]; exact hs9_run
        have hs10_sp : s10.sp = s.sp := by rw [hs10, hst9.2.2.2.1]; exact hs9_sp
        have hs10_regs : ∀ k, s10.readReg64 (.gpr k) = s9.readReg64 (.gpr k) := fun k => by rw [hs10, hst9.2.2.2.2.2]
        have hev9 : mkEvent cL1LoopB s9 = ⟨s9.pc, s.sp, [], none⟩ := by
          dsimp only [mkEvent, dataAccesses]; rw [hs9_sp]
        obtain ⟨f, restEvs, hw_rec, hf_pc, hf_sp, hf_run, hf_sav, hf_18, hacc_rec, hlen_rec, hev_rec, hout_rec⟩ :=
          ih (idx + 1) (acc + GetPendingBalanceToWithdrawForBuilder.withdrawalAmount m ca idx) (by omega) hov s10
            hs10_run hs10_pc hs10_mem
            (by rw [hs10_regs, hs9_other 0#5 (by decide) (by decide), hs6_other 0#5 (by decide) (by decide), hx0])
            (by rw [hs10_regs, hs9_other 1#5 (by decide) (by decide), hs6_other 1#5 (by decide) (by decide), hx1])
            (by rw [hs10_regs, hs9_other 2#5 (by decide) (by decide), hs6_other 2#5 (by decide) (by decide), hx2])
            (by rw [hs10_regs, hs9_other 3#5 (by decide) (by decide), hs6_x3])
            (by rw [hs10_regs, hs9, hst8.2.2.2.2.2.2 _ (by decide), hs8_x4])
            (by rw [hs10_regs, hs9_x5])
            (by rw [hs10_regs, hs9_other 30#5 (by decide) (by decide), hs6_other 30#5 (by decide) (by decide), hx30])
        have hw0 : DWalk cProg mkEvent 0 s f
            (mkEvent cL1Cbz s :: mkEvent cL1LdrIdx s1 :: mkEvent cCmpIdx s2 :: mkEvent cBneNext s3 ::
             mkEvent cL1LdrAmt s4 :: mkEvent cAddsAcc s5 :: mkEvent (cL1BhsOv ca.preset) s6 ::
             mkEvent cL1AddPtr s7 :: mkEvent cL1SubCnt s8 :: mkEvent cL1LoopB s9 :: restEvs) :=
          dwalk_step_nc_eq hrun hf0 rfl rfl hs1 <|
          dwalk_step_nc_eq hs1_run hf1 rfl rfl hs2 <|
          dwalk_step_nc_eq hs2_run hf2 rfl rfl hs3 <|
          dwalk_step_nc_eq hs3_run hf3 rfl rfl hs4 <|
          dwalk_step_nc_eq hs4_run hf4 rfl rfl hs5 <|
          dwalk_step_nc_eq hs5_run hf5 rfl rfl hs6 <|
          dwalk_step_nc_eq hs6_run hf6 rfl rfl hs7 <|
          dwalk_step_nc_eq hs7_run hf7 rfl rfl hs8 <|
          dwalk_step_nc_eq hs8_run hf8 rfl rfl hs9 <|
          dwalk_step_nc_eq hs9_run hf9 rfl rfl hs10 hw_rec
        have hwo_step : GetPendingBalanceToWithdrawForBuilder.withdrawalsLoopOutcome m ca acc idx (rem + 1) =
            GetPendingBalanceToWithdrawForBuilder.withdrawalsLoopOutcome m ca
              (acc + GetPendingBalanceToWithdrawForBuilder.withdrawalAmount m ca idx) (idx + 1) rem := by
          simp [GetPendingBalanceToWithdrawForBuilder.withdrawalsLoopOutcome, hmatch, hov]
        refine ⟨f, _, hw0, hf_pc, hf_sp.trans hs10_sp, hf_run, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro k hk1 hk2
          rw [hf_sav k hk1 hk2]
          change s10.readReg64 (.gpr (BitVec.ofNat 5 k)) = s.readReg64 (.gpr (BitVec.ofNat 5 k))
          rw [hs10_regs,
            hs9_other _ (gpr_preserved_ne hk1 hk2 5#5 (by decide)) (gpr_preserved_ne hk1 hk2 4#5 (by decide)),
            hs6_other _ (gpr_preserved_ne hk1 hk2 3#5 (by decide)) (gpr_preserved_ne hk1 hk2 6#5 (by decide))]
        · rw [hf_18]
          change s10.readReg64 (.gpr 18#5) = s.readReg64 (.gpr 18#5)
          rw [hs10_regs, hs9_other _ (by decide) (by decide), hs6_other _ (by decide) (by decide)]
        · rw [hwo_step]; dsimp only [cLoop1Accesses]
          simp only [hmatch, ite_true, hov]
          rw [List.flatMap_cons, List.flatMap_cons, List.flatMap_cons, List.flatMap_cons, List.flatMap_cons,
            List.flatMap_cons, List.flatMap_cons, List.flatMap_cons, List.flatMap_cons, List.flatMap_cons,
            hev0, hev1, hev2, hev3, hev4, hev5, hev6, hev7, hev8, hev9, hacc_rec]
          simp only [List.nil_append, List.cons_append]
        · rw [hwo_step]; dsimp only [cLoop1Steps]
          simp only [hmatch, ite_true, hov]
          repeat' rw [List.length_cons]
          rw [hlen_rec]
          have hadd : ∀ x y : Nat, x + y + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 = 10 + x + y := fun _ _ => by omega
          exact hadd _ _
        · intro ev hev
          simp only [List.mem_cons] at hev
          rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hrest
          · exact ⟨by rw [hev0], by rw [hev0]⟩
          · exact ⟨by rw [hev1], by rw [hev1]⟩
          · exact ⟨by rw [hev2], by rw [hev2]⟩
          · exact ⟨by rw [hev3], by rw [hev3]⟩
          · exact ⟨by rw [hev4], by rw [hev4]⟩
          · exact ⟨by rw [hev5], by rw [hev5]⟩
          · exact ⟨by rw [hev6], by rw [hev6]⟩
          · exact ⟨by rw [hev7], by rw [hev7]⟩
          · exact ⟨by rw [hev8], by rw [hev8]⟩
          · exact ⟨by rw [hev9], by rw [hev9]⟩
          · obtain ⟨hl, ht⟩ := hev_rec ev hrest; exact ⟨hl.trans hs10_sp, ht⟩
        · rw [hwo_step]; exact hout_rec
      · have hc_t : s6.pstate.c = true := by rw [hs6_c]; exact decide_eq_true (by omega)
        have hs7_pc : s7.pc = cBase + BitVec.ofNat 64 (4 * cTailOvBase ca.preset) := by
          rw [hs7, hst6.1, hc_t]; simp only [ite_true]; rw [hs6_pc]; exact cPc_l1_bhs_ov cBase ca.preset
        obtain ⟨f, restEvs, hw_tail, hf_pc, hf_sp, hf_run, hf_sav, hf_18, hf_0, hf_mem, hacc_tail, hlen_tail, hev_tail⟩ :=
          cTail_ov_eval cBase ca.preset s7 hs7_run hs7_pc (hs7_mem ▸ hload) retPc
            (by rw [hs7_regs, hs6_other 30#5 (by decide) (by decide), hx30])
        have hw0 : DWalk cProg mkEvent 0 s f
            (mkEvent cL1Cbz s :: mkEvent cL1LdrIdx s1 :: mkEvent cCmpIdx s2 :: mkEvent cBneNext s3 ::
             mkEvent cL1LdrAmt s4 :: mkEvent cAddsAcc s5 :: mkEvent (cL1BhsOv ca.preset) s6 :: restEvs) :=
          dwalk_step_nc_eq hrun hf0 rfl rfl hs1 <|
          dwalk_step_nc_eq hs1_run hf1 rfl rfl hs2 <|
          dwalk_step_nc_eq hs2_run hf2 rfl rfl hs3 <|
          dwalk_step_nc_eq hs3_run hf3 rfl rfl hs4 <|
          dwalk_step_nc_eq hs4_run hf4 rfl rfl hs5 <|
          dwalk_step_nc_eq hs5_run hf5 rfl rfl hs6 <|
          dwalk_step_nc_eq hs6_run hf6 rfl rfl hs7 hw_tail
        have hwo_eq : GetPendingBalanceToWithdrawForBuilder.withdrawalsLoopOutcome m ca acc idx (rem + 1) = none := by
          simp [GetPendingBalanceToWithdrawForBuilder.withdrawalsLoopOutcome, hmatch, hov]
        refine ⟨f, _, hw0, hf_pc, hf_sp.trans hs7_sp, hf_run, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro k hk1 hk2
          rw [hf_sav k hk1 hk2]
          change s7.readReg64 (.gpr (BitVec.ofNat 5 k)) = s.readReg64 (.gpr (BitVec.ofNat 5 k))
          rw [hs7_regs,
            hs6_other _ (gpr_preserved_ne hk1 hk2 3#5 (by decide)) (gpr_preserved_ne hk1 hk2 6#5 (by decide))]
        · rw [hf_18]
          change s7.readReg64 (.gpr 18#5) = s.readReg64 (.gpr 18#5)
          rw [hs7_regs, hs6_other _ (by decide) (by decide)]
        · rw [hwo_eq]; dsimp only [cLoop1Accesses]
          simp only [hmatch, ite_true, hov, ite_false]
          rw [List.flatMap_cons, List.flatMap_cons, List.flatMap_cons, List.flatMap_cons, List.flatMap_cons,
            List.flatMap_cons, List.flatMap_cons, hev0, hev1, hev2, hev3, hev4, hev5, hev6, hacc_tail]; simp only [List.nil_append, List.append_nil, List.cons_append]
        · rw [hwo_eq]; dsimp only [cLoop1Steps]
          simp only [hmatch, ite_true, hov, ite_false]
          repeat' rw [List.length_cons]
          rw [hlen_tail]; try ac_rfl
        · intro ev hev
          simp only [List.mem_cons] at hev
          rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | hrest
          · exact ⟨by rw [hev0], by rw [hev0]⟩
          · exact ⟨by rw [hev1], by rw [hev1]⟩
          · exact ⟨by rw [hev2], by rw [hev2]⟩
          · exact ⟨by rw [hev3], by rw [hev3]⟩
          · exact ⟨by rw [hev4], by rw [hev4]⟩
          · exact ⟨by rw [hev5], by rw [hev5]⟩
          · exact ⟨by rw [hev6], by rw [hev6]⟩
          · obtain ⟨hl, ht⟩ := hev_tail ev hrest; exact ⟨hl.trans hs7_sp, ht⟩
        · rw [hwo_eq]; exact ⟨hf_0, hf_mem.trans hs7_mem⟩
    · have hz_f : s3.pstate.z = false := by rw [hs3_z]; simp [hmatch]
      have hs4_pc : s4.pc = cBase + BitVec.ofNat 64 (4 * (cLoop1Base ca.preset + 7)) := by
        rw [hs4, hst3.1, hz_f]; simp only [Bool.not_false, ite_true]; rw [hs3_pc]; exact cPc_l1_bne_next cBase ca.preset
      -- 7: add x4, x4, #0x28
      have hf7 : cProg.fetchMem s4.mem s4.pc = some cL1AddPtr := by
        rw [hs4_mem, hs4_pc]; simpa [cProg, cLoop1Instr] using cFetch_loop1 hload (j := 7) (by decide)
      have hst7 := step_add_imm cProg s4 4#5 4#5 (by decide) 0x028#12
      obtain ⟨s8, hs8⟩ : ∃ s8, s8 = cProg.evalInst cL1AddPtr s4 := ⟨_, rfl⟩
      have hs8_pc : s8.pc = cBase + BitVec.ofNat 64 (4 * (cLoop1Base ca.preset + 8)) := by
        rw [hs8, hst7.1, hs4_pc]; exact cPc_step cBase (cLoop1Base ca.preset + 7)
      have hs8_mem : s8.mem = mem0 := by rw [hs8, hst7.2.1, hs4_mem]
      have hs8_run : s8.status = .Running := by rw [hs8, hst7.2.2.1]; exact hs4_run
      have hs8_sp : s8.sp = s.sp := by rw [hs8, hst7.2.2.2.1]; exact hs4_sp
      have hs8_x4 : s8.readReg64 (.gpr 4#5) =
          addr (GetPendingBalanceToWithdrawForBuilder.withdrawalAddr m ca (idx + 1)) := by
        have h28 : (0x028#12 : BitVec 12).setWidth 64 =
            BitVec.ofNat 64 GetPendingBalanceToWithdrawForBuilder.withdrawalMemBytes := rfl
        rw [hs8, hst7.2.2.2.2.2.1, hs4_regs, hs2_other 4#5 (by decide), hx4, h28]
        exact withdrawalAddr_succ m ca idx
      have hs8_other : ∀ k, k ≠ 4#5 → k ≠ 6#5 → s8.readReg64 (.gpr k) = s.readReg64 (.gpr k) :=
        fun k hk4 hk6 => by rw [hs8, hst7.2.2.2.2.2.2 _ hk4, hs4_regs, hs2_other _ hk6]
      have hev7 : mkEvent cL1AddPtr s4 = ⟨s4.pc, s.sp, [], none⟩ := by
        dsimp only [mkEvent, dataAccesses]; rw [hs4_sp]
      -- 8: sub x5, x5, #1
      have hf8 : cProg.fetchMem s8.mem s8.pc = some cL1SubCnt := by
        rw [hs8_mem, hs8_pc]; simpa [cProg, cLoop1Instr] using cFetch_loop1 hload (j := 8) (by decide)
      have hst8 := step_sub_imm1 cProg s8 5#5 5#5 (by decide)
      obtain ⟨s9, hs9⟩ : ∃ s9, s9 = cProg.evalInst cL1SubCnt s8 := ⟨_, rfl⟩
      have hs9_pc : s9.pc = cBase + BitVec.ofNat 64 (4 * (cLoop1Base ca.preset + 9)) := by
        rw [hs9, hst8.1, hs8_pc]; exact cPc_step cBase (cLoop1Base ca.preset + 8)
      have hs9_mem : s9.mem = mem0 := by rw [hs9, hst8.2.1, hs8_mem]
      have hs9_run : s9.status = .Running := by rw [hs9, hst8.2.2.1]; exact hs8_run
      have hs9_sp : s9.sp = s.sp := by rw [hs9, hst8.2.2.2.1]; exact hs8_sp
      have hs9_x5 : s9.readReg64 (.gpr 5#5) = BitVec.ofNat 64 rem := by
        rw [hs9, hst8.2.2.2.2.2.1, hs8_other 5#5 (by decide) (by decide), hx5, BitVec.ofNat_add]
        exact BitVec.add_sub_cancel _ _
      have hs9_other : ∀ k, k ≠ 5#5 → k ≠ 4#5 → k ≠ 6#5 → s9.readReg64 (.gpr k) = s.readReg64 (.gpr k) :=
        fun k hk5 hk4 hk6 => by rw [hs9, hst8.2.2.2.2.2.2 _ hk5, hs8_other _ hk4 hk6]
      have hev8 : mkEvent cL1SubCnt s8 = ⟨s8.pc, s.sp, [], none⟩ := by
        dsimp only [mkEvent, dataAccesses]; rw [hs8_sp]
      -- 9: b -0x24
      have hf9 : cProg.fetchMem s9.mem s9.pc = some cL1LoopB := by
        rw [hs9_mem, hs9_pc]; simpa [cProg, cLoop1Instr] using cFetch_loop1 hload (j := 9) (by decide)
      have hst9 := step_b cProg s9 0xffffffffffffffdc#64
      obtain ⟨s10, hs10⟩ : ∃ s10, s10 = cProg.evalInst cL1LoopB s9 := ⟨_, rfl⟩
      have hs10_pc : s10.pc = cBase + BitVec.ofNat 64 (4 * cLoop1Base ca.preset) := by
        rw [hs10, hst9.1, hs9_pc]; exact cPc_l1_back cBase ca.preset
      have hs10_mem : s10.mem = mem0 := by rw [hs10, hst9.2.1, hs9_mem]
      have hs10_run : s10.status = .Running := by rw [hs10, hst9.2.2.1]; exact hs9_run
      have hs10_sp : s10.sp = s.sp := by rw [hs10, hst9.2.2.2.1]; exact hs9_sp
      have hs10_regs : ∀ k, s10.readReg64 (.gpr k) = s9.readReg64 (.gpr k) := fun k => by rw [hs10, hst9.2.2.2.2.2]
      have hev9 : mkEvent cL1LoopB s9 = ⟨s9.pc, s.sp, [], none⟩ := by
        dsimp only [mkEvent, dataAccesses]; rw [hs9_sp]
      obtain ⟨f, restEvs, hw_rec, hf_pc, hf_sp, hf_run, hf_sav, hf_18, hacc_rec, hlen_rec, hev_rec, hout_rec⟩ :=
        ih (idx + 1) acc (by omega) hacc_lt s10
          hs10_run hs10_pc hs10_mem
          (by rw [hs10_regs, hs9_other 0#5 (by decide) (by decide) (by decide), hx0])
          (by rw [hs10_regs, hs9_other 1#5 (by decide) (by decide) (by decide), hx1])
          (by rw [hs10_regs, hs9_other 2#5 (by decide) (by decide) (by decide), hx2])
          (by rw [hs10_regs, hs9_other 3#5 (by decide) (by decide) (by decide), hx3])
          (by rw [hs10_regs, hs9, hst8.2.2.2.2.2.2 _ (by decide), hs8_x4])
          (by rw [hs10_regs, hs9_x5])
          (by rw [hs10_regs, hs9_other 30#5 (by decide) (by decide) (by decide), hx30])
      have hw0 : DWalk cProg mkEvent 0 s f
          (mkEvent cL1Cbz s :: mkEvent cL1LdrIdx s1 :: mkEvent cCmpIdx s2 :: mkEvent cBneNext s3 ::
           mkEvent cL1AddPtr s4 :: mkEvent cL1SubCnt s8 :: mkEvent cL1LoopB s9 :: restEvs) :=
        dwalk_step_nc_eq hrun hf0 rfl rfl hs1 <|
        dwalk_step_nc_eq hs1_run hf1 rfl rfl hs2 <|
        dwalk_step_nc_eq hs2_run hf2 rfl rfl hs3 <|
        dwalk_step_nc_eq hs3_run hf3 rfl rfl hs4 <|
        dwalk_step_nc_eq hs4_run hf7 rfl rfl hs8 <|
        dwalk_step_nc_eq hs8_run hf8 rfl rfl hs9 <|
        dwalk_step_nc_eq hs9_run hf9 rfl rfl hs10 hw_rec
      have hwo_step : GetPendingBalanceToWithdrawForBuilder.withdrawalsLoopOutcome m ca acc idx (rem + 1) =
          GetPendingBalanceToWithdrawForBuilder.withdrawalsLoopOutcome m ca acc (idx + 1) rem := by
        simp [GetPendingBalanceToWithdrawForBuilder.withdrawalsLoopOutcome, hmatch]
      refine ⟨f, _, hw0, hf_pc, hf_sp.trans hs10_sp, hf_run, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro k hk1 hk2
        rw [hf_sav k hk1 hk2]
        change s10.readReg64 (.gpr (BitVec.ofNat 5 k)) = s.readReg64 (.gpr (BitVec.ofNat 5 k))
        rw [hs10_regs,
          hs9_other _ (gpr_preserved_ne hk1 hk2 5#5 (by decide)) (gpr_preserved_ne hk1 hk2 4#5 (by decide))
            (gpr_preserved_ne hk1 hk2 6#5 (by decide))]
      · rw [hf_18]
        change s10.readReg64 (.gpr 18#5) = s.readReg64 (.gpr 18#5)
        rw [hs10_regs, hs9_other _ (by decide) (by decide) (by decide)]
      · rw [hwo_step]; dsimp only [cLoop1Accesses]
        simp only [hmatch, ite_false]
        rw [List.flatMap_cons, List.flatMap_cons, List.flatMap_cons, List.flatMap_cons, List.flatMap_cons,
          List.flatMap_cons, List.flatMap_cons, hev0, hev1, hev2, hev3, hev7, hev8, hev9, hacc_rec]
        simp only [List.nil_append, List.cons_append]
      · rw [hwo_step]; dsimp only [cLoop1Steps]
        simp only [hmatch, ite_false]
        repeat' rw [List.length_cons]
        rw [hlen_rec]
        have hadd : ∀ x y : Nat, x + y + 1 + 1 + 1 + 1 + 1 + 1 + 1 = 7 + x + y := fun _ _ => by omega
        exact hadd _ _
      · intro ev hev
        simp only [List.mem_cons] at hev
        rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | hrest
        · exact ⟨by rw [hev0], by rw [hev0]⟩
        · exact ⟨by rw [hev1], by rw [hev1]⟩
        · exact ⟨by rw [hev2], by rw [hev2]⟩
        · exact ⟨by rw [hev3], by rw [hev3]⟩
        · exact ⟨by rw [hev7], by rw [hev7]⟩
        · exact ⟨by rw [hev8], by rw [hev8]⟩
        · exact ⟨by rw [hev9], by rw [hev9]⟩
        · obtain ⟨hl, ht⟩ := hev_rec ev hrest; exact ⟨hl.trans hs10_sp, ht⟩
      · rw [hwo_step]; exact hout_rec

private theorem cPrologue_mainnet (cBase : BitVec 64) (m : CMemory) (ca : CArgs)
    (hfit_st : Fits ca.state (GetPendingBalanceToWithdrawForBuilder.beaconStateMinBytes ca.preset))
    (hfit_bi : Fits ca.builderIndex 8)
    (mem0 : Arm64.Memory)
    (hload : (Arm64.Program.ofWords cBase (cPresetWords ca.preset).toList).CodeLoaded mem0)
    (hm_all : ∀ p, mem0.read8 p = m p)
    (hcanR_st : ∀ p, Within ca.state (GetPendingBalanceToWithdrawForBuilder.beaconStateMinBytes ca.preset) p →
      mem0.canRead p 1 = true)
    (hcanR_bi : mem0.canRead (addr ca.builderIndex) 8 = true)
    (retPc : BitVec 64)
    (s : Arm64.State) (hrun : s.status = .Running)
    (hpc : s.pc = cBase)
    (hmem : s.mem = mem0)
    (hx0 : s.readReg64 (.gpr 0#5) = addr ca.state)
    (hx1 : s.readReg64 (.gpr 1#5) = addr ca.builderIndex)
    (hx2 : s.readReg64 (.gpr 2#5) = addr ca.out)
    (hx30 : s.readReg64 (.gpr 30#5) = retPc)
    (hp : ca.preset = .mainnet) :
    let cProg := Arm64.Program.ofWords cBase (cPresetWords ca.preset).toList
    ∃ s9 proEvs,
      (∀ f restEvs, DWalk cProg mkEvent 0 s9 f restEvs → DWalk cProg mkEvent 0 s f (proEvs ++ restEvs)) ∧
      s9.status = .Running ∧
      s9.pc = cBase + BitVec.ofNat 64 (4 * cLoop1Base ca.preset) ∧
      s9.mem = mem0 ∧
      s9.sp = s.sp ∧
      s9.readReg64 (.gpr 0#5) = addr ca.state ∧
      s9.readReg64 (.gpr 1#5) = BitVec.ofNat 64 (GetPendingBalanceToWithdrawForBuilder.builderIndexVal m ca) ∧
      s9.readReg64 (.gpr 2#5) = addr ca.out ∧
      s9.readReg64 (.gpr 3#5) = BitVec.ofNat 64 0 ∧
      s9.readReg64 (.gpr 4#5) = addr (GetPendingBalanceToWithdrawForBuilder.withdrawalAddr m ca 0) ∧
      s9.readReg64 (.gpr 5#5) = BitVec.ofNat 64 (GetPendingBalanceToWithdrawForBuilder.partCount m ca) ∧
      s9.readReg64 (.gpr 30#5) = retPc ∧
      (∀ k, 19 ≤ k → k ≤ 29 → s9.readReg64 (.gpr (BitVec.ofNat 5 k)) = s.readReg64 (.gpr (BitVec.ofNat 5 k))) ∧
      s9.readReg64 (.gpr 18#5) = s.readReg64 (.gpr 18#5) ∧
      proEvs.flatMap Event.accesses =
        [⟨false, addr ca.builderIndex, 8⟩,
         ⟨false, addr (ca.state + GetPendingBalanceToWithdrawForBuilder.builderPendingWithdrawalsOffset ca.preset), 8⟩,
         ⟨false, addr (ca.state + GetPendingBalanceToWithdrawForBuilder.builderPendingWithdrawalsCountOffset ca.preset), 8⟩] ∧
      proEvs.length = 9 ∧
      (∀ ev ∈ proEvs, ev.low = s.sp ∧ ev.target = none) := by
  let cProg := Arm64.Program.ofWords cBase (cPresetWords ca.preset).toList
  have hpc0 : s.pc = cBase + BitVec.ofNat 64 (4 * 0) := by rw [hpc]; simp
  have hea_bi : s.readReg64 (.gpr 1#5) + 0#64 = addr ca.builderIndex := by rw [hx1, BitVec.add_zero]
  have hread_bi : s.mem.read64 (addr ca.builderIndex) =
      BitVec.ofNat 64 (GetPendingBalanceToWithdrawForBuilder.builderIndexVal m ca) := by
    rw [hmem]; exact read64_eq_ofNat_u64At mem0 m hm_all _
  have hfit_cnt : Fits (ca.state + GetPendingBalanceToWithdrawForBuilder.builderPendingWithdrawalsCountOffset ca.preset) 8 := by
    unfold Fits at hfit_st ⊢; have := cState_cnt_fits ca.preset; omega
  have hfit_off : Fits (ca.state + GetPendingBalanceToWithdrawForBuilder.builderPendingWithdrawalsOffset ca.preset) 8 := by
    unfold Fits at hfit_st ⊢; have := cState_off_fits ca.preset; omega
  have hcanR_cnt : mem0.canRead (addr (ca.state +
      GetPendingBalanceToWithdrawForBuilder.builderPendingWithdrawalsCountOffset ca.preset)) 8 = true :=
    canRead8_of_within mem0 _ _ hcanR_st _ hfit_cnt fun j hj =>
      cWithin_state_field ca hfit_st _ (cState_cnt_fits ca.preset) j hj
  have hcanR_off : mem0.canRead (addr (ca.state +
      GetPendingBalanceToWithdrawForBuilder.builderPendingWithdrawalsOffset ca.preset)) 8 = true :=
    canRead8_of_within mem0 _ _ hcanR_st _ hfit_off fun j hj =>
      cWithin_state_field ca hfit_st _ (cState_off_fits ca.preset) j hj
  have hread_cnt : mem0.read64 (addr (ca.state +
      GetPendingBalanceToWithdrawForBuilder.builderPendingWithdrawalsCountOffset ca.preset)) =
      BitVec.ofNat 64 (GetPendingBalanceToWithdrawForBuilder.partCount m ca) :=
    read64_eq_ofNat_u64At mem0 m hm_all _
  have hread_off : mem0.read64 (addr (ca.state +
      GetPendingBalanceToWithdrawForBuilder.builderPendingWithdrawalsOffset ca.preset)) =
      BitVec.ofNat 64 (GetPendingBalanceToWithdrawForBuilder.partOffset m ca) :=
    read64_eq_ofNat_u64At mem0 m hm_all _
  have _ := hfit_bi
  have hp_keep := hp
  cases hp : ca.preset
  · -- Mainnet prologue (9 instructions: 0..8)
    have himg : cProg = Arm64.Program.ofWords cBase (cPresetWords .mainnet).toList := by simp [cProg, hp]
    have hload' : (Arm64.Program.ofWords cBase (cPresetWords .mainnet).toList).CodeLoaded mem0 := hp ▸ hload
    -- 0: ldr x1, [x1]
    have hf0 : cProg.fetchMem s.mem s.pc = some cLdrBIdx := by
      rw [hmem, hpc0, himg, cFetch_at hload' 0 (by decide)]; exact cDec_m0
    have hst0 := step_ldr_off cProg s 1#5 1#5 (by decide) 0#64 _ hea_bi (hmem ▸ hcanR_bi)
    obtain ⟨s1, hs1⟩ : ∃ s1, s1 = cProg.evalInst cLdrBIdx s := ⟨_, rfl⟩
    have hs1_pc : s1.pc = cBase + BitVec.ofNat 64 (4 * 1) := by rw [hs1, hst0.1, hpc0]; exact cPc_step cBase 0
    have hs1_mem : s1.mem = mem0 := by rw [hs1, hst0.2.1, hmem]
    have hs1_run : s1.status = .Running := by rw [hs1, hst0.2.2.1]; exact hrun
    have hs1_sp : s1.sp = s.sp := by rw [hs1, hst0.2.2.2.1]
    have hs1_x1 : s1.readReg64 (.gpr 1#5) =
        BitVec.ofNat 64 (GetPendingBalanceToWithdrawForBuilder.builderIndexVal m ca) := by
      rw [hs1, hst0.2.2.2.2.2.1, hread_bi]
    have hs1_other : ∀ k, k ≠ 1#5 → s1.readReg64 (.gpr k) = s.readReg64 (.gpr k) := fun k hk => by
      rw [hs1, hst0.2.2.2.2.2.2 _ hk]
    -- 1: mov x3, #0
    have hf1 : cProg.fetchMem s1.mem s1.pc = some cMovZeroAcc := by
      rw [hs1_mem, hs1_pc, himg, cFetch_at hload' 1 (by decide)]; exact cDec_m1
    have hst1 := step_movz cProg s1 3#5 (by decide) 0#16
    obtain ⟨s2, hs2⟩ : ∃ s2, s2 = cProg.evalInst cMovZeroAcc s1 := ⟨_, rfl⟩
    have hs2_pc : s2.pc = cBase + BitVec.ofNat 64 (4 * 2) := by rw [hs2, hst1.1, hs1_pc]; exact cPc_step cBase 1
    have hs2_mem : s2.mem = mem0 := by rw [hs2, hst1.2.1, hs1_mem]
    have hs2_run : s2.status = .Running := by rw [hs2, hst1.2.2.1]; exact hs1_run
    have hs2_sp : s2.sp = s.sp := by rw [hs2, hst1.2.2.2.1]; exact hs1_sp
    have hs2_x3 : s2.readReg64 (.gpr 3#5) = BitVec.ofNat 64 0 := by rw [hs2, hst1.2.2.2.2.2.1]; rfl
    have hs2_other : ∀ k, k ≠ 3#5 → s2.readReg64 (.gpr k) = s1.readReg64 (.gpr k) := fun k hk => by
      rw [hs2, hst1.2.2.2.2.2.2 _ hk]
    -- 2: movz x16, #0xd710
    have hf2 : cProg.fetchMem s2.mem s2.pc = some cmMovzOff := by
      rw [hs2_mem, hs2_pc, himg, cFetch_at hload' 2 (by decide)]; exact cDec_m2
    have hst2 := step_movz cProg s2 16#5 (by decide) 0xd710#16
    obtain ⟨s3, hs3⟩ : ∃ s3, s3 = cProg.evalInst cmMovzOff s2 := ⟨_, rfl⟩
    have hs3_pc : s3.pc = cBase + BitVec.ofNat 64 (4 * 3) := by rw [hs3, hst2.1, hs2_pc]; exact cPc_step cBase 2
    have hs3_mem : s3.mem = mem0 := by rw [hs3, hst2.2.1, hs2_mem]
    have hs3_run : s3.status = .Running := by rw [hs3, hst2.2.2.1]; exact hs2_run
    have hs3_sp : s3.sp = s.sp := by rw [hs3, hst2.2.2.2.1]; exact hs2_sp
    have hs3_x16 : s3.readReg64 (.gpr 16#5) = 0xd710#64 := by rw [hs3, hst2.2.2.2.2.2.1]; rfl
    have hs3_other : ∀ k, k ≠ 16#5 → s3.readReg64 (.gpr k) = s2.readReg64 (.gpr k) := fun k hk => by
      rw [hs3, hst2.2.2.2.2.2.2 _ hk]
    -- 3: movk x16, #0x29, lsl #16
    have hf3 : cProg.fetchMem s3.mem s3.pc = some cmMovk29 := by
      rw [hs3_mem, hs3_pc, himg, cFetch_at hload' 3 (by decide)]; exact cDec_m3
    have hst3 := step_movk16 cProg s3 16#5 (by decide) 0x0029#16
    obtain ⟨s4, hs4⟩ : ∃ s4, s4 = cProg.evalInst cmMovk29 s3 := ⟨_, rfl⟩
    have hs4_pc : s4.pc = cBase + BitVec.ofNat 64 (4 * 4) := by rw [hs4, hst3.1, hs3_pc]; exact cPc_step cBase 3
    have hs4_mem : s4.mem = mem0 := by rw [hs4, hst3.2.1, hs3_mem]
    have hs4_run : s4.status = .Running := by rw [hs4, hst3.2.2.1]; exact hs3_run
    have hs4_sp : s4.sp = s.sp := by rw [hs4, hst3.2.2.2.1]; exact hs3_sp
    have hs4_x16 : s4.readReg64 (.gpr 16#5) = 0x0029d710#64 := by
      rw [hs4, hst3.2.2.2.2.2.1, hs3_x16]; decide
    have hs4_other : ∀ k, k ≠ 16#5 → s4.readReg64 (.gpr k) = s2.readReg64 (.gpr k) := fun k hk => by
      rw [hs4, hst3.2.2.2.2.2.2 _ hk, hs3_other _ hk]
    -- 4: ldr x4, [x0, x16]
    have hf4 : cProg.fetchMem s4.mem s4.pc = some cmLdrOff := by
      rw [hs4_mem, hs4_pc, himg, cFetch_at hload' 4 (by decide)]; exact cDec_m4
    have hea4 : s4.readReg64 (.gpr 0#5) + s4.readReg64 (.gpr 16#5) =
        addr (ca.state + GetPendingBalanceToWithdrawForBuilder.builderPendingWithdrawalsOffset ca.preset) := by
      rw [hs4_other 0#5 (by decide), hs2_other 0#5 (by decide), hs1_other 0#5 (by decide), hx0, hs4_x16, hp]
      unfold addr; rw [← BitVec.ofNat_add]; rfl
    have hst4 := step_ldr_reg cProg s4 4#5 0#5 16#5 (by decide) _ hea4 (hs4_mem ▸ hcanR_off)
    obtain ⟨s5, hs5⟩ : ∃ s5, s5 = cProg.evalInst cmLdrOff s4 := ⟨_, rfl⟩
    have hs5_pc : s5.pc = cBase + BitVec.ofNat 64 (4 * 5) := by rw [hs5, hst4.1, hs4_pc]; exact cPc_step cBase 4
    have hs5_mem : s5.mem = mem0 := by rw [hs5, hst4.2.1, hs4_mem]
    have hs5_run : s5.status = .Running := by rw [hs5, hst4.2.2.1]; exact hs4_run
    have hs5_sp : s5.sp = s.sp := by rw [hs5, hst4.2.2.2.1]; exact hs4_sp
    have hs5_x4 : s5.readReg64 (.gpr 4#5) =
        BitVec.ofNat 64 (GetPendingBalanceToWithdrawForBuilder.partOffset m ca) := by
      rw [hs5, hst4.2.2.2.2.2.1, hs4_mem, hread_off]
    have hs5_other : ∀ k, k ≠ 4#5 → k ≠ 16#5 → s5.readReg64 (.gpr k) = s2.readReg64 (.gpr k) :=
      fun k hk4 hk16 => by rw [hs5, hst4.2.2.2.2.2.2 _ hk4, hs4_other _ hk16]
    -- 5: movz x16, #0xd718
    have hf5 : cProg.fetchMem s5.mem s5.pc = some cmMovzCnt := by
      rw [hs5_mem, hs5_pc, himg, cFetch_at hload' 5 (by decide)]; exact cDec_m5
    have hst5 := step_movz cProg s5 16#5 (by decide) 0xd718#16
    obtain ⟨s6, hs6⟩ : ∃ s6, s6 = cProg.evalInst cmMovzCnt s5 := ⟨_, rfl⟩
    have hs6_pc : s6.pc = cBase + BitVec.ofNat 64 (4 * 6) := by rw [hs6, hst5.1, hs5_pc]; exact cPc_step cBase 5
    have hs6_mem : s6.mem = mem0 := by rw [hs6, hst5.2.1, hs5_mem]
    have hs6_run : s6.status = .Running := by rw [hs6, hst5.2.2.1]; exact hs5_run
    have hs6_sp : s6.sp = s.sp := by rw [hs6, hst5.2.2.2.1]; exact hs5_sp
    have hs6_x16 : s6.readReg64 (.gpr 16#5) = 0xd718#64 := by rw [hs6, hst5.2.2.2.2.2.1]; rfl
    have hs6_other : ∀ k, k ≠ 16#5 → s6.readReg64 (.gpr k) = s5.readReg64 (.gpr k) := fun k hk => by
      rw [hs6, hst5.2.2.2.2.2.2 _ hk]
    -- 6: movk x16, #0x29, lsl #16
    have hf6 : cProg.fetchMem s6.mem s6.pc = some cmMovk29 := by
      rw [hs6_mem, hs6_pc, himg, cFetch_at hload' 6 (by decide)]; exact cDec_m6
    have hst6 := step_movk16 cProg s6 16#5 (by decide) 0x0029#16
    obtain ⟨s7, hs7⟩ : ∃ s7, s7 = cProg.evalInst cmMovk29 s6 := ⟨_, rfl⟩
    have hs7_pc : s7.pc = cBase + BitVec.ofNat 64 (4 * 7) := by rw [hs7, hst6.1, hs6_pc]; exact cPc_step cBase 6
    have hs7_mem : s7.mem = mem0 := by rw [hs7, hst6.2.1, hs6_mem]
    have hs7_run : s7.status = .Running := by rw [hs7, hst6.2.2.1]; exact hs6_run
    have hs7_sp : s7.sp = s.sp := by rw [hs7, hst6.2.2.2.1]; exact hs6_sp
    have hs7_x16 : s7.readReg64 (.gpr 16#5) = 0x0029d718#64 := by
      rw [hs7, hst6.2.2.2.2.2.1, hs6_x16]; decide
    have hs7_other : ∀ k, k ≠ 16#5 → s7.readReg64 (.gpr k) = s5.readReg64 (.gpr k) := fun k hk => by
      rw [hs7, hst6.2.2.2.2.2.2 _ hk, hs6_other _ hk]
    -- 7: ldr x5, [x0, x16]
    have hf7 : cProg.fetchMem s7.mem s7.pc = some cmLdrCnt := by
      rw [hs7_mem, hs7_pc, himg, cFetch_at hload' 7 (by decide)]; exact cDec_m7
    have hea7 : s7.readReg64 (.gpr 0#5) + s7.readReg64 (.gpr 16#5) =
        addr (ca.state + GetPendingBalanceToWithdrawForBuilder.builderPendingWithdrawalsCountOffset ca.preset) := by
      rw [hs7_other 0#5 (by decide), hs5_other 0#5 (by decide) (by decide),
        hs2_other 0#5 (by decide), hs1_other 0#5 (by decide), hx0, hs7_x16, hp]
      unfold addr; rw [← BitVec.ofNat_add]; rfl
    have hst7 := step_ldr_reg cProg s7 5#5 0#5 16#5 (by decide) _ hea7 (hs7_mem ▸ hcanR_cnt)
    obtain ⟨s8, hs8⟩ : ∃ s8, s8 = cProg.evalInst cmLdrCnt s7 := ⟨_, rfl⟩
    have hs8_pc : s8.pc = cBase + BitVec.ofNat 64 (4 * 8) := by rw [hs8, hst7.1, hs7_pc]; exact cPc_step cBase 7
    have hs8_mem : s8.mem = mem0 := by rw [hs8, hst7.2.1, hs7_mem]
    have hs8_run : s8.status = .Running := by rw [hs8, hst7.2.2.1]; exact hs7_run
    have hs8_sp : s8.sp = s.sp := by rw [hs8, hst7.2.2.2.1]; exact hs7_sp
    have hs8_x5 : s8.readReg64 (.gpr 5#5) =
        BitVec.ofNat 64 (GetPendingBalanceToWithdrawForBuilder.partCount m ca) := by
      rw [hs8, hst7.2.2.2.2.2.1, hs7_mem, hread_cnt]
    have hs8_other : ∀ k, k ≠ 5#5 → k ≠ 16#5 → s8.readReg64 (.gpr k) = s5.readReg64 (.gpr k) :=
      fun k hk5 hk16 => by rw [hs8, hst7.2.2.2.2.2.2 _ hk5, hs7_other _ hk16]
    -- 8: add x4, x0, x4
    have hf8 : cProg.fetchMem s8.mem s8.pc = some cAddWdrBase := by
      rw [hs8_mem, hs8_pc, himg, cFetch_at hload' 8 (by decide)]; exact cDec_m8
    have hst8 := step_add_shift cProg s8 4#5 0#5 4#5 (by decide)
    obtain ⟨s9, hs9⟩ : ∃ s9, s9 = cProg.evalInst cAddWdrBase s8 := ⟨_, rfl⟩
    have hs9_pc : s9.pc = cBase + BitVec.ofNat 64 (4 * cLoop1Base ca.preset) := by
      rw [hs9, hst8.1, hs8_pc, hp]; exact cPc_step cBase 8
    have hs9_mem : s9.mem = mem0 := by rw [hs9, hst8.2.1, hs8_mem]
    have hs9_run : s9.status = .Running := by rw [hs9, hst8.2.2.1]; exact hs8_run
    have hs9_sp : s9.sp = s.sp := by rw [hs9, hst8.2.2.2.1]; exact hs8_sp
    have hs9_x4 : s9.readReg64 (.gpr 4#5) =
        addr (GetPendingBalanceToWithdrawForBuilder.withdrawalAddr m ca 0) := by
      rw [hs9, hst8.2.2.2.2.2.1, hs8_other 0#5 (by decide) (by decide), hs5_other 0#5 (by decide) (by decide),
        hs2_other 0#5 (by decide), hs1_other 0#5 (by decide), hx0,
        hs8_other 4#5 (by decide) (by decide), hs5_x4]
      unfold addr GetPendingBalanceToWithdrawForBuilder.withdrawalAddr
      rw [← BitVec.ofNat_add, Nat.mul_zero, Nat.add_zero]
    have hs9_other : ∀ k, k ≠ 4#5 → k ≠ 5#5 → k ≠ 16#5 → s9.readReg64 (.gpr k) = s5.readReg64 (.gpr k) :=
      fun k hk4 hk5 hk16 => by rw [hs9, hst8.2.2.2.2.2.2 _ hk4, hs8_other _ hk5 hk16]
    have hev0 : mkEvent cLdrBIdx s = ⟨s.pc, s.sp, [⟨false, addr ca.builderIndex, 8⟩], none⟩ :=
      mkEvent_ldr_off s 1#5 1#5 0#64 _ hea_bi
    have hev1 : mkEvent cMovZeroAcc s1 = ⟨s1.pc, s.sp, [], none⟩ := by dsimp only [mkEvent, dataAccesses]; rw [hs1_sp]
    have hev2 : mkEvent cmMovzOff s2 = ⟨s2.pc, s.sp, [], none⟩ := by dsimp only [mkEvent, dataAccesses]; rw [hs2_sp]
    have hev3 : mkEvent cmMovk29 s3 = ⟨s3.pc, s.sp, [], none⟩ := by dsimp only [mkEvent, dataAccesses]; rw [hs3_sp]
    have hev4 : mkEvent cmLdrOff s4 =
        ⟨s4.pc, s.sp, [⟨false, addr (ca.state +
          GetPendingBalanceToWithdrawForBuilder.builderPendingWithdrawalsOffset ca.preset), 8⟩], none⟩ := by
      rw [← hs4_sp]; exact mkEvent_ldr_reg s4 4#5 0#5 16#5 _ hea4
    have hev5 : mkEvent cmMovzCnt s5 = ⟨s5.pc, s.sp, [], none⟩ := by dsimp only [mkEvent, dataAccesses]; rw [hs5_sp]
    have hev6 : mkEvent cmMovk29 s6 = ⟨s6.pc, s.sp, [], none⟩ := by dsimp only [mkEvent, dataAccesses]; rw [hs6_sp]
    have hev7 : mkEvent cmLdrCnt s7 =
        ⟨s7.pc, s.sp, [⟨false, addr (ca.state +
          GetPendingBalanceToWithdrawForBuilder.builderPendingWithdrawalsCountOffset ca.preset), 8⟩], none⟩ := by
      rw [← hs7_sp]; exact mkEvent_ldr_reg s7 5#5 0#5 16#5 _ hea7
    have hev8 : mkEvent cAddWdrBase s8 = ⟨s8.pc, s.sp, [], none⟩ := by dsimp only [mkEvent, dataAccesses]; rw [hs8_sp]
    refine ⟨s9,
      [mkEvent cLdrBIdx s, mkEvent cMovZeroAcc s1, mkEvent cmMovzOff s2, mkEvent cmMovk29 s3,
       mkEvent cmLdrOff s4, mkEvent cmMovzCnt s5, mkEvent cmMovk29 s6, mkEvent cmLdrCnt s7,
       mkEvent cAddWdrBase s8],
      ?_, hs9_run, (by rw [← hp]; exact hs9_pc), hs9_mem, hs9_sp, ?_, ?_, ?_, ?_, hs9_x4, ?_, ?_, ?_, ?_, ?_, rfl, ?_⟩
    · intro f restEvs hw_l1
      have hw0 : DWalk cProg mkEvent 0 s f
          (mkEvent cLdrBIdx s :: mkEvent cMovZeroAcc s1 :: mkEvent cmMovzOff s2 :: mkEvent cmMovk29 s3 ::
           mkEvent cmLdrOff s4 :: mkEvent cmMovzCnt s5 :: mkEvent cmMovk29 s6 :: mkEvent cmLdrCnt s7 ::
           mkEvent cAddWdrBase s8 :: restEvs) :=
        dwalk_step_nc_eq hrun hf0 rfl rfl hs1 <|
        dwalk_step_nc_eq hs1_run hf1 rfl rfl hs2 <|
        dwalk_step_nc_eq hs2_run hf2 rfl rfl hs3 <|
        dwalk_step_nc_eq hs3_run hf3 rfl rfl hs4 <|
        dwalk_step_nc_eq hs4_run hf4 rfl rfl hs5 <|
        dwalk_step_nc_eq hs5_run hf5 rfl rfl hs6 <|
        dwalk_step_nc_eq hs6_run hf6 rfl rfl hs7 <|
        dwalk_step_nc_eq hs7_run hf7 rfl rfl hs8 <|
        dwalk_step_nc_eq hs8_run hf8 rfl rfl hs9 (himg ▸ hw_l1)
      exact himg ▸ hw0
    · rw [hs9_other 0#5 (by decide) (by decide) (by decide), hs5_other 0#5 (by decide) (by decide),
        hs2_other 0#5 (by decide), hs1_other 0#5 (by decide), hx0]
    · rw [hs9_other 1#5 (by decide) (by decide) (by decide), hs5_other 1#5 (by decide) (by decide),
        hs2_other 1#5 (by decide), hs1_x1]
    · rw [hs9_other 2#5 (by decide) (by decide) (by decide), hs5_other 2#5 (by decide) (by decide),
        hs2_other 2#5 (by decide), hs1_other 2#5 (by decide), hx2]
    · rw [hs9_other 3#5 (by decide) (by decide) (by decide), hs5_other 3#5 (by decide) (by decide), hs2_x3]
    · rw [hs9, hst8.2.2.2.2.2.2 _ (by decide), hs8_x5]
    · rw [hs9_other 30#5 (by decide) (by decide) (by decide), hs5_other 30#5 (by decide) (by decide),
        hs2_other 30#5 (by decide), hs1_other 30#5 (by decide), hx30]
    · intro k hk1 hk2
      change s9.readReg64 (.gpr (BitVec.ofNat 5 k)) = s.readReg64 (.gpr (BitVec.ofNat 5 k))
      rw [hs9_other _ (gpr_preserved_ne hk1 hk2 4#5 (by decide)) (gpr_preserved_ne hk1 hk2 5#5 (by decide))
          (gpr_preserved_ne hk1 hk2 16#5 (by decide)),
        hs5_other _ (gpr_preserved_ne hk1 hk2 4#5 (by decide)) (gpr_preserved_ne hk1 hk2 16#5 (by decide)),
        hs2_other _ (gpr_preserved_ne hk1 hk2 3#5 (by decide)),
        hs1_other _ (gpr_preserved_ne hk1 hk2 1#5 (by decide))]
    · rw [hs9_other _ (by decide) (by decide) (by decide),
        hs5_other _ (by decide) (by decide), hs2_other _ (by decide), hs1_other _ (by decide)]
    · rw [← hp, List.flatMap_cons, List.flatMap_cons, List.flatMap_cons, List.flatMap_cons, List.flatMap_cons,
        List.flatMap_cons, List.flatMap_cons, List.flatMap_cons, List.flatMap_cons,
        hev0, hev1, hev2, hev3, hev4, hev5, hev6, hev7, hev8]
      simp only [List.flatMap_nil, List.nil_append, List.cons_append]
    · intro ev hev
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨by rw [hev0], by rw [hev0]⟩
      · exact ⟨by rw [hev1], by rw [hev1]⟩
      · exact ⟨by rw [hev2], by rw [hev2]⟩
      · exact ⟨by rw [hev3], by rw [hev3]⟩
      · exact ⟨by rw [hev4], by rw [hev4]⟩
      · exact ⟨by rw [hev5], by rw [hev5]⟩
      · exact ⟨by rw [hev6], by rw [hev6]⟩
      · exact ⟨by rw [hev7], by rw [hev7]⟩
      · exact ⟨by rw [hev8], by rw [hev8]⟩
  · rw [hp_keep] at hp; cases hp

private theorem cCallee_mainnet (cBase : BitVec 64) (m : CMemory) (ca : CArgs)
    (hfit_st : Fits ca.state (GetPendingBalanceToWithdrawForBuilder.beaconStateMinBytes ca.preset))
    (hfit_w : Fits (ca.state + GetPendingBalanceToWithdrawForBuilder.partOffset m ca)
      (GetPendingBalanceToWithdrawForBuilder.withdrawalMemBytes * GetPendingBalanceToWithdrawForBuilder.partCount m ca))
    (hfit_bi : Fits ca.builderIndex 8)
    (hfit_out : Fits ca.out 8)
    (hdisjOut : ∀ p, Within ca.out 8 p → ¬Within cBase.toNat (4 * (cPresetWords ca.preset).size) p)
    (mem0 : Arm64.Memory)
    (hload : (Arm64.Program.ofWords cBase (cPresetWords ca.preset).toList).CodeLoaded mem0)
    (hm_all : ∀ p, mem0.read8 p = m p)
    (hcanR_st : ∀ p, Within ca.state (GetPendingBalanceToWithdrawForBuilder.beaconStateMinBytes ca.preset) p →
      mem0.canRead p 1 = true)
    (hcanR_w : ∀ p, Within (ca.state + GetPendingBalanceToWithdrawForBuilder.partOffset m ca)
      (GetPendingBalanceToWithdrawForBuilder.withdrawalMemBytes * GetPendingBalanceToWithdrawForBuilder.partCount m ca) p →
      mem0.canRead p 1 = true)
    (hcanR_bi : mem0.canRead (addr ca.builderIndex) 8 = true)
    (hcanW_out : mem0.canWrite (addr ca.out) 8 = true)
    (retPc : BitVec 64)
    (s : Arm64.State) (hrun : s.status = .Running)
    (hpc : s.pc = cBase)
    (hmem : s.mem = mem0)
    (hx0 : s.readReg64 (.gpr 0#5) = addr ca.state)
    (hx1 : s.readReg64 (.gpr 1#5) = addr ca.builderIndex)
    (hx2 : s.readReg64 (.gpr 2#5) = addr ca.out)
    (hx30 : s.readReg64 (.gpr 30#5) = retPc)
    (hp : ca.preset = .mainnet) :
    let cProg := Arm64.Program.ofWords cBase (cPresetWords ca.preset).toList
    ∃ f evs,
      DWalk cProg mkEvent 0 s f evs ∧
      f.pc = retPc ∧ f.sp = s.sp ∧ f.status = .Running ∧
      (∀ k, 19 ≤ k → k ≤ 29 → f.readReg64 (argReg k) = s.readReg64 (argReg k)) ∧
      f.readReg64 (argReg 18) = s.readReg64 (argReg 18) ∧
      evs.flatMap Event.accesses = cExpectedAccesses m ca ∧
      evs.length = cExpectedSteps m ca ∧
      (∀ ev ∈ evs, ev.low = s.sp ∧ ev.target = none) ∧
      match GetPendingBalanceToWithdrawForBuilder.twoPhaseOutcome m ca with
      | some total =>
        total < 2 ^ 64 ∧
        f.readReg64 (argReg 0) = 0#64 ∧
        f.mem = mem0.write64 (addr ca.out) (BitVec.ofNat 64 total)
      | none =>
        f.readReg64 (argReg 0) = 4#64 ∧
        f.mem = mem0 := by
  obtain ⟨s9, proEvs, hpre, hs9_run, hs9_pc, hs9_mem, hs9_sp,
      hs9_x0, hs9_x1, hs9_x2, hs9_x3, hs9_x4, hs9_x5, hs9_x30,
      hs9_sav, hs9_18, hacc_pro, hlen_pro, hev_pro⟩ :=
    cPrologue_mainnet cBase m ca hfit_st hfit_bi mem0 hload hm_all hcanR_st hcanR_bi retPc s hrun hpc hmem hx0 hx1 hx2 hx30 hp
  obtain ⟨f, restEvs, hw_l1, hf_pc, hf_sp, hf_run, hf_sav, hf_18, hacc_l1, hlen_l1, hev_l1, hout_l1⟩ :=
    cLoop1_eval cBase m ca hfit_st hfit_w hfit_out hdisjOut mem0 hload hm_all hcanR_st hcanR_w hcanW_out retPc
      (GetPendingBalanceToWithdrawForBuilder.partCount m ca) 0 0 (Nat.zero_add _) (by decide) s9
      hs9_run hs9_pc hs9_mem hs9_x0 hs9_x1 hs9_x2 hs9_x3 hs9_x4 hs9_x5 hs9_x30
  refine ⟨f, proEvs ++ restEvs, hpre f restEvs hw_l1, hf_pc, hf_sp.trans hs9_sp, hf_run, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk1 hk2
    rw [hf_sav k hk1 hk2]
    exact hs9_sav k hk1 hk2
  · rw [hf_18]
    exact hs9_18
  · dsimp only [cExpectedAccesses]
    rw [List.flatMap_append, hacc_pro, hacc_l1, List.append_assoc]
  · have hpro : cProSteps ca.preset = 9 := by rw [hp]; rfl
    rw [List.length_append, hlen_pro, hlen_l1]
    dsimp only [cExpectedSteps]; rw [hpro, Nat.add_assoc]
  · intro ev hev
    rw [List.mem_append] at hev
    rcases hev with h1 | h2
    · exact hev_pro ev h1
    · obtain ⟨hl, ht⟩ := hev_l1 ev h2; exact ⟨hl.trans hs9_sp, ht⟩
  · dsimp only [GetPendingBalanceToWithdrawForBuilder.twoPhaseOutcome]
    cases hw_out : GetPendingBalanceToWithdrawForBuilder.withdrawalsLoopOutcome m ca 0 0
        (GetPendingBalanceToWithdrawForBuilder.partCount m ca) with
    | none =>
      rw [hw_out] at hout_l1; exact hout_l1
    | some acc1 =>
      rw [hw_out] at hout_l1
      dsimp only at hout_l1 ⊢
      cases hp_out : GetPendingBalanceToWithdrawForBuilder.paymentsLoopOutcome m ca acc1 0
          (GetPendingBalanceToWithdrawForBuilder.paymentsCount ca.preset) with
      | none => rw [hp_out] at hout_l1; exact hout_l1
      | some total => rw [hp_out] at hout_l1; exact hout_l1

private theorem cPrologue_minimal (cBase : BitVec 64) (m : CMemory) (ca : CArgs)
    (hfit_st : Fits ca.state (GetPendingBalanceToWithdrawForBuilder.beaconStateMinBytes ca.preset))
    (hfit_bi : Fits ca.builderIndex 8)
    (mem0 : Arm64.Memory)
    (hload : (Arm64.Program.ofWords cBase (cPresetWords ca.preset).toList).CodeLoaded mem0)
    (hm_all : ∀ p, mem0.read8 p = m p)
    (hcanR_st : ∀ p, Within ca.state (GetPendingBalanceToWithdrawForBuilder.beaconStateMinBytes ca.preset) p →
      mem0.canRead p 1 = true)
    (hcanR_bi : mem0.canRead (addr ca.builderIndex) 8 = true)
    (retPc : BitVec 64)
    (s : Arm64.State) (hrun : s.status = .Running)
    (hpc : s.pc = cBase)
    (hmem : s.mem = mem0)
    (hx0 : s.readReg64 (.gpr 0#5) = addr ca.state)
    (hx1 : s.readReg64 (.gpr 1#5) = addr ca.builderIndex)
    (hx2 : s.readReg64 (.gpr 2#5) = addr ca.out)
    (hx30 : s.readReg64 (.gpr 30#5) = retPc)
    (hp : ca.preset = .minimal) :
    let cProg := Arm64.Program.ofWords cBase (cPresetWords ca.preset).toList
    ∃ s5 proEvs,
      (∀ f restEvs, DWalk cProg mkEvent 0 s5 f restEvs → DWalk cProg mkEvent 0 s f (proEvs ++ restEvs)) ∧
      s5.status = .Running ∧
      s5.pc = cBase + BitVec.ofNat 64 (4 * cLoop1Base ca.preset) ∧
      s5.mem = mem0 ∧
      s5.sp = s.sp ∧
      s5.readReg64 (.gpr 0#5) = addr ca.state ∧
      s5.readReg64 (.gpr 1#5) = BitVec.ofNat 64 (GetPendingBalanceToWithdrawForBuilder.builderIndexVal m ca) ∧
      s5.readReg64 (.gpr 2#5) = addr ca.out ∧
      s5.readReg64 (.gpr 3#5) = BitVec.ofNat 64 0 ∧
      s5.readReg64 (.gpr 4#5) = addr (GetPendingBalanceToWithdrawForBuilder.withdrawalAddr m ca 0) ∧
      s5.readReg64 (.gpr 5#5) = BitVec.ofNat 64 (GetPendingBalanceToWithdrawForBuilder.partCount m ca) ∧
      s5.readReg64 (.gpr 30#5) = retPc ∧
      (∀ k, 19 ≤ k → k ≤ 29 → s5.readReg64 (.gpr (BitVec.ofNat 5 k)) = s.readReg64 (.gpr (BitVec.ofNat 5 k))) ∧
      s5.readReg64 (.gpr 18#5) = s.readReg64 (.gpr 18#5) ∧
      proEvs.flatMap Event.accesses =
        [⟨false, addr ca.builderIndex, 8⟩,
         ⟨false, addr (ca.state + GetPendingBalanceToWithdrawForBuilder.builderPendingWithdrawalsOffset ca.preset), 8⟩,
         ⟨false, addr (ca.state + GetPendingBalanceToWithdrawForBuilder.builderPendingWithdrawalsCountOffset ca.preset), 8⟩] ∧
      proEvs.length = 5 ∧
      (∀ ev ∈ proEvs, ev.low = s.sp ∧ ev.target = none) := by
  let cProg := Arm64.Program.ofWords cBase (cPresetWords ca.preset).toList
  have hpc0 : s.pc = cBase + BitVec.ofNat 64 (4 * 0) := by rw [hpc]; simp
  have hea_bi : s.readReg64 (.gpr 1#5) + 0#64 = addr ca.builderIndex := by rw [hx1, BitVec.add_zero]
  have hread_bi : s.mem.read64 (addr ca.builderIndex) =
      BitVec.ofNat 64 (GetPendingBalanceToWithdrawForBuilder.builderIndexVal m ca) := by
    rw [hmem]; exact read64_eq_ofNat_u64At mem0 m hm_all _
  have hfit_cnt : Fits (ca.state + GetPendingBalanceToWithdrawForBuilder.builderPendingWithdrawalsCountOffset ca.preset) 8 := by
    unfold Fits at hfit_st ⊢; have := cState_cnt_fits ca.preset; omega
  have hfit_off : Fits (ca.state + GetPendingBalanceToWithdrawForBuilder.builderPendingWithdrawalsOffset ca.preset) 8 := by
    unfold Fits at hfit_st ⊢; have := cState_off_fits ca.preset; omega
  have hcanR_cnt : mem0.canRead (addr (ca.state +
      GetPendingBalanceToWithdrawForBuilder.builderPendingWithdrawalsCountOffset ca.preset)) 8 = true :=
    canRead8_of_within mem0 _ _ hcanR_st _ hfit_cnt fun j hj =>
      cWithin_state_field ca hfit_st _ (cState_cnt_fits ca.preset) j hj
  have hcanR_off : mem0.canRead (addr (ca.state +
      GetPendingBalanceToWithdrawForBuilder.builderPendingWithdrawalsOffset ca.preset)) 8 = true :=
    canRead8_of_within mem0 _ _ hcanR_st _ hfit_off fun j hj =>
      cWithin_state_field ca hfit_st _ (cState_off_fits ca.preset) j hj
  have hread_cnt : mem0.read64 (addr (ca.state +
      GetPendingBalanceToWithdrawForBuilder.builderPendingWithdrawalsCountOffset ca.preset)) =
      BitVec.ofNat 64 (GetPendingBalanceToWithdrawForBuilder.partCount m ca) :=
    read64_eq_ofNat_u64At mem0 m hm_all _
  have hread_off : mem0.read64 (addr (ca.state +
      GetPendingBalanceToWithdrawForBuilder.builderPendingWithdrawalsOffset ca.preset)) =
      BitVec.ofNat 64 (GetPendingBalanceToWithdrawForBuilder.partOffset m ca) :=
    read64_eq_ofNat_u64At mem0 m hm_all _
  have _ := hfit_bi
  have hp_keep := hp
  cases hp : ca.preset
  · rw [hp_keep] at hp; cases hp
  · -- Minimal prologue (5 instructions: 0..4)
    have himg : cProg = Arm64.Program.ofWords cBase (cPresetWords .minimal).toList := by simp [cProg, hp]
    have hload' : (Arm64.Program.ofWords cBase (cPresetWords .minimal).toList).CodeLoaded mem0 := hp ▸ hload
    -- 0: ldr x1, [x1]
    have hf0 : cProg.fetchMem s.mem s.pc = some cLdrBIdx := by
      rw [hmem, hpc0, himg, cFetch_at hload' 0 (by decide)]; exact cDec_n0
    have hst0 := step_ldr_off cProg s 1#5 1#5 (by decide) 0#64 _ hea_bi (hmem ▸ hcanR_bi)
    obtain ⟨s1, hs1⟩ : ∃ s1, s1 = cProg.evalInst cLdrBIdx s := ⟨_, rfl⟩
    have hs1_pc : s1.pc = cBase + BitVec.ofNat 64 (4 * 1) := by rw [hs1, hst0.1, hpc0]; exact cPc_step cBase 0
    have hs1_mem : s1.mem = mem0 := by rw [hs1, hst0.2.1, hmem]
    have hs1_run : s1.status = .Running := by rw [hs1, hst0.2.2.1]; exact hrun
    have hs1_sp : s1.sp = s.sp := by rw [hs1, hst0.2.2.2.1]
    have hs1_x1 : s1.readReg64 (.gpr 1#5) =
        BitVec.ofNat 64 (GetPendingBalanceToWithdrawForBuilder.builderIndexVal m ca) := by
      rw [hs1, hst0.2.2.2.2.2.1, hread_bi]
    have hs1_other : ∀ k, k ≠ 1#5 → s1.readReg64 (.gpr k) = s.readReg64 (.gpr k) := fun k hk => by
      rw [hs1, hst0.2.2.2.2.2.2 _ hk]
    -- 1: mov x3, #0
    have hf1 : cProg.fetchMem s1.mem s1.pc = some cMovZeroAcc := by
      rw [hs1_mem, hs1_pc, himg, cFetch_at hload' 1 (by decide)]; exact cDec_n1
    have hst1 := step_movz cProg s1 3#5 (by decide) 0#16
    obtain ⟨s2, hs2⟩ : ∃ s2, s2 = cProg.evalInst cMovZeroAcc s1 := ⟨_, rfl⟩
    have hs2_pc : s2.pc = cBase + BitVec.ofNat 64 (4 * 2) := by rw [hs2, hst1.1, hs1_pc]; exact cPc_step cBase 1
    have hs2_mem : s2.mem = mem0 := by rw [hs2, hst1.2.1, hs1_mem]
    have hs2_run : s2.status = .Running := by rw [hs2, hst1.2.2.1]; exact hs1_run
    have hs2_sp : s2.sp = s.sp := by rw [hs2, hst1.2.2.2.1]; exact hs1_sp
    have hs2_x3 : s2.readReg64 (.gpr 3#5) = BitVec.ofNat 64 0 := by rw [hs2, hst1.2.2.2.2.2.1]; rfl
    have hs2_other : ∀ k, k ≠ 3#5 → s2.readReg64 (.gpr k) = s1.readReg64 (.gpr k) := fun k hk => by
      rw [hs2, hst1.2.2.2.2.2.2 _ hk]
    -- 2: ldr x4, [x0, #0x2d18]
    have hf2 : cProg.fetchMem s2.mem s2.pc = some cnLdrOff := by
      rw [hs2_mem, hs2_pc, himg, cFetch_at hload' 2 (by decide)]; exact cDec_n2
    have hea2 : s2.readReg64 (.gpr 0#5) + 0x2d18#64 =
        addr (ca.state + GetPendingBalanceToWithdrawForBuilder.builderPendingWithdrawalsOffset ca.preset) := by
      rw [hs2_other 0#5 (by decide), hs1_other 0#5 (by decide), hx0, hp]
      unfold addr; rw [← BitVec.ofNat_add]; rfl
    have hst2 := step_ldr_off cProg s2 4#5 0#5 (by decide) 0x2d18#64 _ hea2 (hs2_mem ▸ hcanR_off)
    obtain ⟨s3, hs3⟩ : ∃ s3, s3 = cProg.evalInst cnLdrOff s2 := ⟨_, rfl⟩
    have hs3_pc : s3.pc = cBase + BitVec.ofNat 64 (4 * 3) := by rw [hs3, hst2.1, hs2_pc]; exact cPc_step cBase 2
    have hs3_mem : s3.mem = mem0 := by rw [hs3, hst2.2.1, hs2_mem]
    have hs3_run : s3.status = .Running := by rw [hs3, hst2.2.2.1]; exact hs2_run
    have hs3_sp : s3.sp = s.sp := by rw [hs3, hst2.2.2.2.1]; exact hs2_sp
    have hs3_x4 : s3.readReg64 (.gpr 4#5) =
        BitVec.ofNat 64 (GetPendingBalanceToWithdrawForBuilder.partOffset m ca) := by
      rw [hs3, hst2.2.2.2.2.2.1, hs2_mem, hread_off]
    have hs3_other : ∀ k, k ≠ 4#5 → s3.readReg64 (.gpr k) = s2.readReg64 (.gpr k) := fun k hk => by
      rw [hs3, hst2.2.2.2.2.2.2 _ hk]
    -- 3: ldr x5, [x0, #0x2d20]
    have hf3 : cProg.fetchMem s3.mem s3.pc = some cnLdrCnt := by
      rw [hs3_mem, hs3_pc, himg, cFetch_at hload' 3 (by decide)]; exact cDec_n3
    have hea3 : s3.readReg64 (.gpr 0#5) + 0x2d20#64 =
        addr (ca.state + GetPendingBalanceToWithdrawForBuilder.builderPendingWithdrawalsCountOffset ca.preset) := by
      rw [hs3_other 0#5 (by decide), hs2_other 0#5 (by decide), hs1_other 0#5 (by decide), hx0, hp]
      unfold addr; rw [← BitVec.ofNat_add]; rfl
    have hst3 := step_ldr_off cProg s3 5#5 0#5 (by decide) 0x2d20#64 _ hea3 (hs3_mem ▸ hcanR_cnt)
    obtain ⟨s4, hs4⟩ : ∃ s4, s4 = cProg.evalInst cnLdrCnt s3 := ⟨_, rfl⟩
    have hs4_pc : s4.pc = cBase + BitVec.ofNat 64 (4 * 4) := by rw [hs4, hst3.1, hs3_pc]; exact cPc_step cBase 3
    have hs4_mem : s4.mem = mem0 := by rw [hs4, hst3.2.1, hs3_mem]
    have hs4_run : s4.status = .Running := by rw [hs4, hst3.2.2.1]; exact hs3_run
    have hs4_sp : s4.sp = s.sp := by rw [hs4, hst3.2.2.2.1]; exact hs3_sp
    have hs4_x5 : s4.readReg64 (.gpr 5#5) =
        BitVec.ofNat 64 (GetPendingBalanceToWithdrawForBuilder.partCount m ca) := by
      rw [hs4, hst3.2.2.2.2.2.1, hs3_mem, hread_cnt]
    have hs4_other : ∀ k, k ≠ 5#5 → s4.readReg64 (.gpr k) = s3.readReg64 (.gpr k) := fun k hk => by
      rw [hs4, hst3.2.2.2.2.2.2 _ hk]
    -- 4: add x4, x0, x4
    have hf4 : cProg.fetchMem s4.mem s4.pc = some cAddWdrBase := by
      rw [hs4_mem, hs4_pc, himg, cFetch_at hload' 4 (by decide)]; exact cDec_n4
    have hst4 := step_add_shift cProg s4 4#5 0#5 4#5 (by decide)
    obtain ⟨s5, hs5⟩ : ∃ s5, s5 = cProg.evalInst cAddWdrBase s4 := ⟨_, rfl⟩
    have hs5_pc : s5.pc = cBase + BitVec.ofNat 64 (4 * cLoop1Base ca.preset) := by
      rw [hs5, hst4.1, hs4_pc, hp]; exact cPc_step cBase 4
    have hs5_mem : s5.mem = mem0 := by rw [hs5, hst4.2.1, hs4_mem]
    have hs5_run : s5.status = .Running := by rw [hs5, hst4.2.2.1]; exact hs4_run
    have hs5_sp : s5.sp = s.sp := by rw [hs5, hst4.2.2.2.1]; exact hs4_sp
    have hs5_x4 : s5.readReg64 (.gpr 4#5) =
        addr (GetPendingBalanceToWithdrawForBuilder.withdrawalAddr m ca 0) := by
      rw [hs5, hst4.2.2.2.2.2.1, hs4_other 0#5 (by decide), hs3_other 0#5 (by decide),
        hs2_other 0#5 (by decide), hs1_other 0#5 (by decide), hx0, hs4_other 4#5 (by decide), hs3_x4]
      unfold addr GetPendingBalanceToWithdrawForBuilder.withdrawalAddr
      rw [← BitVec.ofNat_add, Nat.mul_zero, Nat.add_zero]
    have hs5_other : ∀ k, k ≠ 4#5 → k ≠ 5#5 → s5.readReg64 (.gpr k) = s3.readReg64 (.gpr k) :=
      fun k hk4 hk5 => by rw [hs5, hst4.2.2.2.2.2.2 _ hk4, hs4_other _ hk5]
    have hev0 : mkEvent cLdrBIdx s = ⟨s.pc, s.sp, [⟨false, addr ca.builderIndex, 8⟩], none⟩ :=
      mkEvent_ldr_off s 1#5 1#5 0#64 _ hea_bi
    have hev1 : mkEvent cMovZeroAcc s1 = ⟨s1.pc, s.sp, [], none⟩ := by dsimp only [mkEvent, dataAccesses]; rw [hs1_sp]
    have hev2 : mkEvent cnLdrOff s2 =
        ⟨s2.pc, s.sp, [⟨false, addr (ca.state +
          GetPendingBalanceToWithdrawForBuilder.builderPendingWithdrawalsOffset ca.preset), 8⟩], none⟩ := by
      rw [← hs2_sp]; exact mkEvent_ldr_off s2 4#5 0#5 0x2d18#64 _ hea2
    have hev3 : mkEvent cnLdrCnt s3 =
        ⟨s3.pc, s.sp, [⟨false, addr (ca.state +
          GetPendingBalanceToWithdrawForBuilder.builderPendingWithdrawalsCountOffset ca.preset), 8⟩], none⟩ := by
      rw [← hs3_sp]; exact mkEvent_ldr_off s3 5#5 0#5 0x2d20#64 _ hea3
    have hev4 : mkEvent cAddWdrBase s4 = ⟨s4.pc, s.sp, [], none⟩ := by dsimp only [mkEvent, dataAccesses]; rw [hs4_sp]
    refine ⟨s5,
      [mkEvent cLdrBIdx s, mkEvent cMovZeroAcc s1, mkEvent cnLdrOff s2,
       mkEvent cnLdrCnt s3, mkEvent cAddWdrBase s4],
      ?_, hs5_run, (by rw [← hp]; exact hs5_pc), hs5_mem, hs5_sp, ?_, ?_, ?_, ?_, hs5_x4, ?_, ?_, ?_, ?_, ?_, rfl, ?_⟩
    · intro f restEvs hw_l1
      have hw0 : DWalk cProg mkEvent 0 s f
          (mkEvent cLdrBIdx s :: mkEvent cMovZeroAcc s1 :: mkEvent cnLdrOff s2 ::
           mkEvent cnLdrCnt s3 :: mkEvent cAddWdrBase s4 :: restEvs) :=
        dwalk_step_nc_eq hrun hf0 rfl rfl hs1 <|
        dwalk_step_nc_eq hs1_run hf1 rfl rfl hs2 <|
        dwalk_step_nc_eq hs2_run hf2 rfl rfl hs3 <|
        dwalk_step_nc_eq hs3_run hf3 rfl rfl hs4 <|
        dwalk_step_nc_eq hs4_run hf4 rfl rfl hs5 (himg ▸ hw_l1)
      exact himg ▸ hw0
    · rw [hs5_other 0#5 (by decide) (by decide), hs3_other 0#5 (by decide),
        hs2_other 0#5 (by decide), hs1_other 0#5 (by decide), hx0]
    · rw [hs5_other 1#5 (by decide) (by decide), hs3_other 1#5 (by decide),
        hs2_other 1#5 (by decide), hs1_x1]
    · rw [hs5_other 2#5 (by decide) (by decide), hs3_other 2#5 (by decide),
        hs2_other 2#5 (by decide), hs1_other 2#5 (by decide), hx2]
    · rw [hs5_other 3#5 (by decide) (by decide), hs3_other 3#5 (by decide), hs2_x3]
    · rw [hs5, hst4.2.2.2.2.2.2 _ (by decide), hs4_x5]
    · rw [hs5_other 30#5 (by decide) (by decide), hs3_other 30#5 (by decide),
        hs2_other 30#5 (by decide), hs1_other 30#5 (by decide), hx30]
    · intro k hk1 hk2
      change s5.readReg64 (.gpr (BitVec.ofNat 5 k)) = s.readReg64 (.gpr (BitVec.ofNat 5 k))
      rw [hs5_other _ (gpr_preserved_ne hk1 hk2 4#5 (by decide)) (gpr_preserved_ne hk1 hk2 5#5 (by decide)),
        hs3_other _ (gpr_preserved_ne hk1 hk2 4#5 (by decide)),
        hs2_other _ (gpr_preserved_ne hk1 hk2 3#5 (by decide)),
        hs1_other _ (gpr_preserved_ne hk1 hk2 1#5 (by decide))]
    · rw [hs5_other _ (by decide) (by decide),
        hs3_other _ (by decide), hs2_other _ (by decide), hs1_other _ (by decide)]
    · rw [← hp, List.flatMap_cons, List.flatMap_cons, List.flatMap_cons, List.flatMap_cons, List.flatMap_cons,
        hev0, hev1, hev2, hev3, hev4]
      simp only [List.flatMap_nil, List.nil_append, List.cons_append]
    · intro ev hev
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl | rfl | rfl
      · exact ⟨by rw [hev0], by rw [hev0]⟩
      · exact ⟨by rw [hev1], by rw [hev1]⟩
      · exact ⟨by rw [hev2], by rw [hev2]⟩
      · exact ⟨by rw [hev3], by rw [hev3]⟩
      · exact ⟨by rw [hev4], by rw [hev4]⟩

private theorem cCallee_minimal (cBase : BitVec 64) (m : CMemory) (ca : CArgs)
    (hfit_st : Fits ca.state (GetPendingBalanceToWithdrawForBuilder.beaconStateMinBytes ca.preset))
    (hfit_w : Fits (ca.state + GetPendingBalanceToWithdrawForBuilder.partOffset m ca)
      (GetPendingBalanceToWithdrawForBuilder.withdrawalMemBytes * GetPendingBalanceToWithdrawForBuilder.partCount m ca))
    (hfit_bi : Fits ca.builderIndex 8)
    (hfit_out : Fits ca.out 8)
    (hdisjOut : ∀ p, Within ca.out 8 p → ¬Within cBase.toNat (4 * (cPresetWords ca.preset).size) p)
    (mem0 : Arm64.Memory)
    (hload : (Arm64.Program.ofWords cBase (cPresetWords ca.preset).toList).CodeLoaded mem0)
    (hm_all : ∀ p, mem0.read8 p = m p)
    (hcanR_st : ∀ p, Within ca.state (GetPendingBalanceToWithdrawForBuilder.beaconStateMinBytes ca.preset) p →
      mem0.canRead p 1 = true)
    (hcanR_w : ∀ p, Within (ca.state + GetPendingBalanceToWithdrawForBuilder.partOffset m ca)
      (GetPendingBalanceToWithdrawForBuilder.withdrawalMemBytes * GetPendingBalanceToWithdrawForBuilder.partCount m ca) p →
      mem0.canRead p 1 = true)
    (hcanR_bi : mem0.canRead (addr ca.builderIndex) 8 = true)
    (hcanW_out : mem0.canWrite (addr ca.out) 8 = true)
    (retPc : BitVec 64)
    (s : Arm64.State) (hrun : s.status = .Running)
    (hpc : s.pc = cBase)
    (hmem : s.mem = mem0)
    (hx0 : s.readReg64 (.gpr 0#5) = addr ca.state)
    (hx1 : s.readReg64 (.gpr 1#5) = addr ca.builderIndex)
    (hx2 : s.readReg64 (.gpr 2#5) = addr ca.out)
    (hx30 : s.readReg64 (.gpr 30#5) = retPc)
    (hp : ca.preset = .minimal) :
    let cProg := Arm64.Program.ofWords cBase (cPresetWords ca.preset).toList
    ∃ f evs,
      DWalk cProg mkEvent 0 s f evs ∧
      f.pc = retPc ∧ f.sp = s.sp ∧ f.status = .Running ∧
      (∀ k, 19 ≤ k → k ≤ 29 → f.readReg64 (argReg k) = s.readReg64 (argReg k)) ∧
      f.readReg64 (argReg 18) = s.readReg64 (argReg 18) ∧
      evs.flatMap Event.accesses = cExpectedAccesses m ca ∧
      evs.length = cExpectedSteps m ca ∧
      (∀ ev ∈ evs, ev.low = s.sp ∧ ev.target = none) ∧
      match GetPendingBalanceToWithdrawForBuilder.twoPhaseOutcome m ca with
      | some total =>
        total < 2 ^ 64 ∧
        f.readReg64 (argReg 0) = 0#64 ∧
        f.mem = mem0.write64 (addr ca.out) (BitVec.ofNat 64 total)
      | none =>
        f.readReg64 (argReg 0) = 4#64 ∧
        f.mem = mem0 := by
  obtain ⟨s5, proEvs, hpre, hs5_run, hs5_pc, hs5_mem, hs5_sp,
      hs5_x0, hs5_x1, hs5_x2, hs5_x3, hs5_x4, hs5_x5, hs5_x30,
      hs5_sav, hs5_18, hacc_pro, hlen_pro, hev_pro⟩ :=
    cPrologue_minimal cBase m ca hfit_st hfit_bi mem0 hload hm_all hcanR_st hcanR_bi retPc s hrun hpc hmem hx0 hx1 hx2 hx30 hp
  obtain ⟨f, restEvs, hw_l1, hf_pc, hf_sp, hf_run, hf_sav, hf_18, hacc_l1, hlen_l1, hev_l1, hout_l1⟩ :=
    cLoop1_eval cBase m ca hfit_st hfit_w hfit_out hdisjOut mem0 hload hm_all hcanR_st hcanR_w hcanW_out retPc
      (GetPendingBalanceToWithdrawForBuilder.partCount m ca) 0 0 (Nat.zero_add _) (by decide) s5
      hs5_run hs5_pc hs5_mem hs5_x0 hs5_x1 hs5_x2 hs5_x3 hs5_x4 hs5_x5 hs5_x30
  refine ⟨f, proEvs ++ restEvs, hpre f restEvs hw_l1, hf_pc, hf_sp.trans hs5_sp, hf_run, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk1 hk2
    rw [hf_sav k hk1 hk2]
    exact hs5_sav k hk1 hk2
  · rw [hf_18]
    exact hs5_18
  · dsimp only [cExpectedAccesses]
    rw [List.flatMap_append, hacc_pro, hacc_l1, List.append_assoc]
  · have hpro : cProSteps ca.preset = 5 := by rw [hp]; rfl
    rw [List.length_append, hlen_pro, hlen_l1]
    dsimp only [cExpectedSteps]; rw [hpro, Nat.add_assoc]
  · intro ev hev
    rw [List.mem_append] at hev
    rcases hev with h1 | h2
    · exact hev_pro ev h1
    · obtain ⟨hl, ht⟩ := hev_l1 ev h2; exact ⟨hl.trans hs5_sp, ht⟩
  · dsimp only [GetPendingBalanceToWithdrawForBuilder.twoPhaseOutcome]
    cases hw_out : GetPendingBalanceToWithdrawForBuilder.withdrawalsLoopOutcome m ca 0 0
        (GetPendingBalanceToWithdrawForBuilder.partCount m ca) with
    | none =>
      rw [hw_out] at hout_l1; exact hout_l1
    | some acc1 =>
      rw [hw_out] at hout_l1
      dsimp only at hout_l1 ⊢
      cases hp_out : GetPendingBalanceToWithdrawForBuilder.paymentsLoopOutcome m ca acc1 0
          (GetPendingBalanceToWithdrawForBuilder.paymentsCount ca.preset) with
      | none => rw [hp_out] at hout_l1; exact hout_l1
      | some total => rw [hp_out] at hout_l1; exact hout_l1

private theorem callee_trace_info (cBase : BitVec 64) (m : CMemory) (ca : CArgs)
    (hfit_st : Fits ca.state (GetPendingBalanceToWithdrawForBuilder.beaconStateMinBytes ca.preset))
    (hfit_w : Fits (ca.state + GetPendingBalanceToWithdrawForBuilder.partOffset m ca)
      (GetPendingBalanceToWithdrawForBuilder.withdrawalMemBytes * GetPendingBalanceToWithdrawForBuilder.partCount m ca))
    (hfit_bi : Fits ca.builderIndex 8)
    (hfit_out : Fits ca.out 8)
    (hdisjOut : ∀ p, Within ca.out 8 p → ¬Within cBase.toNat (4 * (cPresetWords ca.preset).size) p)
    (mem0 : Arm64.Memory)
    (hload : (Arm64.Program.ofWords cBase (cPresetWords ca.preset).toList).CodeLoaded mem0)
    (hm_all : ∀ p, mem0.read8 p = m p)
    (hcanR_st : ∀ p, Within ca.state (GetPendingBalanceToWithdrawForBuilder.beaconStateMinBytes ca.preset) p →
      mem0.canRead p 1 = true)
    (hcanR_w : ∀ p, Within (ca.state + GetPendingBalanceToWithdrawForBuilder.partOffset m ca)
      (GetPendingBalanceToWithdrawForBuilder.withdrawalMemBytes * GetPendingBalanceToWithdrawForBuilder.partCount m ca) p →
      mem0.canRead p 1 = true)
    (hcanR_bi : mem0.canRead (addr ca.builderIndex) 8 = true)
    (hcanW_out : mem0.canWrite (addr ca.out) 8 = true)
    (retPc : BitVec 64)
    (s : Arm64.State) (hrun : s.status = .Running)
    (hpc : s.pc = cBase)
    (hmem : s.mem = mem0)
    (hx0 : s.readReg64 (.gpr 0#5) = addr ca.state)
    (hx1 : s.readReg64 (.gpr 1#5) = addr ca.builderIndex)
    (hx2 : s.readReg64 (.gpr 2#5) = addr ca.out)
    (hx30 : s.readReg64 (.gpr 30#5) = retPc) :
    let cProg := Arm64.Program.ofWords cBase (cPresetWords ca.preset).toList
    ∃ f evs,
      DWalk cProg mkEvent 0 s f evs ∧
      f.pc = retPc ∧ f.sp = s.sp ∧ f.status = .Running ∧
      (∀ k, 19 ≤ k → k ≤ 29 → f.readReg64 (argReg k) = s.readReg64 (argReg k)) ∧
      f.readReg64 (argReg 18) = s.readReg64 (argReg 18) ∧
      evs.flatMap Event.accesses = cExpectedAccesses m ca ∧
      evs.length = cExpectedSteps m ca ∧
      (∀ ev ∈ evs, ev.low = s.sp ∧ ev.target = none) ∧
      match GetPendingBalanceToWithdrawForBuilder.twoPhaseOutcome m ca with
      | some total =>
        total < 2 ^ 64 ∧
        f.readReg64 (argReg 0) = 0#64 ∧
        f.mem = mem0.write64 (addr ca.out) (BitVec.ofNat 64 total)
      | none =>
        f.readReg64 (argReg 0) = 4#64 ∧
        f.mem = mem0 := by
  let cProg := Arm64.Program.ofWords cBase (cPresetWords ca.preset).toList
  have hpc0 : s.pc = cBase + BitVec.ofNat 64 (4 * 0) := by rw [hpc]; simp
  have hea_bi : s.readReg64 (.gpr 1#5) + 0#64 = addr ca.builderIndex := by rw [hx1, BitVec.add_zero]
  have hread_bi : s.mem.read64 (addr ca.builderIndex) =
      BitVec.ofNat 64 (GetPendingBalanceToWithdrawForBuilder.builderIndexVal m ca) := by
    rw [hmem]; exact read64_eq_ofNat_u64At mem0 m hm_all _
  have hfit_cnt : Fits (ca.state + GetPendingBalanceToWithdrawForBuilder.builderPendingWithdrawalsCountOffset ca.preset) 8 := by
    unfold Fits at hfit_st ⊢; have := cState_cnt_fits ca.preset; omega
  have hfit_off : Fits (ca.state + GetPendingBalanceToWithdrawForBuilder.builderPendingWithdrawalsOffset ca.preset) 8 := by
    unfold Fits at hfit_st ⊢; have := cState_off_fits ca.preset; omega
  have hcanR_cnt : mem0.canRead (addr (ca.state +
      GetPendingBalanceToWithdrawForBuilder.builderPendingWithdrawalsCountOffset ca.preset)) 8 = true :=
    canRead8_of_within mem0 _ _ hcanR_st _ hfit_cnt fun j hj =>
      cWithin_state_field ca hfit_st _ (cState_cnt_fits ca.preset) j hj
  have hcanR_off : mem0.canRead (addr (ca.state +
      GetPendingBalanceToWithdrawForBuilder.builderPendingWithdrawalsOffset ca.preset)) 8 = true :=
    canRead8_of_within mem0 _ _ hcanR_st _ hfit_off fun j hj =>
      cWithin_state_field ca hfit_st _ (cState_off_fits ca.preset) j hj
  have hread_cnt : mem0.read64 (addr (ca.state +
      GetPendingBalanceToWithdrawForBuilder.builderPendingWithdrawalsCountOffset ca.preset)) =
      BitVec.ofNat 64 (GetPendingBalanceToWithdrawForBuilder.partCount m ca) :=
    read64_eq_ofNat_u64At mem0 m hm_all _
  have hread_off : mem0.read64 (addr (ca.state +
      GetPendingBalanceToWithdrawForBuilder.builderPendingWithdrawalsOffset ca.preset)) =
      BitVec.ofNat 64 (GetPendingBalanceToWithdrawForBuilder.partOffset m ca) :=
    read64_eq_ofNat_u64At mem0 m hm_all _
  have _ := hfit_bi
  cases hp : ca.preset
  · rw [← hp]; exact cCallee_mainnet cBase m ca hfit_st hfit_w hfit_bi hfit_out hdisjOut mem0 hload hm_all hcanR_st hcanR_w hcanR_bi hcanW_out retPc s hrun hpc hmem hx0 hx1 hx2 hx30 hp
  · rw [← hp]; exact cCallee_minimal cBase m ca hfit_st hfit_w hfit_bi hfit_out hdisjOut mem0 hload hm_all hcanR_st hcanR_w hcanR_bi hcanW_out retPc s hrun hpc hmem hx0 hx1 hx2 hx30 hp


/-! ### Caller Helpers & Full-Function Execution (`eval_fn`) -/

private theorem u64At_eq_of_sameBytes {m1 m2 : CMemory} {base len off : Nat}
    (hsb : SameBytes m1 m2 base len) (hoff : off + 8 ≤ len) :
    u64At m2 (base + off) = u64At m1 (base + off) :=
  u64At_eq_of_agree fun j hj => by rw [Nat.add_assoc]; exact hsb (off + j) (by omega)

private theorem payment_u64_eq_of_sameBytes {m1 m2 : CMemory} {p : Preset} {st idx off : Nat}
    (hsb : SameBytes m1 m2 st (GetBuilderBidLimit.beaconStateMinBytes p))
    (hlim : idx < GetPendingBalanceToWithdrawForBuilder.paymentsCount p)
    (hoff : off + 8 ≤ GetPendingBalanceToWithdrawForBuilder.paymentMemBytes) :
    u64At m2 (st + GetPendingBalanceToWithdrawForBuilder.builderPendingPaymentsOffset p +
      GetPendingBalanceToWithdrawForBuilder.paymentMemBytes * idx + off) =
    u64At m1 (st + GetPendingBalanceToWithdrawForBuilder.builderPendingPaymentsOffset p +
      GetPendingBalanceToWithdrawForBuilder.paymentMemBytes * idx + off) := by
  rw [Nat.add_assoc, Nat.add_assoc]
  refine u64At_eq_of_sameBytes hsb ?_
  cases p <;>
    dsimp only [GetPendingBalanceToWithdrawForBuilder.paymentsCount,
      GetBuilderBidLimit.beaconStateMinBytes,
      GetPendingBalanceToWithdrawForBuilder.builderPendingPaymentsOffset,
      GetPendingBalanceToWithdrawForBuilder.paymentMemBytes,
      GetPendingBalanceToWithdrawForBuilder.beaconStateMinBytes,
      GetPendingBalanceToWithdrawForBuilder.builderPendingWithdrawalsCountOffset,
      GetPendingBalanceToWithdrawForBuilder.builderPendingWithdrawalsOffset] at hlim hoff ⊢ <;>
    omega

private theorem withdrawal_u64_eq_of_sameBytes {m1 m2 : CMemory} {base cnt idx off : Nat}
    (hsb : SameBytes m1 m2 base (GetBuilderBidLimit.withdrawalMemBytes * cnt))
    (hlim : idx < cnt) (hoff : off + 8 ≤ GetBuilderBidLimit.withdrawalMemBytes) :
    u64At m2 (base + GetBuilderBidLimit.withdrawalMemBytes * idx + off) =
    u64At m1 (base + GetBuilderBidLimit.withdrawalMemBytes * idx + off) := by
  rw [Nat.add_assoc]
  refine u64At_eq_of_sameBytes hsb ?_
  have hm : GetBuilderBidLimit.withdrawalMemBytes * idx + GetBuilderBidLimit.withdrawalMemBytes ≤
      GetBuilderBidLimit.withdrawalMemBytes * cnt := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hlim
  omega

private theorem bv64_sub48_slot_mem {sp : BitVec 64} (h48 : 48 ≤ sp.toNat)
    {d : Nat} (hd1 : 8 ≤ d) (hd2 : d ≤ 48) {j : Nat} (hj : j < 8) :
    sp.toNat - 48 ≤ ((sp - BitVec.ofNat 64 d) + BitVec.ofNat 64 j).toNat ∧
    ((sp - BitVec.ofNat 64 d) + BitVec.ofNat 64 j).toNat < sp.toNat := by
  have hsp := sp.isLt
  have hsub := bv64_sub_toNat sp d hd2 h48
  rw [BitVec.toNat_add, hsub, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega)]
  omega

private theorem read8_write64_not_stack (mem : Arm64.Memory) (sp0 : BitVec 64)
    (h48 : 48 ≤ sp0.toNat) {d : Nat} (hd1 : 8 ≤ d) (hd2 : d ≤ 48)
    (v p : BitVec 64) (hns : ¬(sp0.toNat - 48 ≤ p.toNat ∧ p.toNat < sp0.toNat)) :
    (mem.write64 (sp0 - BitVec.ofNat 64 d) v).read8 p = mem.read8 p := by
  have hne : ∀ j < 8, p ≠ (sp0 - BitVec.ofNat 64 d) + BitVec.ofNat 64 j := by
    intro j hj heq
    apply hns
    rw [heq]
    exact bv64_sub48_slot_mem h48 hd1 hd2 hj
  simp only [Arm64.Memory.write64]
  rw [read8_write8_ne _ _ (hne 7 (by omega)), read8_write8_ne _ _ (hne 6 (by omega)),
      read8_write8_ne _ _ (hne 5 (by omega)), read8_write8_ne _ _ (hne 4 (by omega)),
      read8_write8_ne _ _ (hne 3 (by omega)), read8_write8_ne _ _ (hne 2 (by omega)),
      read8_write8_ne _ _ (hne 1 (by omega)), read8_write8_ne _ _ (by simpa using hne 0 (by omega))]

private theorem cLoop1Steps_le (m : CMemory) (ca : CArgs) :
    ∀ acc idx rem, cLoop1Steps m ca acc idx rem ≤ 1 + 10 * rem
  | _, _, 0 => by simp [cLoop1Steps]
  | acc, idx, rem + 1 => by
    dsimp only [cLoop1Steps]
    by_cases hm : GetPendingBalanceToWithdrawForBuilder.withdrawalBuilderIndex m ca idx =
        GetPendingBalanceToWithdrawForBuilder.builderIndexVal m ca
    · simp only [hm, ↓reduceIte]
      by_cases hov : acc + GetPendingBalanceToWithdrawForBuilder.withdrawalAmount m ca idx < 2 ^ 64
      · simp only [hov, ↓reduceIte]
        have ih := cLoop1Steps_le m ca (acc + GetPendingBalanceToWithdrawForBuilder.withdrawalAmount m ca idx) (idx + 1) rem
        omega
      · simp only [hov, ↓reduceIte]; omega
    · simp only [hm, ↓reduceIte]
      have ih := cLoop1Steps_le m ca acc (idx + 1) rem
      omega

private theorem cLoop2Steps_le (m : CMemory) (ca : CArgs) :
    ∀ acc idx rem', cLoop2Steps m ca acc idx rem' ≤ 9 * (rem' + 1)
  | acc, idx, 0 => by
    dsimp only [cLoop2Steps]
    by_cases hm : GetPendingBalanceToWithdrawForBuilder.paymentBuilderIndex m ca idx =
        GetPendingBalanceToWithdrawForBuilder.builderIndexVal m ca
    · simp only [hm, ↓reduceIte]
      by_cases hov : acc + GetPendingBalanceToWithdrawForBuilder.paymentAmount m ca idx < 2 ^ 64 <;> simp [hov]
    · simp [hm]
  | acc, idx, rem' + 1 => by
    dsimp only [cLoop2Steps]
    by_cases hm : GetPendingBalanceToWithdrawForBuilder.paymentBuilderIndex m ca idx =
        GetPendingBalanceToWithdrawForBuilder.builderIndexVal m ca
    · simp only [hm, ↓reduceIte]
      by_cases hov : acc + GetPendingBalanceToWithdrawForBuilder.paymentAmount m ca idx < 2 ^ 64
      · simp only [hov, ↓reduceIte]
        have ih := cLoop2Steps_le m ca (acc + GetPendingBalanceToWithdrawForBuilder.paymentAmount m ca idx) (idx + 1) rem'
        omega
      · simp only [hov, ↓reduceIte]; omega
    · simp only [hm, ↓reduceIte]
      have ih := cLoop2Steps_le m ca acc (idx + 1) rem'
      omega

private theorem cExpectedSteps_le_callee (m0 m : CMemory) (ca : CArgs) (a : Args)
    (hp : ca.preset = a.preset) (hst : ca.state = a.state)
    (hagree_fixed : SameBytes m0 m a.state (GetBuilderBidLimit.beaconStateMinBytes a.preset)) :
    cExpectedSteps m ca ≤
      Lantern.Proofs.ARM64.lantern_get_pending_balance_to_withdraw_for_builder.stepBound m0 (toPendingArgs a 0 0) := by
  have hcnt : GetPendingBalanceToWithdrawForBuilder.partCount m ca =
      GetPendingBalanceToWithdrawForBuilder.partCount m0 (toPendingArgs a 0 0) := by
    unfold GetPendingBalanceToWithdrawForBuilder.partCount
    dsimp only [toPendingArgs]; rw [hp, hst]
    exact u64At_eq_of_sameBytes hagree_fixed (cState_cnt_fits a.preset)
  unfold cExpectedSteps Lantern.Proofs.ARM64.lantern_get_pending_balance_to_withdraw_for_builder.stepBound
  rw [hp, hcnt]
  dsimp only [toPendingArgs]
  have h1 := cLoop1Steps_le m ca 0 0 (GetPendingBalanceToWithdrawForBuilder.partCount m0 (toPendingArgs a 0 0))
  dsimp only [toPendingArgs] at h1
  cases hpr : a.preset
  · rw [hpr] at h1
    dsimp only [cProSteps, cMidSteps, GetPendingBalanceToWithdrawForBuilder.paymentsCount]
    have h2 : ∀ acc1, cLoop2Steps m ca acc1 0 63 ≤ 9 * 64 := fun acc1 =>
      Nat.le_trans (cLoop2Steps_le m ca acc1 0 63) (by decide)
    cases GetPendingBalanceToWithdrawForBuilder.withdrawalsLoopOutcome m ca 0 0
        (GetPendingBalanceToWithdrawForBuilder.partCount m0
          { preset := .mainnet, state := a.state, builderIndex := 0, out := 0 }) with
    | none => dsimp only; omega
    | some acc1 =>
      have h2' := h2 acc1
      cases hpo : GetPendingBalanceToWithdrawForBuilder.paymentsLoopOutcome m ca acc1 0 64 <;>
        (simp only [hpo, Nat.reduceSub]; omega)
  · rw [hpr] at h1
    dsimp only [cProSteps, cMidSteps, GetPendingBalanceToWithdrawForBuilder.paymentsCount]
    have h2 : ∀ acc1, cLoop2Steps m ca acc1 0 15 ≤ 9 * 16 := fun acc1 =>
      Nat.le_trans (cLoop2Steps_le m ca acc1 0 15) (by decide)
    cases GetPendingBalanceToWithdrawForBuilder.withdrawalsLoopOutcome m ca 0 0
        (GetPendingBalanceToWithdrawForBuilder.partCount m0
          { preset := .minimal, state := a.state, builderIndex := 0, out := 0 }) with
    | none => dsimp only; omega
    | some acc1 =>
      have h2' := h2 acc1
      cases hpo : GetPendingBalanceToWithdrawForBuilder.paymentsLoopOutcome m ca acc1 0 16 <;>
        (simp only [hpo, Nat.reduceSub]; omega)

private theorem cLoop1Accesses_within (m0 m : CMemory) (ca : CArgs) (a : Args)
    (hp : ca.preset = a.preset) (hst : ca.state = a.state)
    (hagree_fixed : SameBytes m0 m a.state (GetBuilderBidLimit.beaconStateMinBytes a.preset))
    (hent : GetBuilderBidLimit.entry m0 a) :
    ∀ acc idx rem (_hlim : idx + rem ≤ GetBuilderBidLimit.withdrawalsCount m0 a)
      da, da ∈ cLoop1Accesses m ca acc idx rem →
        da.write = false ∧ da.bytes = 8 ∧
        ∀ j < 8, spec.readable m0 a (da.address + BitVec.ofNat 64 j)
  | _, _, 0, _, _, hmem => by simp [cLoop1Accesses] at hmem
  | acc, idx, rem + 1, hlim, da, hmem => by
    have hoff_eq : GetPendingBalanceToWithdrawForBuilder.partOffset m ca =
        GetBuilderBidLimit.withdrawalsPartOffset m0 a := by
      unfold GetPendingBalanceToWithdrawForBuilder.partOffset GetBuilderBidLimit.withdrawalsPartOffset
      rw [hp, hst]
      exact u64At_eq_of_sameBytes hagree_fixed (cState_off_fits a.preset)
    have hwa_eq : GetPendingBalanceToWithdrawForBuilder.withdrawalAddr m ca idx =
        GetBuilderBidLimit.withdrawalAddr m0 a idx := by
      unfold GetPendingBalanceToWithdrawForBuilder.withdrawalAddr GetBuilderBidLimit.withdrawalAddr
      rw [hst, hoff_eq]
    have hfit_w : Fits (a.state + GetBuilderBidLimit.withdrawalsPartOffset m0 a)
        (GetBuilderBidLimit.withdrawalMemBytes * GetBuilderBidLimit.withdrawalsCount m0 a) := hent.2.2.2.2.1
    have hw_in : ∀ (off : Nat), off + 8 ≤ GetBuilderBidLimit.withdrawalMemBytes → ∀ j < 8,
        spec.readable m0 a
          (addr (GetPendingBalanceToWithdrawForBuilder.withdrawalAddr m ca idx + off) + BitVec.ofNat 64 j) := by
      intro off hoff j hj
      rw [hwa_eq]
      exact Or.inr (Or.inl (by
        unfold GetBuilderBidLimit.withdrawalAddr
        rw [Nat.add_assoc]
        apply addr_within_sub hfit_w
        · have hm : GetBuilderBidLimit.withdrawalMemBytes * idx + GetBuilderBidLimit.withdrawalMemBytes ≤
              GetBuilderBidLimit.withdrawalMemBytes * GetBuilderBidLimit.withdrawalsCount m0 a := by
            rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
          omega
        · exact hj))
    have hidx_ok : ∀ j < 8, spec.readable m0 a
        (addr (GetPendingBalanceToWithdrawForBuilder.withdrawalAddr m ca idx +
          GetPendingBalanceToWithdrawForBuilder.withdrawalBuilderIndexOffset) + BitVec.ofNat 64 j) :=
      hw_in _ (by decide)
    have hamt_ok : ∀ j < 8, spec.readable m0 a
        (addr (GetPendingBalanceToWithdrawForBuilder.withdrawalAddr m ca idx +
          GetPendingBalanceToWithdrawForBuilder.withdrawalAmountOffset) + BitVec.ofNat 64 j) :=
      hw_in _ (by decide)
    dsimp only [cLoop1Accesses] at hmem
    by_cases hm : GetPendingBalanceToWithdrawForBuilder.withdrawalBuilderIndex m ca idx =
        GetPendingBalanceToWithdrawForBuilder.builderIndexVal m ca
    · simp only [hm, ↓reduceIte] at hmem
      by_cases hov : acc + GetPendingBalanceToWithdrawForBuilder.withdrawalAmount m ca idx < 2 ^ 64
      · simp only [hov, ↓reduceIte] at hmem
        rcases List.mem_cons.mp hmem with rfl | hmem
        · exact ⟨rfl, rfl, hidx_ok⟩
        · rcases List.mem_cons.mp hmem with rfl | hmem
          · exact ⟨rfl, rfl, hamt_ok⟩
          · exact cLoop1Accesses_within m0 m ca a hp hst hagree_fixed hent _ (idx + 1) rem (by omega) da hmem
      · simp only [hov, ↓reduceIte] at hmem
        rcases List.mem_cons.mp hmem with rfl | hmem
        · exact ⟨rfl, rfl, hidx_ok⟩
        · rcases List.mem_cons.mp hmem with rfl | hmem
          · exact ⟨rfl, rfl, hamt_ok⟩
          · simp at hmem
    · simp only [hm, ↓reduceIte] at hmem
      rcases List.mem_cons.mp hmem with rfl | hmem
      · exact ⟨rfl, rfl, hidx_ok⟩
      · exact cLoop1Accesses_within m0 m ca a hp hst hagree_fixed hent acc (idx + 1) rem (by omega) da hmem

private theorem cLoop2Accesses_within (m0 m : CMemory) (ca : CArgs) (a : Args)
    (hp : ca.preset = a.preset) (hst : ca.state = a.state) (hent : GetBuilderBidLimit.entry m0 a) :
    ∀ acc idx rem' (_hlim : idx + rem' < GetPendingBalanceToWithdrawForBuilder.paymentsCount a.preset)
      da, da ∈ cLoop2Accesses m ca acc idx rem' →
        da.write = false ∧ da.bytes = 8 ∧
        ∀ j < 8, spec.readable m0 a (da.address + BitVec.ofNat 64 j)
  | _, idx, 0, hlim, da, hmem => by
    have hpa : GetPendingBalanceToWithdrawForBuilder.paymentAddr ca idx =
        GetBuilderBidLimit.paymentAddr a idx := by
      unfold GetPendingBalanceToWithdrawForBuilder.paymentAddr GetBuilderBidLimit.paymentAddr
      rw [hp, hst]
    have hfit_st : Fits a.state (GetBuilderBidLimit.beaconStateMinBytes a.preset) := hent.2.1
    have hp_in : ∀ off, off + 8 ≤ GetPendingBalanceToWithdrawForBuilder.paymentMemBytes → ∀ j < 8,
        spec.readable m0 a (addr (GetPendingBalanceToWithdrawForBuilder.paymentAddr ca idx + off) + BitVec.ofNat 64 j) := by
      intro off hoff j hj
      rw [hpa]
      exact Or.inl (by
        unfold GetBuilderBidLimit.paymentAddr
        rw [Nat.add_assoc, Nat.add_assoc]
        apply addr_within_sub hfit_st _ hj
        cases hpr : a.preset <;>
          (try rw [hpr] at hlim) <;>
          (try rw [hpr]) <;>
          dsimp only [GetPendingBalanceToWithdrawForBuilder.paymentsCount,
            GetBuilderBidLimit.beaconStateMinBytes,
            GetBuilderBidLimit.builderPendingPaymentsOffset,
            GetPendingBalanceToWithdrawForBuilder.builderPendingPaymentsOffset,
            GetBuilderBidLimit.paymentMemBytes,
            GetPendingBalanceToWithdrawForBuilder.paymentMemBytes,
            GetPendingBalanceToWithdrawForBuilder.beaconStateMinBytes,
            GetPendingBalanceToWithdrawForBuilder.builderPendingWithdrawalsCountOffset,
            GetPendingBalanceToWithdrawForBuilder.builderPendingWithdrawalsOffset] at hlim hoff ⊢ <;>
          omega)
    dsimp only [cLoop2Accesses] at hmem
    by_cases hm : GetPendingBalanceToWithdrawForBuilder.paymentBuilderIndex m ca idx =
        GetPendingBalanceToWithdrawForBuilder.builderIndexVal m ca
    · simp only [hm, ↓reduceIte] at hmem
      rcases List.mem_cons.mp hmem with rfl | hmem
      · exact ⟨rfl, rfl, hp_in _ (by decide)⟩
      · rcases List.mem_cons.mp hmem with rfl | hmem
        · exact ⟨rfl, rfl, hp_in _ (by decide)⟩
        · simp at hmem
    · simp only [hm, ↓reduceIte] at hmem
      rcases List.mem_cons.mp hmem with rfl | hmem
      · exact ⟨rfl, rfl, hp_in _ (by decide)⟩
      · simp at hmem
  | acc, idx, rem' + 1, hlim, da, hmem => by
    have hpa : GetPendingBalanceToWithdrawForBuilder.paymentAddr ca idx =
        GetBuilderBidLimit.paymentAddr a idx := by
      unfold GetPendingBalanceToWithdrawForBuilder.paymentAddr GetBuilderBidLimit.paymentAddr
      rw [hp, hst]
    have hfit_st : Fits a.state (GetBuilderBidLimit.beaconStateMinBytes a.preset) := hent.2.1
    have hp_in : ∀ off, off + 8 ≤ GetPendingBalanceToWithdrawForBuilder.paymentMemBytes → ∀ j < 8,
        spec.readable m0 a (addr (GetPendingBalanceToWithdrawForBuilder.paymentAddr ca idx + off) + BitVec.ofNat 64 j) := by
      intro off hoff j hj
      rw [hpa]
      exact Or.inl (by
        unfold GetBuilderBidLimit.paymentAddr
        rw [Nat.add_assoc, Nat.add_assoc]
        apply addr_within_sub hfit_st _ hj
        cases hpr : a.preset <;>
          (try rw [hpr] at hlim) <;>
          (try rw [hpr]) <;>
          dsimp only [GetPendingBalanceToWithdrawForBuilder.paymentsCount,
            GetBuilderBidLimit.beaconStateMinBytes,
            GetBuilderBidLimit.builderPendingPaymentsOffset,
            GetPendingBalanceToWithdrawForBuilder.builderPendingPaymentsOffset,
            GetBuilderBidLimit.paymentMemBytes,
            GetPendingBalanceToWithdrawForBuilder.paymentMemBytes,
            GetPendingBalanceToWithdrawForBuilder.beaconStateMinBytes,
            GetPendingBalanceToWithdrawForBuilder.builderPendingWithdrawalsCountOffset,
            GetPendingBalanceToWithdrawForBuilder.builderPendingWithdrawalsOffset] at hlim hoff ⊢ <;>
          omega)
    dsimp only [cLoop2Accesses] at hmem
    by_cases hm : GetPendingBalanceToWithdrawForBuilder.paymentBuilderIndex m ca idx =
        GetPendingBalanceToWithdrawForBuilder.builderIndexVal m ca
    · simp only [hm, ↓reduceIte] at hmem
      by_cases hov : acc + GetPendingBalanceToWithdrawForBuilder.paymentAmount m ca idx < 2 ^ 64
      · simp only [hov, ↓reduceIte] at hmem
        rcases List.mem_cons.mp hmem with rfl | hmem
        · exact ⟨rfl, rfl, hp_in _ (by decide)⟩
        · rcases List.mem_cons.mp hmem with rfl | hmem
          · exact ⟨rfl, rfl, hp_in _ (by decide)⟩
          · exact cLoop2Accesses_within m0 m ca a hp hst hent _ (idx + 1) rem' (by omega) da hmem
      · simp only [hov, ↓reduceIte] at hmem
        rcases List.mem_cons.mp hmem with rfl | hmem
        · exact ⟨rfl, rfl, hp_in _ (by decide)⟩
        · rcases List.mem_cons.mp hmem with rfl | hmem
          · exact ⟨rfl, rfl, hp_in _ (by decide)⟩
          · simp at hmem
    · simp only [hm, ↓reduceIte] at hmem
      rcases List.mem_cons.mp hmem with rfl | hmem
      · exact ⟨rfl, rfl, hp_in _ (by decide)⟩
      · exact cLoop2Accesses_within m0 m ca a hp hst hent acc (idx + 1) rem' (by omega) da hmem

private def refLoop1Accesses (m : CMemory) (a : Args) : Nat → Nat → Nat → List DataAccess
  | _, _, 0 => []
  | acc, idx, rem + 1 =>
    let rdIdx : DataAccess :=
      ⟨false, addr (GetBuilderBidLimit.withdrawalAddr m a idx +
        GetPendingBalanceToWithdrawForBuilder.withdrawalBuilderIndexOffset), 8⟩
    if GetBuilderBidLimit.withdrawalBuilderIndex m a idx = a.builderIndex then
      let rdAmt : DataAccess :=
        ⟨false, addr (GetBuilderBidLimit.withdrawalAddr m a idx +
          GetPendingBalanceToWithdrawForBuilder.withdrawalAmountOffset), 8⟩
      if acc + GetBuilderBidLimit.withdrawalAmount m a idx < 2 ^ 64 then
        rdIdx :: rdAmt :: refLoop1Accesses m a (acc + GetBuilderBidLimit.withdrawalAmount m a idx) (idx + 1) rem
      else
        [rdIdx, rdAmt]
    else
      rdIdx :: refLoop1Accesses m a acc (idx + 1) rem

private def refLoop2Accesses (m : CMemory) (a : Args) : Nat → Nat → Nat → List DataAccess
  | _, idx, 0 =>
    let rdIdx : DataAccess :=
      ⟨false, addr (GetBuilderBidLimit.paymentAddr a idx +
        GetPendingBalanceToWithdrawForBuilder.paymentBuilderIndexOffset), 8⟩
    if GetBuilderBidLimit.paymentBuilderIndex m a idx = a.builderIndex then
      [rdIdx, ⟨false, addr (GetBuilderBidLimit.paymentAddr a idx +
        GetPendingBalanceToWithdrawForBuilder.paymentAmountOffset), 8⟩]
    else
      [rdIdx]
  | acc, idx, rem' + 1 =>
    let rdIdx : DataAccess :=
      ⟨false, addr (GetBuilderBidLimit.paymentAddr a idx +
        GetPendingBalanceToWithdrawForBuilder.paymentBuilderIndexOffset), 8⟩
    if GetBuilderBidLimit.paymentBuilderIndex m a idx = a.builderIndex then
      let rdAmt : DataAccess :=
        ⟨false, addr (GetBuilderBidLimit.paymentAddr a idx +
          GetPendingBalanceToWithdrawForBuilder.paymentAmountOffset), 8⟩
      if acc + GetBuilderBidLimit.paymentAmount m a idx < 2 ^ 64 then
        rdIdx :: rdAmt :: refLoop2Accesses m a (acc + GetBuilderBidLimit.paymentAmount m a idx) (idx + 1) rem'
      else
        [rdIdx, rdAmt]
    else
      rdIdx :: refLoop2Accesses m a acc (idx + 1) rem'

private def refWithdrawalsOutcome (m : CMemory) (a : Args) : Nat → Nat → Nat → Option Nat
  | acc, _, 0 => some acc
  | acc, idx, rem + 1 =>
    if GetBuilderBidLimit.withdrawalBuilderIndex m a idx = a.builderIndex then
      if acc + GetBuilderBidLimit.withdrawalAmount m a idx < 2 ^ 64 then
        refWithdrawalsOutcome m a (acc + GetBuilderBidLimit.withdrawalAmount m a idx) (idx + 1) rem
      else none
    else refWithdrawalsOutcome m a acc (idx + 1) rem

private def refPaymentsOutcome (m : CMemory) (a : Args) : Nat → Nat → Nat → Option Nat
  | acc, _, 0 => some acc
  | acc, idx, rem + 1 =>
    if GetBuilderBidLimit.paymentBuilderIndex m a idx = a.builderIndex then
      if acc + GetBuilderBidLimit.paymentAmount m a idx < 2 ^ 64 then
        refPaymentsOutcome m a (acc + GetBuilderBidLimit.paymentAmount m a idx) (idx + 1) rem
      else none
    else refPaymentsOutcome m a acc (idx + 1) rem

private def refLoop1Steps (m : CMemory) (a : Args) : Nat → Nat → Nat → Nat
  | _, _, 0 => 1
  | acc, idx, rem + 1 =>
    if GetBuilderBidLimit.withdrawalBuilderIndex m a idx = a.builderIndex then
      if acc + GetBuilderBidLimit.withdrawalAmount m a idx < 2 ^ 64 then
        10 + refLoop1Steps m a (acc + GetBuilderBidLimit.withdrawalAmount m a idx) (idx + 1) rem
      else 7
    else
      7 + refLoop1Steps m a acc (idx + 1) rem

private def refLoop2Steps (m : CMemory) (a : Args) : Nat → Nat → Nat → Nat
  | acc, idx, 0 =>
    if GetBuilderBidLimit.paymentBuilderIndex m a idx = a.builderIndex then
      if acc + GetBuilderBidLimit.paymentAmount m a idx < 2 ^ 64 then 9 else 6
    else 6
  | acc, idx, rem' + 1 =>
    if GetBuilderBidLimit.paymentBuilderIndex m a idx = a.builderIndex then
      if acc + GetBuilderBidLimit.paymentAmount m a idx < 2 ^ 64 then
        9 + refLoop2Steps m a (acc + GetBuilderBidLimit.paymentAmount m a idx) (idx + 1) rem'
      else 6
    else
      6 + refLoop2Steps m a acc (idx + 1) rem'

private def refNonStackAccesses (m : CMemory) (a : Args) : List DataAccess :=
  [⟨false, addr (a.state + GetPendingBalanceToWithdrawForBuilder.builderPendingWithdrawalsOffset a.preset), 8⟩,
   ⟨false, addr (a.state + GetPendingBalanceToWithdrawForBuilder.builderPendingWithdrawalsCountOffset a.preset), 8⟩] ++
    refLoop1Accesses m a 0 0 (GetBuilderBidLimit.withdrawalsCount m a) ++
    (match refWithdrawalsOutcome m a 0 0 (GetBuilderBidLimit.withdrawalsCount m a) with
    | none => []
    | some acc1 => refLoop2Accesses m a acc1 0 (GetPendingBalanceToWithdrawForBuilder.paymentsCount a.preset - 1)) ++
    (match GetBuilderBidLimit.pendingOutcome m a with
    | none => []
    | some _ =>
      [⟨false, addr (a.state + GetBuilderBidLimit.buildersOffset a.preset), 8⟩,
       ⟨false, addr (a.state + GetBuilderBidLimit.buildersCountOffset a.preset), 8⟩,
       ⟨false, addr (GetBuilderBidLimit.builderAddr m a a.builderIndex + GetBuilderBidLimit.builderBalanceOffset), 8⟩])

private def refExpectedSteps (m : CMemory) (a : Args) : Nat :=
  let cSteps :=
    cProSteps a.preset +
      refLoop1Steps m a 0 0 (GetBuilderBidLimit.withdrawalsCount m a) +
      match refWithdrawalsOutcome m a 0 0 (GetBuilderBidLimit.withdrawalsCount m a) with
      | none => 2
      | some acc1 =>
        cMidSteps a.preset +
          refLoop2Steps m a acc1 0 (GetPendingBalanceToWithdrawForBuilder.paymentsCount a.preset - 1) +
          match refPaymentsOutcome m a acc1 0 (GetPendingBalanceToWithdrawForBuilder.paymentsCount a.preset) with
          | some _ => 3
          | none => 2
  match GetBuilderBidLimit.pendingOutcome m a with
  | none => 12 + cSteps
  | some _ => (match a.preset with | .mainnet => 33 | .minimal => 29) + cSteps

private theorem cLoop1Accesses_eq_ref (m0 m : CMemory) (ca : CArgs) (a : Args)
    (hp : ca.preset = a.preset) (hst : ca.state = a.state)
    (hbi : GetPendingBalanceToWithdrawForBuilder.builderIndexVal m ca = a.builderIndex)
    (hagree_fixed : SameBytes m0 m a.state (GetBuilderBidLimit.beaconStateMinBytes a.preset))
    (hagree_w : SameBytes m0 m (a.state + GetBuilderBidLimit.withdrawalsPartOffset m0 a)
      (GetBuilderBidLimit.withdrawalMemBytes * GetBuilderBidLimit.withdrawalsCount m0 a)) :
    ∀ acc idx rem (_hlim : idx + rem ≤ GetBuilderBidLimit.withdrawalsCount m0 a),
      cLoop1Accesses m ca acc idx rem = refLoop1Accesses m0 a acc idx rem
  | _, _, 0, _ => rfl
  | acc, idx, rem + 1, hlim => by
    have hoff_eq : GetPendingBalanceToWithdrawForBuilder.partOffset m ca =
        GetBuilderBidLimit.withdrawalsPartOffset m0 a := by
      unfold GetPendingBalanceToWithdrawForBuilder.partOffset GetBuilderBidLimit.withdrawalsPartOffset
      rw [hp, hst]
      exact u64At_eq_of_sameBytes hagree_fixed (cState_off_fits a.preset)
    have hwa : GetPendingBalanceToWithdrawForBuilder.withdrawalAddr m ca idx =
        GetBuilderBidLimit.withdrawalAddr m0 a idx := by
      unfold GetPendingBalanceToWithdrawForBuilder.withdrawalAddr GetBuilderBidLimit.withdrawalAddr
      rw [hst, hoff_eq]
    have hw_ag : ∀ off, off + 8 ≤ GetBuilderBidLimit.withdrawalMemBytes →
        u64At m (GetPendingBalanceToWithdrawForBuilder.withdrawalAddr m ca idx + off) =
        u64At m0 (GetBuilderBidLimit.withdrawalAddr m0 a idx + off) := by
      intro off hoff
      rw [hwa]; unfold GetBuilderBidLimit.withdrawalAddr
      exact withdrawal_u64_eq_of_sameBytes hagree_w (by omega) hoff
    have hwbi : GetPendingBalanceToWithdrawForBuilder.withdrawalBuilderIndex m ca idx =
        GetBuilderBidLimit.withdrawalBuilderIndex m0 a idx := hw_ag GetPendingBalanceToWithdrawForBuilder.withdrawalBuilderIndexOffset (by decide)
    have hwamt : GetPendingBalanceToWithdrawForBuilder.withdrawalAmount m ca idx =
        GetBuilderBidLimit.withdrawalAmount m0 a idx := hw_ag GetPendingBalanceToWithdrawForBuilder.withdrawalAmountOffset (by decide)
    dsimp only [cLoop1Accesses, refLoop1Accesses]
    rw [hwa, hwbi, hwamt, hbi]
    by_cases hm : GetBuilderBidLimit.withdrawalBuilderIndex m0 a idx = a.builderIndex
    · simp only [hm, ↓reduceIte]
      by_cases hov : acc + GetBuilderBidLimit.withdrawalAmount m0 a idx < 2 ^ 64
      · simp only [hov, ↓reduceIte]
        rw [cLoop1Accesses_eq_ref m0 m ca a hp hst hbi hagree_fixed hagree_w _ (idx + 1) rem (by omega)]
      · simp [hov]
    · simp only [hm, ↓reduceIte]
      rw [cLoop1Accesses_eq_ref m0 m ca a hp hst hbi hagree_fixed hagree_w acc (idx + 1) rem (by omega)]

private theorem cLoop2Accesses_eq_ref (m0 m : CMemory) (ca : CArgs) (a : Args)
    (hp : ca.preset = a.preset) (hst : ca.state = a.state)
    (hbi : GetPendingBalanceToWithdrawForBuilder.builderIndexVal m ca = a.builderIndex)
    (hagree_fixed : SameBytes m0 m a.state (GetBuilderBidLimit.beaconStateMinBytes a.preset)) :
    ∀ acc idx rem' (_hlim : idx + rem' < GetPendingBalanceToWithdrawForBuilder.paymentsCount a.preset),
      cLoop2Accesses m ca acc idx rem' = refLoop2Accesses m0 a acc idx rem'
  | _, idx, 0, hlim => by
    have hpa : GetPendingBalanceToWithdrawForBuilder.paymentAddr ca idx =
        GetBuilderBidLimit.paymentAddr a idx := by
      unfold GetPendingBalanceToWithdrawForBuilder.paymentAddr GetBuilderBidLimit.paymentAddr
      rw [hp, hst]
    have hp_ag : ∀ off, off + 8 ≤ GetPendingBalanceToWithdrawForBuilder.paymentMemBytes →
        u64At m (GetPendingBalanceToWithdrawForBuilder.paymentAddr ca idx + off) =
        u64At m0 (GetBuilderBidLimit.paymentAddr a idx + off) := by
      intro off hoff
      rw [hpa]; unfold GetBuilderBidLimit.paymentAddr
      exact payment_u64_eq_of_sameBytes hagree_fixed (by omega) hoff
    have hpbi : GetPendingBalanceToWithdrawForBuilder.paymentBuilderIndex m ca idx =
        GetBuilderBidLimit.paymentBuilderIndex m0 a idx :=
      hp_ag GetPendingBalanceToWithdrawForBuilder.paymentBuilderIndexOffset (by decide)
    dsimp only [cLoop2Accesses, refLoop2Accesses]
    rw [hpbi, hbi, hpa]
  | acc, idx, rem' + 1, hlim => by
    have hpa : GetPendingBalanceToWithdrawForBuilder.paymentAddr ca idx =
        GetBuilderBidLimit.paymentAddr a idx := by
      unfold GetPendingBalanceToWithdrawForBuilder.paymentAddr GetBuilderBidLimit.paymentAddr
      rw [hp, hst]
    have hp_ag : ∀ off, off + 8 ≤ GetPendingBalanceToWithdrawForBuilder.paymentMemBytes →
        u64At m (GetPendingBalanceToWithdrawForBuilder.paymentAddr ca idx + off) =
        u64At m0 (GetBuilderBidLimit.paymentAddr a idx + off) := by
      intro off hoff
      rw [hpa]; unfold GetBuilderBidLimit.paymentAddr
      exact payment_u64_eq_of_sameBytes hagree_fixed (by omega) hoff
    have hpbi : GetPendingBalanceToWithdrawForBuilder.paymentBuilderIndex m ca idx =
        GetBuilderBidLimit.paymentBuilderIndex m0 a idx := hp_ag GetPendingBalanceToWithdrawForBuilder.paymentBuilderIndexOffset (by decide)
    have hpamt : GetPendingBalanceToWithdrawForBuilder.paymentAmount m ca idx =
        GetBuilderBidLimit.paymentAmount m0 a idx := hp_ag GetPendingBalanceToWithdrawForBuilder.paymentAmountOffset (by decide)
    dsimp only [cLoop2Accesses, refLoop2Accesses]
    rw [hpbi, hpamt, hbi, hpa]
    by_cases hm : GetBuilderBidLimit.paymentBuilderIndex m0 a idx = a.builderIndex
    · simp only [hm, ↓reduceIte]
      by_cases hov : acc + GetBuilderBidLimit.paymentAmount m0 a idx < 2 ^ 64
      · simp only [hov, ↓reduceIte]
        rw [cLoop2Accesses_eq_ref m0 m ca a hp hst hbi hagree_fixed _ (idx + 1) rem' (by omega)]
      · simp [hov]
    · simp only [hm, ↓reduceIte]
      rw [cLoop2Accesses_eq_ref m0 m ca a hp hst hbi hagree_fixed acc (idx + 1) rem' (by omega)]

private theorem cLoop1Steps_eq_ref (m0 m : CMemory) (ca : CArgs) (a : Args)
    (hp : ca.preset = a.preset) (hst : ca.state = a.state)
    (hbi : GetPendingBalanceToWithdrawForBuilder.builderIndexVal m ca = a.builderIndex)
    (hagree_fixed : SameBytes m0 m a.state (GetBuilderBidLimit.beaconStateMinBytes a.preset))
    (hagree_w : SameBytes m0 m (a.state + GetBuilderBidLimit.withdrawalsPartOffset m0 a)
      (GetBuilderBidLimit.withdrawalMemBytes * GetBuilderBidLimit.withdrawalsCount m0 a)) :
    ∀ acc idx rem (_hlim : idx + rem ≤ GetBuilderBidLimit.withdrawalsCount m0 a),
      cLoop1Steps m ca acc idx rem = refLoop1Steps m0 a acc idx rem ∧
      GetPendingBalanceToWithdrawForBuilder.withdrawalsLoopOutcome m ca acc idx rem =
        refWithdrawalsOutcome m0 a acc idx rem
  | _, _, 0, _ => ⟨rfl, rfl⟩
  | acc, idx, rem + 1, hlim => by
    have hoff_eq : GetPendingBalanceToWithdrawForBuilder.partOffset m ca =
        GetBuilderBidLimit.withdrawalsPartOffset m0 a := by
      unfold GetPendingBalanceToWithdrawForBuilder.partOffset GetBuilderBidLimit.withdrawalsPartOffset
      rw [hp, hst]
      exact u64At_eq_of_sameBytes hagree_fixed (cState_off_fits a.preset)
    have hwa : GetPendingBalanceToWithdrawForBuilder.withdrawalAddr m ca idx =
        GetBuilderBidLimit.withdrawalAddr m0 a idx := by
      unfold GetPendingBalanceToWithdrawForBuilder.withdrawalAddr GetBuilderBidLimit.withdrawalAddr
      rw [hst, hoff_eq]
    have hw_ag : ∀ off, off + 8 ≤ GetBuilderBidLimit.withdrawalMemBytes →
        u64At m (GetPendingBalanceToWithdrawForBuilder.withdrawalAddr m ca idx + off) =
        u64At m0 (GetBuilderBidLimit.withdrawalAddr m0 a idx + off) := by
      intro off hoff
      rw [hwa]; unfold GetBuilderBidLimit.withdrawalAddr
      exact withdrawal_u64_eq_of_sameBytes hagree_w (by omega) hoff
    have hwbi : GetPendingBalanceToWithdrawForBuilder.withdrawalBuilderIndex m ca idx =
        GetBuilderBidLimit.withdrawalBuilderIndex m0 a idx := hw_ag GetPendingBalanceToWithdrawForBuilder.withdrawalBuilderIndexOffset (by decide)
    have hwamt : GetPendingBalanceToWithdrawForBuilder.withdrawalAmount m ca idx =
        GetBuilderBidLimit.withdrawalAmount m0 a idx := hw_ag GetPendingBalanceToWithdrawForBuilder.withdrawalAmountOffset (by decide)
    dsimp only [cLoop1Steps, refLoop1Steps, GetPendingBalanceToWithdrawForBuilder.withdrawalsLoopOutcome,
      refWithdrawalsOutcome]
    rw [hwbi, hwamt, hbi]
    by_cases hm : GetBuilderBidLimit.withdrawalBuilderIndex m0 a idx = a.builderIndex
    · simp only [hm, ↓reduceIte]
      by_cases hov : acc + GetBuilderBidLimit.withdrawalAmount m0 a idx < 2 ^ 64
      · simp only [hov, ↓reduceIte]
        obtain ⟨ihS, ihO⟩ := cLoop1Steps_eq_ref m0 m ca a hp hst hbi hagree_fixed hagree_w
          (acc + GetBuilderBidLimit.withdrawalAmount m0 a idx) (idx + 1) rem (by omega)
        rw [ihS, ihO]; exact ⟨rfl, rfl⟩
      · simp [hov]
    · simp only [hm, ↓reduceIte]
      obtain ⟨ihS, ihO⟩ := cLoop1Steps_eq_ref m0 m ca a hp hst hbi hagree_fixed hagree_w
        acc (idx + 1) rem (by omega)
      rw [ihS, ihO]; exact ⟨rfl, rfl⟩

private theorem cLoop2Steps_eq_ref (m0 m : CMemory) (ca : CArgs) (a : Args)
    (hp : ca.preset = a.preset) (hst : ca.state = a.state)
    (hbi : GetPendingBalanceToWithdrawForBuilder.builderIndexVal m ca = a.builderIndex)
    (hagree_fixed : SameBytes m0 m a.state (GetBuilderBidLimit.beaconStateMinBytes a.preset)) :
    ∀ acc idx rem' (_hlim : idx + rem' < GetPendingBalanceToWithdrawForBuilder.paymentsCount a.preset),
      cLoop2Steps m ca acc idx rem' = refLoop2Steps m0 a acc idx rem' ∧
      GetPendingBalanceToWithdrawForBuilder.paymentsLoopOutcome m ca acc idx (rem' + 1) =
        refPaymentsOutcome m0 a acc idx (rem' + 1)
  | acc, idx, 0, hlim => by
    have hpa : GetPendingBalanceToWithdrawForBuilder.paymentAddr ca idx =
        GetBuilderBidLimit.paymentAddr a idx := by
      unfold GetPendingBalanceToWithdrawForBuilder.paymentAddr GetBuilderBidLimit.paymentAddr
      rw [hp, hst]
    have hp_ag : ∀ off, off + 8 ≤ GetPendingBalanceToWithdrawForBuilder.paymentMemBytes →
        u64At m (GetPendingBalanceToWithdrawForBuilder.paymentAddr ca idx + off) =
        u64At m0 (GetBuilderBidLimit.paymentAddr a idx + off) := by
      intro off hoff
      rw [hpa]; unfold GetBuilderBidLimit.paymentAddr
      exact payment_u64_eq_of_sameBytes hagree_fixed (by omega) hoff
    have hpbi : GetPendingBalanceToWithdrawForBuilder.paymentBuilderIndex m ca idx =
        GetBuilderBidLimit.paymentBuilderIndex m0 a idx := hp_ag GetPendingBalanceToWithdrawForBuilder.paymentBuilderIndexOffset (by decide)
    have hpamt : GetPendingBalanceToWithdrawForBuilder.paymentAmount m ca idx =
        GetBuilderBidLimit.paymentAmount m0 a idx := hp_ag GetPendingBalanceToWithdrawForBuilder.paymentAmountOffset (by decide)
    unfold cLoop2Steps refLoop2Steps GetPendingBalanceToWithdrawForBuilder.paymentsLoopOutcome
      refPaymentsOutcome
    rw [hpbi, hpamt, hbi]
    by_cases hm : GetBuilderBidLimit.paymentBuilderIndex m0 a idx = a.builderIndex
    · simp only [hm, ↓reduceIte]
      by_cases hov : acc + GetBuilderBidLimit.paymentAmount m0 a idx < 2 ^ 64 <;>
        simp [hov, GetPendingBalanceToWithdrawForBuilder.paymentsLoopOutcome, refPaymentsOutcome]
    · simp [hm, GetPendingBalanceToWithdrawForBuilder.paymentsLoopOutcome, refPaymentsOutcome]
  | acc, idx, rem' + 1, hlim => by
    have hpa : GetPendingBalanceToWithdrawForBuilder.paymentAddr ca idx =
        GetBuilderBidLimit.paymentAddr a idx := by
      unfold GetPendingBalanceToWithdrawForBuilder.paymentAddr GetBuilderBidLimit.paymentAddr
      rw [hp, hst]
    have hp_ag : ∀ off, off + 8 ≤ GetPendingBalanceToWithdrawForBuilder.paymentMemBytes →
        u64At m (GetPendingBalanceToWithdrawForBuilder.paymentAddr ca idx + off) =
        u64At m0 (GetBuilderBidLimit.paymentAddr a idx + off) := by
      intro off hoff
      rw [hpa]; unfold GetBuilderBidLimit.paymentAddr
      exact payment_u64_eq_of_sameBytes hagree_fixed (by omega) hoff
    have hpbi : GetPendingBalanceToWithdrawForBuilder.paymentBuilderIndex m ca idx =
        GetBuilderBidLimit.paymentBuilderIndex m0 a idx := hp_ag GetPendingBalanceToWithdrawForBuilder.paymentBuilderIndexOffset (by decide)
    have hpamt : GetPendingBalanceToWithdrawForBuilder.paymentAmount m ca idx =
        GetBuilderBidLimit.paymentAmount m0 a idx := hp_ag GetPendingBalanceToWithdrawForBuilder.paymentAmountOffset (by decide)
    unfold cLoop2Steps refLoop2Steps GetPendingBalanceToWithdrawForBuilder.paymentsLoopOutcome
      refPaymentsOutcome
    rw [hpbi, hpamt, hbi]
    by_cases hm : GetBuilderBidLimit.paymentBuilderIndex m0 a idx = a.builderIndex
    · simp only [hm, ↓reduceIte]
      by_cases hov : acc + GetBuilderBidLimit.paymentAmount m0 a idx < 2 ^ 64
      · simp only [hov, ↓reduceIte]
        obtain ⟨ihS, ihO⟩ := cLoop2Steps_eq_ref m0 m ca a hp hst hbi hagree_fixed
          (acc + GetBuilderBidLimit.paymentAmount m0 a idx) (idx + 1) rem' (by omega)
        rw [ihS, ihO]; exact ⟨rfl, rfl⟩
      · simp [hov]
    · simp only [hm, ↓reduceIte]
      obtain ⟨ihS, ihO⟩ := cLoop2Steps_eq_ref m0 m ca a hp hst hbi hagree_fixed
        acc (idx + 1) rem' (by omega)
      rw [ihS, ihO]; exact ⟨rfl, rfl⟩

private theorem refLoop1Accesses_congr (m1 m2 : CMemory) (a : Args)
    (inputs : GetBuilderBidLimit.ABI.PublicInputsAgree m1 m2 a) :
    ∀ acc idx rem (_hlim : idx + rem ≤ GetBuilderBidLimit.withdrawalsCount m1 a),
      refLoop1Accesses m1 a acc idx rem = refLoop1Accesses m2 a acc idx rem
  | _, _, 0, _ => rfl
  | acc, idx, rem + 1, hlim => by
    have hoff_eq : withdrawalsPartOffset m1 a = withdrawalsPartOffset m2 a := inputs.pending.offset
    have hwa : GetBuilderBidLimit.withdrawalAddr m1 a idx =
        GetBuilderBidLimit.withdrawalAddr m2 a idx := by
      unfold GetBuilderBidLimit.withdrawalAddr; rw [hoff_eq]
    have hwbi : withdrawalBuilderIndex m1 a idx = withdrawalBuilderIndex m2 a idx :=
      (inputs.pending.withdrawals idx (show idx < withdrawalsCount m1 a by omega)).1
    have hwamt : withdrawalAmount m1 a idx = withdrawalAmount m2 a idx :=
      (inputs.pending.withdrawals idx (show idx < withdrawalsCount m1 a by omega)).2
    dsimp only [refLoop1Accesses]
    rw [hwa, hwbi, hwamt]
    by_cases hm : GetBuilderBidLimit.withdrawalBuilderIndex m2 a idx = a.builderIndex
    · simp only [hm, ↓reduceIte]
      by_cases hov : acc + GetBuilderBidLimit.withdrawalAmount m2 a idx < 2 ^ 64
      · simp only [hov, ↓reduceIte]
        rw [refLoop1Accesses_congr m1 m2 a inputs _ (idx + 1) rem (by omega)]
      · simp [hov]
    · simp only [hm, ↓reduceIte]
      rw [refLoop1Accesses_congr m1 m2 a inputs acc (idx + 1) rem (by omega)]

private theorem refLoop2Accesses_congr (m1 m2 : CMemory) (a : Args)
    (inputs : GetBuilderBidLimit.ABI.PublicInputsAgree m1 m2 a) :
    ∀ acc idx rem' (_hlim : idx + rem' < GetPendingBalanceToWithdrawForBuilder.paymentsCount a.preset),
      refLoop2Accesses m1 a acc idx rem' = refLoop2Accesses m2 a acc idx rem'
  | _, idx, 0, hlim => by
    have hpbi : paymentBuilderIndex m1 a idx = paymentBuilderIndex m2 a idx :=
      (inputs.pending.payments idx (show idx < GetPendingBalanceToWithdrawForBuilder.paymentsCount a.preset by omega)).1
    dsimp only [refLoop2Accesses]
    rw [hpbi]
  | acc, idx, rem' + 1, hlim => by
    have hpbi : paymentBuilderIndex m1 a idx = paymentBuilderIndex m2 a idx :=
      (inputs.pending.payments idx (show idx < GetPendingBalanceToWithdrawForBuilder.paymentsCount a.preset by omega)).1
    have hpamt : paymentAmount m1 a idx = paymentAmount m2 a idx :=
      (inputs.pending.payments idx (show idx < GetPendingBalanceToWithdrawForBuilder.paymentsCount a.preset by omega)).2
    dsimp only [refLoop2Accesses]
    rw [hpbi, hpamt]
    by_cases hm : GetBuilderBidLimit.paymentBuilderIndex m2 a idx = a.builderIndex
    · simp only [hm, ↓reduceIte]
      by_cases hov : acc + GetBuilderBidLimit.paymentAmount m2 a idx < 2 ^ 64
      · simp only [hov, ↓reduceIte]
        rw [refLoop2Accesses_congr m1 m2 a inputs _ (idx + 1) rem' (by omega)]
      · simp [hov]
    · simp only [hm, ↓reduceIte]
      rw [refLoop2Accesses_congr m1 m2 a inputs acc (idx + 1) rem' (by omega)]

private theorem referenceTrace_public (m1 m2 : CMemory) (a : Args)
    (inputs : GetBuilderBidLimit.ABI.PublicInputsAgree m1 m2 a) :
    refNonStackAccesses m1 a = refNonStackAccesses m2 a ∧
    refExpectedSteps m1 a = refExpectedSteps m2 a ∧
    pendingOutcome m1 a = pendingOutcome m2 a := by
  have hwcnt : withdrawalsCount m1 a = withdrawalsCount m2 a := inputs.pending.count
  have hboff : buildersPartOffset m1 a = buildersPartOffset m2 a := inputs.buildersOffset
  have hba : GetBuilderBidLimit.builderAddr m1 a a.builderIndex =
      GetBuilderBidLimit.builderAddr m2 a a.builderIndex := by
    unfold GetBuilderBidLimit.builderAddr; rw [hboff]
  have hr1 : refLoop1Accesses m1 a 0 0 (GetBuilderBidLimit.withdrawalsCount m1 a) =
      refLoop1Accesses m2 a 0 0 (GetBuilderBidLimit.withdrawalsCount m2 a) := by
    rw [← hwcnt]
    exact refLoop1Accesses_congr m1 m2 a inputs 0 0 _ (by omega)
  have hstep1 : ∀ acc idx rem (hlim : idx + rem ≤ GetBuilderBidLimit.withdrawalsCount m1 a),
      refLoop1Steps m1 a acc idx rem = refLoop1Steps m2 a acc idx rem ∧
      refWithdrawalsOutcome m1 a acc idx rem = refWithdrawalsOutcome m2 a acc idx rem := by
    intro acc idx rem
    induction rem generalizing acc idx with
    | zero => intro _; exact ⟨rfl, rfl⟩
    | succ rem ih =>
      intro hlim
      have hwbi : withdrawalBuilderIndex m1 a idx = withdrawalBuilderIndex m2 a idx :=
        (inputs.pending.withdrawals idx (show idx < withdrawalsCount m1 a by omega)).1
      have hwamt : withdrawalAmount m1 a idx = withdrawalAmount m2 a idx :=
        (inputs.pending.withdrawals idx (show idx < withdrawalsCount m1 a by omega)).2
      unfold refLoop1Steps refWithdrawalsOutcome
      rw [hwbi, hwamt]
      by_cases hm : GetBuilderBidLimit.withdrawalBuilderIndex m2 a idx = a.builderIndex
      · simp only [hm, ↓reduceIte]
        by_cases hov : acc + GetBuilderBidLimit.withdrawalAmount m2 a idx < 2 ^ 64
        · simp only [hov, ↓reduceIte]
          obtain ⟨ihS, ihO⟩ := ih _ (idx + 1) (by omega)
          rw [ihS, ihO]; exact ⟨rfl, rfl⟩
        · simp [hov]
      · simp only [hm, ↓reduceIte]
        obtain ⟨ihS, ihO⟩ := ih acc (idx + 1) (by omega)
        rw [ihS, ihO]; exact ⟨rfl, rfl⟩
  have hstep2 : ∀ acc idx rem' (hlim : idx + rem' < GetPendingBalanceToWithdrawForBuilder.paymentsCount a.preset),
      refLoop2Steps m1 a acc idx rem' = refLoop2Steps m2 a acc idx rem' ∧
      refPaymentsOutcome m1 a acc idx (rem' + 1) = refPaymentsOutcome m2 a acc idx (rem' + 1) := by
    intro acc idx rem'
    induction rem' generalizing acc idx with
    | zero =>
      intro hlim
      have hpbi : paymentBuilderIndex m1 a idx = paymentBuilderIndex m2 a idx :=
        (inputs.pending.payments idx (show idx < GetPendingBalanceToWithdrawForBuilder.paymentsCount a.preset by omega)).1
      have hpamt : paymentAmount m1 a idx = paymentAmount m2 a idx :=
        (inputs.pending.payments idx (show idx < GetPendingBalanceToWithdrawForBuilder.paymentsCount a.preset by omega)).2
      unfold refLoop2Steps refPaymentsOutcome
      rw [hpbi, hpamt]
      by_cases hm : GetBuilderBidLimit.paymentBuilderIndex m2 a idx = a.builderIndex
      · simp only [hm, ↓reduceIte]
        by_cases hov : acc + GetBuilderBidLimit.paymentAmount m2 a idx < 2 ^ 64
        · simp [hov, refPaymentsOutcome]
        · simp [hov]
      · simp [hm, refPaymentsOutcome]
    | succ rem' ih =>
      intro hlim
      have hpbi : paymentBuilderIndex m1 a idx = paymentBuilderIndex m2 a idx :=
        (inputs.pending.payments idx (show idx < GetPendingBalanceToWithdrawForBuilder.paymentsCount a.preset by omega)).1
      have hpamt : paymentAmount m1 a idx = paymentAmount m2 a idx :=
        (inputs.pending.payments idx (show idx < GetPendingBalanceToWithdrawForBuilder.paymentsCount a.preset by omega)).2
      unfold refLoop2Steps refPaymentsOutcome
      rw [hpbi, hpamt]
      by_cases hm : GetBuilderBidLimit.paymentBuilderIndex m2 a idx = a.builderIndex
      · simp only [hm, ↓reduceIte]
        by_cases hov : acc + GetBuilderBidLimit.paymentAmount m2 a idx < 2 ^ 64
        · simp only [hov, ↓reduceIte]
          obtain ⟨ihS, ihO⟩ := ih _ (idx + 1) (by omega)
          rw [ihS, ihO]; exact ⟨rfl, rfl⟩
        · simp [hov]
      · simp only [hm, ↓reduceIte]
        obtain ⟨ihS, ihO⟩ := ih acc (idx + 1) (by omega)
        rw [ihS, ihO]; exact ⟨rfl, rfl⟩
  have hpc : GetPendingBalanceToWithdrawForBuilder.paymentsCount a.preset ≥ 1 := by
    cases a.preset <;> decide
  have hr2 : ∀ acc1,
      refLoop2Accesses m1 a acc1 0 (GetPendingBalanceToWithdrawForBuilder.paymentsCount a.preset - 1) =
      refLoop2Accesses m2 a acc1 0 (GetPendingBalanceToWithdrawForBuilder.paymentsCount a.preset - 1) :=
    fun acc1 => refLoop2Accesses_congr m1 m2 a inputs acc1 0 _ (by omega)
  have hwsum : ∀ n idx (_hlim : idx + n ≤ GetBuilderBidLimit.withdrawalsCount m1 a),
      GetBuilderBidLimit.pendingWithdrawalsSum m1 a idx n =
      GetBuilderBidLimit.pendingWithdrawalsSum m2 a idx n := by
    intro n
    induction n with
    | zero => intro idx _; rfl
    | succ n ih =>
      intro idx hlim
      dsimp only [GetBuilderBidLimit.pendingWithdrawalsSum]
      have hwbi : withdrawalBuilderIndex m1 a idx = withdrawalBuilderIndex m2 a idx :=
        (inputs.pending.withdrawals idx (show idx < withdrawalsCount m1 a by omega)).1
      have hwamt : withdrawalAmount m1 a idx = withdrawalAmount m2 a idx :=
        (inputs.pending.withdrawals idx (show idx < withdrawalsCount m1 a by omega)).2
      rw [hwbi, hwamt, ih (idx + 1) (by omega)]
  have hpsum : ∀ n idx (_hlim : idx + n ≤ GetPendingBalanceToWithdrawForBuilder.paymentsCount a.preset),
      GetBuilderBidLimit.pendingPaymentsSum m1 a idx n =
      GetBuilderBidLimit.pendingPaymentsSum m2 a idx n := by
    intro n
    induction n with
    | zero => intro idx _; rfl
    | succ n ih =>
      intro idx hlim
      dsimp only [GetBuilderBidLimit.pendingPaymentsSum]
      have hpbi : paymentBuilderIndex m1 a idx = paymentBuilderIndex m2 a idx :=
        (inputs.pending.payments idx (show idx < GetPendingBalanceToWithdrawForBuilder.paymentsCount a.preset by omega)).1
      have hpamt : paymentAmount m1 a idx = paymentAmount m2 a idx :=
        (inputs.pending.payments idx (show idx < GetPendingBalanceToWithdrawForBuilder.paymentsCount a.preset by omega)).2
      rw [hpbi, hpamt, ih (idx + 1) (by omega)]
  have hpo : GetBuilderBidLimit.pendingOutcome m1 a = GetBuilderBidLimit.pendingOutcome m2 a := by
    unfold GetBuilderBidLimit.pendingOutcome
    rw [← hwcnt, hwsum (GetBuilderBidLimit.withdrawalsCount m1 a) 0 (by omega),
        hpsum (GetPendingBalanceToWithdrawForBuilder.paymentsCount a.preset) 0 (Nat.le_of_eq (Nat.zero_add _))]
  obtain ⟨hs1, ho1⟩ := hstep1 0 0 (GetBuilderBidLimit.withdrawalsCount m1 a) (by omega)
  refine ⟨?_, ?_, hpo⟩
  · unfold refNonStackAccesses
    rw [hr1, ho1, hpo, hba, ← hwcnt]
    cases hwo : refWithdrawalsOutcome m2 a 0 0 (GetBuilderBidLimit.withdrawalsCount m1 a) with
    | none => rfl
    | some acc1 => dsimp only; rw [hr2 acc1]
  · unfold refExpectedSteps
    rw [hs1, ho1, hpo, ← hwcnt]
    cases hwo : refWithdrawalsOutcome m2 a 0 0 (GetBuilderBidLimit.withdrawalsCount m1 a) with
    | none => rfl
    | some acc1 =>
      obtain ⟨hs2, ho2⟩ := hstep2 acc1 0 (GetPendingBalanceToWithdrawForBuilder.paymentsCount a.preset - 1) (by omega)
      have hpc_eq : GetPendingBalanceToWithdrawForBuilder.paymentsCount a.preset - 1 + 1 =
          GetPendingBalanceToWithdrawForBuilder.paymentsCount a.preset := by omega
      rw [hpc_eq] at ho2
      dsimp only; rw [hs2, ho2]

private theorem filter_dataAccess_stack_nil (e : Env) (da : DataAccess)
    (hst : ∀ j < da.bytes, stack e (da.address + BitVec.ofNat 64 j)) :
    (da.addresses.filter fun p => !decide (stack e p) && !decide (image e p)) = [] := by
  rw [List.filter_eq_nil_iff]
  intro p hp
  simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
  rcases hp with ⟨j, hj, rfl⟩
  simp [hst j hj]

private theorem dataBytes_append (e : Env) (w : Bool) (l1 l2 : List Event) :
    dataBytes e w (l1 ++ l2) = dataBytes e w l1 ++ dataBytes e w l2 := by
  simp only [dataBytes, List.flatMap_append, List.filter_append]

private theorem calls_append (e : Env) (l1 l2 : List Event) :
    calls e (l1 ++ l2) = calls e l1 ++ calls e l2 := by
  simp only [calls, List.filterMap_append]

private theorem dataBytes_true_eq_nil_of_stack (e : Env) (evs : List Event)
    (h : ∀ da ∈ evs.flatMap Event.accesses, da.write = true →
      ∀ j < da.bytes, stack e (da.address + BitVec.ofNat 64 j)) :
    dataBytes e true evs = [] := by
  unfold dataBytes
  rw [List.filter_eq_nil_iff]
  intro p hp
  simp only [List.mem_flatMap, List.mem_filter, beq_iff_eq, DataAccess.addresses,
    List.mem_map, List.mem_range] at hp
  rcases hp with ⟨da, ⟨hda_mem, hda_w⟩, j, hj, rfl⟩
  have hst := h da (List.mem_flatMap.mpr hda_mem) hda_w j hj
  simp [hst]

private theorem caller_codeLoaded_of_out (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (cBase : BitVec 64)
    (hload_e : e.prog.CodeLoaded e.state.mem) (hm_mem : ∀ p, e.state.mem.read8 p = m p)
    (hsp_apart : ∀ p, stack e p → ¬image e p) (hplaced : e.base.toNat + e.textBytes ≤ 2 ^ 64)
    (hprog : e.prog = Arm64.Program.ofWords e.base (linkedWords a.preset e.base cBase))
    (htext_p : e.textBytes = 4 * (presetWords a.preset).size)
    (mem : Arm64.Memory)
    (hp : ∀ p, mem.perm p = e.state.mem.perm p)
    (hl : ∀ p, e.state.mem.isLazyFree p = false → mem.isLazyFree p = false)
    (ho : ∀ p, ¬stack e p → mem.read8 p = m p) :
    e.prog.CodeLoaded mem := by
  apply codeLoaded_of_mem_eq hload_e _ hp hl
  intro i hi
  have hin : image e (e.prog.base + BitVec.ofNat 64 i) := by
    unfold image Within
    have hb_eq : e.prog.base = e.base := by rw [hprog]; rfl
    have hlen : e.prog.code.length = e.textBytes := by
      rw [hprog]; simp only [ofWords_code_length, linkedWords, Array.length_toList, linkedArr_size, htext_p]
    rw [hb_eq, BitVec.toNat_add, BitVec.toNat_ofNat]
    have h1 : i < e.textBytes := by rw [← hlen]; exact hi
    rw [Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]; omega
  have hns : ¬stack e (e.prog.base + BitVec.ofNat 64 i) := fun hst => hsp_apart _ hst hin
  exact (ho _ hns).trans (hm_mem _).symm

private theorem codeLoaded_write64_stack (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (cBase : BitVec 64)
    (hload_e : e.prog.CodeLoaded e.state.mem) (hm_mem : ∀ p, e.state.mem.read8 p = m p)
    (hsp_apart : ∀ p, stack e p → ¬image e p) (hplaced : e.base.toNat + e.textBytes ≤ 2 ^ 64)
    (hprog : e.prog = Arm64.Program.ofWords e.base (linkedWords a.preset e.base cBase))
    (htext_p : e.textBytes = 4 * (presetWords a.preset).size)
    (hstack_eq : e.stackBytes = 48) (h48 : 48 ≤ e.state.sp.toNat)
    {mem : Arm64.Memory} (_hl_mem : e.prog.CodeLoaded mem)
    (hperm : ∀ p, mem.perm p = e.state.mem.perm p)
    (hlazy : ∀ p, e.state.mem.isLazyFree p = false → mem.isLazyFree p = false)
    (hout : ∀ p, ¬stack e p → mem.read8 p = m p)
    {d : Nat} (hd1 : 8 ≤ d) (hd2 : d ≤ 48) (v : BitVec 64) :
    e.prog.CodeLoaded (mem.write64 (e.state.sp - BitVec.ofNat 64 d) v) ∧
    (∀ p, (mem.write64 (e.state.sp - BitVec.ofNat 64 d) v).perm p = e.state.mem.perm p) ∧
    (∀ p, e.state.mem.isLazyFree p = false →
      (mem.write64 (e.state.sp - BitVec.ofNat 64 d) v).isLazyFree p = false) ∧
    (∀ p, ¬stack e p → (mem.write64 (e.state.sp - BitVec.ofNat 64 d) v).read8 p = m p) := by
  have hp : ∀ p, (mem.write64 (e.state.sp - BitVec.ofNat 64 d) v).perm p = e.state.mem.perm p := by
    intro p; simp [perm_write64, hperm p]
  have hl : ∀ p, e.state.mem.isLazyFree p = false →
      (mem.write64 (e.state.sp - BitVec.ofNat 64 d) v).isLazyFree p = false := fun p h =>
    isLazyFree_write64_false _ _ _ _ (hlazy p h)
  have ho : ∀ p, ¬stack e p → (mem.write64 (e.state.sp - BitVec.ofNat 64 d) v).read8 p = m p := by
    intro p hns
    have hns' : ¬(e.state.sp.toNat - 48 ≤ p.toNat ∧ p.toNat < e.state.sp.toNat) := by
      simpa [stack, hstack_eq] using hns
    rw [read8_write64_not_stack _ _ h48 hd1 hd2 _ p hns', hout p hns]
  exact ⟨caller_codeLoaded_of_out e m a cBase hload_e hm_mem hsp_apart hplaced hprog htext_p _ hp hl ho, hp, hl, ho⟩

private theorem eval_prologue_s12 (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (cBase : BitVec 64) (hadm : machine.admissible e m a)
    (hprog : e.prog = Arm64.Program.ofWords e.base (linkedWords a.preset e.base cBase))
    (htext_p : e.textBytes = 4 * (presetWords a.preset).size) :
    ∃ (s1 s2 : Arm64.State),
      s1 = e.prog.evalInst i0 e.state ∧
      s2 = e.prog.evalInst i1 s1 ∧
      s1.status = .Running ∧ s1.pc = e.base + 4#64 ∧ s1.sp = e.state.sp - 48#64 ∧
      s2.status = .Running ∧ s2.pc = s1.pc + 4#64 ∧ s2.sp = s1.sp ∧
      s2.spAligned = true ∧
      s2.readReg64 (.gpr 0#5) = addr a.state ∧
      s2.readReg64 (.gpr 1#5) = addr a.builderIndexPtr ∧
      s2.readReg64 (.gpr 2#5) = addr a.out ∧
      s2.mem = (e.state.mem.write64 (e.state.sp - 48#64) (e.state.readReg64 (.gpr 29#5))).write64
        (e.state.sp - 40#64) (e.state.readReg64 (.gpr 30#5)) ∧
      (∀ k, 3 ≤ k → k ≤ 28 → s2.readReg64 (argReg k) = e.state.readReg64 (argReg k)) ∧
      e.prog.CodeLoaded s1.mem ∧
      e.prog.CodeLoaded s2.mem ∧
      (∀ p, s2.mem.perm p = e.state.mem.perm p) ∧
      (∀ p, e.state.mem.isLazyFree p = false → s2.mem.isLazyFree p = false) ∧
      (∀ p, ¬stack e p → s2.mem.read8 p = m p) := by
  rcases hadm with ⟨⟨hfix, hadm_base⟩, _⟩
  rcases hfix with ⟨_, _, _, hentry0, _⟩
  have hload_e := hadm_base.loaded
  have hrun := hadm_base.running
  have hpc0 : e.state.pc = e.base := by rw [hadm_base.pc, hentry0]; simp
  have hm_mem := hadm_base.memory
  have harg0 : e.state.readReg64 (argReg 0) = addr a.state := by
    simpa [argsList, GetBuilderBidLimit.argsList] using
      hadm_base.argRegs 0 (by simp [argsList, GetBuilderBidLimit.argsList])
  have harg1 : e.state.readReg64 (argReg 1) = addr a.builderIndexPtr := by
    simpa [argsList, GetBuilderBidLimit.argsList] using
      hadm_base.argRegs 1 (by simp [argsList, GetBuilderBidLimit.argsList])
  have harg2 : e.state.readReg64 (argReg 2) = addr a.out := by
    simpa [argsList, GetBuilderBidLimit.argsList] using
      hadm_base.argRegs 2 (by simp [argsList, GetBuilderBidLimit.argsList])
  have hal := hadm_base.spAligned
  have hsp_b : ABISpec.stackBound .arm64 m a = 48 := rfl
  have hstack_eq : e.stackBytes = 48 := hadm_base.stackBytes.trans hsp_b
  have h48 : 48 ≤ e.state.sp.toNat := by simpa [hsp_b] using hadm_base.stackRoom
  have hsp_apart : ∀ p, stack e p → ¬image e p ∧ ¬ABISpec.readable m a p ∧ ¬ABISpec.writable m a p :=
    hadm_base.stackApart
  have hsp_perm : ∀ p, e.state.sp.toNat - 48 ≤ p.toNat ∧ p.toNat < e.state.sp.toNat →
      e.state.mem.canRead p 1 = true ∧ e.state.mem.canWrite p 1 = true := by
    intro p hp; apply hadm_base.stackPerm p; simpa [stack, hstack_eq] using hp
  have hsp_al0 : e.state.spAligned = true := by
    unfold Arm64.State.spAligned
    apply beq_iff_eq.mpr; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (15#64 : BitVec 64).toNat = 2 ^ 4 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod, hal]
    rfl
  have hsub48 : e.state.sp + (-48#64) = e.state.sp - 48#64 := by bv_omega
  have hcw0 : e.state.mem.canWrite (e.state.sp + (-48#64)) 8 = true := by
    rw [hsub48, ← BitVec.add_zero (e.state.sp - 48#64)]; exact canWrite8_of_stack e.state.mem e.state.sp h48 hsp_perm 0 (by omega)
  have hcw8 : e.state.mem.canWrite (e.state.sp + (-48#64) + 8#64) 8 = true := by
    rw [hsub48]; exact canWrite8_of_stack e.state.mem e.state.sp h48 hsp_perm 8 (by omega)
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = e.prog.evalInst i0 e.state := ⟨_, rfl⟩
  obtain ⟨h1_st, h1_pc, h1_sp, h1_mem, _, h1_oth⟩ :=
    step_stp_pre_sp (prog := e.prog) (s := e.state) (s' := s1) hs1 hsp_al0 hcw0 hcw8
  rw [hsub48] at h1_sp h1_mem
  obtain ⟨s2, hs2⟩ : ∃ s2, s2 = e.prog.evalInst i1 s1 := ⟨_, rfl⟩
  obtain ⟨h2_st, h2_pc, h2_sp, h2_mem, _, _h2_x29, h2_oth⟩ :=
    step_add_sp_gpr (prog := e.prog) (s := s1) (s' := s2) hs2
  have hsp_al2 : s2.spAligned = true := by
    unfold Arm64.State.spAligned; rw [h2_sp, h1_sp]; exact bv64_sub48_aligned e.state.sp h48 hal
  have hx0_s2 : s2.readReg64 (.gpr 0#5) = addr a.state := by
    rw [h2_oth _ (by decide), h1_oth]; exact harg0
  have hx1_s2 : s2.readReg64 (.gpr 1#5) = addr a.builderIndexPtr := by
    rw [h2_oth _ (by decide), h1_oth]; exact harg1
  have hx2_s2 : s2.readReg64 (.gpr 2#5) = addr a.out := by
    rw [h2_oth _ (by decide), h1_oth]; exact harg2
  have hmem2_eq : s2.mem = (e.state.mem.write64 (e.state.sp - 48#64) (e.state.readReg64 (.gpr 29#5))).write64
      (e.state.sp - 40#64) (e.state.readReg64 (.gpr 30#5)) := by
    rw [h2_mem, h1_mem, bv64_sub48_add8]
  have hkeep2 : ∀ k, 3 ≤ k → k ≤ 28 → s2.readReg64 (argReg k) = e.state.readReg64 (argReg k) := by
    intro k hk1 hk2
    have hne29 : BitVec.ofNat 5 k ≠ 29#5 := by intro h; have := congrArg BitVec.toNat h; simp at this; omega
    change s2.readReg64 (.gpr (BitVec.ofNat 5 k)) = e.state.readReg64 (.gpr (BitVec.ofNat 5 k))
    rw [h2_oth _ hne29, h1_oth]
  have hstep1a := codeLoaded_write64_stack e m a cBase hload_e hm_mem
    (fun p hst => (hsp_apart p hst).1) hadm_base.placed hprog htext_p hstack_eq h48
    hload_e (fun _ => rfl) (fun _ h => h) (fun p _ => hm_mem p) (d := 48) (by omega) (by omega) (e.state.readReg64 (.gpr 29#5))
  have hstep1b := codeLoaded_write64_stack e m a cBase hload_e hm_mem
    (fun p hst => (hsp_apart p hst).1) hadm_base.placed hprog htext_p hstack_eq h48
    hstep1a.1 hstep1a.2.1 hstep1a.2.2.1 hstep1a.2.2.2 (d := 40) (by omega) (by omega) (e.state.readReg64 (.gpr 30#5))
  have hload1 : e.prog.CodeLoaded s1.mem := by rw [h1_mem, bv64_sub48_add8]; exact hstep1b.1
  have hload2 : e.prog.CodeLoaded s2.mem := by rw [h2_mem]; exact hload1
  exact ⟨s1, s2, hs1, hs2,
    h1_st.trans hrun, h1_pc.trans (by rw [hpc0]), h1_sp,
    h2_st.trans (h1_st.trans hrun), h2_pc, h2_sp,
    hsp_al2, hx0_s2, hx1_s2, hx2_s2, hmem2_eq, hkeep2, hload1, hload2,
    fun p => by rw [hmem2_eq]; exact hstep1b.2.1 p,
    fun p h => by rw [hmem2_eq]; exact hstep1b.2.2.1 p h,
    fun p hns => by rw [hmem2_eq]; exact hstep1b.2.2.2 p hns⟩

private theorem eval_prologue_s14 (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (cBase : BitVec 64) (hent : ABIEntry m a) (hadm : machine.admissible e m a)
    (hprog : e.prog = Arm64.Program.ofWords e.base (linkedWords a.preset e.base cBase))
    (htext_p : e.textBytes = 4 * (presetWords a.preset).size) :
    ∃ (s1 s2 s3 sSave sRead s4 : Arm64.State),
      s1 = e.prog.evalInst i0 e.state ∧
      s2 = e.prog.evalInst i1 s1 ∧
      s3 = e.prog.evalInst i2 s2 ∧
      sSave = e.prog.evalInst iSaveOut s3 ∧
      sRead = e.prog.evalInst iReadIndex sSave ∧
      s4 = e.prog.evalInst i3 sRead ∧
      s1.status = .Running ∧ s1.pc = e.base + 4#64 ∧ s1.sp = e.state.sp - 48#64 ∧
      s2.status = .Running ∧ s2.pc = s1.pc + 4#64 ∧ s2.sp = s1.sp ∧
      s3.status = .Running ∧ s3.pc = s2.pc + 4#64 ∧ s3.sp = s2.sp ∧
      sSave.status = .Running ∧ sSave.pc = s3.pc + 4#64 ∧ sSave.sp = s3.sp ∧
      sRead.status = .Running ∧ sRead.pc = sSave.pc + 4#64 ∧ sRead.sp = sSave.sp ∧
      s4.status = .Running ∧ s4.pc = sRead.pc + 4#64 ∧ s4.sp = sRead.sp ∧
      sSave.readReg64 (.gpr 1#5) = addr a.builderIndexPtr ∧
      s4.readReg64 (.gpr 0#5) = addr a.state ∧
      s4.mem = ((((e.state.mem.write64 (e.state.sp - 48#64) (e.state.readReg64 (.gpr 29#5))).write64
        (e.state.sp - 40#64) (e.state.readReg64 (.gpr 30#5))).write64
        (e.state.sp - 16#64) (addr a.state)).write64 (e.state.sp - 8#64) (addr a.out)).write64
        (e.state.sp - 32#64) (BitVec.ofNat 64 a.builderIndex) ∧
      (∀ k, 3 ≤ k → k ≤ 28 → s4.readReg64 (argReg k) = e.state.readReg64 (argReg k)) ∧
      e.prog.CodeLoaded s1.mem ∧
      e.prog.CodeLoaded s2.mem ∧
      e.prog.CodeLoaded s3.mem ∧
      e.prog.CodeLoaded sSave.mem ∧
      e.prog.CodeLoaded sRead.mem ∧
      e.prog.CodeLoaded s4.mem := by
  rcases hadm with ⟨⟨hfix, hadm_base⟩, hcal⟩
  rcases hfix with ⟨v, hv1, hv2, hentry0, hmke⟩
  have hload_e := hadm_base.loaded
  have hm_mem := hadm_base.memory
  have hal := hadm_base.spAligned
  have hsp_b : ABISpec.stackBound .arm64 m a = 48 := rfl
  have hstack_eq : e.stackBytes = 48 := hadm_base.stackBytes.trans hsp_b
  have h48 : 48 ≤ e.state.sp.toNat := by simpa [hsp_b] using hadm_base.stackRoom
  have hsp_apart : ∀ p, stack e p → ¬image e p ∧ ¬ABISpec.readable m a p ∧ ¬ABISpec.writable m a p :=
    hadm_base.stackApart
  have hsp_perm : ∀ p, e.state.sp.toNat - 48 ≤ p.toNat ∧ p.toNat < e.state.sp.toNat →
      e.state.mem.canRead p 1 = true ∧ e.state.mem.canWrite p 1 = true := by
    intro p hp; apply hadm_base.stackPerm p; simpa [stack, hstack_eq] using hp
  obtain ⟨s1, s2, hs1, hs2, h1_st, h1_pc, h1_sp, h2_st, h2_pc, h2_sp,
      hsp_al2, hx0_s2, hx1_s2, hx2_s2, hmem2_eq, hkeep2, hload1, hload2, h2_perm, h2_lazy, h2_out⟩ :=
    eval_prologue_s12 e m a cBase ⟨⟨⟨v, hv1, hv2, hentry0, hmke⟩, hadm_base⟩, hcal⟩ hprog htext_p
  have hcw32 : s2.mem.canWrite (s2.sp + 32#64) 8 = true := by
    rw [h2_sp, h1_sp, canWrite_of_perm_eq h2_perm]
    exact canWrite8_of_stack e.state.mem e.state.sp h48 hsp_perm 32 (by omega)
  obtain ⟨s3, hs3⟩ : ∃ s3, s3 = e.prog.evalInst i2 s2 := ⟨_, rfl⟩
  obtain ⟨h3_st, h3_pc, h3_sp, h3_mem, _, h3_oth⟩ :=
    step_str_sp_off (prog := e.prog) (s := s2) (s' := s3) hs3 hsp_al2 hcw32
  have hmem3_eq : s3.mem = s2.mem.write64 (e.state.sp - 16#64) (addr a.state) := by
    rw [h3_mem, h2_sp, h1_sp, bv64_sub48_add32, hx0_s2]
  have hsp3 : s3.sp = e.state.sp - 48#64 := h3_sp.trans (h2_sp.trans h1_sp)
  have hal3 : s3.spAligned = true := by
    unfold Arm64.State.spAligned
    rw [hsp3]
    exact bv64_sub48_aligned e.state.sp h48 hal
  have hstep3 := codeLoaded_write64_stack e m a cBase hload_e hm_mem
    (fun p hst => (hsp_apart p hst).1) hadm_base.placed hprog htext_p hstack_eq h48
    hload2 h2_perm h2_lazy h2_out (d := 16) (by omega) (by omega) (addr a.state)
  have hload3 : e.prog.CodeLoaded s3.mem := by rw [hmem3_eq]; exact hstep3.1
  have hcw40 : s3.mem.canWrite (s3.sp + 40#64) 8 = true := by
    rw [hsp3, hmem3_eq, canWrite_of_perm_eq hstep3.2.1]
    exact canWrite8_of_stack e.state.mem e.state.sp h48 hsp_perm 40 (by omega)
  obtain ⟨sSave, hsSave⟩ : ∃ sSave, sSave = e.prog.evalInst iSaveOut s3 := ⟨_, rfl⟩
  obtain ⟨hs_st, hs_pc, hs_sp, hs_mem, _, hs_oth⟩ :=
    step_str_sp_off (prog := e.prog) (s := s3) (s' := sSave) hsSave hal3 hcw40
  have hs_mem_eq : sSave.mem = (s2.mem.write64 (e.state.sp - 16#64) (addr a.state)).write64
      (e.state.sp - 8#64) (addr a.out) := by
    rw [hs_mem, hmem3_eq, hsp3, bv64_sub48_add40, h3_oth, hx2_s2]
  have hstepSave := codeLoaded_write64_stack e m a cBase hload_e hm_mem
    (fun p hst => (hsp_apart p hst).1) hadm_base.placed hprog htext_p hstack_eq h48
    hstep3.1 hstep3.2.1 hstep3.2.2.1 hstep3.2.2.2 (d := 8) (by omega) (by omega) (addr a.out)
  have hloadSave : e.prog.CodeLoaded sSave.mem := by rw [hs_mem_eq]; exact hstepSave.1
  have hidx (j : Nat) (hj : j < 8) :
      Within a.builderIndexPtr 8 (addr (a.builderIndexPtr + j)) := by
    have hf := hent.indexFits
    unfold Within addr Fits at *
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  have hcanI : sSave.mem.canRead (addr a.builderIndexPtr) 8 = true := by
    rw [hs_mem_eq]
    exact canRead_of_perm_mono hstepSave.2.1 hstepSave.2.2.1 _ 8
      (canRead8_of_within e.state.mem a.builderIndexPtr 8
        (fun p hp => hadm_base.readPerm p (Or.inr hp)) _ hent.indexFits hidx)
  have hx1_save : sSave.readReg64 (.gpr 1#5) = addr a.builderIndexPtr := by
    rw [hs_oth, h3_oth, hx1_s2]
  obtain ⟨sRead, hsRead⟩ : ∃ sRead, sRead = e.prog.evalInst iReadIndex sSave := ⟨_, rfl⟩
  have haddrI : sSave.readReg64 (.gpr 1#5) + 0#64 = addr a.builderIndexPtr := by
    rw [hx1_save, BitVec.add_zero]
  obtain ⟨hr_pc, hr_mem, hr_st, hr_sp, _, hr_idx, hr_oth⟩ :=
    hsRead ▸ step_ldr_off e.prog sSave 1#5 1#5 (by decide) 0#64 _ haddrI hcanI
  have hindex_read : sSave.mem.read64 (addr a.builderIndexPtr) = BitVec.ofNat 64 a.builderIndex := by
    have hm_idx : ∀ j < 8, sSave.mem.read8 (addr (a.builderIndexPtr + j)) =
        m (addr (a.builderIndexPtr + j)) := by
      intro j hj
      rw [hs_mem_eq]
      exact hstepSave.2.2.2 _ (fun hs => (hsp_apart _ hs).2.1 (Or.inr (hidx j hj)))
    rw [read64_eq_ofNat_u64At sSave.mem (fun p => sSave.mem.read8 p) (fun _ => rfl),
      u64At_eq_of_agree hm_idx, ← hent.indexValue]
  have hspRead : sRead.sp = e.state.sp - 48#64 := hr_sp.trans (hs_sp.trans hsp3)
  have halRead : sRead.spAligned = true := by
    unfold Arm64.State.spAligned
    rw [hspRead]
    exact bv64_sub48_aligned e.state.sp h48 hal
  have hcw16 : sRead.mem.canWrite (sRead.sp + 16#64) 8 = true := by
    rw [hspRead, hr_mem, hs_mem_eq, canWrite_of_perm_eq hstepSave.2.1]
    exact canWrite8_of_stack e.state.mem e.state.sp h48 hsp_perm 16 (by omega)
  obtain ⟨s4, hs4⟩ : ∃ s4, s4 = e.prog.evalInst i3 sRead := ⟨_, rfl⟩
  obtain ⟨h4_st, h4_pc, h4_sp, h4_mem, _, h4_oth⟩ :=
    step_str_sp_off (prog := e.prog) (s := sRead) (s' := s4) hs4 halRead hcw16
  have hx0_s4 : s4.readReg64 (.gpr 0#5) = addr a.state := by
    rw [h4_oth, hr_oth _ (by decide), hs_oth, h3_oth, hx0_s2]
  have hmem4_eq : s4.mem =
      ((((e.state.mem.write64 (e.state.sp - 48#64) (e.state.readReg64 (.gpr 29#5))).write64
        (e.state.sp - 40#64) (e.state.readReg64 (.gpr 30#5))).write64
        (e.state.sp - 16#64) (addr a.state)).write64 (e.state.sp - 8#64) (addr a.out)).write64
        (e.state.sp - 32#64) (BitVec.ofNat 64 a.builderIndex) := by
    rw [h4_mem, hr_mem, hs_mem_eq, hmem2_eq, hspRead, bv64_sub48_add16, hr_idx, hindex_read]
  have hstep4 := codeLoaded_write64_stack e m a cBase hload_e hm_mem
    (fun p hst => (hsp_apart p hst).1) hadm_base.placed hprog htext_p hstack_eq h48
    hstepSave.1 hstepSave.2.1 hstepSave.2.2.1 hstepSave.2.2.2 (d := 32) (by omega) (by omega) (BitVec.ofNat 64 a.builderIndex)
  have hloadRead : e.prog.CodeLoaded sRead.mem := by rw [hr_mem]; exact hloadSave
  have hload4 : e.prog.CodeLoaded s4.mem := by
    rw [h4_mem, hspRead, bv64_sub48_add16, hr_idx, hindex_read, hr_mem, hs_mem_eq]; exact hstep4.1
  have hkeep4 : ∀ k, 3 ≤ k → k ≤ 28 → s4.readReg64 (argReg k) = e.state.readReg64 (argReg k) := by
    intro k hk1 hk2
    have hne1 : BitVec.ofNat 5 k ≠ 1#5 := by intro h; have := congrArg BitVec.toNat h; simp at this; omega
    change s4.readReg64 (.gpr (BitVec.ofNat 5 k)) = e.state.readReg64 (.gpr (BitVec.ofNat 5 k))
    rw [h4_oth, hr_oth _ hne1, hs_oth, h3_oth]; exact hkeep2 k hk1 hk2
  have h3_running := h3_st.trans h2_st
  have hs_running := hs_st.trans h3_running
  have hr_running := hr_st.trans hs_running
  exact ⟨s1, s2, s3, sSave, sRead, s4, hs1, hs2, hs3, hsSave, hsRead, hs4,
    h1_st, h1_pc, h1_sp, h2_st, h2_pc, h2_sp, h3_running, h3_pc, h3_sp,
    hs_running, hs_pc, hs_sp, hr_running, hr_pc, hr_sp,
    h4_st.trans hr_running, h4_pc, h4_sp, hx1_save, hx0_s4, hmem4_eq, hkeep4,
    hload1, hload2, hload3, hloadSave, hloadRead, hload4⟩

private theorem eval_prologue_s7 (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (cBase : BitVec 64) (hent : ABIEntry m a) (hadm : machine.admissible e m a)
    (hprog : e.prog = Arm64.Program.ofWords e.base (linkedWords a.preset e.base cBase))
    (htext_p : e.textBytes = 4 * (presetWords a.preset).size)
    (hcall_reach : CallReach (e.base + 32#64) cBase)
    (hload_c : (Arm64.Program.ofWords cBase (cPresetWords a.preset).toList).CodeLoaded e.state.mem)
    (hc_nostack : ∀ p, Within cBase.toNat (4 * (cPresetWords a.preset).size) p → ¬stack e p) :
    ∃ (s1 s2 s3 sSave sRead s4 s5 s6 s7 : Arm64.State),
      s1 = e.prog.evalInst i0 e.state ∧
      s2 = e.prog.evalInst i1 s1 ∧
      s3 = e.prog.evalInst i2 s2 ∧
      sSave = e.prog.evalInst iSaveOut s3 ∧
      sRead = e.prog.evalInst iReadIndex sSave ∧
      s4 = e.prog.evalInst i3 sRead ∧
      s5 = e.prog.evalInst i4 s4 ∧
      s6 = e.prog.evalInst i5 s5 ∧
      s7 = e.prog.evalInst (.bl ((callImm (e.base + 32#64) cBase).signExtend 64 <<< 2)) s6 ∧
      s1.status = .Running ∧ s1.pc = e.base + 4#64 ∧ s1.sp = e.state.sp - 48#64 ∧
      s2.status = .Running ∧ s2.pc = s1.pc + 4#64 ∧ s2.sp = s1.sp ∧
      s3.status = .Running ∧ s3.pc = s2.pc + 4#64 ∧ s3.sp = s2.sp ∧
      sSave.status = .Running ∧ sSave.pc = s3.pc + 4#64 ∧ sSave.sp = s3.sp ∧
      sRead.status = .Running ∧ sRead.pc = sSave.pc + 4#64 ∧ sRead.sp = sSave.sp ∧
      s4.status = .Running ∧ s4.pc = sRead.pc + 4#64 ∧ s4.sp = sRead.sp ∧
      sSave.readReg64 (.gpr 1#5) = addr a.builderIndexPtr ∧
      s5.status = .Running ∧ s5.pc = s4.pc + 4#64 ∧ s5.sp = s4.sp ∧
      s6.status = .Running ∧ s6.pc = s5.pc + 4#64 ∧ s6.sp = s5.sp ∧
      s7.status = .Running ∧ s7.pc = cBase ∧ s7.sp = e.state.sp - 48#64 ∧
      s7.readReg64 (.gpr 0#5) = addr a.state ∧
      s7.readReg64 (.gpr 1#5) = addr (e.state.sp.toNat - 32) ∧
      s7.readReg64 (.gpr 2#5) = addr (e.state.sp.toNat - 24) ∧
      s7.readReg64 (.gpr 30#5) = e.base + 36#64 ∧
      (∀ k, 3 ≤ k → k ≤ 28 → s7.readReg64 (argReg k) = e.state.readReg64 (argReg k)) ∧
      (∀ p, s7.mem.perm p = e.state.mem.perm p) ∧
      (∀ p, e.state.mem.isLazyFree p = false → s7.mem.isLazyFree p = false) ∧
      (∀ p, ¬stack e p → s7.mem.read8 p = m p) ∧
      e.prog.CodeLoaded s1.mem ∧
      e.prog.CodeLoaded s2.mem ∧
      e.prog.CodeLoaded s3.mem ∧
      e.prog.CodeLoaded sSave.mem ∧ e.prog.CodeLoaded sRead.mem ∧
      e.prog.CodeLoaded s4.mem ∧
      e.prog.CodeLoaded s5.mem ∧
      e.prog.CodeLoaded s6.mem ∧
      e.prog.CodeLoaded s7.mem ∧
      (Arm64.Program.ofWords cBase (cPresetWords a.preset).toList).CodeLoaded s7.mem ∧
      s7.mem.read64 (e.state.sp - 48#64) = e.state.readReg64 (.gpr 29#5) ∧
      s7.mem.read64 (e.state.sp - 40#64) = e.state.readReg64 (.gpr 30#5) ∧
      s7.mem.read64 (e.state.sp - 16#64) = addr a.state ∧
      s7.mem.read64 (e.state.sp - 32#64) = BitVec.ofNat 64 a.builderIndex ∧
      s7.mem.read64 (e.state.sp - 8#64) = addr a.out := by
  rcases hadm with ⟨⟨hfix, hadm_base⟩, hcal⟩
  rcases hfix with ⟨v, hv1, hv2, hentry0, hmke⟩
  have hm_mem := hadm_base.memory
  have hpc0 : e.state.pc = e.base := by rw [hadm_base.pc, hentry0]; simp
  have hsp_b : ABISpec.stackBound .arm64 m a = 48 := rfl
  have hstack_eq : e.stackBytes = 48 := hadm_base.stackBytes.trans hsp_b
  have h48 : 48 ≤ e.state.sp.toNat := by simpa [hsp_b] using hadm_base.stackRoom
  obtain ⟨s1, s2, s3, sSave, sRead, s4, hs1, hs2, hs3, hsSave, hsRead, hs4,
      h1_st, h1_pc, h1_sp, h2_st, h2_pc, h2_sp, h3_st, h3_pc, h3_sp,
      hs_st, hs_pc, hs_sp, hr_st, hr_pc, hr_sp,
      h4_st, h4_pc, h4_sp, hx1_save, hx0_s4, hmem4_eq, hkeep4,
      hload1, hload2, hload3, hloadSave, hloadRead, hload4⟩ :=
    eval_prologue_s14 e m a cBase hent ⟨⟨⟨v, hv1, hv2, hentry0, hmke⟩, hadm_base⟩, hcal⟩ hprog htext_p
  obtain ⟨s5, hs5⟩ : ∃ s5, s5 = e.prog.evalInst i4 s4 := ⟨_, rfl⟩
  obtain ⟨h5_st, h5_pc, h5_sp, h5_mem, _, h5_x1, h5_oth⟩ :=
    step_add_sp_gpr (prog := e.prog) (s := s4) (s' := s5) hs5
  obtain ⟨s6, hs6⟩ : ∃ s6, s6 = e.prog.evalInst i5 s5 := ⟨_, rfl⟩
  obtain ⟨h6_st, h6_pc, h6_sp, h6_mem, _, h6_x2, h6_oth⟩ :=
    step_add_sp_gpr (prog := e.prog) (s := s5) (s' := s6) hs6
  let blOff : BitVec 64 := (callImm (e.base + 32#64) cBase).signExtend 64 <<< 2
  obtain ⟨s7, hs7⟩ : ∃ s7, s7 = e.prog.evalInst (.bl blOff) s6 := ⟨_, rfl⟩
  obtain ⟨h7_st, h7_pc, h7_sp, h7_mem, _, h7_x30, h7_oth⟩ :=
    step_bl (prog := e.prog) (s := s6) (s' := s7) (off := blOff) hs7
  have hmem7_eq : s7.mem = s4.mem := by rw [h7_mem, h6_mem, h5_mem]
  have h7_perm : ∀ p, s7.mem.perm p = e.state.mem.perm p := by
    intro p; rw [hmem7_eq, hmem4_eq]; simp [perm_write64]
  have h7_lazy : ∀ p, e.state.mem.isLazyFree p = false → s7.mem.isLazyFree p = false := by
    intro p hl; rw [hmem7_eq, hmem4_eq]
    exact isLazyFree_write64_false _ _ _ _
      (isLazyFree_write64_false _ _ _ _
        (isLazyFree_write64_false _ _ _ _
          (isLazyFree_write64_false _ _ _ _
            (isLazyFree_write64_false _ _ _ _ hl))))
  have h7_out : ∀ p, ¬stack e p → s7.mem.read8 p = m p := by
    intro p hns
    have hns' : ¬(e.state.sp.toNat - 48 ≤ p.toNat ∧ p.toNat < e.state.sp.toNat) := by
      simpa [stack, hstack_eq] using hns
    rw [hmem7_eq, hmem4_eq,
        read8_write64_not_stack _ _ h48 (by omega) (by omega) _ p hns',
        read8_write64_not_stack _ _ h48 (by omega) (by omega) _ p hns',
        read8_write64_not_stack _ _ h48 (by omega) (by omega) _ p hns',
        read8_write64_not_stack _ _ h48 (by omega) (by omega) _ p hns',
        read8_write64_not_stack _ _ h48 (by omega) (by omega) _ p hns',
        hm_mem p]
  have h7_load_e : e.prog.CodeLoaded s7.mem := by rw [hmem7_eq]; exact hload4
  have hload5 : e.prog.CodeLoaded s5.mem := by rw [h5_mem]; exact hload4
  have hload6 : e.prog.CodeLoaded s6.mem := by rw [h6_mem, h5_mem]; exact hload4
  have h7_load_c : (Arm64.Program.ofWords cBase (cPresetWords a.preset).toList).CodeLoaded s7.mem := by
    apply codeLoaded_of_mem_eq hload_c _ h7_perm h7_lazy
    intro i hi
    have hin : Within cBase.toNat (4 * (cPresetWords a.preset).size) (cBase + BitVec.ofNat 64 i) := by
      unfold Within
      unfold Arm64.Program.CodeLoaded at hload_c
      rcases hload_c with ⟨_, hfit_c, _⟩
      have hb_eq : (Arm64.Program.ofWords cBase (cPresetWords a.preset).toList).base = cBase := rfl
      rw [hb_eq] at hfit_c
      have hcBase_lt := cBase.isLt
      simp only [ofWords_code_length, Array.length_toList] at hfit_c hi
      rw [BitVec.toNat_add, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega)]
      omega
    have hns : ¬stack e (cBase + BitVec.ofNat 64 i) := hc_nostack _ hin
    exact (h7_out _ hns).trans (hm_mem _).symm
  have h7_pc_c : s7.pc = cBase := by
    rw [h7_pc, h6_pc, h5_pc, h4_pc, hr_pc, hs_pc, h3_pc, h2_pc, h1_pc]
    have hpc6 : e.base + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 = e.base + 32#64 := by bv_omega
    rw [hpc6]; exact hcall_reach
  have h7_x0 : s7.readReg64 (.gpr 0#5) = addr a.state := by
    rw [h7_oth _ (by decide), h6_oth _ (by decide), h5_oth _ (by decide), hx0_s4]
  have h7_x1 : s7.readReg64 (.gpr 1#5) = addr (e.state.sp.toNat - 32) := by
    rw [addr_sub32_eq e.state.sp h48, h7_oth _ (by decide), h6_oth _ (by decide), h5_x1 (by decide),
        h4_sp, hr_sp, hs_sp, h3_sp, h2_sp, h1_sp]
    bv_omega
  have h7_x2 : s7.readReg64 (.gpr 2#5) = addr (e.state.sp.toNat - 24) := by
    rw [addr_sub24_eq e.state.sp h48, h7_oth _ (by decide), h6_x2 (by decide),
        h5_sp, h4_sp, hr_sp, hs_sp, h3_sp, h2_sp, h1_sp]
    bv_omega
  have h7_x30 : s7.readReg64 (.gpr 30#5) = e.base + 36#64 := by
    rw [h7_x30, h6_pc, h5_pc, h4_pc, hr_pc, hs_pc, h3_pc, h2_pc, h1_pc]; bv_omega
  have h7_sp_eq : s7.sp = e.state.sp - 48#64 := by
    rw [h7_sp, h6_sp, h5_sp, h4_sp, hr_sp, hs_sp, h3_sp, h2_sp, h1_sp]
  have h7_st_eq : s7.status = .Running := by
    rw [h7_st, h6_st, h5_st]; exact h4_st
  have h7_keep : ∀ k, 3 ≤ k → k ≤ 28 → s7.readReg64 (argReg k) = e.state.readReg64 (argReg k) := by
    intro k hk1 hk2
    have hne1 : BitVec.ofNat 5 k ≠ 1#5 := by intro h; have := congrArg BitVec.toNat h; simp at this; omega
    have hne2 : BitVec.ofNat 5 k ≠ 2#5 := by intro h; have := congrArg BitVec.toNat h; simp at this; omega
    have hne30 : BitVec.ofNat 5 k ≠ 30#5 := by intro h; have := congrArg BitVec.toNat h; simp at this; omega
    change s7.readReg64 (.gpr (BitVec.ofNat 5 k)) = e.state.readReg64 (.gpr (BitVec.ofNat 5 k))
    rw [h7_oth _ hne30, h6_oth _ hne2, h5_oth _ hne1]; exact hkeep4 k hk1 hk2
  have h7_slot29 : s7.mem.read64 (e.state.sp - 48#64) = e.state.readReg64 (.gpr 29#5) := by
    rw [hmem7_eq, hmem4_eq,
        read64_write64_disjoint _ _ _ _ (bv64_sub_slot_disj e.state.sp h48 48 32 (by omega) (by omega) (by omega) (by omega) (Or.inr (by omega))),
        read64_write64_disjoint _ _ _ _ (bv64_sub_slot_disj e.state.sp h48 48 8 (by omega) (by omega) (by omega) (by omega) (Or.inr (by omega))),
        read64_write64_disjoint _ _ _ _ (bv64_sub_slot_disj e.state.sp h48 48 16 (by omega) (by omega) (by omega) (by omega) (Or.inr (by omega))),
        read64_write64_disjoint _ _ _ _ (bv64_sub_slot_disj e.state.sp h48 48 40 (by omega) (by omega) (by omega) (by omega) (Or.inr (by omega))),
        read64_write64]
  have h7_slot30 : s7.mem.read64 (e.state.sp - 40#64) = e.state.readReg64 (.gpr 30#5) := by
    rw [hmem7_eq, hmem4_eq,
        read64_write64_disjoint _ _ _ _ (bv64_sub_slot_disj e.state.sp h48 40 32 (by omega) (by omega) (by omega) (by omega) (Or.inr (by omega))),
        read64_write64_disjoint _ _ _ _ (bv64_sub_slot_disj e.state.sp h48 40 8 (by omega) (by omega) (by omega) (by omega) (Or.inr (by omega))),
        read64_write64_disjoint _ _ _ _ (bv64_sub_slot_disj e.state.sp h48 40 16 (by omega) (by omega) (by omega) (by omega) (Or.inr (by omega))),
        read64_write64]
  have h7_slot_st : s7.mem.read64 (e.state.sp - 16#64) = addr a.state := by
    rw [hmem7_eq, hmem4_eq,
        read64_write64_disjoint _ _ _ _ (bv64_sub_slot_disj e.state.sp h48 16 32 (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega))),
        read64_write64_disjoint _ _ _ _ (bv64_sub_slot_disj e.state.sp h48 16 8 (by omega) (by omega) (by omega) (by omega) (Or.inr (by omega))),
        read64_write64]
  have h7_slot_bi : s7.mem.read64 (e.state.sp - 32#64) = BitVec.ofNat 64 a.builderIndex := by
    rw [hmem7_eq, hmem4_eq, read64_write64]
  have h7_slot_out : s7.mem.read64 (e.state.sp - 8#64) = addr a.out := by
    rw [hmem7_eq, hmem4_eq,
        read64_write64_disjoint _ _ _ _ (bv64_sub_slot_disj e.state.sp h48 8 32
          (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega))),
        read64_write64]
  exact ⟨s1, s2, s3, sSave, sRead, s4, s5, s6, s7,
    hs1, hs2, hs3, hsSave, hsRead, hs4, hs5, hs6, hs7,
    h1_st, h1_pc, h1_sp, h2_st, h2_pc, h2_sp, h3_st, h3_pc, h3_sp, hs_st, hs_pc, hs_sp, hr_st, hr_pc, hr_sp,
    h4_st, h4_pc, h4_sp, hx1_save,
    h5_st.trans h4_st, h5_pc, h5_sp,
    h6_st.trans (h5_st.trans h4_st), h6_pc, h6_sp,
    h7_st_eq, h7_pc_c, h7_sp_eq, h7_x0, h7_x1, h7_x2, h7_x30,
    h7_keep, h7_perm, h7_lazy, h7_out,
    hload1, hload2, hload3, hloadSave, hloadRead, hload4, hload5, hload6, h7_load_e, h7_load_c,
    h7_slot29, h7_slot30, h7_slot_st, h7_slot_bi, h7_slot_out⟩

private def wordPCs (base : BitVec 64) (words : List Nat) : List (BitVec 64) :=
  words.map (fun i => base + BitVec.ofNat 64 (4 * i))

private theorem eventPC (e : Env) (hmk : e.mkEvent = mkEvent) (i : Arm64.Instr) (s : Arm64.State) :
    (e.mkEvent i s).pc = s.pc := by rw [hmk]; rfl

private theorem eval_prologue (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (cBase : BitVec 64) (hent : ABIEntry m a) (hadm : machine.admissible e m a)
    (hprog : e.prog = Arm64.Program.ofWords e.base (linkedWords a.preset e.base cBase))
    (htext_p : e.textBytes = 4 * (presetWords a.preset).size)
    (hcall_reach : CallReach (e.base + 32#64) cBase)
    (hcallee_name : e.calleeName cBase = "lantern_get_pending_balance_to_withdraw_for_builder")
    (hload_c : (Arm64.Program.ofWords cBase (cPresetWords a.preset).toList).CodeLoaded e.state.mem)
    (hc_nostack : ∀ p, Within cBase.toNat (4 * (cPresetWords a.preset).size) p → ¬stack e p) :
    ∃ (s7 : Arm64.State) (evs_pro : List Event),
      s7.status = .Running ∧
      s7.pc = cBase ∧
      s7.sp = e.state.sp - 48#64 ∧
      s7.readReg64 (.gpr 0#5) = addr a.state ∧
      s7.readReg64 (.gpr 1#5) = addr (e.state.sp.toNat - 32) ∧
      s7.readReg64 (.gpr 2#5) = addr (e.state.sp.toNat - 24) ∧
      s7.readReg64 (.gpr 30#5) = e.base + 36#64 ∧
      (∀ k, 3 ≤ k → k ≤ 28 → s7.readReg64 (argReg k) = e.state.readReg64 (argReg k)) ∧
      (∀ p, s7.mem.perm p = e.state.mem.perm p) ∧
      (∀ p, e.state.mem.isLazyFree p = false → s7.mem.isLazyFree p = false) ∧
      (∀ p, ¬stack e p → s7.mem.read8 p = m p) ∧
      e.prog.CodeLoaded s7.mem ∧
      (Arm64.Program.ofWords cBase (cPresetWords a.preset).toList).CodeLoaded s7.mem ∧
      s7.mem.read64 (e.state.sp - 48#64) = e.state.readReg64 (.gpr 29#5) ∧
      s7.mem.read64 (e.state.sp - 40#64) = e.state.readReg64 (.gpr 30#5) ∧
      s7.mem.read64 (e.state.sp - 16#64) = addr a.state ∧
      s7.mem.read64 (e.state.sp - 32#64) = BitVec.ofNat 64 a.builderIndex ∧
      s7.mem.read64 (e.state.sp - 8#64) = addr a.out ∧
      (∀ {f : Arm64.State} {evs_tail : List Event},
        DWalk e.prog e.mkEvent 1 s7 f evs_tail →
        DWalk e.prog e.mkEvent 0 e.state f (evs_pro ++ evs_tail)) ∧
      evs_pro.flatMap Event.accesses =
        [⟨true, e.state.sp - 48#64, 8⟩, ⟨true, e.state.sp - 40#64, 8⟩,
         ⟨true, e.state.sp - 16#64, 8⟩, ⟨true, e.state.sp - 8#64, 8⟩,
         ⟨false, addr a.builderIndexPtr, 8⟩, ⟨true, e.state.sp - 32#64, 8⟩] ∧
      calls e evs_pro = ["lantern_get_pending_balance_to_withdraw_for_builder"] ∧
      (∀ ev ∈ evs_pro, (e.state.sp - ev.low).toNat ≤ 48) ∧
      evs_pro.length = 9 ∧ floatingState s7 = floatingState e.state ∧
      evs_pro.map Event.pc = wordPCs e.base (List.range 9) := by
  rcases hadm with ⟨⟨hfix, hadm_base⟩, _⟩
  rcases hfix with ⟨v, hv1, hv2, hentry0, hmke⟩
  have hload_e := hadm_base.loaded
  have hrun := hadm_base.running
  have hpc0 : e.state.pc = e.base := by rw [hadm_base.pc, hentry0]; simp
  obtain ⟨s1, s2, s3, sSave, sRead, s4, s5, s6, s7,
      hs1, hs2, hs3, hsSave, hsRead, hs4, hs5, hs6, hs7,
      h1_st, h1_pc, h1_sp, h2_st, h2_pc, h2_sp, h3_st, h3_pc, h3_sp,
      hs_st, hs_pc, hs_sp, hr_st, hr_pc, hr_sp,
      h4_st, h4_pc, h4_sp, hx1_save, h5_st, h5_pc, h5_sp, h6_st, h6_pc, h6_sp,
      h7_st_eq, h7_pc_c, h7_sp_eq, h7_x0, h7_x1, h7_x2, h7_x30,
      h7_keep, h7_perm, h7_lazy, h7_out,
      hload1, hload2, hload3, hloadSave, hloadRead, hload4, hload5, hload6, h7_load_e, h7_load_c,
      h7_slot29, h7_slot30, h7_slot_st, h7_slot_bi, h7_slot_out⟩ :=
    eval_prologue_s7 e m a cBase hent ⟨⟨⟨v, hv1, hv2, hentry0, hmke⟩, hadm_base⟩,
      cBase, hprog, htext_p, hcall_reach, hcallee_name, hload_c, hc_nostack⟩
      hprog htext_p hcall_reach hload_c hc_nostack
  let blOff : BitVec 64 := (callImm (e.base + 32#64) cBase).signExtend 64 <<< 2
  let ev_i0 := e.mkEvent i0 e.state
  let ev_i1 := e.mkEvent i1 s1
  let ev_i2 := e.mkEvent i2 s2
  let ev_save := e.mkEvent iSaveOut s3
  let ev_read := e.mkEvent iReadIndex sSave
  let ev_i3 := e.mkEvent i3 sRead
  let ev_i4 := e.mkEvent i4 s4
  let ev_i5 := e.mkEvent i5 s5
  let ev_i6 := e.mkEvent (.bl blOff) s6
  let evs_pro : List Event := [ev_i0, ev_i1, ev_i2, ev_save, ev_read, ev_i3, ev_i4, ev_i5, ev_i6]
  have hf6_bl : e.prog.fetchMem s6.mem s6.pc = some (.bl blOff) := by
    rw [hprog]; rw [hprog] at hload6
    rw [h6_pc, h5_pc, h4_pc, hr_pc, hs_pc, h3_pc, h2_pc, h1_pc, show e.base + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 = e.base + 32#64 by bv_omega]
    exact fetch_caller_bl hload6
  have hwalk_pro : ∀ {f : Arm64.State} {evs_tail : List Event},
      DWalk e.prog e.mkEvent 1 s7 f evs_tail →
      DWalk e.prog e.mkEvent 0 e.state f (evs_pro ++ evs_tail) := by
    intro f evs_tail hwalk_tail
    have hw6 : DWalk e.prog e.mkEvent 0 s6 f (ev_i6 :: evs_tail) := by
      refine .step h6_st hf6_bl (fun h => by simp [isReturn] at h) ?_
      change DWalk e.prog e.mkEvent (depthAfter (.bl blOff) 0) (e.prog.evalInst (.bl blOff) s6) f evs_tail
      rw [← hs7, depthAfter_call 0 rfl]
      exact hwalk_tail
    have hload0 : e.prog.CodeLoaded e.state.mem := hload_e
    have hsz : ∀ k < 8, k < (presetWords a.preset).size := by
      intro k hk; cases a.preset <;> simp only [presetWords, words0_size, words1_size] <;> omega
    have hfk : ∀ k (hk : k < (presetWords a.preset).size) (hne : k ≠ 8) {inst : Arm64.Instr},
        Arm64.decode ((presetWords a.preset)[k]'hk) = some inst →
        ∀ mem, e.prog.CodeLoaded mem →
          e.prog.fetchMem mem (e.base + BitVec.ofNat 64 (4 * k)) = some inst := by
      intro k hk hne inst hdec mem hm; rw [hprog]; rw [hprog] at hm
      exact fetch_caller_ne hm hk hne hdec
    have hw5 : DWalk e.prog e.mkEvent 0 s5 f (ev_i5 :: ev_i6 :: evs_tail) :=
      dwalk_step_nc_eq h5_st
        (by rw [h5_pc, h4_pc, hr_pc, hs_pc, h3_pc, h2_pc, h1_pc,
              show e.base + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 = e.base + BitVec.ofNat 64 (4 * 7) by bv_omega]
            exact hfk 7 (hsz 7 (by omega)) (by omega) (dec5 a.preset) s5.mem hload5) rfl rfl hs6 hw6
    have hw4 : DWalk e.prog e.mkEvent 0 s4 f (ev_i4 :: ev_i5 :: ev_i6 :: evs_tail) :=
      dwalk_step_nc_eq h4_st
        (by rw [h4_pc, hr_pc, hs_pc, h3_pc, h2_pc, h1_pc,
              show e.base + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 = e.base + BitVec.ofNat 64 (4 * 6) by bv_omega]
            exact hfk 6 (hsz 6 (by omega)) (by omega) (dec4 a.preset) s4.mem hload4) rfl rfl hs5 hw5
    have hw3 : DWalk e.prog e.mkEvent 0 sRead f (ev_i3 :: ev_i4 :: ev_i5 :: ev_i6 :: evs_tail) :=
      dwalk_step_nc_eq hr_st
        (by rw [hr_pc, hs_pc, h3_pc, h2_pc, h1_pc,
              show e.base + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 =
                e.base + BitVec.ofNat 64 (4 * 5) by bv_omega]
            exact hfk 5 (hsz 5 (by omega)) (by omega) (dec3 a.preset) sRead.mem hloadRead) rfl rfl hs4 hw4
    have hwRead : DWalk e.prog e.mkEvent 0 sSave f (ev_read :: ev_i3 :: ev_i4 :: ev_i5 :: ev_i6 :: evs_tail) :=
      dwalk_step_nc_eq hs_st
        (by rw [hs_pc, h3_pc, h2_pc, h1_pc,
              show e.base + 4#64 + 4#64 + 4#64 + 4#64 = e.base + BitVec.ofNat 64 (4 * 4) by bv_omega]
            exact hfk 4 (hsz 4 (by omega)) (by omega) (decReadIndex a.preset) sSave.mem hloadSave)
        rfl rfl hsRead hw3
    have hwSave : DWalk e.prog e.mkEvent 0 s3 f (ev_save :: ev_read :: ev_i3 :: ev_i4 :: ev_i5 :: ev_i6 :: evs_tail) :=
      dwalk_step_nc_eq h3_st
        (by rw [h3_pc, h2_pc, h1_pc,
              show e.base + 4#64 + 4#64 + 4#64 = e.base + BitVec.ofNat 64 (4 * 3) by bv_omega]
            exact hfk 3 (hsz 3 (by omega)) (by omega) (decSaveOut a.preset) s3.mem hload3)
        rfl rfl hsSave hwRead
    have hw2 : DWalk e.prog e.mkEvent 0 s2 f (ev_i2 :: ev_save :: ev_read :: ev_i3 :: ev_i4 :: ev_i5 :: ev_i6 :: evs_tail) :=
      dwalk_step_nc_eq h2_st
        (by rw [h2_pc, h1_pc,
              show e.base + 4#64 + 4#64 = e.base + BitVec.ofNat 64 (4 * 2) by bv_omega]
            exact hfk 2 (hsz 2 (by omega)) (by omega) (dec2 a.preset) s2.mem hload2) rfl rfl hs3 hwSave
    have hw1 : DWalk e.prog e.mkEvent 0 s1 f (ev_i1 :: ev_i2 :: ev_save :: ev_read :: ev_i3 :: ev_i4 :: ev_i5 :: ev_i6 :: evs_tail) :=
      dwalk_step_nc_eq h1_st
        (by rw [h1_pc, show (4#64 : BitVec 64) = BitVec.ofNat 64 (4 * 1) from rfl]
            exact hfk 1 (hsz 1 (by omega)) (by omega) (dec1 a.preset) s1.mem hload1) rfl rfl hs2 hw2
    simpa [evs_pro, List.cons_append] using
      dwalk_step_nc_eq hrun
        (by rw [hpc0]; simpa using hfk 0 (hsz 0 (by omega)) (by omega) (dec0 a.preset) e.state.mem hload0)
        rfl rfl hs1 hw1
  have hev_pro_acc : evs_pro.flatMap Event.accesses =
      [⟨true, e.state.sp - 48#64, 8⟩, ⟨true, e.state.sp - 40#64, 8⟩,
       ⟨true, e.state.sp - 16#64, 8⟩, ⟨true, e.state.sp - 8#64, 8⟩,
         ⟨false, addr a.builderIndexPtr, 8⟩, ⟨true, e.state.sp - 32#64, 8⟩] := by
    have ha0 : ev_i0.accesses = [⟨true, e.state.sp - 48#64, 8⟩, ⟨true, e.state.sp - 40#64, 8⟩] := by
      dsimp only [ev_i0]; rw [hmke]
      simp only [mkEvent, dataAccesses, evalAddrMode, MemWidth.bytes, Arm64.State.readReg64]
      rw [show e.state.sp + (-48#64) = e.state.sp - 48#64 by bv_omega, bv64_sub48_add8]
    have ha1 : ev_i1.accesses = [] := by dsimp only [ev_i1]; rw [hmke]; rfl
    have ha2 : ev_i2.accesses = [⟨true, e.state.sp - 16#64, 8⟩] := by
      dsimp only [ev_i2]; rw [hmke]
      simp only [mkEvent, dataAccesses, evalAddrMode, MemWidth.bytes]
      change [({ write := true, address := s2.sp + 32#64, bytes := 8 } : DataAccess)] = _
      rw [h2_sp, h1_sp, bv64_sub48_add32]
    have haSave : ev_save.accesses = [⟨true, e.state.sp - 8#64, 8⟩] := by
      dsimp only [ev_save]; rw [hmke]
      simp only [mkEvent, dataAccesses, evalAddrMode, MemWidth.bytes]
      change [({ write := true, address := s3.sp + 40#64, bytes := 8 } : DataAccess)] = _
      rw [h3_sp, h2_sp, h1_sp, bv64_sub48_add40]
    have haRead : ev_read.accesses = [⟨false, addr a.builderIndexPtr, 8⟩] := by
      dsimp only [ev_read]; rw [hmke, mkEvent_ldr_off _ _ _ _ _ (by rw [hx1_save, BitVec.add_zero])]
    have ha3 : ev_i3.accesses = [⟨true, e.state.sp - 32#64, 8⟩] := by
      dsimp only [ev_i3]; rw [hmke]
      simp only [mkEvent, dataAccesses, evalAddrMode, MemWidth.bytes]
      change [({ write := true, address := sRead.sp + 16#64, bytes := 8 } : DataAccess)] = _
      rw [hr_sp, hs_sp, h3_sp, h2_sp, h1_sp, bv64_sub48_add16]
    have ha4 : ev_i4.accesses = [] := by dsimp only [ev_i4]; rw [hmke]; rfl
    have ha5 : ev_i5.accesses = [] := by dsimp only [ev_i5]; rw [hmke]; rfl
    have ha6 : ev_i6.accesses = [] := by dsimp only [ev_i6]; rw [hmke]; rfl
    simp only [evs_pro, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      ha0, ha1, ha2, haSave, haRead, ha3, ha4, ha5, ha6]
    rfl
  have hpro_calls : calls e evs_pro = ["lantern_get_pending_balance_to_withdraw_for_builder"] := by
    have ht0 : ev_i0.target = none := by dsimp only [ev_i0]; rw [hmke]; rfl
    have ht1 : ev_i1.target = none := by dsimp only [ev_i1]; rw [hmke]; rfl
    have ht2 : ev_i2.target = none := by dsimp only [ev_i2]; rw [hmke]; rfl
    have htSave : ev_save.target = none := by dsimp only [ev_save]; rw [hmke]; rfl
    have htRead : ev_read.target = none := by dsimp only [ev_read]; rw [hmke]; rfl
    have ht3 : ev_i3.target = none := by dsimp only [ev_i3]; rw [hmke]; rfl
    have ht4 : ev_i4.target = none := by dsimp only [ev_i4]; rw [hmke]; rfl
    have ht5 : ev_i5.target = none := by dsimp only [ev_i5]; rw [hmke]; rfl
    have ht6 : ev_i6.target = some cBase := by
      dsimp only [ev_i6]; rw [hmke]; dsimp only [mkEvent]
      rw [h6_pc, h5_pc, h4_pc, hr_pc, hs_pc, h3_pc, h2_pc, h1_pc]
      have : e.base + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 = e.base + 32#64 := by bv_omega
      rw [this, hcall_reach]
    simp only [calls, evs_pro, List.filterMap_cons, List.filterMap_nil,
      ht0, ht1, ht2, htSave, htRead, ht3, ht4, ht5, ht6, Option.map_none, Option.map_some, hcallee_name]
  have hpro_low : ∀ ev ∈ evs_pro, (e.state.sp - ev.low).toNat ≤ 48 := by
    intro ev hev
    have h48_sub : (e.state.sp - (e.state.sp - 48#64)).toNat ≤ 48 := by
      have : e.state.sp - (e.state.sp - 48#64) = 48#64 := by bv_omega
      rw [this]; decide
    simp only [evs_pro, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have : ev_i0.low = e.state.sp := by dsimp only [ev_i0]; rw [hmke]; rfl
      rw [this, BitVec.sub_self]; decide
    · have : ev_i1.low = e.state.sp - 48#64 := by dsimp only [ev_i1]; rw [hmke]; dsimp only [mkEvent]; rw [h1_sp]
      rw [this]; exact h48_sub
    · have : ev_i2.low = e.state.sp - 48#64 := by dsimp only [ev_i2]; rw [hmke]; dsimp only [mkEvent]; rw [h2_sp, h1_sp]
      rw [this]; exact h48_sub
    · have : ev_save.low = e.state.sp - 48#64 := by
        dsimp only [ev_save]; rw [hmke]; dsimp only [mkEvent]; rw [h3_sp, h2_sp, h1_sp]
      rw [this]; exact h48_sub
    · have : ev_read.low = e.state.sp - 48#64 := by
        dsimp only [ev_read]; rw [hmke]; dsimp only [mkEvent]; rw [hs_sp, h3_sp, h2_sp, h1_sp]
      rw [this]; exact h48_sub
    · have : ev_i3.low = e.state.sp - 48#64 := by
        dsimp only [ev_i3]; rw [hmke]; dsimp only [mkEvent]; rw [hr_sp, hs_sp, h3_sp, h2_sp, h1_sp]
      rw [this]; exact h48_sub
    · have : ev_i4.low = e.state.sp - 48#64 := by dsimp only [ev_i4]; rw [hmke]; dsimp only [mkEvent]; rw [h4_sp, hr_sp, hs_sp, h3_sp, h2_sp, h1_sp]
      rw [this]; exact h48_sub
    · have : ev_i5.low = e.state.sp - 48#64 := by dsimp only [ev_i5]; rw [hmke]; dsimp only [mkEvent]; rw [h5_sp, h4_sp, hr_sp, hs_sp, h3_sp, h2_sp, h1_sp]
      rw [this]; exact h48_sub
    · have : ev_i6.low = e.state.sp - 48#64 := by dsimp only [ev_i6]; rw [hmke]; dsimp only [mkEvent]; rw [h6_sp, h5_sp, h4_sp, hr_sp, hs_sp, h3_sp, h2_sp, h1_sp]
      rw [this]; exact h48_sub
  have hproPC : evs_pro.map Event.pc = wordPCs e.base (List.range 9) := by
    simp only [evs_pro, ev_i0, ev_i1, ev_i2, ev_save, ev_read, ev_i3, ev_i4, ev_i5, ev_i6,
      List.map_cons, List.map_nil, eventPC e hmke, h6_pc, h5_pc, h4_pc, hr_pc, hs_pc, h3_pc, h2_pc, h1_pc, hpc0]
    simp only [wordPCs, List.range_succ, List.range_zero, List.map_append, List.map_cons, List.map_nil,
      BitVec.add_assoc, List.nil_append, show BitVec.ofNat 64 (4 * 0) = 0#64 from rfl, BitVec.add_zero]
    rfl
  exact ⟨s7, evs_pro, h7_st_eq, h7_pc_c, h7_sp_eq, h7_x0, h7_x1, h7_x2, h7_x30,
    h7_keep, h7_perm, h7_lazy, h7_out, h7_load_e, h7_load_c,
    h7_slot29, h7_slot30, h7_slot_st, h7_slot_bi, h7_slot_out,
    hwalk_pro, hev_pro_acc, hpro_calls, hpro_low, rfl,
    (floatingStep hs7).trans ((floatingStep hs6).trans ((floatingStep hs5).trans ((floatingStep hs4).trans ((floatingStep hsRead).trans ((floatingStep hsSave).trans ((floatingStep hs3).trans ((floatingStep hs2).trans (floatingStep hs1)))))))), hproPC⟩

private theorem pc_cbnz_ret (base : BitVec 64) (p : Preset) :
    base + BitVec.ofNat 64 (4 * 9) + (match p with | .mainnet => 0x58#64 | .minimal => 0x48#64) =
      base + BitVec.ofNat 64 (4 * retBase p) := by
  cases p <;> rw [BitVec.add_assoc] <;> rfl

private theorem eval_epilogue (e : Env) (_m : Lantern.Reference.Memory) (a : Args)
    (cBase : BitVec 64)
    (hprog : e.prog = Arm64.Program.ofWords e.base (linkedWords a.preset e.base cBase))
    (hmke : e.mkEvent = mkEvent)
    (h48 : 48 ≤ e.state.sp.toNat) (hal : e.state.sp.toNat % 16 = 0)
    (hsp_perm : ∀ p, e.state.sp.toNat - 48 ≤ p.toNat ∧ p.toNat < e.state.sp.toNat →
      e.state.mem.canRead p 1 = true ∧ e.state.mem.canWrite p 1 = true)
    (s0 : Arm64.State)
    (hs0_st : s0.status = .Running)
    (hs0_pc : s0.pc = e.base + BitVec.ofNat 64 (4 * retBase a.preset))
    (hs0_sp : s0.sp = e.state.sp - 48#64)
    (hs0_perm : ∀ p, s0.mem.perm p = e.state.mem.perm p)
    (hs0_lazy : ∀ p, e.state.mem.isLazyFree p = false → s0.mem.isLazyFree p = false)
    (hs0_load : e.prog.CodeLoaded s0.mem)
    (hs0_x29_mem : s0.mem.read64 (e.state.sp - 48#64) = e.state.readReg64 (.gpr 29#5))
    (hs0_x30_mem : s0.mem.read64 (e.state.sp - 40#64) = e.state.readReg64 (.gpr 30#5)) :
    ∃ (f : Arm64.State) (evs : List Event),
      DWalk e.prog e.mkEvent 0 s0 f evs ∧
      f.pc = e.state.readReg64 (.gpr 30#5) ∧
      f.sp = e.state.sp ∧
      f.status = .Running ∧
      f.mem = s0.mem ∧
      f.readReg64 (.gpr 0#5) = s0.readReg64 (.gpr 0#5) ∧
      f.readReg64 (.gpr 1#5) = s0.readReg64 (.gpr 1#5) ∧
      f.readReg64 (.gpr 29#5) = e.state.readReg64 (.gpr 29#5) ∧
      f.readReg64 (.gpr 30#5) = e.state.readReg64 (.gpr 30#5) ∧
      (∀ k, 18 ≤ k → k ≤ 28 → f.readReg64 (argReg k) = s0.readReg64 (argReg k)) ∧
      evs.flatMap Event.accesses =
        [{ write := false, address := e.state.sp - 48#64, bytes := 8 },
         { write := false, address := e.state.sp - 40#64, bytes := 8 }] ∧
      evs.length = 2 ∧
      (∀ ev ∈ evs, (e.state.sp - ev.low).toNat ≤ 48 ∧ ev.target = none) ∧
      floatingState f = floatingState s0 ∧
      evs.map Event.pc = wordPCs e.base (List.range' (retBase a.preset) 2) := by
  have hret_k : ∀ j (hj : j < 2),
      e.prog.fetchMem s0.mem (e.base + BitVec.ofNat 64 (4 * (retBase a.preset + j))) = some (retInstr j) := by
    intro j hj
    have hlt : retBase a.preset + j < (presetWords a.preset).size := by
      cases a.preset <;> simp only [retBase, presetWords, words0_size, words1_size] <;> omega
    have hne : retBase a.preset + j ≠ 8 := by cases a.preset <;> simp only [retBase] <;> omega
    rw [hprog]; rw [hprog] at hs0_load
    exact fetch_caller_ne hs0_load hlt hne (dec_ret a.preset j hj)
  have hcr_x29 : s0.mem.canRead s0.sp 8 = true := by
    rw [hs0_sp, ← BitVec.add_zero (e.state.sp - 48#64)]
    exact canRead_of_perm_mono hs0_perm hs0_lazy _ 8 (canRead8_of_stack e.state.mem e.state.sp h48 hsp_perm 0 (by omega))
  have hcr_x30 : s0.mem.canRead (s0.sp + 8#64) 8 = true := by
    rw [hs0_sp]
    exact canRead_of_perm_mono hs0_perm hs0_lazy _ 8 (canRead8_of_stack e.state.mem e.state.sp h48 hsp_perm 8 (by omega))
  have hsp_al0 : s0.spAligned = true := by
    unfold Arm64.State.spAligned; rw [hs0_sp]; exact bv64_sub48_aligned e.state.sp h48 hal
  obtain ⟨t1, ht1⟩ : ∃ t1, t1 = e.prog.evalInst irLdp s0 := ⟨_, rfl⟩
  obtain ⟨h1_st, h1_pc, h1_sp, h1_mem, _h1_ps, h1_x29, h1_x30, h1_oth⟩ :=
    step_ldp_post_sp (prog := e.prog) (s := s0) (s' := t1) ht1 hsp_al0 hcr_x29 hcr_x30 (by decide)
  obtain ⟨f, hf_def⟩ : ∃ f, f = e.prog.evalInst irRet t1 := ⟨_, rfl⟩
  have hret_f := step_ret e.prog t1
  dsimp only at hret_f; rw [← hf_def] at hret_f
  rcases hret_f with ⟨hf_pc, hf_mem, hf_st, hf_sp, hf_reg⟩
  have hpc0 : s0.pc = e.base + BitVec.ofNat 64 (4 * (retBase a.preset + 0)) := hs0_pc
  have hpc1 : t1.pc = e.base + BitVec.ofNat 64 (4 * (retBase a.preset + 1)) := by rw [h1_pc, hpc0, pc_step]
  have hst1 : t1.status = .Running := h1_st.trans hs0_st
  have hstf : f.status = .Running := hf_st.trans hst1
  have hwalk : DWalk e.prog e.mkEvent 0 s0 f [e.mkEvent (retInstr 0) s0, e.mkEvent (retInstr 1) t1] := by
    have w1 : DWalk e.prog e.mkEvent 0 t1 f [e.mkEvent (retInstr 1) t1] := by
      rw [hf_def]
      change DWalk e.prog e.mkEvent 0 t1 (e.prog.evalInst (retInstr 1) t1) [e.mkEvent (retInstr 1) t1]
      exact .last hst1 (by rw [hpc1, h1_mem]; exact hret_k 1 (by omega)) rfl
        (by change (e.prog.evalInst irRet t1).status = .Running; rw [← hf_def]; exact hstf)
    exact dwalk_step_nc_eq hs0_st (by rw [hpc0]; exact hret_k 0 (by omega)) rfl rfl ht1 w1
  refine ⟨f, _, hwalk, ?_, ?_, hstf, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, ?_,
    (floatingStep hf_def).trans (floatingStep ht1), ?_⟩
  · rw [hf_pc, h1_x30 (by decide), hs0_sp, bv64_sub48_add8, hs0_x30_mem]
  · rw [hf_sp, h1_sp, hs0_sp, show e.state.sp - 48#64 + 48#64 = e.state.sp by bv_omega]
  · rw [hf_mem, h1_mem]
  · rw [hf_reg, h1_oth 0#5 (by decide) (by decide)]
  · rw [hf_reg, h1_oth 1#5 (by decide) (by decide)]
  · rw [hf_reg, h1_x29 (by decide), hs0_sp, hs0_x29_mem]
  · rw [hf_reg, h1_x30 (by decide), hs0_sp, bv64_sub48_add8, hs0_x30_mem]
  · intro k hk1 hk2
    have hne29 : BitVec.ofNat 5 k ≠ 29#5 := by intro h; have := congrArg BitVec.toNat h; simp at this; omega
    have hne30 : BitVec.ofNat 5 k ≠ 30#5 := by intro h; have := congrArg BitVec.toNat h; simp at this; omega
    change f.readReg64 (.gpr (BitVec.ofNat 5 k)) = s0.readReg64 (.gpr (BitVec.ofNat 5 k))
    rw [hf_reg, h1_oth _ hne29 hne30]
  · rw [hmke]; dsimp only [mkEvent, retInstr, irLdp, irRet, dataAccesses, evalAddrMode, MemWidth.bytes]
    change [({ write := false, address := s0.sp, bytes := 8 } : DataAccess),
            ({ write := false, address := s0.sp + 8#64, bytes := 8 } : DataAccess)] = _
    rw [hs0_sp, bv64_sub48_add8]
  · intro ev hev
    have h48_sub : (e.state.sp - (e.state.sp - 48#64)).toNat ≤ 48 := by
      have : e.state.sp - (e.state.sp - 48#64) = 48#64 := by bv_omega
      rw [this]; decide
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl <;> rw [hmke]
    · exact ⟨by dsimp only [mkEvent]; rw [hs0_sp]; exact h48_sub, rfl⟩
    · exact ⟨by dsimp only [mkEvent]; rw [h1_sp, hs0_sp]; bv_omega, rfl⟩

  · simp only [List.map_cons, List.map_nil, eventPC e hmke, hpc0, hpc1]
    cases a.preset <;> rfl

private theorem fetch_mainnet_word (e : Env) (a : Args) (cBase : BitVec 64)
    (hpr : a.preset = .mainnet)
    (hprog : e.prog = Arm64.Program.ofWords e.base (linkedWords a.preset e.base cBase))
    {mem : Arm64.Memory} (hload : e.prog.CodeLoaded mem)
    (k : Nat) (hk : k < words0.size) (hne : k ≠ 8) {inst : Arm64.Instr}
    (hd : Arm64.decode words0[k] = some inst) :
    e.prog.fetchMem mem (e.base + BitVec.ofNat 64 (4 * k)) = some inst := by
  rw [hprog]; rw [hprog] at hload
  revert hload hk hd
  rw [hpr]
  exact fun hl hk' hd' => fetch_caller_ne hl hk' hne hd'

private theorem fetch_minimal_word (e : Env) (a : Args) (cBase : BitVec 64)
    (hpr : a.preset = .minimal)
    (hprog : e.prog = Arm64.Program.ofWords e.base (linkedWords a.preset e.base cBase))
    {mem : Arm64.Memory} (hload : e.prog.CodeLoaded mem)
    (k : Nat) (hk : k < words1.size) (hne : k ≠ 8) {inst : Arm64.Instr}
    (hd : Arm64.decode words1[k] = some inst) :
    e.prog.fetchMem mem (e.base + BitVec.ofNat 64 (4 * k)) = some inst := by
  rw [hprog]; rw [hprog] at hload
  revert hload hk hd
  rw [hpr]
  exact fun hl hk' hd' => fetch_caller_ne hl hk' hne hd'

private theorem bv64_sub_ofNat_eq {x y : Nat} (hle : y ≤ x) (hx : x < 2 ^ 64) :
    BitVec.ofNat 64 x - BitVec.ofNat 64 y = BitVec.ofNat 64 (x - y) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt (by omega : y < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : x - y < 2 ^ 64)]
  rw [show 2 ^ 64 - y + x = (x - y) + 2 ^ 64 * 1 by omega, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (by omega)]


private def limitWord (m : Lantern.Reference.Memory) (a : Args) (total : Nat) : BitVec 64 :=
  BitVec.ofNat 64 ((if total ≤ GetBuilderBidLimit.builderBalance m a then
    GetBuilderBidLimit.builderBalance m a - total else 0) / GetBuilderBidLimit.ethToGwei)

set_option maxHeartbeats 1800000 in
private theorem eval_tail (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (cBase : BitVec 64)
    (hent : spec.entry m a)
    (hprog : e.prog = Arm64.Program.ofWords e.base (linkedWords a.preset e.base cBase))
    (hmke : e.mkEvent = mkEvent)
    (h48 : 48 ≤ e.state.sp.toNat) (hal : e.state.sp.toNat % 16 = 0)
    (hsp_perm : ∀ p, e.state.sp.toNat - 48 ≤ p.toNat ∧ p.toNat < e.state.sp.toNat →
      e.state.mem.canRead p 1 = true ∧ e.state.mem.canWrite p 1 = true)
    (hsp_nonread : ∀ p, stack e p → ¬spec.readable m a p)
    (hread_perm : ∀ p, spec.readable m a p → e.state.mem.canRead p 1 = true)
    (hout_fit : Fits a.out 8)
    (hout_write : e.state.mem.canWrite (addr a.out) 8 = true)
    (hout_code : ∀ p, Within a.out 8 p → ¬image e p)
    (hout_stack : ∀ p, Within a.out 8 p → ¬stack e p)
    (hstack_eq : e.stackBytes = 48)
    (htext : e.textBytes = 4 * (presetWords a.preset).size)
    (s0 : Arm64.State)
    (hs0_st : s0.status = .Running)
    (hs0_pc : s0.pc = e.base + BitVec.ofNat 64 (4 * tailBase a.preset))
    (hs0_sp : s0.sp = e.state.sp - 48#64)
    (hs0_perm : ∀ p, s0.mem.perm p = e.state.mem.perm p)
    (hs0_lazy : ∀ p, e.state.mem.isLazyFree p = false → s0.mem.isLazyFree p = false)
    (hs0_load : e.prog.CodeLoaded s0.mem)
    (hs0_out : ∀ p, ¬stack e p → s0.mem.read8 p = m p)
    (hs0_x9 : s0.readReg64 (.gpr 9#5) = addr a.state)
    (hs0_x10 : s0.readReg64 (.gpr 10#5) = BitVec.ofNat 64 a.builderIndex)
    (hs0_x11 : s0.readReg64 (.gpr 11#5) = BitVec.ofNat 64 (GetBuilderBidLimit.buildersPartOffset m a))
    (total : Nat) (htot_lt : total < 2 ^ 64)
    (hs0_pend_mem : s0.mem.read64 (e.state.sp - 24#64) = BitVec.ofNat 64 total)
    (hs0_x29_mem : s0.mem.read64 (e.state.sp - 48#64) = e.state.readReg64 (.gpr 29#5))
    (hs0_out_mem : s0.mem.read64 (e.state.sp - 8#64) = addr a.out)
    (hs0_x30_mem : s0.mem.read64 (e.state.sp - 40#64) = e.state.readReg64 (.gpr 30#5)) :
    ∃ (f : Arm64.State) (evs : List Event),
      DWalk e.prog e.mkEvent 0 s0 f evs ∧
      f.pc = e.state.readReg64 (.gpr 30#5) ∧
      f.sp = e.state.sp ∧
      f.status = .Running ∧
      f.mem = s0.mem.write64 (addr a.out) (limitWord m a total) ∧
      f.readReg64 (.gpr 0#5) = 0#64 ∧
      f.readReg64 (.gpr 1#5) = BitVec.ofNat 64
        ((if total ≤ GetBuilderBidLimit.builderBalance m a then GetBuilderBidLimit.builderBalance m a - total else 0) /
          GetBuilderBidLimit.ethToGwei) ∧
      f.readReg64 (.gpr 29#5) = e.state.readReg64 (.gpr 29#5) ∧
      f.readReg64 (.gpr 30#5) = e.state.readReg64 (.gpr 30#5) ∧
      (∀ k, 18 ≤ k → k ≤ 28 → f.readReg64 (argReg k) = s0.readReg64 (argReg k)) ∧
      evs.flatMap Event.accesses =
        [{ write := false, address := addr (GetBuilderBidLimit.builderAddr m a a.builderIndex + GetBuilderBidLimit.builderBalanceOffset), bytes := 8 },
         { write := false, address := e.state.sp - 24#64, bytes := 8 },
         { write := false, address := e.state.sp - 8#64, bytes := 8 },
         { write := true, address := addr a.out, bytes := 8 },
         { write := false, address := e.state.sp - 48#64, bytes := 8 },
         { write := false, address := e.state.sp - 40#64, bytes := 8 }] ∧
      evs.length = 15 ∧
      (∀ ev ∈ evs, (e.state.sp - ev.low).toNat ≤ 48 ∧ ev.target = none) ∧
      floatingState f = floatingState s0 ∧
      evs.map Event.pc = wordPCs e.base (List.range' (tailBase a.preset) 15) := by
  have hfk : ∀ mem, e.prog.CodeLoaded mem → ∀ k (hk : k < (presetWords a.preset).size) (_hne : k ≠ 8) {inst : Arm64.Instr},
      Arm64.decode ((presetWords a.preset)[k]'hk) = some inst →
      e.prog.fetchMem mem (e.base + BitVec.ofNat 64 (4 * k)) = some inst := by
    intro mem loaded k hk hne inst hdec
    rw [hprog]; rw [hprog] at loaded
    exact fetch_caller_ne loaded hk hne hdec
  have htail_k : ∀ mem, e.prog.CodeLoaded mem → ∀ j (hj : j < 13),
      e.prog.fetchMem mem (e.base + BitVec.ofNat 64 (4 * (tailBase a.preset + j))) = some (tailInstr j) := by
    intro mem loaded j hj
    have hlt : tailBase a.preset + j < (presetWords a.preset).size := by
      cases a.preset <;> simp only [tailBase, presetWords, words0_size, words1_size] <;> omega
    have hne : tailBase a.preset + j ≠ 8 := by cases a.preset <;> simp only [tailBase] <;> omega
    exact hfk mem loaded (tailBase a.preset + j) hlt hne (dec_tail a.preset j hj)
  have hret_k : ∀ mem, e.prog.CodeLoaded mem → ∀ j (hj : j < 2),
      e.prog.fetchMem mem (e.base + BitVec.ofNat 64 (4 * (retBase a.preset + j))) = some (retInstr j) := by
    intro mem loaded j hj
    have hlt : retBase a.preset + j < (presetWords a.preset).size := by
      cases a.preset <;> simp only [retBase, presetWords, words0_size, words1_size] <;> omega
    have hne : retBase a.preset + j ≠ 8 := by cases a.preset <;> simp only [retBase] <;> omega
    exact hfk mem loaded (retBase a.preset + j) hlt hne (dec_ret a.preset j hj)
  have hret_pc : tailBase a.preset + 13 = retBase a.preset := by cases a.preset <;> rfl
  have hfit_st : Fits a.state (GetBuilderBidLimit.beaconStateMinBytes a.preset) := hent.2.1
  have hfit_b : Fits (a.state + GetBuilderBidLimit.buildersPartOffset m a)
      (GetBuilderBidLimit.builderMemBytes * GetBuilderBidLimit.buildersCount m a) := hent.2.2.2.2.2.2.2.1
  have hidxLt : a.builderIndex < GetBuilderBidLimit.buildersCount m a := hent.2.2.2.2.2.2.2.2
  have hm_le : GetBuilderBidLimit.builderMemBytes * a.builderIndex + GetBuilderBidLimit.builderMemBytes ≤
      GetBuilderBidLimit.builderMemBytes * GetBuilderBidLimit.buildersCount m a := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hidxLt
  have hbal_lt : GetBuilderBidLimit.builderBalance m a < 2 ^ 64 := by
    unfold GetBuilderBidLimit.builderBalance; exact u64At_lt _ _
  have hbi_lt : a.builderIndex < 2 ^ 64 := by
    have hcnt_lt : GetBuilderBidLimit.buildersCount m a < 2 ^ 64 := by
      unfold GetBuilderBidLimit.buildersCount; exact u64At_lt _ _
    omega
  have hbmem : GetBuilderBidLimit.builderMemBytes = 96 := rfl
  have hm_le' : a.builderIndex * 96 + 96 ≤ GetBuilderBidLimit.builderMemBytes * GetBuilderBidLimit.buildersCount m a := by
    rw [Nat.mul_comm a.builderIndex 96, ← hbmem]; exact hm_le
  have hb_base_ea : addr a.state + BitVec.ofNat 64 (GetBuilderBidLimit.buildersPartOffset m a) =
      addr (a.state + GetBuilderBidLimit.buildersPartOffset m a) := by
    unfold Fits at hfit_b; exact addr_add_nat _ _ (by omega)
  have hb_mul_ea : addr (a.state + GetBuilderBidLimit.buildersPartOffset m a) +
      BitVec.ofNat 64 a.builderIndex * 0x60#64 =
      addr (GetBuilderBidLimit.builderAddr m a a.builderIndex) := by
    apply BitVec.eq_of_toNat_eq
    unfold GetBuilderBidLimit.builderAddr Fits at *
    have hprod_lt : a.builderIndex * 96 < 2 ^ 64 := by omega
    have hsum_lt : a.state + GetBuilderBidLimit.buildersPartOffset m a + a.builderIndex * 96 < 2 ^ 64 := by omega
    have hs0_lt : a.state + GetBuilderBidLimit.buildersPartOffset m a < 2 ^ 64 := by omega
    simp only [addr]
    rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hbi_lt, Nat.mod_eq_of_lt (by omega : 96 < 2 ^ 64),
        Nat.mod_eq_of_lt hprod_lt, Nat.mod_eq_of_lt hs0_lt,
        Nat.mod_eq_of_lt hsum_lt, Nat.mod_eq_of_lt (by rw [hbmem, Nat.mul_comm 96 a.builderIndex]; exact hsum_lt),
        hbmem, Nat.mul_comm 96 a.builderIndex]
  have hb_bal_ea : addr (GetBuilderBidLimit.builderAddr m a a.builderIndex) + 0x48#64 =
      addr (GetBuilderBidLimit.builderAddr m a a.builderIndex + GetBuilderBidLimit.builderBalanceOffset) := by
    unfold GetBuilderBidLimit.builderAddr GetBuilderBidLimit.builderBalanceOffset Fits at *
    rw [show (0x48#64 : BitVec 64) = BitVec.ofNat 64 72 from rfl]
    exact addr_add_nat _ _ (by omega)
  have hbal_fit : Fits (GetBuilderBidLimit.builderAddr m a a.builderIndex + GetBuilderBidLimit.builderBalanceOffset) 8 := by
    unfold GetBuilderBidLimit.builderAddr GetBuilderBidLimit.builderBalanceOffset Fits at *
    have hbmem : GetBuilderBidLimit.builderMemBytes = 96 := rfl; omega
  have hbal_within : ∀ j < 8,
      Within (a.state + GetBuilderBidLimit.buildersPartOffset m a)
        (GetBuilderBidLimit.builderMemBytes * GetBuilderBidLimit.buildersCount m a)
        (addr (GetBuilderBidLimit.builderAddr m a a.builderIndex + GetBuilderBidLimit.builderBalanceOffset + j)) := by
    intro j hj
    unfold GetBuilderBidLimit.builderAddr GetBuilderBidLimit.builderBalanceOffset Within addr Fits at *
    have hbmem : GetBuilderBidLimit.builderMemBytes = 96 := rfl
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  have hcr_bal : s0.mem.canRead
      (addr (GetBuilderBidLimit.builderAddr m a a.builderIndex + GetBuilderBidLimit.builderBalanceOffset)) 8 = true :=
    canRead8_of_within s0.mem (a.state + GetBuilderBidLimit.buildersPartOffset m a)
      (GetBuilderBidLimit.builderMemBytes * GetBuilderBidLimit.buildersCount m a)
      (fun p hp => canRead_of_perm_mono hs0_perm hs0_lazy p 1 (hread_perm p (Or.inr (Or.inr hp))))
      _ hbal_fit hbal_within
  have hbal_read64 : s0.mem.read64
      (addr (GetBuilderBidLimit.builderAddr m a a.builderIndex + GetBuilderBidLimit.builderBalanceOffset)) =
      BitVec.ofNat 64 (GetBuilderBidLimit.builderBalance m a) := by
    have hm_bal : ∀ j < 8,
        s0.mem.read8 (addr (GetBuilderBidLimit.builderAddr m a a.builderIndex + GetBuilderBidLimit.builderBalanceOffset + j)) =
        m (addr (GetBuilderBidLimit.builderAddr m a a.builderIndex + GetBuilderBidLimit.builderBalanceOffset + j)) := by
      intro j hj; apply hs0_out; intro hst
      exact hsp_nonread _ hst (Or.inr (Or.inr (hbal_within j hj)))
    apply BitVec.eq_of_toNat_eq
    rw [read64_toNat_eq_u64At s0.mem (fun p => s0.mem.read8 p) (fun _ => rfl)]
    unfold GetBuilderBidLimit.builderBalance at hbal_lt ⊢
    rw [u64At_eq_of_agree hm_bal, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbal_lt]
  have hcr_pend : s0.mem.canRead (e.state.sp - 24#64) 8 = true := by
    rw [← bv64_sub48_add24 e.state.sp]
    exact canRead_of_perm_mono hs0_perm hs0_lazy _ 8 (canRead8_of_stack e.state.mem e.state.sp h48 hsp_perm 24 (by omega))
  have hcr_x29 : s0.mem.canRead (e.state.sp - 48#64) 8 = true := by
    rw [← BitVec.add_zero (e.state.sp - 48#64)]
    exact canRead_of_perm_mono hs0_perm hs0_lazy _ 8 (canRead8_of_stack e.state.mem e.state.sp h48 hsp_perm 0 (by omega))
  have hcr_x30 : s0.mem.canRead (e.state.sp - 40#64) 8 = true := by
    rw [← bv64_sub48_add8 e.state.sp]
    exact canRead_of_perm_mono hs0_perm hs0_lazy _ 8 (canRead8_of_stack e.state.mem e.state.sp h48 hsp_perm 8 (by omega))
  have hsp_al0 : s0.spAligned = true := by
    unfold Arm64.State.spAligned; rw [hs0_sp]; exact bv64_sub48_aligned e.state.sp h48 hal
  -- j=0: itAddBase
  obtain ⟨t1, ht1⟩ : ∃ t1, t1 = e.prog.evalInst itAddBase s0 := ⟨_, rfl⟩
  obtain ⟨h1_pc, h1_mem, h1_st, h1_sp, _h1_ps, h1_x11, h1_oth⟩ :=
    step_add_shift e.prog s0 11#5 9#5 11#5 (by decide)
  rw [← ht1] at h1_pc h1_mem h1_st h1_sp h1_x11 h1_oth
  have h1_x11' : t1.readReg64 (.gpr 11#5) = addr (a.state + GetBuilderBidLimit.buildersPartOffset m a) := by
    rw [h1_x11, hs0_x9, hs0_x11, hb_base_ea]
  have h1_x10' : t1.readReg64 (.gpr 10#5) = BitVec.ofNat 64 a.builderIndex := by
    rw [h1_oth 10#5 (by decide), hs0_x10]
  -- j=1: itMov60
  obtain ⟨t2, ht2⟩ : ∃ t2, t2 = e.prog.evalInst itMov60 t1 := ⟨_, rfl⟩
  obtain ⟨h2_pc, h2_mem, h2_st, h2_sp, _h2_ps, h2_x12, h2_oth⟩ :=
    step_movz e.prog t1 12#5 (by decide) 0x0060#16
  rw [← ht2] at h2_pc h2_mem h2_st h2_sp h2_x12 h2_oth
  -- j=2: itMadd
  obtain ⟨t3, ht3⟩ : ∃ t3, t3 = e.prog.evalInst itMadd t2 := ⟨_, rfl⟩
  obtain ⟨h3_pc, h3_mem, h3_st, h3_sp, _h3_ps, h3_x11, h3_oth⟩ :=
    step_madd e.prog t2 11#5 10#5 12#5 11#5 (by decide)
  rw [← ht3] at h3_pc h3_mem h3_st h3_sp h3_x11 h3_oth
  have h3_x11' : t3.readReg64 (.gpr 11#5) = addr (GetBuilderBidLimit.builderAddr m a a.builderIndex) := by
    rw [h3_x11, h2_oth 11#5 (by decide), h2_oth 10#5 (by decide), h2_x12, h1_x11', h1_x10']
    exact hb_mul_ea
  -- j=3: itLdrBal
  obtain ⟨t4, ht4⟩ : ∃ t4, t4 = e.prog.evalInst itLdrBal t3 := ⟨_, rfl⟩
  have hea_bal3 : t3.readReg64 (.gpr 11#5) + 0x48#64 =
      addr (GetBuilderBidLimit.builderAddr m a a.builderIndex + GetBuilderBidLimit.builderBalanceOffset) := by
    rw [h3_x11', hb_bal_ea]
  have hcr_bal3 : t3.mem.canRead
      (addr (GetBuilderBidLimit.builderAddr m a a.builderIndex + GetBuilderBidLimit.builderBalanceOffset)) 8 = true := by
    rw [h3_mem, h2_mem, h1_mem]; exact hcr_bal
  obtain ⟨h4_pc, h4_mem, h4_st, h4_sp, _h4_ps, h4_x11, h4_oth⟩ :=
    step_ldr_off e.prog t3 11#5 11#5 (by decide) 0x48#64 _ hea_bal3 hcr_bal3
  rw [← ht4] at h4_pc h4_mem h4_st h4_sp h4_x11 h4_oth
  have h4_x11' : t4.readReg64 (.gpr 11#5) = BitVec.ofNat 64 (GetBuilderBidLimit.builderBalance m a) := by
    rw [h4_x11, h3_mem, h2_mem, h1_mem]; exact hbal_read64
  -- j=4: itLdrPend
  obtain ⟨t5, ht5⟩ : ∃ t5, t5 = e.prog.evalInst itLdrPend t4 := ⟨_, rfl⟩
  have hsp4 : t4.sp = e.state.sp - 48#64 := by rw [h4_sp, h3_sp, h2_sp, h1_sp, hs0_sp]
  have hsp_al4 : t4.spAligned = true := by unfold Arm64.State.spAligned; rw [hsp4]; exact bv64_sub48_aligned e.state.sp h48 hal
  have hcr_pend4 : t4.mem.canRead (t4.sp + 24#64) 8 = true := by
    rw [h4_mem, h3_mem, h2_mem, h1_mem, hsp4, bv64_sub48_add24]; exact hcr_pend
  obtain ⟨h5_st, h5_pc, h5_sp, h5_mem, _h5_ps, h5_x12, h5_oth⟩ :=
    step_ldr_sp_off (prog := e.prog) (s := t4) (s' := t5) ht5 hsp_al4 hcr_pend4
  have h5_x12' : t5.readReg64 (.gpr 12#5) = BitVec.ofNat 64 total := by
    rw [h5_x12 (by decide), h4_mem, h3_mem, h2_mem, h1_mem, hsp4, bv64_sub48_add24]; exact hs0_pend_mem
  have h5_x11' : t5.readReg64 (.gpr 11#5) = BitVec.ofNat 64 (GetBuilderBidLimit.builderBalance m a) := by
    rw [h5_oth 11#5 (by decide), h4_x11']
  -- j=5: itSubs
  obtain ⟨t6, ht6⟩ : ∃ t6, t6 = e.prog.evalInst itSubs t5 := ⟨_, rfl⟩
  obtain ⟨h6_pc, h6_mem, h6_st, h6_sp, h6_x11, h6_psc, h6_oth⟩ :=
    step_subs_reg e.prog t5 11#5 (by decide) 11#5 12#5
  rw [← ht6] at h6_pc h6_mem h6_st h6_sp h6_x11 h6_psc h6_oth
  have h6_psc' : t6.pstate.c = decide (total ≤ GetBuilderBidLimit.builderBalance m a) := by
    rw [h6_psc, h5_x11', h5_x12', BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt htot_lt, Nat.mod_eq_of_lt hbal_lt]
  -- j=6: itCsel
  obtain ⟨t7, ht7⟩ : ∃ t7, t7 = e.prog.evalInst itCsel t6 := ⟨_, rfl⟩
  obtain ⟨h7_pc, h7_mem, h7_st, h7_sp, h7_x11, h7_oth⟩ := step_csel_hs_xzr_x11 e.prog t6
  rw [← ht7] at h7_pc h7_mem h7_st h7_sp h7_x11 h7_oth
  have h7_x11' : t7.readReg64 (.gpr 11#5) =
      BitVec.ofNat 64 (if total ≤ GetBuilderBidLimit.builderBalance m a then
        GetBuilderBidLimit.builderBalance m a - total else 0) := by
    rw [h7_x11, h6_psc', h6_x11, h5_x11', h5_x12']
    by_cases hle : total ≤ GetBuilderBidLimit.builderBalance m a
    · simp only [hle, decide_true, ↓reduceIte]; exact bv64_sub_ofNat_eq hle hbal_lt
    · simp [hle]
  -- j=7: itMovLo
  obtain ⟨t8, ht8⟩ : ∃ t8, t8 = e.prog.evalInst itMovLo t7 := ⟨_, rfl⟩
  obtain ⟨h8_pc, h8_mem, h8_st, h8_sp, _h8_ps, h8_x12, h8_oth⟩ :=
    step_movz e.prog t7 12#5 (by decide) 0xca00#16
  rw [← ht8] at h8_pc h8_mem h8_st h8_sp h8_x12 h8_oth
  -- j=8: itMovHi
  obtain ⟨t9, ht9⟩ : ∃ t9, t9 = e.prog.evalInst itMovHi t8 := ⟨_, rfl⟩
  obtain ⟨h9_pc, h9_mem, h9_st, h9_sp, _h9_ps, h9_x12, h9_oth⟩ :=
    step_movk16 e.prog t8 12#5 (by decide) 0x3b9a#16
  rw [← ht9] at h9_pc h9_mem h9_st h9_sp h9_x12 h9_oth
  have h9_x12' : t9.readReg64 (.gpr 12#5) = BitVec.ofNat 64 GetBuilderBidLimit.ethToGwei := by
    rw [h9_x12, h8_x12]; decide
  have h9_x12_nz : t9.readReg64 (.gpr 12#5) ≠ 0#64 := by rw [h9_x12']; decide
  have h9_x11' : t9.readReg64 (.gpr 11#5) =
      BitVec.ofNat 64 (if total ≤ GetBuilderBidLimit.builderBalance m a then
        GetBuilderBidLimit.builderBalance m a - total else 0) := by
    rw [h9_oth 11#5 (by decide), h8_oth 11#5 (by decide), h7_x11']
  -- j=9: itUdiv
  obtain ⟨t10, ht10⟩ : ∃ t10, t10 = e.prog.evalInst itUdiv t9 := ⟨_, rfl⟩
  obtain ⟨h10_pc, h10_mem, h10_st, h10_sp, _h10_ps, h10_x1, h10_oth⟩ :=
    step_udiv e.prog 1#5 11#5 12#5 t9 (by decide) h9_x12_nz
  rw [← ht10] at h10_pc h10_mem h10_st h10_sp h10_x1 h10_oth
  have h10_x1' : t10.readReg64 (.gpr 1#5) = BitVec.ofNat 64
      ((if total ≤ GetBuilderBidLimit.builderBalance m a then
        GetBuilderBidLimit.builderBalance m a - total else 0) / GetBuilderBidLimit.ethToGwei) := by
    have hlt_diff : (if total ≤ GetBuilderBidLimit.builderBalance m a then
        GetBuilderBidLimit.builderBalance m a - total else 0) < 2 ^ 64 := by
      split <;> omega
    have heth_lt : GetBuilderBidLimit.ethToGwei < 2 ^ 64 := by decide
    rw [h10_x1, h9_x11', h9_x12', BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hlt_diff, Nat.mod_eq_of_lt heth_lt]
  have ht10_mem : t10.mem = s0.mem := by
    rw [h10_mem, h9_mem, h8_mem, h7_mem, h6_mem, h5_mem, h4_mem, h3_mem, h2_mem, h1_mem]
  have ht10_sp : t10.sp = e.state.sp - 48#64 := by
    rw [h10_sp, h9_sp, h8_sp, h7_sp, h6_sp, h5_sp, hsp4]
  have h10_align : t10.spAligned = true := by
    unfold Arm64.State.spAligned; rw [ht10_sp]; exact bv64_sub48_aligned e.state.sp h48 hal
  have h10_read : t10.mem.canRead (t10.sp + 40#64) 8 = true := by
    rw [ht10_mem, ht10_sp]
    exact canRead_of_perm_mono hs0_perm hs0_lazy _ 8
      (canRead8_of_stack e.state.mem e.state.sp h48 hsp_perm 40 (by omega))
  obtain ⟨tOut, htOut⟩ : ∃ tOut, tOut = e.prog.evalInst itLdrOut t10 := ⟨_, rfl⟩
  obtain ⟨hOut_st, hOut_pc, hOut_sp, hOut_mem, _, hOut_x9, hOut_oth⟩ :=
    step_ldr_sp_off htOut h10_align h10_read
  have haddrOut : tOut.readReg64 (.gpr 9#5) + 0#64 = addr a.out := by
    rw [hOut_x9 (by decide), ht10_mem, ht10_sp, bv64_sub48_add40, hs0_out_mem, BitVec.add_zero]
  have hvalOut : tOut.readReg64 (.gpr 1#5) = limitWord m a total := by
    rw [hOut_oth _ (by decide)]
    exact h10_x1'
  have hcanWrite : tOut.mem.canWrite (addr a.out) 8 = true := by
    rw [hOut_mem, ht10_mem, canWrite_of_perm_eq hs0_perm]
    exact hout_write
  obtain ⟨tStore, htStore⟩ : ∃ tStore, tStore = e.prog.evalInst itWriteOut tOut := ⟨_, rfl⟩
  obtain ⟨hStore_pc, hStore_mem, hStore_st, hStore_sp, hStore_oth⟩ :=
    htStore ▸ step_str_off e.prog tOut 1#5 9#5 0#64 _ _ haddrOut hvalOut hcanWrite
  have htStore_mem : tStore.mem = s0.mem.write64 (addr a.out) (limitWord m a total) := by
    rw [hStore_mem, hOut_mem, ht10_mem]
  have htStore_load : e.prog.CodeLoaded tStore.mem := by
    rw [htStore_mem]
    have hb : e.prog.base = e.base := by rw [hprog]; rfl
    have hlen : e.prog.code.length = e.textBytes := by
      rw [hprog, ofWords_code_length, linkedWords, Array.length_toList, linkedArr_size, htext]
    exact codeLoaded_write64_outside hs0_load hb hlen _ _ hout_fit hout_code
  have hsaved_slot (d : Nat) (dlo : 8 ≤ d) (dhi : d ≤ 48) :
      (s0.mem.write64 (addr a.out) (limitWord m a total)).read64 (e.state.sp - BitVec.ofNat 64 d) =
        s0.mem.read64 (e.state.sp - BitVec.ofNat 64 d) := by
    apply read64_write64_disjoint
    intro j hj k hk eq
    have hsp : stack e (e.state.sp - BitVec.ofNat 64 d + BitVec.ofNat 64 j) := by
      unfold stack; rw [hstack_eq]
      exact bv64_sub48_slot_mem h48 dlo dhi hj
    have hout : Within a.out 8 (addr a.out + BitVec.ofNat 64 k) := by
      rw [addr_add_nat _ _ (by unfold Fits at hout_fit; omega)]
      unfold Within addr
      have hfit := hout_fit
      unfold Fits at hfit
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega
    exact hout_stack _ hout (eq ▸ hsp)
  -- j=12: itMov0
  obtain ⟨t11, ht11⟩ : ∃ t11, t11 = e.prog.evalInst itMov0 tStore := ⟨_, rfl⟩
  obtain ⟨h11_pc, h11_mem, h11_st, h11_sp, _h11_ps, h11_x0, h11_oth⟩ :=
    step_movz e.prog tStore 0#5 (by decide) 0#16
  rw [← ht11] at h11_pc h11_mem h11_st h11_sp h11_x0 h11_oth
  -- ret 0: irLdp
  obtain ⟨t12, ht12⟩ : ∃ t12, t12 = e.prog.evalInst irLdp t11 := ⟨_, rfl⟩
  have hmem_t11 : t11.mem = tStore.mem := h11_mem
  have hsp_out : tOut.sp = e.state.sp - 48#64 := hOut_sp.trans ht10_sp
  have hsp_store : tStore.sp = e.state.sp - 48#64 := hStore_sp.trans hsp_out
  have hsp_t11 : t11.sp = e.state.sp - 48#64 := h11_sp.trans hsp_store
  have hsp_al11 : t11.spAligned = true := by
    unfold Arm64.State.spAligned; rw [hsp_t11]; exact bv64_sub48_aligned e.state.sp h48 hal
  have hpermStore : ∀ p, t11.mem.perm p = s0.mem.perm p := by
    intro p; rw [hmem_t11, htStore_mem, perm_write64]
  have hlazyStore : ∀ p, s0.mem.isLazyFree p = false → t11.mem.isLazyFree p = false := by
    intro p h; rw [hmem_t11, htStore_mem]
    exact isLazyFree_write64_false _ _ _ _ h
  have hcr_x29_11 : t11.mem.canRead t11.sp 8 = true := by
    rw [hsp_t11]; exact canRead_of_perm_mono hpermStore hlazyStore _ 8 hcr_x29
  have hcr_x30_11 : t11.mem.canRead (t11.sp + 8#64) 8 = true := by
    rw [hsp_t11, bv64_sub48_add8]; exact canRead_of_perm_mono hpermStore hlazyStore _ 8 hcr_x30
  obtain ⟨h12_st, h12_pc, h12_sp, h12_mem, _h12_ps, h12_x29, h12_x30, h12_oth⟩ :=
    step_ldp_post_sp (prog := e.prog) (s := t11) (s' := t12) ht12 hsp_al11 hcr_x29_11 hcr_x30_11 (by decide)
  -- ret 1: irRet
  obtain ⟨f, hf_def⟩ : ∃ f, f = e.prog.evalInst irRet t12 := ⟨_, rfl⟩
  have hret_f := step_ret e.prog t12
  dsimp only at hret_f; rw [← hf_def] at hret_f
  rcases hret_f with ⟨hf_pc, hf_mem, hf_st, hf_sp, hf_reg⟩
  -- PCs, running, mem, regs
  have hpc0 : s0.pc = e.base + BitVec.ofNat 64 (4 * (tailBase a.preset + 0)) := hs0_pc
  have hpc1 : t1.pc = e.base + BitVec.ofNat 64 (4 * (tailBase a.preset + 1)) := by rw [h1_pc, hpc0, pc_step]
  have hpc2 : t2.pc = e.base + BitVec.ofNat 64 (4 * (tailBase a.preset + 2)) := by rw [h2_pc, hpc1, pc_step]
  have hpc3 : t3.pc = e.base + BitVec.ofNat 64 (4 * (tailBase a.preset + 3)) := by rw [h3_pc, hpc2, pc_step]
  have hpc4 : t4.pc = e.base + BitVec.ofNat 64 (4 * (tailBase a.preset + 4)) := by rw [h4_pc, hpc3, pc_step]
  have hpc5 : t5.pc = e.base + BitVec.ofNat 64 (4 * (tailBase a.preset + 5)) := by rw [h5_pc, hpc4, pc_step]
  have hpc6 : t6.pc = e.base + BitVec.ofNat 64 (4 * (tailBase a.preset + 6)) := by rw [h6_pc, hpc5, pc_step]
  have hpc7 : t7.pc = e.base + BitVec.ofNat 64 (4 * (tailBase a.preset + 7)) := by rw [h7_pc, hpc6, pc_step]
  have hpc8 : t8.pc = e.base + BitVec.ofNat 64 (4 * (tailBase a.preset + 8)) := by rw [h8_pc, hpc7, pc_step]
  have hpc9 : t9.pc = e.base + BitVec.ofNat 64 (4 * (tailBase a.preset + 9)) := by rw [h9_pc, hpc8, pc_step]
  have hpc10 : t10.pc = e.base + BitVec.ofNat 64 (4 * (tailBase a.preset + 10)) := by rw [h10_pc, hpc9, pc_step]
  have hpcOut : tOut.pc = e.base + BitVec.ofNat 64 (4 * (tailBase a.preset + 11)) := by
    rw [hOut_pc, hpc10, pc_step]
  have hpcStore : tStore.pc = e.base + BitVec.ofNat 64 (4 * (tailBase a.preset + 12)) := by
    rw [hStore_pc, hpcOut, pc_step]
  have hpc11 : t11.pc = e.base + BitVec.ofNat 64 (4 * (retBase a.preset + 0)) := by
    rw [h11_pc, hpcStore, pc_step, hret_pc]; rfl
  have hpc12 : t12.pc = e.base + BitVec.ofNat 64 (4 * (retBase a.preset + 1)) := by rw [h12_pc, hpc11, pc_step]
  have hst1 : t1.status = .Running := h1_st.trans hs0_st
  have hst2 : t2.status = .Running := h2_st.trans hst1
  have hst3 : t3.status = .Running := h3_st.trans hst2
  have hst4 : t4.status = .Running := h4_st.trans hst3
  have hst5 : t5.status = .Running := h5_st.trans hst4
  have hst6 : t6.status = .Running := h6_st.trans hst5
  have hst7 : t7.status = .Running := h7_st.trans hst6
  have hst8 : t8.status = .Running := h8_st.trans hst7
  have hst9 : t9.status = .Running := h9_st.trans hst8
  have hst10 : t10.status = .Running := h10_st.trans hst9
  have hstOut : tOut.status = .Running := hOut_st.trans hst10
  have hstStore : tStore.status = .Running := hStore_st.trans hstOut
  have hst11 : t11.status = .Running := h11_st.trans hstStore
  have hst12 : t12.status = .Running := h12_st.trans hst11
  have hstf : f.status = .Running := hf_st.trans hst12
  have hwalk : DWalk e.prog e.mkEvent 0 s0 f
      [e.mkEvent (tailInstr 0) s0, e.mkEvent (tailInstr 1) t1, e.mkEvent (tailInstr 2) t2,
       e.mkEvent (tailInstr 3) t3, e.mkEvent (tailInstr 4) t4, e.mkEvent (tailInstr 5) t5,
       e.mkEvent (tailInstr 6) t6, e.mkEvent (tailInstr 7) t7, e.mkEvent (tailInstr 8) t8,
       e.mkEvent (tailInstr 9) t9, e.mkEvent (tailInstr 10) t10, e.mkEvent (tailInstr 11) tOut,
       e.mkEvent (tailInstr 12) tStore, e.mkEvent (retInstr 0) t11,
       e.mkEvent (retInstr 1) t12] := by
    have w12 : DWalk e.prog e.mkEvent 0 t12 f [e.mkEvent (retInstr 1) t12] := by
      rw [hf_def]
      change DWalk e.prog e.mkEvent 0 t12 (e.prog.evalInst (retInstr 1) t12) [e.mkEvent (retInstr 1) t12]
      exact .last hst12 (by rw [hpc12, h12_mem, hmem_t11]; exact hret_k _ htStore_load 1 (by omega)) rfl
        (by change (e.prog.evalInst irRet t12).status = .Running; rw [← hf_def]; exact hstf)
    have w11 := dwalk_step_nc_eq hst11 (by rw [hpc11, hmem_t11]; exact hret_k _ htStore_load 0 (by omega)) rfl rfl ht12 w12
    have wStore := dwalk_step_nc_eq hstStore
      (by rw [hpcStore]; exact htail_k _ htStore_load 12 (by omega)) rfl rfl ht11 w11
    have wOut := dwalk_step_nc_eq hstOut
      (by rw [hpcOut, hOut_mem, ht10_mem]; exact htail_k _ hs0_load 11 (by omega)) rfl rfl htStore wStore
    have w10 := dwalk_step_nc_eq hst10
      (by rw [hpc10, ht10_mem]; exact htail_k _ hs0_load 10 (by omega)) rfl rfl htOut wOut
    have w9  := dwalk_step_nc_eq hst9  (by rw [hpc9,  h9_mem, h8_mem, h7_mem, h6_mem, h5_mem, h4_mem, h3_mem, h2_mem, h1_mem]; exact htail_k _ hs0_load 9 (by omega)) rfl rfl ht10 w10
    have w8  := dwalk_step_nc_eq hst8  (by rw [hpc8,  h8_mem, h7_mem, h6_mem, h5_mem, h4_mem, h3_mem, h2_mem, h1_mem]; exact htail_k _ hs0_load 8 (by omega)) rfl rfl ht9 w9
    have w7  := dwalk_step_nc_eq hst7  (by rw [hpc7,  h7_mem, h6_mem, h5_mem, h4_mem, h3_mem, h2_mem, h1_mem]; exact htail_k _ hs0_load 7 (by omega)) rfl rfl ht8 w8
    have w6  := dwalk_step_nc_eq hst6  (by rw [hpc6,  h6_mem, h5_mem, h4_mem, h3_mem, h2_mem, h1_mem]; exact htail_k _ hs0_load 6 (by omega)) rfl rfl ht7 w7
    have w5  := dwalk_step_nc_eq hst5  (by rw [hpc5,  h5_mem, h4_mem, h3_mem, h2_mem, h1_mem]; exact htail_k _ hs0_load 5 (by omega)) rfl rfl ht6 w6
    have w4  := dwalk_step_nc_eq hst4  (by rw [hpc4,  h4_mem, h3_mem, h2_mem, h1_mem]; exact htail_k _ hs0_load 4 (by omega)) rfl rfl ht5 w5
    have w3  := dwalk_step_nc_eq hst3  (by rw [hpc3,  h3_mem, h2_mem, h1_mem]; exact htail_k _ hs0_load 3 (by omega)) rfl rfl ht4 w4
    have w2  := dwalk_step_nc_eq hst2  (by rw [hpc2,  h2_mem, h1_mem]; exact htail_k _ hs0_load 2 (by omega)) rfl rfl ht3 w3
    have w1  := dwalk_step_nc_eq hst1  (by rw [hpc1,  h1_mem]; exact htail_k _ hs0_load 1 (by omega)) rfl rfl ht2 w2
    exact dwalk_step_nc_eq hs0_st (by rw [hpc0]; exact htail_k _ hs0_load 0 (by omega)) rfl rfl ht1 w1
  refine ⟨f, _, hwalk, ?_, ?_, hstf, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, ?_,
    (floatingStep hf_def).trans ((floatingStep ht12).trans ((floatingStep ht11).trans ((floatingStep htStore).trans ((floatingStep htOut).trans ((floatingStep ht10).trans ((floatingStep ht9).trans ((floatingStep ht8).trans ((floatingStep ht7).trans ((floatingStep ht6).trans ((floatingStep ht5).trans ((floatingStep ht4).trans ((floatingStep ht3).trans ((floatingStep ht2).trans (floatingStep ht1)))))))))))))), ?_⟩
  · rw [hf_pc, h12_x30 (by decide), hmem_t11, htStore_mem, hsp_t11, bv64_sub48_add8,
      hsaved_slot 40 (by omega) (by omega), hs0_x30_mem]
  · rw [hf_sp, h12_sp, hsp_t11, show e.state.sp - 48#64 + 48#64 = e.state.sp by bv_omega]
  · rw [hf_mem, h12_mem, hmem_t11, htStore_mem]
  · rw [hf_reg, h12_oth 0#5 (by decide) (by decide), h11_x0]; rfl
  · rw [hf_reg, h12_oth 1#5 (by decide) (by decide), h11_oth 1#5 (by decide), hStore_oth, hOut_oth 1#5 (by decide), h10_x1']
  · rw [hf_reg, h12_x29 (by decide), hmem_t11, htStore_mem, hsp_t11,
      hsaved_slot 48 (by omega) (by omega), hs0_x29_mem]
  · rw [hf_reg, h12_x30 (by decide), hmem_t11, htStore_mem, hsp_t11, bv64_sub48_add8,
      hsaved_slot 40 (by omega) (by omega), hs0_x30_mem]
  · intro k hk1 hk2
    have hne9 : BitVec.ofNat 5 k ≠ 9#5 := by intro h; have := congrArg BitVec.toNat h; simp at this; omega
    have hne0 : BitVec.ofNat 5 k ≠ 0#5 := by intro h; have := congrArg BitVec.toNat h; simp at this; omega
    have hne1 : BitVec.ofNat 5 k ≠ 1#5 := by intro h; have := congrArg BitVec.toNat h; simp at this; omega
    have hne11 : BitVec.ofNat 5 k ≠ 11#5 := by intro h; have := congrArg BitVec.toNat h; simp at this; omega
    have hne12 : BitVec.ofNat 5 k ≠ 12#5 := by intro h; have := congrArg BitVec.toNat h; simp at this; omega
    have hne29 : BitVec.ofNat 5 k ≠ 29#5 := by intro h; have := congrArg BitVec.toNat h; simp at this; omega
    have hne30 : BitVec.ofNat 5 k ≠ 30#5 := by intro h; have := congrArg BitVec.toNat h; simp at this; omega
    change f.readReg64 (.gpr (BitVec.ofNat 5 k)) = s0.readReg64 (.gpr (BitVec.ofNat 5 k))
    rw [hf_reg, h12_oth _ hne29 hne30, h11_oth _ hne0, hStore_oth, hOut_oth _ hne9, h10_oth _ hne1, h9_oth _ hne12,
        h8_oth _ hne12, h7_oth _ hne11, h6_oth _ hne11, h5_oth _ hne12, h4_oth _ hne11,
        h3_oth _ hne11, h2_oth _ hne12, h1_oth _ hne11]
  · have ha3 : (e.mkEvent (tailInstr 3) t3).accesses =
        [{ write := false, address := addr (GetBuilderBidLimit.builderAddr m a a.builderIndex + GetBuilderBidLimit.builderBalanceOffset), bytes := 8 }] := by
      rw [hmke]; simp only [mkEvent, tailInstr, itLdrBal, dataAccesses, evalAddrMode, MemWidth.bytes]
      rw [hea_bal3]
    have ha4 : (e.mkEvent (tailInstr 4) t4).accesses = [{ write := false, address := e.state.sp - 24#64, bytes := 8 }] := by
      rw [hmke]; dsimp only [mkEvent, tailInstr, itLdrPend, dataAccesses, evalAddrMode, MemWidth.bytes]
      change [({ write := false, address := t4.sp + 24#64, bytes := 8 } : DataAccess)] = _
      rw [hsp4, bv64_sub48_add24]
    have hEventOut : (e.mkEvent (tailInstr 10) t10).accesses =
        [{ write := false, address := e.state.sp - 8#64, bytes := 8 }] := by
      rw [hmke]; dsimp only [mkEvent, tailInstr, itLdrOut, dataAccesses, evalAddrMode, MemWidth.bytes]
      change [({ write := false, address := t10.sp + 40#64, bytes := 8 } : DataAccess)] = _
      rw [ht10_sp, bv64_sub48_add40]
    have hEventStore : (e.mkEvent (tailInstr 11) tOut).accesses =
        [{ write := true, address := addr a.out, bytes := 8 }] := by
      rw [hmke]
      change (mkEvent (.str .X64 (.gpr 1#5) (.Offset (.gpr 9#5) 0#64)) tOut).accesses = _
      rw [mkEvent_str_off _ _ _ _ _ haddrOut]
    have ha11 : (e.mkEvent (retInstr 0) t11).accesses =
        [{ write := false, address := e.state.sp - 48#64, bytes := 8 },
         { write := false, address := e.state.sp - 40#64, bytes := 8 }] := by
      rw [hmke]; dsimp only [mkEvent, retInstr, irLdp, dataAccesses, evalAddrMode, MemWidth.bytes]
      change [({ write := false, address := t11.sp, bytes := 8 } : DataAccess),
              ({ write := false, address := t11.sp + 8#64, bytes := 8 } : DataAccess)] = _
      rw [hsp_t11, bv64_sub48_add8]
    have ha_nil : ∀ {ins : Arm64.Instr} {st : Arm64.State},
        dataAccesses ins st = [] → (e.mkEvent ins st).accesses = [] := by
      intro ins st h; rw [hmke]; simp only [mkEvent, h]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, ha3, ha4, hEventOut, hEventStore, ha11,
      ha_nil (by rfl : dataAccesses (tailInstr 0) s0 = []),
      ha_nil (by rfl : dataAccesses (tailInstr 1) t1 = []),
      ha_nil (by rfl : dataAccesses (tailInstr 2) t2 = []),
      ha_nil (by rfl : dataAccesses (tailInstr 5) t5 = []),
      ha_nil (by rfl : dataAccesses (tailInstr 6) t6 = []),
      ha_nil (by rfl : dataAccesses (tailInstr 7) t7 = []),
      ha_nil (by rfl : dataAccesses (tailInstr 8) t8 = []),
      ha_nil (by rfl : dataAccesses (tailInstr 9) t9 = []),
      ha_nil (by rfl : dataAccesses (tailInstr 12) tStore = []),
      ha_nil (by rfl : dataAccesses (retInstr 1) t12 = [])]
    rfl
  · intro ev hev
    have h48_sub : (e.state.sp - (e.state.sp - 48#64)).toNat ≤ 48 := by
      have : e.state.sp - (e.state.sp - 48#64) = 48#64 := by bv_omega
      rw [this]; decide
    have hsp_all : ∀ {ins : Arm64.Instr} {st : Arm64.State},
        st.sp = e.state.sp - 48#64 → (mkEvent ins st).target = none →
        (e.state.sp - (e.mkEvent ins st).low).toNat ≤ 48 ∧ (e.mkEvent ins st).target = none := by
      intro ins st hsp ht; rw [hmke]; refine ⟨?_, ht⟩
      dsimp only [mkEvent]; rw [hsp]; exact h48_sub
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hsp_all hs0_sp rfl
    · exact hsp_all (by rw [h1_sp, hs0_sp]) rfl
    · exact hsp_all (by rw [h2_sp, h1_sp, hs0_sp]) rfl
    · exact hsp_all (by rw [h3_sp, h2_sp, h1_sp, hs0_sp]) rfl
    · exact hsp_all hsp4 rfl
    · exact hsp_all (by rw [h5_sp, hsp4]) rfl
    · exact hsp_all (by rw [h6_sp, h5_sp, hsp4]) rfl
    · exact hsp_all (by rw [h7_sp, h6_sp, h5_sp, hsp4]) rfl
    · exact hsp_all (by rw [h8_sp, h7_sp, h6_sp, h5_sp, hsp4]) rfl
    · exact hsp_all (by rw [h9_sp, h8_sp, h7_sp, h6_sp, h5_sp, hsp4]) rfl
    · exact hsp_all (by rw [h10_sp, h9_sp, h8_sp, h7_sp, h6_sp, h5_sp, hsp4]) rfl
    · exact hsp_all hsp_out rfl
    · exact hsp_all hsp_store rfl
    · exact hsp_all hsp_t11 rfl
    · refine ⟨?_, ?_⟩
      · rw [hmke]; dsimp only [mkEvent]
        rw [h12_sp, hsp_t11, bv64_sub48_add48, BitVec.sub_self]; decide
      · rw [hmke]; rfl
  · simp only [List.map_cons, List.map_nil, eventPC e hmke, hpc0, hpc1, hpc2, hpc3, hpc4, hpc5, hpc6, hpc7, hpc8, hpc9, hpc10, hpcOut, hpcStore, hpc11, hpc12]
    cases a.preset <;> rfl

private theorem eval_mid_mainnet (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (cBase : BitVec 64)
    (hpr : a.preset = .mainnet)
    (hent : spec.entry m a)
    (hprog : e.prog = Arm64.Program.ofWords e.base (linkedWords a.preset e.base cBase))
    (hmke : e.mkEvent = mkEvent)
    (h48 : 48 ≤ e.state.sp.toNat) (hal : e.state.sp.toNat % 16 = 0)
    (hsp_perm : ∀ p, e.state.sp.toNat - 48 ≤ p.toNat ∧ p.toNat < e.state.sp.toNat →
      e.state.mem.canRead p 1 = true ∧ e.state.mem.canWrite p 1 = true)
    (hsp_nonread : ∀ p, stack e p → ¬spec.readable m a p)
    (hread_perm : ∀ p, spec.readable m a p → e.state.mem.canRead p 1 = true)
    (hout_fit : Fits a.out 8)
    (hout_write : e.state.mem.canWrite (addr a.out) 8 = true)
    (hout_code : ∀ p, Within a.out 8 p → ¬image e p)
    (hout_stack : ∀ p, Within a.out 8 p → ¬stack e p)
    (hstack_eq : e.stackBytes = 48)
    (htext : e.textBytes = 4 * (presetWords a.preset).size)
    (s8 : Arm64.State)
    (hs8_st : s8.status = .Running)
    (hs8_pc : s8.pc = e.base + BitVec.ofNat 64 (4 * 10))
    (hs8_sp : s8.sp = e.state.sp - 48#64)
    (hs8_perm : ∀ p, s8.mem.perm p = e.state.mem.perm p)
    (hs8_lazy : ∀ p, e.state.mem.isLazyFree p = false → s8.mem.isLazyFree p = false)
    (hs8_load : e.prog.CodeLoaded s8.mem)
    (hs8_out : ∀ p, ¬stack e p → s8.mem.read8 p = m p)
    (hs8_st_mem : s8.mem.read64 (e.state.sp - 16#64) = addr a.state)
    (hs8_bi_mem : s8.mem.read64 (e.state.sp - 32#64) = BitVec.ofNat 64 a.builderIndex)
    (total : Nat) (htot_lt : total < 2 ^ 64)
    (hs8_pend_mem : s8.mem.read64 (e.state.sp - 24#64) = BitVec.ofNat 64 total)
    (hs8_x29_mem : s8.mem.read64 (e.state.sp - 48#64) = e.state.readReg64 (.gpr 29#5))
    (hs8_out_mem : s8.mem.read64 (e.state.sp - 8#64) = addr a.out)
    (hs8_x30_mem : s8.mem.read64 (e.state.sp - 40#64) = e.state.readReg64 (.gpr 30#5)) :
    ∃ (f : Arm64.State) (evs : List Event),
      DWalk e.prog e.mkEvent 0 s8 f evs ∧
      f.pc = e.state.readReg64 (.gpr 30#5) ∧
      f.sp = e.state.sp ∧
      f.status = .Running ∧
      f.mem = s8.mem.write64 (addr a.out) (limitWord m a total) ∧
      f.readReg64 (.gpr 0#5) = 0#64 ∧
      f.readReg64 (.gpr 1#5) = BitVec.ofNat 64
        ((if total ≤ GetBuilderBidLimit.builderBalance m a then GetBuilderBidLimit.builderBalance m a - total else 0) /
          GetBuilderBidLimit.ethToGwei) ∧
      f.readReg64 (.gpr 29#5) = e.state.readReg64 (.gpr 29#5) ∧
      f.readReg64 (.gpr 30#5) = e.state.readReg64 (.gpr 30#5) ∧
      (∀ k, 18 ≤ k → k ≤ 28 → f.readReg64 (argReg k) = s8.readReg64 (argReg k)) ∧
      evs.flatMap Event.accesses =
        [{ write := false, address := e.state.sp - 16#64, bytes := 8 },
         { write := false, address := e.state.sp - 32#64, bytes := 8 },
         { write := false, address := addr (a.state + GetBuilderBidLimit.buildersOffset .mainnet), bytes := 8 },
         { write := false, address := addr (a.state + GetBuilderBidLimit.buildersCountOffset .mainnet), bytes := 8 },
         { write := false, address := addr (GetBuilderBidLimit.builderAddr m a a.builderIndex + GetBuilderBidLimit.builderBalanceOffset), bytes := 8 },
         { write := false, address := e.state.sp - 24#64, bytes := 8 },
         { write := false, address := e.state.sp - 8#64, bytes := 8 },
         { write := true, address := addr a.out, bytes := 8 },
         { write := false, address := e.state.sp - 48#64, bytes := 8 },
         { write := false, address := e.state.sp - 40#64, bytes := 8 }] ∧
      evs.length = 23 ∧
      (∀ ev ∈ evs, (e.state.sp - ev.low).toNat ≤ 48 ∧ ev.target = none) ∧
      floatingState f = floatingState s8 ∧
      evs.map Event.pc = wordPCs e.base (List.range' 10 23) := by
  have hfk : ∀ k (hk : k < (presetWords a.preset).size) (_hne : k ≠ 8) {inst : Arm64.Instr},
      Arm64.decode ((presetWords a.preset)[k]'hk) = some inst →
      e.prog.fetchMem s8.mem (e.base + BitVec.ofNat 64 (4 * k)) = some inst := by
    intro k hk hne inst hdec
    rw [hprog]; rw [hprog] at hs8_load
    exact fetch_caller_ne hs8_load hk hne hdec
  have hf8 : e.prog.fetchMem s8.mem (e.base + BitVec.ofNat 64 (4 * 10)) = some iLdrX9Sp :=
    hfk 10 (by rw [hpr]; decide) (by omega) (dec8 a.preset)
  have hf9 : e.prog.fetchMem s8.mem (e.base + BitVec.ofNat 64 (4 * 11)) = some iLdrX10Sp :=
    hfk 11 (by rw [hpr]; decide) (by omega) (dec9 a.preset)
  have hfm10 := fetch_mainnet_word e a cBase hpr hprog hs8_load 12 (by decide) (by omega) dec_m10
  have hfm11 := fetch_mainnet_word e a cBase hpr hprog hs8_load 13 (by decide) (by omega) dec_m11
  have hfm12 := fetch_mainnet_word e a cBase hpr hprog hs8_load 14 (by decide) (by omega) dec_m12
  have hfm13 := fetch_mainnet_word e a cBase hpr hprog hs8_load 15 (by decide) (by omega) dec_m13
  have hfm14 := fetch_mainnet_word e a cBase hpr hprog hs8_load 16 (by decide) (by omega) dec_m14
  have hfm15 := fetch_mainnet_word e a cBase hpr hprog hs8_load 17 (by decide) (by omega) dec_m15
  have hfit_st : Fits a.state (GetBuilderBidLimit.beaconStateMinBytes .mainnet) := by rw [← hpr]; exact hent.2.1
  have hfit_st' : a.state + GetBuilderBidLimit.beaconStateMinBytes .mainnet ≤ 2 ^ 64 := hfit_st
  have hbo_le : GetBuilderBidLimit.buildersOffset .mainnet + 8 ≤ GetBuilderBidLimit.beaconStateMinBytes .mainnet := by decide
  have hbc_le : GetBuilderBidLimit.buildersCountOffset .mainnet + 8 ≤ GetBuilderBidLimit.beaconStateMinBytes .mainnet := by decide
  have hbo_ea : addr a.state + 0x29c4f8#64 = addr (a.state + GetBuilderBidLimit.buildersOffset .mainnet) := by
    have : GetBuilderBidLimit.buildersOffset .mainnet = 0x29c4f8 := rfl
    rw [this, show (0x29c4f8#64 : BitVec 64) = BitVec.ofNat 64 0x29c4f8 from rfl]
    exact addr_add_nat _ _ (by omega)
  have hbc_ea : addr a.state + 0x29c500#64 = addr (a.state + GetBuilderBidLimit.buildersCountOffset .mainnet) := by
    have : GetBuilderBidLimit.buildersCountOffset .mainnet = 0x29c500 := rfl
    rw [this, show (0x29c500#64 : BitVec 64) = BitVec.ofNat 64 0x29c500 from rfl]
    exact addr_add_nat _ _ (by omega)
  have hcr_st16 : s8.mem.canRead (e.state.sp - 16#64) 8 = true := by
    rw [← bv64_sub48_add32 e.state.sp]
    exact canRead_of_perm_mono hs8_perm hs8_lazy _ 8 (canRead8_of_stack e.state.mem e.state.sp h48 hsp_perm 32 (by omega))
  have hcr_bi32 : s8.mem.canRead (e.state.sp - 32#64) 8 = true := by
    rw [← bv64_sub48_add16 e.state.sp]
    exact canRead_of_perm_mono hs8_perm hs8_lazy _ 8 (canRead8_of_stack e.state.mem e.state.sp h48 hsp_perm 16 (by omega))
  have hcr_bo : s8.mem.canRead (addr (a.state + GetBuilderBidLimit.buildersOffset .mainnet)) 8 = true :=
    canRead8_of_within s8.mem a.state (GetBuilderBidLimit.beaconStateMinBytes .mainnet)
      (fun p hp => canRead_of_perm_mono hs8_perm hs8_lazy p 1 (hread_perm p (Or.inl (by rw [hpr]; exact hp))))
      (a.state + GetBuilderBidLimit.buildersOffset .mainnet)
      (by unfold Fits; omega)
      (fun j hj => by unfold Within addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
  have hcr_bc : s8.mem.canRead (addr (a.state + GetBuilderBidLimit.buildersCountOffset .mainnet)) 8 = true :=
    canRead8_of_within s8.mem a.state (GetBuilderBidLimit.beaconStateMinBytes .mainnet)
      (fun p hp => canRead_of_perm_mono hs8_perm hs8_lazy p 1 (hread_perm p (Or.inl (by rw [hpr]; exact hp))))
      (a.state + GetBuilderBidLimit.buildersCountOffset .mainnet)
      (by unfold Fits; omega)
      (fun j hj => by unfold Within addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
  have hbo_read64 : s8.mem.read64 (addr (a.state + GetBuilderBidLimit.buildersOffset .mainnet)) =
      BitVec.ofNat 64 (GetBuilderBidLimit.buildersPartOffset m a) := by
    have hm_bo : ∀ j < 8,
        s8.mem.read8 (addr (a.state + GetBuilderBidLimit.buildersOffset .mainnet + j)) =
        m (addr (a.state + GetBuilderBidLimit.buildersOffset .mainnet + j)) := by
      intro j hj; apply hs8_out; intro hst
      exact hsp_nonread _ hst (Or.inl (by
        rw [hpr]; unfold Within addr; unfold Fits at hfit_st
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have : GetBuilderBidLimit.buildersOffset a.preset + 8 ≤ GetBuilderBidLimit.beaconStateMinBytes a.preset := by
          cases a.preset <;> decide
        rw [hpr] at this; omega))
    apply BitVec.eq_of_toNat_eq
    have hlt : GetBuilderBidLimit.buildersPartOffset m a < 2 ^ 64 := by
      unfold GetBuilderBidLimit.buildersPartOffset; exact u64At_lt _ _
    rw [read64_toNat_eq_u64At s8.mem (fun p => s8.mem.read8 p) (fun _ => rfl)]
    unfold GetBuilderBidLimit.buildersPartOffset at hlt ⊢
    rw [hpr, u64At_eq_of_agree hm_bo, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by rw [hpr] at hlt; exact hlt)]
  have hsp_al8 : s8.spAligned = true := by
    unfold Arm64.State.spAligned; rw [hs8_sp]; exact bv64_sub48_aligned e.state.sp h48 hal
  -- k=8: iLdrX9Sp
  obtain ⟨m1, hm1⟩ : ∃ m1, m1 = e.prog.evalInst iLdrX9Sp s8 := ⟨_, rfl⟩
  have hcr8' : s8.mem.canRead (s8.sp + 32#64) 8 = true := by rw [hs8_sp, bv64_sub48_add32]; exact hcr_st16
  obtain ⟨h1_st, h1_pc, h1_sp, h1_mem, _h1_ps, h1_x9, h1_oth⟩ :=
    step_ldr_sp_off (prog := e.prog) (s := s8) (s' := m1) hm1 hsp_al8 hcr8'
  have h1_x9' : m1.readReg64 (.gpr 9#5) = addr a.state := by
    rw [h1_x9 (by decide), hs8_sp, bv64_sub48_add32, hs8_st_mem]
  -- k=9: iLdrX10Sp
  obtain ⟨m2, hm2⟩ : ∃ m2, m2 = e.prog.evalInst iLdrX10Sp m1 := ⟨_, rfl⟩
  have hsp1 : m1.sp = e.state.sp - 48#64 := by rw [h1_sp, hs8_sp]
  have hsp_al1 : m1.spAligned = true := by unfold Arm64.State.spAligned; rw [hsp1]; exact bv64_sub48_aligned e.state.sp h48 hal
  have hcr9' : m1.mem.canRead (m1.sp + 16#64) 8 = true := by rw [h1_mem, hsp1, bv64_sub48_add16]; exact hcr_bi32
  obtain ⟨h2_st, h2_pc, h2_sp, h2_mem, _h2_ps, h2_x10, h2_oth⟩ :=
    step_ldr_sp_off (prog := e.prog) (s := m1) (s' := m2) hm2 hsp_al1 hcr9'
  have h2_x10' : m2.readReg64 (.gpr 10#5) = BitVec.ofNat 64 a.builderIndex := by
    rw [h2_x10 (by decide), h1_mem, hsp1, bv64_sub48_add16, hs8_bi_mem]
  have h2_x9' : m2.readReg64 (.gpr 9#5) = addr a.state := by rw [h2_oth 9#5 (by decide), h1_x9']
  -- k=10: imMovzB
  obtain ⟨m3, hm3⟩ : ∃ m3, m3 = e.prog.evalInst imMovzB m2 := ⟨_, rfl⟩
  obtain ⟨h3_pc, h3_mem, h3_st, h3_sp, _h3_ps, h3_x16, h3_oth⟩ :=
    step_movz e.prog m2 16#5 (by decide) 0xc4f8#16
  rw [← hm3] at h3_pc h3_mem h3_st h3_sp h3_x16 h3_oth
  -- k=11: imMovk29
  obtain ⟨m4, hm4⟩ : ∃ m4, m4 = e.prog.evalInst imMovk29 m3 := ⟨_, rfl⟩
  obtain ⟨h4_pc, h4_mem, h4_st, h4_sp, _h4_ps, h4_x16, h4_oth⟩ :=
    step_movk16 e.prog m3 16#5 (by decide) 0x0029#16
  rw [← hm4] at h4_pc h4_mem h4_st h4_sp h4_x16 h4_oth
  have h4_x16' : m4.readReg64 (.gpr 16#5) = 0x29c4f8#64 := by rw [h4_x16, h3_x16]; decide
  have h4_x9' : m4.readReg64 (.gpr 9#5) = addr a.state := by
    rw [h4_oth 9#5 (by decide), h3_oth 9#5 (by decide), h2_x9']
  -- k=12: imLdrB
  obtain ⟨m5, hm5⟩ : ∃ m5, m5 = e.prog.evalInst imLdrB m4 := ⟨_, rfl⟩
  have hea_bo : m4.readReg64 (.gpr 9#5) + m4.readReg64 (.gpr 16#5) =
      addr (a.state + GetBuilderBidLimit.buildersOffset .mainnet) := by
    rw [h4_x9', h4_x16', hbo_ea]
  have hmem_m4 : m4.mem = s8.mem := by rw [h4_mem, h3_mem, h2_mem, h1_mem]
  have hcr_bo4 : m4.mem.canRead (addr (a.state + GetBuilderBidLimit.buildersOffset .mainnet)) 8 = true := by
    rw [hmem_m4]; exact hcr_bo
  obtain ⟨h5_pc, h5_mem, h5_st, h5_sp, _h5_ps, h5_x11, h5_oth⟩ :=
    step_ldr_reg e.prog m4 11#5 9#5 16#5 (by decide) _ hea_bo hcr_bo4
  rw [← hm5] at h5_pc h5_mem h5_st h5_sp h5_x11 h5_oth
  have h5_x11' : m5.readReg64 (.gpr 11#5) = BitVec.ofNat 64 (GetBuilderBidLimit.buildersPartOffset m a) := by
    rw [h5_x11, hmem_m4]; exact hbo_read64
  have h5_x9' : m5.readReg64 (.gpr 9#5) = addr a.state := by rw [h5_oth 9#5 (by decide), h4_x9']
  -- k=13: imMovzCnt
  obtain ⟨m6, hm6⟩ : ∃ m6, m6 = e.prog.evalInst imMovzCnt m5 := ⟨_, rfl⟩
  obtain ⟨h6_pc, h6_mem, h6_st, h6_sp, _h6_ps, h6_x16, h6_oth⟩ :=
    step_movz e.prog m5 16#5 (by decide) 0xc500#16
  rw [← hm6] at h6_pc h6_mem h6_st h6_sp h6_x16 h6_oth
  -- k=14: imMovk29
  obtain ⟨m7, hm7⟩ : ∃ m7, m7 = e.prog.evalInst imMovk29 m6 := ⟨_, rfl⟩
  obtain ⟨h7_pc, h7_mem, h7_st, h7_sp, _h7_ps, h7_x16, h7_oth⟩ :=
    step_movk16 e.prog m6 16#5 (by decide) 0x0029#16
  rw [← hm7] at h7_pc h7_mem h7_st h7_sp h7_x16 h7_oth
  have h7_x16' : m7.readReg64 (.gpr 16#5) = 0x29c500#64 := by rw [h7_x16, h6_x16]; decide
  have h7_x9' : m7.readReg64 (.gpr 9#5) = addr a.state := by
    rw [h7_oth 9#5 (by decide), h6_oth 9#5 (by decide), h5_x9']
  -- k=15: imLdrCnt
  obtain ⟨m8, hm8⟩ : ∃ m8, m8 = e.prog.evalInst imLdrCnt m7 := ⟨_, rfl⟩
  have hea_bc : m7.readReg64 (.gpr 9#5) + m7.readReg64 (.gpr 16#5) =
      addr (a.state + GetBuilderBidLimit.buildersCountOffset .mainnet) := by
    rw [h7_x9', h7_x16', hbc_ea]
  have hmem_m7 : m7.mem = s8.mem := by rw [h7_mem, h6_mem, h5_mem, hmem_m4]
  have hcr_bc7 : m7.mem.canRead (addr (a.state + GetBuilderBidLimit.buildersCountOffset .mainnet)) 8 = true := by
    rw [hmem_m7]; exact hcr_bc
  obtain ⟨h8_pc, h8_mem, h8_st, h8_sp, _h8_ps, _h8_x12, h8_oth⟩ :=
    step_ldr_reg e.prog m7 12#5 9#5 16#5 (by decide) _ hea_bc hcr_bc7
  rw [← hm8] at h8_pc h8_mem h8_st h8_sp h8_oth
  have hmem_m8 : m8.mem = s8.mem := by rw [h8_mem, hmem_m7]
  have hsp_m8 : m8.sp = e.state.sp - 48#64 := by
    rw [h8_sp, h7_sp, h6_sp, h5_sp, h4_sp, h3_sp, h2_sp, hsp1]
  have hpc1 : m1.pc = e.base + BitVec.ofNat 64 (4 * 11) := by rw [h1_pc, hs8_pc, pc_step]
  have hpc2 : m2.pc = e.base + BitVec.ofNat 64 (4 * 12) := by rw [h2_pc, hpc1, pc_step]
  have hpc3 : m3.pc = e.base + BitVec.ofNat 64 (4 * 13) := by rw [h3_pc, hpc2, pc_step]
  have hpc4 : m4.pc = e.base + BitVec.ofNat 64 (4 * 14) := by rw [h4_pc, hpc3, pc_step]
  have hpc5 : m5.pc = e.base + BitVec.ofNat 64 (4 * 15) := by rw [h5_pc, hpc4, pc_step]
  have hpc6 : m6.pc = e.base + BitVec.ofNat 64 (4 * 16) := by rw [h6_pc, hpc5, pc_step]
  have hpc7 : m7.pc = e.base + BitVec.ofNat 64 (4 * 17) := by rw [h7_pc, hpc6, pc_step]
  have hpc8 : m8.pc = e.base + BitVec.ofNat 64 (4 * tailBase a.preset) := by
    rw [h8_pc, hpc7, pc_step, hpr]; rfl
  have hst1 : m1.status = .Running := h1_st.trans hs8_st
  have hst2 : m2.status = .Running := h2_st.trans hst1
  have hst3 : m3.status = .Running := h3_st.trans hst2
  have hst4 : m4.status = .Running := h4_st.trans hst3
  have hst5 : m5.status = .Running := h5_st.trans hst4
  have hst6 : m6.status = .Running := h6_st.trans hst5
  have hst7 : m7.status = .Running := h7_st.trans hst6
  have hst8 : m8.status = .Running := h8_st.trans hst7
  have hm8_x9 : m8.readReg64 (.gpr 9#5) = addr a.state := by rw [h8_oth 9#5 (by decide), h7_x9']
  have hm8_x10 : m8.readReg64 (.gpr 10#5) = BitVec.ofNat 64 a.builderIndex := by
    rw [h8_oth 10#5 (by decide), h7_oth 10#5 (by decide), h6_oth 10#5 (by decide),
        h5_oth 10#5 (by decide), h4_oth 10#5 (by decide), h3_oth 10#5 (by decide), h2_x10']
  have hm8_x11 : m8.readReg64 (.gpr 11#5) = BitVec.ofNat 64 (GetBuilderBidLimit.buildersPartOffset m a) := by
    rw [h8_oth 11#5 (by decide), h7_oth 11#5 (by decide), h6_oth 11#5 (by decide), h5_x11']
  have hm8_keep : ∀ k, 18 ≤ k → k ≤ 28 → m8.readReg64 (argReg k) = s8.readReg64 (argReg k) := by
    intro k hk1 hk2
    have hne9 : BitVec.ofNat 5 k ≠ 9#5 := by intro h; have := congrArg BitVec.toNat h; simp at this; omega
    have hne10 : BitVec.ofNat 5 k ≠ 10#5 := by intro h; have := congrArg BitVec.toNat h; simp at this; omega
    have hne11 : BitVec.ofNat 5 k ≠ 11#5 := by intro h; have := congrArg BitVec.toNat h; simp at this; omega
    have hne12 : BitVec.ofNat 5 k ≠ 12#5 := by intro h; have := congrArg BitVec.toNat h; simp at this; omega
    have hne16 : BitVec.ofNat 5 k ≠ 16#5 := by intro h; have := congrArg BitVec.toNat h; simp at this; omega
    change m8.readReg64 (.gpr (BitVec.ofNat 5 k)) = s8.readReg64 (.gpr (BitVec.ofNat 5 k))
    rw [h8_oth _ hne12, h7_oth _ hne16, h6_oth _ hne16, h5_oth _ hne11,
        h4_oth _ hne16, h3_oth _ hne16, h2_oth _ hne10, h1_oth _ hne9]
  obtain ⟨f, evs_tail, hwalk_t, hf_pc, hf_sp, hf_st, hf_mem, hf_x0, hf_x1, hf_x29, hf_x30,
      hf_oth, htail_acc, htail_len, htail_ev, htailFP, htailPC⟩ :=
    eval_tail e m a cBase hent hprog hmke h48 hal hsp_perm hsp_nonread hread_perm
      hout_fit hout_write hout_code hout_stack hstack_eq htext
      m8 hst8 hpc8 hsp_m8 (fun p => by rw [hmem_m8, hs8_perm p])
      (fun p h => by rw [hmem_m8]; exact hs8_lazy p h)
      (by rw [hmem_m8]; exact hs8_load)
      (fun p h => by rw [hmem_m8]; exact hs8_out p h)
      hm8_x9 hm8_x10 hm8_x11 total htot_lt
      (by rw [hmem_m8, hs8_pend_mem]) (by rw [hmem_m8, hs8_x29_mem]) (by rw [hmem_m8, hs8_out_mem]) (by rw [hmem_m8, hs8_x30_mem])
  have hwalk_all : DWalk e.prog e.mkEvent 0 s8 f
      (e.mkEvent iLdrX9Sp s8 :: e.mkEvent iLdrX10Sp m1 :: e.mkEvent imMovzB m2 ::
       e.mkEvent imMovk29 m3 :: e.mkEvent imLdrB m4 :: e.mkEvent imMovzCnt m5 ::
       e.mkEvent imMovk29 m6 :: e.mkEvent imLdrCnt m7 :: evs_tail) := by
    have w7 := dwalk_step_nc_eq hst7 (by rw [hpc7, hmem_m7]; exact hfm15) rfl rfl hm8 hwalk_t
    have w6 := dwalk_step_nc_eq hst6 (by rw [hpc6, h6_mem, h5_mem, hmem_m4]; exact hfm14) rfl rfl hm7 w7
    have w5 := dwalk_step_nc_eq hst5 (by rw [hpc5, h5_mem, hmem_m4]; exact hfm13) rfl rfl hm6 w6
    have w4 := dwalk_step_nc_eq hst4 (by rw [hpc4, hmem_m4]; exact hfm12) rfl rfl hm5 w5
    have w3 := dwalk_step_nc_eq hst3 (by rw [hpc3, h3_mem, h2_mem, h1_mem]; exact hfm11) rfl rfl hm4 w4
    have w2 := dwalk_step_nc_eq hst2 (by rw [hpc2, h2_mem, h1_mem]; exact hfm10) rfl rfl hm3 w3
    have w1 := dwalk_step_nc_eq hst1 (by rw [hpc1, h1_mem]; exact hf9) rfl rfl hm2 w2
    exact dwalk_step_nc_eq hs8_st (by rw [hs8_pc]; exact hf8) rfl rfl hm1 w1
  refine ⟨f, _, hwalk_all, hf_pc, hf_sp, hf_st, by rw [hf_mem, hmem_m8], hf_x0, hf_x1, hf_x29, hf_x30,
      fun k hk1 hk2 => (hf_oth k hk1 hk2).trans (hm8_keep k hk1 hk2), ?_, ?_, ?_,
    htailFP.trans ((floatingStep hm8).trans ((floatingStep hm7).trans ((floatingStep hm6).trans ((floatingStep hm5).trans ((floatingStep hm4).trans ((floatingStep hm3).trans ((floatingStep hm2).trans (floatingStep hm1)))))))), ?_⟩
  · have ha0 : (e.mkEvent iLdrX9Sp s8).accesses = [{ write := false, address := e.state.sp - 16#64, bytes := 8 }] := by
      rw [hmke]; dsimp only [mkEvent, iLdrX9Sp, dataAccesses, evalAddrMode, MemWidth.bytes]
      change [({ write := false, address := s8.sp + 32#64, bytes := 8 } : DataAccess)] = _
      rw [hs8_sp, bv64_sub48_add32]
    have ha1 : (e.mkEvent iLdrX10Sp m1).accesses = [{ write := false, address := e.state.sp - 32#64, bytes := 8 }] := by
      rw [hmke]; dsimp only [mkEvent, iLdrX10Sp, dataAccesses, evalAddrMode, MemWidth.bytes]
      change [({ write := false, address := m1.sp + 16#64, bytes := 8 } : DataAccess)] = _
      rw [hsp1, bv64_sub48_add16]
    have ha4 : (e.mkEvent imLdrB m4).accesses =
        [{ write := false, address := addr (a.state + GetBuilderBidLimit.buildersOffset .mainnet), bytes := 8 }] := by
      rw [hmke]; dsimp only [mkEvent, imLdrB, dataAccesses, evalAddrMode, extendVal, MemWidth.bytes]
      rw [BitVec.shiftLeft_zero, hea_bo]
    have ha7 : (e.mkEvent imLdrCnt m7).accesses =
        [{ write := false, address := addr (a.state + GetBuilderBidLimit.buildersCountOffset .mainnet), bytes := 8 }] := by
      rw [hmke]; dsimp only [mkEvent, imLdrCnt, dataAccesses, evalAddrMode, extendVal, MemWidth.bytes]
      rw [BitVec.shiftLeft_zero, hea_bc]
    have ha_nil : ∀ {ins : Arm64.Instr} {st : Arm64.State},
        dataAccesses ins st = [] → (e.mkEvent ins st).accesses = [] := by
      intro ins st h; rw [hmke]; simp only [mkEvent, h]
    simp only [List.flatMap_cons, ha0, ha1, ha4, ha7,
      ha_nil (by rfl : dataAccesses imMovzB m2 = []),
      ha_nil (by rfl : dataAccesses imMovk29 m3 = []),
      ha_nil (by rfl : dataAccesses imMovzCnt m5 = []),
      ha_nil (by rfl : dataAccesses imMovk29 m6 = []),
      htail_acc]
    rfl
  · simp only [List.length_cons, htail_len]
  · intro ev hev
    have h48_sub : (e.state.sp - (e.state.sp - 48#64)).toNat ≤ 48 := by
      have : e.state.sp - (e.state.sp - 48#64) = 48#64 := by bv_omega
      rw [this]; decide
    have hsp_all : ∀ {ins : Arm64.Instr} {st : Arm64.State},
        st.sp = e.state.sp - 48#64 → (mkEvent ins st).target = none →
        (e.state.sp - (e.mkEvent ins st).low).toNat ≤ 48 ∧ (e.mkEvent ins st).target = none := by
      intro ins st hsp ht; rw [hmke]; refine ⟨?_, ht⟩
      dsimp only [mkEvent]; rw [hsp]; exact h48_sub
    simp only [List.mem_cons] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hev
    · exact hsp_all hs8_sp rfl
    · exact hsp_all hsp1 rfl
    · exact hsp_all (by rw [h2_sp, hsp1]) rfl
    · exact hsp_all (by rw [h3_sp, h2_sp, hsp1]) rfl
    · exact hsp_all (by rw [h4_sp, h3_sp, h2_sp, hsp1]) rfl
    · exact hsp_all (by rw [h5_sp, h4_sp, h3_sp, h2_sp, hsp1]) rfl
    · exact hsp_all (by rw [h6_sp, h5_sp, h4_sp, h3_sp, h2_sp, hsp1]) rfl
    · exact hsp_all (by rw [h7_sp, h6_sp, h5_sp, h4_sp, h3_sp, h2_sp, hsp1]) rfl
    · exact htail_ev ev hev
  · simp only [List.map_cons, eventPC e hmke, hs8_pc, hpc1, hpc2, hpc3, hpc4, hpc5, hpc6, hpc7, htailPC, hpr]
    rfl

private theorem eval_mid_minimal (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (cBase : BitVec 64)
    (hpr : a.preset = .minimal)
    (hent : spec.entry m a)
    (hprog : e.prog = Arm64.Program.ofWords e.base (linkedWords a.preset e.base cBase))
    (hmke : e.mkEvent = mkEvent)
    (h48 : 48 ≤ e.state.sp.toNat) (hal : e.state.sp.toNat % 16 = 0)
    (hsp_perm : ∀ p, e.state.sp.toNat - 48 ≤ p.toNat ∧ p.toNat < e.state.sp.toNat →
      e.state.mem.canRead p 1 = true ∧ e.state.mem.canWrite p 1 = true)
    (hsp_nonread : ∀ p, stack e p → ¬spec.readable m a p)
    (hread_perm : ∀ p, spec.readable m a p → e.state.mem.canRead p 1 = true)
    (hout_fit : Fits a.out 8)
    (hout_write : e.state.mem.canWrite (addr a.out) 8 = true)
    (hout_code : ∀ p, Within a.out 8 p → ¬image e p)
    (hout_stack : ∀ p, Within a.out 8 p → ¬stack e p)
    (hstack_eq : e.stackBytes = 48)
    (htext : e.textBytes = 4 * (presetWords a.preset).size)
    (s8 : Arm64.State)
    (hs8_st : s8.status = .Running)
    (hs8_pc : s8.pc = e.base + BitVec.ofNat 64 (4 * 10))
    (hs8_sp : s8.sp = e.state.sp - 48#64)
    (hs8_perm : ∀ p, s8.mem.perm p = e.state.mem.perm p)
    (hs8_lazy : ∀ p, e.state.mem.isLazyFree p = false → s8.mem.isLazyFree p = false)
    (hs8_load : e.prog.CodeLoaded s8.mem)
    (hs8_out : ∀ p, ¬stack e p → s8.mem.read8 p = m p)
    (hs8_st_mem : s8.mem.read64 (e.state.sp - 16#64) = addr a.state)
    (hs8_bi_mem : s8.mem.read64 (e.state.sp - 32#64) = BitVec.ofNat 64 a.builderIndex)
    (total : Nat) (htot_lt : total < 2 ^ 64)
    (hs8_pend_mem : s8.mem.read64 (e.state.sp - 24#64) = BitVec.ofNat 64 total)
    (hs8_x29_mem : s8.mem.read64 (e.state.sp - 48#64) = e.state.readReg64 (.gpr 29#5))
    (hs8_out_mem : s8.mem.read64 (e.state.sp - 8#64) = addr a.out)
    (hs8_x30_mem : s8.mem.read64 (e.state.sp - 40#64) = e.state.readReg64 (.gpr 30#5)) :
    ∃ (f : Arm64.State) (evs : List Event),
      DWalk e.prog e.mkEvent 0 s8 f evs ∧
      f.pc = e.state.readReg64 (.gpr 30#5) ∧
      f.sp = e.state.sp ∧
      f.status = .Running ∧
      f.mem = s8.mem.write64 (addr a.out) (limitWord m a total) ∧
      f.readReg64 (.gpr 0#5) = 0#64 ∧
      f.readReg64 (.gpr 1#5) = BitVec.ofNat 64
        ((if total ≤ GetBuilderBidLimit.builderBalance m a then GetBuilderBidLimit.builderBalance m a - total else 0) /
          GetBuilderBidLimit.ethToGwei) ∧
      f.readReg64 (.gpr 29#5) = e.state.readReg64 (.gpr 29#5) ∧
      f.readReg64 (.gpr 30#5) = e.state.readReg64 (.gpr 30#5) ∧
      (∀ k, 18 ≤ k → k ≤ 28 → f.readReg64 (argReg k) = s8.readReg64 (argReg k)) ∧
      evs.flatMap Event.accesses =
        [{ write := false, address := e.state.sp - 16#64, bytes := 8 },
         { write := false, address := e.state.sp - 32#64, bytes := 8 },
         { write := false, address := addr (a.state + GetBuilderBidLimit.buildersOffset .minimal), bytes := 8 },
         { write := false, address := addr (a.state + GetBuilderBidLimit.buildersCountOffset .minimal), bytes := 8 },
         { write := false, address := addr (GetBuilderBidLimit.builderAddr m a a.builderIndex + GetBuilderBidLimit.builderBalanceOffset), bytes := 8 },
         { write := false, address := e.state.sp - 24#64, bytes := 8 },
         { write := false, address := e.state.sp - 8#64, bytes := 8 },
         { write := true, address := addr a.out, bytes := 8 },
         { write := false, address := e.state.sp - 48#64, bytes := 8 },
         { write := false, address := e.state.sp - 40#64, bytes := 8 }] ∧
      evs.length = 19 ∧
      (∀ ev ∈ evs, (e.state.sp - ev.low).toNat ≤ 48 ∧ ev.target = none) ∧
      floatingState f = floatingState s8 ∧
      evs.map Event.pc = wordPCs e.base (List.range' 10 19) := by
  have hfk : ∀ k (hk : k < (presetWords a.preset).size) (_hne : k ≠ 8) {inst : Arm64.Instr},
      Arm64.decode ((presetWords a.preset)[k]'hk) = some inst →
      e.prog.fetchMem s8.mem (e.base + BitVec.ofNat 64 (4 * k)) = some inst := by
    intro k hk hne inst hdec
    rw [hprog]; rw [hprog] at hs8_load
    exact fetch_caller_ne hs8_load hk hne hdec
  have hf8 : e.prog.fetchMem s8.mem (e.base + BitVec.ofNat 64 (4 * 10)) = some iLdrX9Sp :=
    hfk 10 (by rw [hpr]; decide) (by omega) (dec8 a.preset)
  have hf9 : e.prog.fetchMem s8.mem (e.base + BitVec.ofNat 64 (4 * 11)) = some iLdrX10Sp :=
    hfk 11 (by rw [hpr]; decide) (by omega) (dec9 a.preset)
  have hfn10 := fetch_minimal_word e a cBase hpr hprog hs8_load 12 (by decide) (by omega) dec_n10
  have hfn11 := fetch_minimal_word e a cBase hpr hprog hs8_load 13 (by decide) (by omega) dec_n11
  have hfit_st : Fits a.state (GetBuilderBidLimit.beaconStateMinBytes .minimal) := by rw [← hpr]; exact hent.2.1
  have hfit_st' : a.state + GetBuilderBidLimit.beaconStateMinBytes .minimal ≤ 2 ^ 64 := hfit_st
  have hbo_le : GetBuilderBidLimit.buildersOffset .minimal + 8 ≤ GetBuilderBidLimit.beaconStateMinBytes .minimal := by decide
  have hbc_le : GetBuilderBidLimit.buildersCountOffset .minimal + 8 ≤ GetBuilderBidLimit.beaconStateMinBytes .minimal := by decide
  have hbo_ea : addr a.state + 0x2978#64 = addr (a.state + GetBuilderBidLimit.buildersOffset .minimal) := by
    have : GetBuilderBidLimit.buildersOffset .minimal = 0x2978 := rfl
    rw [this, show (0x2978#64 : BitVec 64) = BitVec.ofNat 64 0x2978 from rfl]
    exact addr_add_nat _ _ (by omega)
  have hbc_ea : addr a.state + 0x2980#64 = addr (a.state + GetBuilderBidLimit.buildersCountOffset .minimal) := by
    have : GetBuilderBidLimit.buildersCountOffset .minimal = 0x2980 := rfl
    rw [this, show (0x2980#64 : BitVec 64) = BitVec.ofNat 64 0x2980 from rfl]
    exact addr_add_nat _ _ (by omega)
  have hcr_st16 : s8.mem.canRead (e.state.sp - 16#64) 8 = true := by
    rw [← bv64_sub48_add32 e.state.sp]
    exact canRead_of_perm_mono hs8_perm hs8_lazy _ 8 (canRead8_of_stack e.state.mem e.state.sp h48 hsp_perm 32 (by omega))
  have hcr_bi32 : s8.mem.canRead (e.state.sp - 32#64) 8 = true := by
    rw [← bv64_sub48_add16 e.state.sp]
    exact canRead_of_perm_mono hs8_perm hs8_lazy _ 8 (canRead8_of_stack e.state.mem e.state.sp h48 hsp_perm 16 (by omega))
  have hcr_bo : s8.mem.canRead (addr (a.state + GetBuilderBidLimit.buildersOffset .minimal)) 8 = true :=
    canRead8_of_within s8.mem a.state (GetBuilderBidLimit.beaconStateMinBytes .minimal)
      (fun p hp => canRead_of_perm_mono hs8_perm hs8_lazy p 1 (hread_perm p (Or.inl (by rw [hpr]; exact hp))))
      (a.state + GetBuilderBidLimit.buildersOffset .minimal)
      (by unfold Fits; omega)
      (fun j hj => by unfold Within addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
  have hcr_bc : s8.mem.canRead (addr (a.state + GetBuilderBidLimit.buildersCountOffset .minimal)) 8 = true :=
    canRead8_of_within s8.mem a.state (GetBuilderBidLimit.beaconStateMinBytes .minimal)
      (fun p hp => canRead_of_perm_mono hs8_perm hs8_lazy p 1 (hread_perm p (Or.inl (by rw [hpr]; exact hp))))
      (a.state + GetBuilderBidLimit.buildersCountOffset .minimal)
      (by unfold Fits; omega)
      (fun j hj => by unfold Within addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
  have hbo_read64 : s8.mem.read64 (addr (a.state + GetBuilderBidLimit.buildersOffset .minimal)) =
      BitVec.ofNat 64 (GetBuilderBidLimit.buildersPartOffset m a) := by
    have hm_bo : ∀ j < 8,
        s8.mem.read8 (addr (a.state + GetBuilderBidLimit.buildersOffset .minimal + j)) =
        m (addr (a.state + GetBuilderBidLimit.buildersOffset .minimal + j)) := by
      intro j hj; apply hs8_out; intro hst
      exact hsp_nonread _ hst (Or.inl (by
        rw [hpr]; unfold Within addr; unfold Fits at hfit_st
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have : GetBuilderBidLimit.buildersOffset a.preset + 8 ≤ GetBuilderBidLimit.beaconStateMinBytes a.preset := by
          cases a.preset <;> decide
        rw [hpr] at this; omega))
    apply BitVec.eq_of_toNat_eq
    have hlt : GetBuilderBidLimit.buildersPartOffset m a < 2 ^ 64 := by
      unfold GetBuilderBidLimit.buildersPartOffset; exact u64At_lt _ _
    rw [read64_toNat_eq_u64At s8.mem (fun p => s8.mem.read8 p) (fun _ => rfl)]
    unfold GetBuilderBidLimit.buildersPartOffset at hlt ⊢
    rw [hpr, u64At_eq_of_agree hm_bo, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by rw [hpr] at hlt; exact hlt)]
  have hsp_al8 : s8.spAligned = true := by
    unfold Arm64.State.spAligned; rw [hs8_sp]; exact bv64_sub48_aligned e.state.sp h48 hal
  -- k=8: iLdrX9Sp
  obtain ⟨m1, hm1⟩ : ∃ m1, m1 = e.prog.evalInst iLdrX9Sp s8 := ⟨_, rfl⟩
  have hcr8' : s8.mem.canRead (s8.sp + 32#64) 8 = true := by rw [hs8_sp, bv64_sub48_add32]; exact hcr_st16
  obtain ⟨h1_st, h1_pc, h1_sp, h1_mem, _h1_ps, h1_x9, h1_oth⟩ :=
    step_ldr_sp_off (prog := e.prog) (s := s8) (s' := m1) hm1 hsp_al8 hcr8'
  have h1_x9' : m1.readReg64 (.gpr 9#5) = addr a.state := by
    rw [h1_x9 (by decide), hs8_sp, bv64_sub48_add32, hs8_st_mem]
  -- k=9: iLdrX10Sp
  obtain ⟨m2, hm2⟩ : ∃ m2, m2 = e.prog.evalInst iLdrX10Sp m1 := ⟨_, rfl⟩
  have hsp1 : m1.sp = e.state.sp - 48#64 := by rw [h1_sp, hs8_sp]
  have hsp_al1 : m1.spAligned = true := by unfold Arm64.State.spAligned; rw [hsp1]; exact bv64_sub48_aligned e.state.sp h48 hal
  have hcr9' : m1.mem.canRead (m1.sp + 16#64) 8 = true := by rw [h1_mem, hsp1, bv64_sub48_add16]; exact hcr_bi32
  obtain ⟨h2_st, h2_pc, h2_sp, h2_mem, _h2_ps, h2_x10, h2_oth⟩ :=
    step_ldr_sp_off (prog := e.prog) (s := m1) (s' := m2) hm2 hsp_al1 hcr9'
  have h2_x10' : m2.readReg64 (.gpr 10#5) = BitVec.ofNat 64 a.builderIndex := by
    rw [h2_x10 (by decide), h1_mem, hsp1, bv64_sub48_add16, hs8_bi_mem]
  have h2_x9' : m2.readReg64 (.gpr 9#5) = addr a.state := by rw [h2_oth 9#5 (by decide), h1_x9']
  -- k=10: inLdrB
  obtain ⟨m3, hm3⟩ : ∃ m3, m3 = e.prog.evalInst inLdrB m2 := ⟨_, rfl⟩
  have hea_bo : m2.readReg64 (.gpr 9#5) + 0x2978#64 =
      addr (a.state + GetBuilderBidLimit.buildersOffset .minimal) := by
    rw [h2_x9', hbo_ea]
  have hmem_m2 : m2.mem = s8.mem := by rw [h2_mem, h1_mem]
  have hcr_bo2 : m2.mem.canRead (addr (a.state + GetBuilderBidLimit.buildersOffset .minimal)) 8 = true := by
    rw [hmem_m2]; exact hcr_bo
  obtain ⟨h3_pc, h3_mem, h3_st, h3_sp, _h3_ps, h3_x11, h3_oth⟩ :=
    step_ldr_off e.prog m2 11#5 9#5 (by decide) 0x2978#64 _ hea_bo hcr_bo2
  rw [← hm3] at h3_pc h3_mem h3_st h3_sp h3_x11 h3_oth
  have h3_x11' : m3.readReg64 (.gpr 11#5) = BitVec.ofNat 64 (GetBuilderBidLimit.buildersPartOffset m a) := by
    rw [h3_x11, hmem_m2]; exact hbo_read64
  have h3_x9' : m3.readReg64 (.gpr 9#5) = addr a.state := by rw [h3_oth 9#5 (by decide), h2_x9']
  -- k=11: inLdrCnt
  obtain ⟨m4, hm4⟩ : ∃ m4, m4 = e.prog.evalInst inLdrCnt m3 := ⟨_, rfl⟩
  have hea_bc : m3.readReg64 (.gpr 9#5) + 0x2980#64 =
      addr (a.state + GetBuilderBidLimit.buildersCountOffset .minimal) := by
    rw [h3_x9', hbc_ea]
  have hmem_m3 : m3.mem = s8.mem := by rw [h3_mem, hmem_m2]
  have hcr_bc3 : m3.mem.canRead (addr (a.state + GetBuilderBidLimit.buildersCountOffset .minimal)) 8 = true := by
    rw [hmem_m3]; exact hcr_bc
  obtain ⟨h4_pc, h4_mem, h4_st, h4_sp, _h4_ps, _h4_x12, h4_oth⟩ :=
    step_ldr_off e.prog m3 12#5 9#5 (by decide) 0x2980#64 _ hea_bc hcr_bc3
  rw [← hm4] at h4_pc h4_mem h4_st h4_sp h4_oth
  have hmem_m4 : m4.mem = s8.mem := by rw [h4_mem, hmem_m3]
  have hsp_m4 : m4.sp = e.state.sp - 48#64 := by rw [h4_sp, h3_sp, h2_sp, hsp1]
  have hpc1 : m1.pc = e.base + BitVec.ofNat 64 (4 * 11) := by rw [h1_pc, hs8_pc, pc_step]
  have hpc2 : m2.pc = e.base + BitVec.ofNat 64 (4 * 12) := by rw [h2_pc, hpc1, pc_step]
  have hpc3 : m3.pc = e.base + BitVec.ofNat 64 (4 * 13) := by rw [h3_pc, hpc2, pc_step]
  have hpc4 : m4.pc = e.base + BitVec.ofNat 64 (4 * tailBase a.preset) := by
    rw [h4_pc, hpc3, pc_step, hpr]; rfl
  have hst1 : m1.status = .Running := h1_st.trans hs8_st
  have hst2 : m2.status = .Running := h2_st.trans hst1
  have hst3 : m3.status = .Running := h3_st.trans hst2
  have hst4 : m4.status = .Running := h4_st.trans hst3
  have hm4_x9 : m4.readReg64 (.gpr 9#5) = addr a.state := by rw [h4_oth 9#5 (by decide), h3_x9']
  have hm4_x10 : m4.readReg64 (.gpr 10#5) = BitVec.ofNat 64 a.builderIndex := by
    rw [h4_oth 10#5 (by decide), h3_oth 10#5 (by decide), h2_x10']
  have hm4_x11 : m4.readReg64 (.gpr 11#5) = BitVec.ofNat 64 (GetBuilderBidLimit.buildersPartOffset m a) := by
    rw [h4_oth 11#5 (by decide), h3_x11']
  have hm4_keep : ∀ k, 18 ≤ k → k ≤ 28 → m4.readReg64 (argReg k) = s8.readReg64 (argReg k) := by
    intro k hk1 hk2
    have hne9 : BitVec.ofNat 5 k ≠ 9#5 := by intro h; have := congrArg BitVec.toNat h; simp at this; omega
    have hne10 : BitVec.ofNat 5 k ≠ 10#5 := by intro h; have := congrArg BitVec.toNat h; simp at this; omega
    have hne11 : BitVec.ofNat 5 k ≠ 11#5 := by intro h; have := congrArg BitVec.toNat h; simp at this; omega
    have hne12 : BitVec.ofNat 5 k ≠ 12#5 := by intro h; have := congrArg BitVec.toNat h; simp at this; omega
    change m4.readReg64 (.gpr (BitVec.ofNat 5 k)) = s8.readReg64 (.gpr (BitVec.ofNat 5 k))
    rw [h4_oth _ hne12, h3_oth _ hne11, h2_oth _ hne10, h1_oth _ hne9]
  obtain ⟨f, evs_tail, hwalk_t, hf_pc, hf_sp, hf_st, hf_mem, hf_x0, hf_x1, hf_x29, hf_x30,
      hf_oth, htail_acc, htail_len, htail_ev, htailFP, htailPC⟩ :=
    eval_tail e m a cBase hent hprog hmke h48 hal hsp_perm hsp_nonread hread_perm
      hout_fit hout_write hout_code hout_stack hstack_eq htext
      m4 hst4 hpc4 hsp_m4 (fun p => by rw [hmem_m4, hs8_perm p])
      (fun p h => by rw [hmem_m4]; exact hs8_lazy p h)
      (by rw [hmem_m4]; exact hs8_load)
      (fun p h => by rw [hmem_m4]; exact hs8_out p h)
      hm4_x9 hm4_x10 hm4_x11 total htot_lt
      (by rw [hmem_m4, hs8_pend_mem]) (by rw [hmem_m4, hs8_x29_mem]) (by rw [hmem_m4, hs8_out_mem]) (by rw [hmem_m4, hs8_x30_mem])
  have hwalk_all : DWalk e.prog e.mkEvent 0 s8 f
      (e.mkEvent iLdrX9Sp s8 :: e.mkEvent iLdrX10Sp m1 :: e.mkEvent inLdrB m2 ::
       e.mkEvent inLdrCnt m3 :: evs_tail) := by
    have w3 := dwalk_step_nc_eq hst3 (by rw [hpc3, hmem_m3]; exact hfn11) rfl rfl hm4 hwalk_t
    have w2 := dwalk_step_nc_eq hst2 (by rw [hpc2, hmem_m2]; exact hfn10) rfl rfl hm3 w3
    have w1 := dwalk_step_nc_eq hst1 (by rw [hpc1, h1_mem]; exact hf9) rfl rfl hm2 w2
    exact dwalk_step_nc_eq hs8_st (by rw [hs8_pc]; exact hf8) rfl rfl hm1 w1
  refine ⟨f, _, hwalk_all, hf_pc, hf_sp, hf_st, by rw [hf_mem, hmem_m4], hf_x0, hf_x1, hf_x29, hf_x30,
      fun k hk1 hk2 => (hf_oth k hk1 hk2).trans (hm4_keep k hk1 hk2), ?_, ?_, ?_,
    htailFP.trans ((floatingStep hm4).trans ((floatingStep hm3).trans ((floatingStep hm2).trans (floatingStep hm1)))), ?_⟩
  · have ha0 : (e.mkEvent iLdrX9Sp s8).accesses = [{ write := false, address := e.state.sp - 16#64, bytes := 8 }] := by
      rw [hmke]; dsimp only [mkEvent, iLdrX9Sp, dataAccesses, evalAddrMode, MemWidth.bytes]
      change [({ write := false, address := s8.sp + 32#64, bytes := 8 } : DataAccess)] = _
      rw [hs8_sp, bv64_sub48_add32]
    have ha1 : (e.mkEvent iLdrX10Sp m1).accesses = [{ write := false, address := e.state.sp - 32#64, bytes := 8 }] := by
      rw [hmke]; dsimp only [mkEvent, iLdrX10Sp, dataAccesses, evalAddrMode, MemWidth.bytes]
      change [({ write := false, address := m1.sp + 16#64, bytes := 8 } : DataAccess)] = _
      rw [hsp1, bv64_sub48_add16]
    have ha2 : (e.mkEvent inLdrB m2).accesses =
        [{ write := false, address := addr (a.state + GetBuilderBidLimit.buildersOffset .minimal), bytes := 8 }] := by
      rw [hmke]; dsimp only [mkEvent, inLdrB, dataAccesses, evalAddrMode, MemWidth.bytes]
      rw [hea_bo]
    have ha3 : (e.mkEvent inLdrCnt m3).accesses =
        [{ write := false, address := addr (a.state + GetBuilderBidLimit.buildersCountOffset .minimal), bytes := 8 }] := by
      rw [hmke]; dsimp only [mkEvent, inLdrCnt, dataAccesses, evalAddrMode, MemWidth.bytes]
      rw [hea_bc]
    simp only [List.flatMap_cons, ha0, ha1, ha2, ha3, htail_acc]
    rfl
  · simp only [List.length_cons, htail_len]
  · intro ev hev
    have h48_sub : (e.state.sp - (e.state.sp - 48#64)).toNat ≤ 48 := by
      have : e.state.sp - (e.state.sp - 48#64) = 48#64 := by bv_omega
      rw [this]; decide
    have hsp_all : ∀ {ins : Arm64.Instr} {st : Arm64.State},
        st.sp = e.state.sp - 48#64 → (mkEvent ins st).target = none →
        (e.state.sp - (e.mkEvent ins st).low).toNat ≤ 48 ∧ (e.mkEvent ins st).target = none := by
      intro ins st hsp ht; rw [hmke]; refine ⟨?_, ht⟩
      dsimp only [mkEvent]; rw [hsp]; exact h48_sub
    simp only [List.mem_cons] at hev
    rcases hev with rfl | rfl | rfl | rfl | hev
    · exact hsp_all hs8_sp rfl
    · exact hsp_all hsp1 rfl
    · exact hsp_all (by rw [h2_sp, hsp1]) rfl
    · exact hsp_all (by rw [h3_sp, h2_sp, hsp1]) rfl
    · exact htail_ev ev hev
  · simp only [List.map_cons, eventPC e hmke, hs8_pc, hpc1, hpc2, hpc3, htailPC, hpr]
    rfl

private abbrev leafMachine := Lantern.ARM64.lantern_get_pending_balance_to_withdraw_for_builder.machine
private abbrev leafSpec := GetPendingBalanceToWithdrawForBuilder.spec
private abbrev fullLeafMachine := Lantern.ARM64.lantern_get_pending_balance_to_withdraw_for_builder.ABI.machine
private theorem leafEvent_eq_of_no_target {s : Arm64.State} {i : Arm64.Instr}
    (h : (mkEvent i s).target = none) : cMkEv i s = mkEvent i s := by
  change (⟨s.pc, s.sp, dataAccesses i s, none⟩ : Event) = _
  change (match i with
    | .bl off => some (s.pc + off)
    | .blr rn => some (s.readReg64 rn)
    | _ => none) = none at h
  unfold mkEvent
  simp only [h]

private theorem translateLeafWalk {prog : Arm64.Program} {k : Nat} {s f : Arm64.State} {evs : List Event}
    (walk : DWalk prog mkEvent k s f evs) (h : ∀ ev ∈ evs, ev.target = none) :
    DWalk prog cMkEv k s f evs := by
  induction walk with
  | @last s i running fetch ret alive =>
      rw [← leafEvent_eq_of_no_target (h _ (by simp))]
      exact .last running fetch ret alive
  | @step k s t i evs running fetch inner tail ih =>
      rw [← leafEvent_eq_of_no_target (h _ (by simp))]
      exact .step running fetch inner (ih (fun ev he => h ev (List.mem_cons_of_mem _ he)))

private def observedWord (e : Env) (write : Bool) (word : Nat) : List Lantern.Reference.Address :=
  (⟨write, addr word, 8⟩ : DataAccess).addresses.filter
    (fun p => !decide (stack e p) && !decide (image e p))

private def externalWrite (e : Env) (m : CMemory) (a : Args) : List Lantern.Reference.Address :=
  match expectedResult m a with
  | .error _ => []
  | .ok _ => observedWord e true a.out

private theorem wordByteInside {base : Nat} (h : Fits base 8) {j : Nat} (hj : j < 8) :
    Within base 8 (addr base + BitVec.ofNat 64 j) := by
  unfold Within Fits at *
  rw [show addr base + BitVec.ofNat 64 j = addr (base + j) from by simp [addr, BitVec.ofNat_add]]
  unfold addr
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem writeWordAllowed {e : Env} {a : Args} {p : Lantern.Reference.Address}
    (hfit : Fits a.out 8) (h : p ∈ observedWord e true a.out) : Within a.out 8 p := by
  simp only [observedWord, List.mem_filter, DataAccess.addresses, List.mem_map, List.mem_range] at h
  obtain ⟨⟨j, hj, rfl⟩, _⟩ := h
  exact wordByteInside hfit hj

private def LeafControl (e : Env) (m : Lantern.Reference.Memory) (a : Args) (base : BitVec 64)
    (pcs : List (BitVec 64)) : Prop :=
  ∃ (leaf : Env) (mem : Lantern.Reference.Memory) (final : Arm64.State) (events : List Event),
    let ca := toPendingArgs a (e.state.sp.toNat - 32) (e.state.sp.toNat - 24)
    leafSpec.entry mem ca ∧ leafMachine.admissible leaf mem ca ∧
    leaf.base = base ∧ leaf.textBytes = 4 * (cPresetWords a.preset).size ∧
    leaf.entryOffset = 0 ∧ leaf.stackBytes = 0 ∧ leaf.state.pc = base ∧
    leaf.state.sp = e.state.sp - 48#64 ∧ leaf.state.readReg64 (argReg 30) = e.base + 36#64 ∧
    (∀ k, 3 ≤ k → k < 8 → leaf.state.readReg64 (argReg k) = e.state.readReg64 (argReg k)) ∧
    (GetPendingBalanceToWithdrawForBuilder.builderIndexVal mem ca = a.builderIndex ∧
      GetPendingBalanceToWithdrawForBuilder.partOffset mem ca = withdrawalsPartOffset m a ∧
      GetPendingBalanceToWithdrawForBuilder.partCount mem ca = withdrawalsCount m a ∧
      (∀ i < withdrawalsCount m a,
        GetPendingBalanceToWithdrawForBuilder.withdrawalBuilderIndex mem ca i = withdrawalBuilderIndex m a i ∧
        GetPendingBalanceToWithdrawForBuilder.withdrawalAmount mem ca i = withdrawalAmount m a i) ∧
      (∀ i < paymentsCount a.preset,
        GetPendingBalanceToWithdrawForBuilder.paymentBuilderIndex mem ca i = paymentBuilderIndex m a i ∧
        GetPendingBalanceToWithdrawForBuilder.paymentAmount mem ca i = paymentAmount m a i)) ∧
    DWalk leaf.prog leaf.mkEvent 0 leaf.state final events ∧ events.map Event.pc = pcs

private def suffixPCs (base : BitVec 64) (a : Args) (pending : Option Nat) : List (BitVec 64) :=
  wordPCs base [9] ++
    match pending with
    | none => wordPCs base (List.range' (retBase a.preset) 2)
    | some _ => wordPCs base (List.range' 10 (match a.preset with | .mainnet => 23 | .minimal => 19))

private def ControlParts (e : Env) (m : Lantern.Reference.Memory) (a : Args) (evs : List Event) : Prop :=
  ∃ base pcs,
    e.prog = Arm64.Program.ofWords e.base (linkedWords a.preset e.base base) ∧
    CallReach (e.base + 32#64) base ∧ LeafControl e m a base pcs ∧
    evs.map Event.pc = wordPCs e.base (List.range 9) ++ pcs ++ suffixPCs e.base a (pendingOutcome m a)

set_option maxHeartbeats 8000000 in
private theorem eval_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (habi : ABIEntry m a) (hadm : machine.admissible e m a) :
    ∃ f evs,
      DWalk e.prog e.mkEvent 0 e.state f evs ∧
      (Returned e f ∧ floatingState f = floatingState e.state) ∧
      (∀ p, ¬stack e p → ¬ABISpec.writable m a p → f.mem.read8 p = m p) ∧
      (GetBuilderBidLimit.expectedResult m a = .error Status.INVALID_OVERFLOW →
        ∀ p, ABISpec.writable m a p → f.mem.read8 p = m p) ∧
      dataBytes e false evs =
        observedWord e false a.builderIndexPtr ++ ((refNonStackAccesses m a).flatMap DataAccess.addresses).filter
          (fun p => !decide (stack e p) && !decide (image e p)) ∧
      dataBytes e true evs = externalWrite e m a ∧
      calls e evs = ["lantern_get_pending_balance_to_withdraw_for_builder"] ∧
      stackUse e evs ≤ 48 ∧
      evs.length = refExpectedSteps m a ∧
      evs.length ≤ stepBound m a ∧
      (f.readReg64 (argReg 0)).toNat = GetBuilderBidLimit.expectedStatus m a ∧
      (∀ limit, GetBuilderBidLimit.expectedResult m a = .ok limit →
        u64At f.mem.read8 a.out = limit) ∧
      (∀ p ∈ dataBytes e false evs, ABISpec.readable m a p) ∧ ControlParts e m a evs := by
  have hent := habi.footprint
  rcases hadm with ⟨⟨hfix, hadm_base⟩, hcallee⟩
  rcases hfix with ⟨v, hv1, hv2, hentry0, hmke⟩
  rcases hcallee with ⟨cBase, hprog, htext_p, hcall_reach, hcallee_name, hload_c, hc_nostack⟩
  have hload_e := hadm_base.loaded
  have hrun := hadm_base.running
  have hm_mem := hadm_base.memory
  have hal := hadm_base.spAligned
  have hsp_b : ABISpec.stackBound .arm64 m a = 48 := rfl
  have hstack_eq : e.stackBytes = 48 := hadm_base.stackBytes.trans hsp_b
  have h48 : 48 ≤ e.state.sp.toNat := by simpa only [hsp_b] using hadm_base.stackRoom
  have hsp_apart : ∀ p, stack e p → ¬image e p ∧ ¬spec.readable m a p ∧ ¬ABISpec.writable m a p := by
    intro p hp
    obtain ⟨hi, hr, hw⟩ := hadm_base.stackApart p hp
    exact ⟨hi, fun h => hr (habi.readable_of_footprint h), hw⟩
  have hsp_perm : ∀ p, e.state.sp.toNat - 48 ≤ p.toNat ∧ p.toNat < e.state.sp.toNat →
      e.state.mem.canRead p 1 = true ∧ e.state.mem.canWrite p 1 = true := by
    intro p hp; apply hadm_base.stackPerm p; simpa [stack, hstack_eq] using hp
  have hread_perm : ∀ p, spec.readable m a p → e.state.mem.canRead p 1 = true :=
    fun p hp => hadm_base.readPerm p (habi.readable_of_footprint hp)
  have hout_stack : ∀ p, Within a.out 8 p → ¬stack e p :=
    fun p hp hs => (hsp_apart p hs).2.2 hp
  have hout_code : ∀ p, Within a.out 8 p → ¬image e p := hadm_base.dataApart
  have hout_write : e.state.mem.canWrite (addr a.out) 8 = true :=
    canWrite8_of_canWrite1 _ _ fun j hj => (hadm_base.writePerm _ (wordByteInside habi.outFits hj)).2
  have himg_mem := caller_codeLoaded_of_out e m a cBase hload_e hm_mem
    (fun p hst => (hsp_apart p hst).1) hadm_base.placed hprog htext_p
  obtain ⟨s7, evs_pro, h7_st_eq, h7_pc_c, h7_sp_eq, h7_x0, h7_x1, h7_x2, h7_x30,
      h7_keep, h7_perm, h7_lazy, h7_out, h7_load_e, h7_load_c,
      h7_slot29, h7_slot30, h7_slot_st, h7_slot_bi, h7_slot_out,
      hwalk_pro, hev_pro_acc, hpro_calls, hpro_low, hevs_pro_len, hproFP, hproPC⟩ :=
    eval_prologue e m a cBase habi ⟨⟨⟨v, hv1, hv2, hentry0, hmke⟩, hadm_base⟩, cBase, hprog, htext_p, hcall_reach, hcallee_name, hload_c, hc_nostack⟩
      hprog htext_p hcall_reach hcallee_name hload_c hc_nostack
  let ca : CArgs := toPendingArgs a (e.state.sp.toNat - 32) (e.state.sp.toNat - 24)
  obtain ⟨m7, hm7_eq⟩ : ∃ m7 : CMemory, m7 = fun p => s7.mem.read8 p := ⟨_, rfl⟩
  have hfit_st : Fits ca.state (GetPendingBalanceToWithdrawForBuilder.beaconStateMinBytes ca.preset) := hent.2.1
  have hagree_fixed7 : SameBytes m m7 a.state (GetBuilderBidLimit.beaconStateMinBytes a.preset) := by
    intro i hi
    have hfit0 : Fits a.state (GetBuilderBidLimit.beaconStateMinBytes a.preset) := hent.2.1
    have hwin : Within a.state (GetBuilderBidLimit.beaconStateMinBytes a.preset) (addr (a.state + i)) := by
      unfold Within; unfold Fits at hfit0
      rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    rw [hm7_eq]; exact h7_out _ fun hst => (hsp_apart _ hst).2.1 (Or.inl hwin)
  have hagree_w7 : SameBytes m m7 (a.state + GetBuilderBidLimit.withdrawalsPartOffset m a)
      (GetBuilderBidLimit.withdrawalMemBytes * GetBuilderBidLimit.withdrawalsCount m a) := by
    intro i hi
    have hfit_w0 : Fits (a.state + GetBuilderBidLimit.withdrawalsPartOffset m a)
        (GetBuilderBidLimit.withdrawalMemBytes * GetBuilderBidLimit.withdrawalsCount m a) := hent.2.2.2.2.1
    have hwin : Within (a.state + GetBuilderBidLimit.withdrawalsPartOffset m a)
        (GetBuilderBidLimit.withdrawalMemBytes * GetBuilderBidLimit.withdrawalsCount m a)
        (addr (a.state + GetBuilderBidLimit.withdrawalsPartOffset m a + i)) := by
      unfold Within; unfold Fits at hfit_w0
      rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    rw [hm7_eq]; exact h7_out _ fun hst => (hsp_apart _ hst).2.1 (Or.inr (Or.inl hwin))
  have hw_off_eq : GetPendingBalanceToWithdrawForBuilder.partOffset m7 ca =
      GetBuilderBidLimit.withdrawalsPartOffset m a := by
    unfold GetPendingBalanceToWithdrawForBuilder.partOffset GetBuilderBidLimit.withdrawalsPartOffset
    dsimp only [ca, toPendingArgs]
    exact u64At_eq_of_sameBytes hagree_fixed7 (by cases a.preset <;> decide)
  have hw_cnt_eq : GetPendingBalanceToWithdrawForBuilder.partCount m7 ca =
      GetBuilderBidLimit.withdrawalsCount m a := by
    unfold GetPendingBalanceToWithdrawForBuilder.partCount GetBuilderBidLimit.withdrawalsCount
    dsimp only [ca, toPendingArgs]
    exact u64At_eq_of_sameBytes hagree_fixed7 (by cases a.preset <;> decide)
  have hfit_w : Fits (ca.state + GetPendingBalanceToWithdrawForBuilder.partOffset m7 ca)
      (GetPendingBalanceToWithdrawForBuilder.withdrawalMemBytes * GetPendingBalanceToWithdrawForBuilder.partCount m7 ca) := by
    rw [hw_off_eq, hw_cnt_eq]; dsimp only [ca, toPendingArgs]; exact hent.2.2.2.2.1
  have hfit_bi : Fits ca.builderIndex 8 := by
    unfold Fits; dsimp only [ca, toPendingArgs]; have := e.state.sp.isLt; omega
  have hfit_out : Fits ca.out 8 := by
    unfold Fits; dsimp only [ca, toPendingArgs]; have := e.state.sp.isLt; omega
  have hdisjOut : ∀ p, Within ca.out 8 p → ¬Within cBase.toNat (4 * (cPresetWords ca.preset).size) p := by
    intro p hp hwin
    dsimp only [ca, toPendingArgs] at hp hwin
    refine hc_nostack p hwin ?_
    unfold stack; rw [hstack_eq]
    unfold Within at hp
    omega
  have hcanR_st : ∀ p, Within ca.state (GetPendingBalanceToWithdrawForBuilder.beaconStateMinBytes ca.preset) p →
      s7.mem.canRead p 1 = true := fun p hp =>
    canRead_of_perm_mono h7_perm h7_lazy p 1 (hread_perm p (Or.inl hp))
  have hcanR_w : ∀ p, Within (ca.state + GetPendingBalanceToWithdrawForBuilder.partOffset m7 ca)
      (GetPendingBalanceToWithdrawForBuilder.withdrawalMemBytes * GetPendingBalanceToWithdrawForBuilder.partCount m7 ca) p →
      s7.mem.canRead p 1 = true := fun p hp => by
    apply canRead_of_perm_mono h7_perm h7_lazy p 1
    apply hread_perm p
    refine Or.inr (Or.inl ?_)
    rw [hw_off_eq, hw_cnt_eq] at hp
    dsimp only [ca, toPendingArgs] at hp
    exact hp
  have hcanR_bi : s7.mem.canRead (addr ca.builderIndex) 8 = true := by
    dsimp only [ca, toPendingArgs]
    rw [addr_sub32_eq e.state.sp h48, ← bv64_sub48_add16 e.state.sp]
    exact canRead_of_perm_mono h7_perm h7_lazy _ 8
      (canRead8_of_stack e.state.mem e.state.sp h48 hsp_perm 16 (by omega))
  have hcanW_out : s7.mem.canWrite (addr ca.out) 8 = true := by
    dsimp only [ca, toPendingArgs]
    rw [addr_sub24_eq e.state.sp h48, ← bv64_sub48_add24 e.state.sp, canWrite_of_perm_eq h7_perm]
    exact canWrite8_of_stack e.state.mem e.state.sp h48 hsp_perm 24 (by omega)
  have hbi_val7 : GetPendingBalanceToWithdrawForBuilder.builderIndexVal m7 ca = a.builderIndex := by
    unfold GetPendingBalanceToWithdrawForBuilder.builderIndexVal
    dsimp only [ca, toPendingArgs]
    have hlt_bi : a.builderIndex < 2 ^ 64 := Nat.lt_trans hent.2.2.2.2.2.2.2.2 (GetBuilderBidLimit.buildersCount_lt m a)
    rw [← read64_toNat_eq_u64At s7.mem m7 (fun p => (congrFun hm7_eq p).symm), addr_sub32_eq e.state.sp h48,
        h7_slot_bi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt_bi]
  obtain ⟨fc, evs_c, hwalk_c, hfc_pc, hfc_sp, hfc_st, hfc_keep, hfc_x18, hfc_acc, hfc_len, hfc_ev, hfc_res⟩ :=
    callee_trace_info cBase m7 ca hfit_st hfit_w hfit_bi hfit_out hdisjOut s7.mem h7_load_c (fun p => (congrFun hm7_eq p).symm)
      hcanR_st hcanR_w hcanR_bi hcanW_out (e.base + 36#64) s7 h7_st_eq h7_pc_c rfl h7_x0 h7_x1 h7_x2 h7_x30
  let cProg := Arm64.Program.ofWords cBase (cPresetWords a.preset).toList
  let eC : Env :=
    { state := s7, prog := cProg, base := cBase, textBytes := 4 * (cPresetWords a.preset).size,
      calleeName := fun _ => "", mkEvent := cMkEv, stackBytes := 0, entryOffset := 0 }
  let full : GetPendingBalanceToWithdrawForBuilder.ABI.Args := ⟨ca, a.stateBytes⟩
  have cIdxStack (p : Lantern.Reference.Address) (hp : Within ca.builderIndex 8 p) : stack e p := by
    unfold stack Within at *
    rw [hstack_eq]
    dsimp only [ca, toPendingArgs] at hp
    omega
  have cOutStack (p : Lantern.Reference.Address) (hp : Within ca.out 8 p) : stack e p := by
    unfold stack Within at *
    rw [hstack_eq]
    dsimp only [ca, toPendingArgs] at hp
    omega
  have cEntry : GetPendingBalanceToWithdrawForBuilder.ABI.Entry m7 full := by
    refine ⟨habi.stateAligned, habi.stateFits, ?_, ?_, ?_, ?_, hfit_bi, ?_, hfit_out, ?_, ?_⟩
    · change GetPendingBalanceToWithdrawForBuilder.partOffset m7 ca % 8 = 0
      rw [hw_off_eq]; exact habi.withdrawalsAligned
    · change GetPendingBalanceToWithdrawForBuilder.ABI.fixedStateBytes a.preset ≤
        GetPendingBalanceToWithdrawForBuilder.partOffset m7 ca
      rw [hw_off_eq]
      have hfix : GetPendingBalanceToWithdrawForBuilder.ABI.fixedStateBytes a.preset ≤ buildersPartOffset m a :=
        habi.buildersAfterFixed
      have hi := habi.buildersInside
      omega
    · change GetPendingBalanceToWithdrawForBuilder.partOffset m7 ca +
        GetPendingBalanceToWithdrawForBuilder.withdrawalMemBytes *
          GetPendingBalanceToWithdrawForBuilder.partCount m7 ca ≤ a.stateBytes
      rw [hw_off_eq, hw_cnt_eq]
      exact Nat.le_trans habi.withdrawalsInside habi.logicalInside
    · change (e.state.sp.toNat - 32) % 8 = 0
      omega
    · change (e.state.sp.toNat - 24) % 8 = 0
      omega
    · have hs : ∀ p, Within ca.out 8 p → ¬Within a.state a.stateBytes p := by
        intro p hp hq
        exact (hadm_base.stackApart p (cOutStack p hp)).2.1 (Or.inl hq)
      change Apart ca.out 8 a.state a.stateBytes
      by_cases left : ca.out + 8 ≤ a.state
      · exact Or.inl left
      · right
        apply Classical.byContradiction
        intro hr
        have hlen : 0 < a.stateBytes := by
          have hmin : GetBuilderBidLimit.ABI.fixedStateBytes a.preset > 0 := by cases a.preset <;> decide
          have := habi.buildersAfterFixed; have := habi.buildersInside
          have := habi.withdrawalsInside; have := habi.logicalInside; omega
        let q := max ca.out a.state
        have hq : q < 2 ^ 64 := by
          have hor : q = ca.out ∨ q = a.state := by
            dsimp only [q]
            by_cases h : ca.out ≤ a.state
            · exact Or.inr (Nat.max_eq_right h)
            · exact Or.inl (Nat.max_eq_left (by omega))
          unfold Fits at hfit_out
          have hf := habi.stateFits; unfold Fits at hf
          rcases hor with he | he <;> omega
        have hqn : (addr q).toNat = q := by simp [addr, Nat.mod_eq_of_lt hq]
        exact hs (addr q) (by unfold Within; rw [hqn]; dsimp only [q]; omega)
          (by unfold Within; rw [hqn]; dsimp only [q]; omega)
    · change Apart (e.state.sp.toNat - 24) 8 (e.state.sp.toNat - 32) 8
      unfold Apart; omega
  have cAdmCore : Admissible (GetPendingBalanceToWithdrawForBuilder.argsList ca) 0
      (leafSpec.readable m7 ca) (leafSpec.writable m7 ca) eC m7 := by
    have cPlaced := h7_load_c
    rw [Arm64.Program.CodeLoaded] at cPlaced
    refine { loaded := h7_load_c
             placed := ?_
             running := h7_st_eq
             pc := by simp [eC, h7_pc_c]
             memory := fun p => (congrFun hm7_eq p).symm
             argCount := by simp [GetPendingBalanceToWithdrawForBuilder.argsList]
             argRegs := ?_
             argFit := ?_
             spAligned := by rw [h7_sp_eq, bv64_sub48_toNat e.state.sp h48]; omega
             stackBytes := rfl
             stackRoom := Nat.zero_le _
             stackApart := ?_
             dataApart := fun p hp => hdisjOut p hp
             stackPerm := ?_
             readPerm := ?_
             writePerm := ?_ }
    · have hp := cPlaced.2.1
      change cBase.toNat + (Arm64.Program.ofWords cBase (cPresetWords a.preset).toList).code.length ≤ 2 ^ 64 at hp
      simpa only [eC, ofWords_code_length, Array.length_toList] using hp
    · intro k hk
      have h3 : k < 3 := hk
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
      · exact h7_x0
      · exact h7_x1
      · exact h7_x2
    · intro n hn
      simp only [GetPendingBalanceToWithdrawForBuilder.argsList, List.mem_cons, List.not_mem_nil,
        or_false] at hn
      rcases hn with rfl | rfl | rfl
      · have hfixed : GetPendingBalanceToWithdrawForBuilder.beaconStateMinBytes ca.preset > 0 := by
          dsimp only [ca, toPendingArgs]; cases a.preset <;> decide
        unfold Fits at hfit_st; omega
      · unfold Fits at hfit_bi; omega
      · unfold Fits at hfit_out; omega
    · intro p hp
      change s7.sp.toNat - 0 ≤ p.toNat ∧ p.toNat < s7.sp.toNat at hp
      omega
    · intro p hp
      change s7.sp.toNat - 0 ≤ p.toNat ∧ p.toNat < s7.sp.toNat at hp
      omega
    · intro p hp
      rcases hp with hs | hw | hi
      · exact hcanR_st p hs
      · exact hcanR_w p hw
      · exact canRead_of_perm_mono h7_perm h7_lazy p 1 (hadm_base.stackPerm p (cIdxStack p hi)).1
    · intro p hp
      have h := hadm_base.stackPerm p (cOutStack p hp)
      exact ⟨canRead_of_perm_mono h7_perm h7_lazy p 1 h.1,
        by rw [canWrite_of_perm_eq h7_perm]; exact h.2⟩
  have cVariant : Lantern.Proofs.ARM64.lantern_get_pending_balance_to_withdraw_for_builder.VariantMatch
      eC a.preset := by
    let v : Lantern.Models.ARM64.lantern_get_pending_balance_to_withdraw_for_builder.Variant :=
      ⟨none, a.preset, some .gloas, match a.preset with | .mainnet => 0 | .minimal => 1⟩
    refine ⟨v, ?_, rfl, ?_⟩
    · dsimp only [v]; cases a.preset <;> decide
    · have hw : Lantern.Proofs.ARM64.lantern_get_pending_balance_to_withdraw_for_builder.variantWords v =
          cPresetWords a.preset := by dsimp only [v]; cases a.preset <;> rfl
      unfold Lantern.Proofs.ARM64.lantern_get_pending_balance_to_withdraw_for_builder.HasImage
      rw [hw]
      exact ⟨rfl, rfl, rfl, rfl⟩
  have cAdm : leafMachine.admissible eC m7 ca := by
    refine ⟨⟨?_, cAdmCore⟩, cVariant⟩
    obtain ⟨v, hv, _, himg⟩ := cVariant
    exact ⟨v, hv, himg⟩
  have cAdmFull : fullLeafMachine.admissible eC m7 full := by
    refine ⟨cAdm, fun p hp => ⟨?_, ?_⟩⟩
    · exact canRead_of_perm_mono h7_perm h7_lazy p 1 (hadm_base.readPerm p (Or.inl hp))
    · intro h
      change s7.sp.toNat - 0 ≤ p.toNat ∧ p.toNat < s7.sp.toNat at h
      omega
  have cWalk : DWalk eC.prog eC.mkEvent 0 eC.state fc evs_c :=
    translateLeafWalk hwalk_c fun ev he => (hfc_ev ev he).2
  have cChecked := (Lantern.ARM64.lantern_get_pending_balance_to_withdraw_for_builder.ABI.equal
    eC m7 full cEntry cAdmFull).2 fc (project eC fc evs_c) ⟨evs_c, cWalk, rfl⟩
  have cFP : floatingState fc = floatingState s7 := cChecked.2.2
  have cWithdrawals (i : Nat) (hi : i < withdrawalsCount m a) :
      GetPendingBalanceToWithdrawForBuilder.withdrawalBuilderIndex m7 ca i = withdrawalBuilderIndex m a i ∧
      GetPendingBalanceToWithdrawForBuilder.withdrawalAmount m7 ca i = withdrawalAmount m a i := by
    unfold GetPendingBalanceToWithdrawForBuilder.withdrawalBuilderIndex GetPendingBalanceToWithdrawForBuilder.withdrawalAmount
      GetBuilderBidLimit.withdrawalBuilderIndex GetBuilderBidLimit.withdrawalAmount
      GetPendingBalanceToWithdrawForBuilder.withdrawalAddr GetBuilderBidLimit.withdrawalAddr
    rw [hw_off_eq]
    exact ⟨withdrawal_u64_eq_of_sameBytes hagree_w7 hi (by decide),
      withdrawal_u64_eq_of_sameBytes hagree_w7 hi (by decide)⟩
  have cPayments (i : Nat) (hi : i < paymentsCount a.preset) :
      GetPendingBalanceToWithdrawForBuilder.paymentBuilderIndex m7 ca i = paymentBuilderIndex m a i ∧
      GetPendingBalanceToWithdrawForBuilder.paymentAmount m7 ca i = paymentAmount m a i :=
    ⟨payment_u64_eq_of_sameBytes hagree_fixed7 hi (by decide),
      payment_u64_eq_of_sameBytes hagree_fixed7 hi (by decide)⟩
  have cControl : LeafControl e m a cBase (evs_c.map Event.pc) := by
    exact ⟨eC, m7, fc, evs_c, cEntry.footprint, cAdm, rfl, rfl, rfl, rfl, h7_pc_c, h7_sp_eq, h7_x30,
      fun k hk hi => h7_keep k hk (by omega), ⟨hbi_val7, hw_off_eq, hw_cnt_eq, cWithdrawals, cPayments⟩, cWalk, rfl⟩

  have htwo_eq : GetPendingBalanceToWithdrawForBuilder.twoPhaseOutcome m7 ca =
      GetBuilderBidLimit.pendingOutcome m a :=
    GetBuilderBidLimit.twoPhaseOutcome_congr hagree_fixed7 hagree_w7 hbi_val7
  obtain ⟨h1S_eq, h1O_eq⟩ := cLoop1Steps_eq_ref m m7 ca a rfl rfl hbi_val7 hagree_fixed7 hagree_w7
    0 0 (GetBuilderBidLimit.withdrawalsCount m a) (by omega)
  have h1A_eq := cLoop1Accesses_eq_ref m m7 ca a rfl rfl hbi_val7 hagree_fixed7 hagree_w7
    0 0 (GetBuilderBidLimit.withdrawalsCount m a) (by omega)
  have hcSteps_le : cExpectedSteps m7 ca ≤
      Lantern.Proofs.ARM64.lantern_get_pending_balance_to_withdraw_for_builder.stepBound m (toPendingArgs a 0 0) :=
    cExpectedSteps_le_callee m m7 ca a rfl rfl hagree_fixed7
  have hwrap : ∀ {f : Arm64.State} {evs_after : List Event},
      DWalk e.prog e.mkEvent 0 fc f evs_after →
      DWalk e.prog e.mkEvent 0 e.state f (evs_pro ++ evs_c ++ evs_after) := by
    intro f evs_after hwalk_after
    have hcomp_c : DWalk e.prog e.mkEvent 1 s7 f (evs_c ++ evs_after) := by
      rw [hprog]
      have hwalk_c' : DWalk (Arm64.Program.ofWords cBase (cPresetWords a.preset).toList) mkEvent 0 s7 fc evs_c := hwalk_c
      have hwalk_after' : DWalk (Arm64.Program.ofWords e.base (linkedWords a.preset e.base cBase)) mkEvent (1 - 1) fc f evs_after := by
        simpa [hprog, hmke] using hwalk_after
      have hc := dwalk_compose_call (base1 := cBase) (base2 := e.base)
        (w1 := (cPresetWords a.preset).toList) (w2 := linkedWords a.preset e.base cBase)
        (mkEv := mkEvent) (k := 1) (d := 0) (Nat.le_refl 1) hwalk_c' hwalk_after'
      simpa [hmke] using hc
    simpa [List.append_assoc] using hwalk_pro hcomp_c
  have hc_low : ∀ ev ∈ evs_c, (e.state.sp - ev.low).toNat ≤ 48 := by
    intro ev hev
    rw [(hfc_ev ev hev).1, h7_sp_eq]
    have : e.state.sp - (e.state.sp - 48#64) = 48#64 := by bv_omega
    rw [this]; decide
  have hc_calls : calls e evs_c = [] :=
    calls_eq_nil_of_all e evs_c fun ev hev => (hfc_ev ev hev).2
  have hslot_in_stack : ∀ d, 8 ≤ d → d ≤ 48 → ∀ j < 8, stack e ((e.state.sp - BitVec.ofNat 64 d) + BitVec.ofNat 64 j) := by
    intro d hd1 hd2 j hj
    unfold stack; rw [hstack_eq]
    exact bv64_sub48_slot_mem h48 hd1 hd2 hj
  have hc_acc_within : ∀ da ∈ cExpectedAccesses m7 ca,
      (da.write = true ∧ ∀ j < da.bytes, stack e (da.address + BitVec.ofNat 64 j)) ∨
      (da.write = false ∧
        ((∀ j < da.bytes, stack e (da.address + BitVec.ofNat 64 j)) ∨
         (∀ j < da.bytes, spec.readable m a (da.address + BitVec.ofNat 64 j)))) := by
    intro da hda
    unfold cExpectedAccesses at hda
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hda
    rcases hda with ((rfl | rfl | rfl) | hda) | hda
    · right; refine ⟨rfl, Or.inl ?_⟩
      dsimp only [ca, toPendingArgs]; rw [addr_sub32_eq e.state.sp h48]
      exact hslot_in_stack 32 (by omega) (by omega)
    · right; refine ⟨rfl, Or.inr fun j hj => Or.inl ?_⟩
      dsimp only [ca, toPendingArgs] at hj ⊢
      exact addr_within_sub hent.2.1 (by cases a.preset <;> decide) hj
    · right; refine ⟨rfl, Or.inr fun j hj => Or.inl ?_⟩
      dsimp only [ca, toPendingArgs] at hj ⊢
      exact addr_within_sub hent.2.1 (by cases a.preset <;> decide) hj
    · have := cLoop1Accesses_within m m7 ca a rfl rfl hagree_fixed7 hent 0 0
        (GetPendingBalanceToWithdrawForBuilder.partCount m7 ca) (by rw [hw_cnt_eq]; omega) da hda
      right; exact ⟨this.1, Or.inr fun j hj => this.2.2 j (by rw [← this.2.1]; exact hj)⟩
    · cases hwo : GetPendingBalanceToWithdrawForBuilder.withdrawalsLoopOutcome m7 ca 0 0
          (GetPendingBalanceToWithdrawForBuilder.partCount m7 ca) with
      | none => rw [hwo] at hda; simp at hda
      | some acc1 =>
        rw [hwo] at hda; simp only [List.mem_append] at hda
        rcases hda with hda | hda
        · have hpc : GetPendingBalanceToWithdrawForBuilder.paymentsCount a.preset ≥ 1 := by
            cases a.preset <;> decide
          have := cLoop2Accesses_within m m7 ca a rfl rfl hent acc1 0
            (GetPendingBalanceToWithdrawForBuilder.paymentsCount a.preset - 1) (by omega) da hda
          right; exact ⟨this.1, Or.inr fun j hj => this.2.2 j (by rw [← this.2.1]; exact hj)⟩
        · cases hpo : GetPendingBalanceToWithdrawForBuilder.paymentsLoopOutcome m7 ca acc1 0
              (GetPendingBalanceToWithdrawForBuilder.paymentsCount ca.preset) with
          | none => rw [hpo] at hda; simp at hda
          | some _ =>
            rw [hpo] at hda; simp only [List.mem_singleton] at hda; rw [hda]
            left; refine ⟨rfl, ?_⟩
            dsimp only [ca, toPendingArgs]; rw [addr_sub24_eq e.state.sp h48]
            exact hslot_in_stack 24 (by omega) (by omega)
  have hfc_x1829 : (∀ k, 19 ≤ k → k ≤ 28 → fc.readReg64 (argReg k) = e.state.readReg64 (argReg k)) ∧
      fc.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) :=
    ⟨fun k hk1 hk2 => (hfc_keep k hk1 (by omega)).trans (h7_keep k (by omega) hk2),
     hfc_x18.trans (h7_keep 18 (by omega) (by omega))⟩
  have hfc_pc_28 : fc.pc = e.base + BitVec.ofNat 64 (4 * 9) := by rw [hfc_pc]
  have hfc_sp_eq : fc.sp = e.state.sp - 48#64 := by rw [hfc_sp, h7_sp_eq]
  have hf_fetch7 : ∀ (mem : Arm64.Memory) (_hl : e.prog.CodeLoaded mem),
      e.prog.fetchMem mem fc.pc = some (i7 a.preset) := by
    intro mem hl
    rw [hfc_pc_28, hprog]; rw [hprog] at hl
    exact fetch_caller_ne hl
      (by cases a.preset <;> simp only [presetWords, words0_size, words1_size] <;> omega)
      (by omega) (dec7 a.preset)
  have href_readable : ∀ da ∈ refNonStackAccesses m a,
      da.write = false ∧ ∀ j < da.bytes, spec.readable m a (da.address + BitVec.ofNat 64 j) := by
    intro da hda
    unfold refNonStackAccesses at hda
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hda
    rcases hda with (((rfl | rfl) | hda) | hda) | hda
    · exact ⟨rfl, fun j hj => Or.inl (by
        dsimp only at hj ⊢; exact addr_within_sub hent.2.1 (by cases a.preset <;> decide) hj)⟩
    · exact ⟨rfl, fun j hj => Or.inl (by
        dsimp only at hj ⊢; exact addr_within_sub hent.2.1 (by cases a.preset <;> decide) hj)⟩
    · rw [← h1A_eq, ← hw_cnt_eq] at hda
      have := cLoop1Accesses_within m m7 ca a rfl rfl hagree_fixed7 hent 0 0
        (GetPendingBalanceToWithdrawForBuilder.partCount m7 ca) (by rw [hw_cnt_eq]; omega) da hda
      exact ⟨this.1, fun j hj => this.2.2 j (by rw [← this.2.1]; exact hj)⟩
    · cases hwo : refWithdrawalsOutcome m a 0 0 (GetBuilderBidLimit.withdrawalsCount m a) with
      | none => rw [hwo] at hda; simp at hda
      | some acc1 =>
        rw [hwo] at hda; dsimp only at hda
        have hpc : GetPendingBalanceToWithdrawForBuilder.paymentsCount a.preset ≥ 1 := by
          cases a.preset <;> decide
        have h2A_eq := cLoop2Accesses_eq_ref m m7 ca a rfl rfl hbi_val7 hagree_fixed7
          acc1 0 (GetPendingBalanceToWithdrawForBuilder.paymentsCount a.preset - 1) (by omega)
        rw [← h2A_eq] at hda
        have := cLoop2Accesses_within m m7 ca a rfl rfl hent acc1 0
          (GetPendingBalanceToWithdrawForBuilder.paymentsCount a.preset - 1) (by omega) da hda
        exact ⟨this.1, fun j hj => this.2.2 j (by rw [← this.2.1]; exact hj)⟩
    · cases hpo : GetBuilderBidLimit.pendingOutcome m a with
      | none => rw [hpo] at hda; simp at hda
      | some _ =>
        rw [hpo] at hda
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hda
        rcases hda with rfl | rfl | rfl
        · exact ⟨rfl, fun j hj => Or.inl (by
            dsimp only at hj ⊢; exact addr_within_sub hent.2.1 (by cases a.preset <;> decide) hj)⟩
        · exact ⟨rfl, fun j hj => Or.inl (by
            dsimp only at hj ⊢; exact addr_within_sub hent.2.1 (GetBuilderBidLimit.buildersCountOffset_add8_le a.preset) hj)⟩
        · exact ⟨rfl, fun j hj => Or.inr (Or.inr (by
            unfold GetBuilderBidLimit.builderAddr; rw [Nat.add_assoc]
            apply addr_within_sub hent.2.2.2.2.2.2.2.1 _ hj
            have hidxLt := hent.2.2.2.2.2.2.2.2
            have hm_le : GetBuilderBidLimit.builderMemBytes * a.builderIndex + GetBuilderBidLimit.builderMemBytes ≤
                GetBuilderBidLimit.builderMemBytes * GetBuilderBidLimit.buildersCount m a := by
              rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hidxLt
            have : GetBuilderBidLimit.builderBalanceOffset + 8 ≤ GetBuilderBidLimit.builderMemBytes := by decide
            omega))⟩
  have hread_of_ref : ∀ p ∈ (((refNonStackAccesses m a).flatMap DataAccess.addresses).filter
      (fun p => !decide (stack e p) && !decide (image e p))), spec.readable m a p := by
    intro p hp
    simp only [List.mem_filter, List.mem_flatMap] at hp
    rcases hp with ⟨⟨da, hda, hp_da⟩, _⟩
    simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_da
    rcases hp_da with ⟨j, hj, rfl⟩
    exact (href_readable da hda).2 j hj
  have hread_all : ∀ p ∈ observedWord e false a.builderIndexPtr ++
      (((refNonStackAccesses m a).flatMap DataAccess.addresses).filter
        (fun p => !decide (stack e p) && !decide (image e p))), ABISpec.readable m a p := by
    intro p h
    rcases List.mem_append.mp h with h | h
    · right
      simp only [observedWord, List.mem_filter, DataAccess.addresses, List.mem_map, List.mem_range] at h
      obtain ⟨⟨j, hj, rfl⟩, _⟩ := h
      exact wordByteInside habi.indexFits hj
    · exact habi.readable_of_footprint (hread_of_ref p h)
  have hdb_pro : dataBytes e false evs_pro = observedWord e false a.builderIndexPtr := by
    unfold dataBytes
    rw [hev_pro_acc]
    rfl
  have hdb_pro_write : dataBytes e true evs_pro = [] := by
    apply dataBytes_true_eq_nil_of_stack
    intro da hd hw
    rw [hev_pro_acc] at hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hslot_in_stack 48 (by omega) (by omega)
    · exact hslot_in_stack 40 (by omega) (by omega)
    · exact hslot_in_stack 16 (by omega) (by omega)
    · exact hslot_in_stack 8 (by omega) (by omega)
    · cases hw
    · exact hslot_in_stack 32 (by omega) (by omega)
  have hdb_leaf_write : dataBytes e true evs_c = [] := by
    apply dataBytes_true_eq_nil_of_stack
    intro da hd hw
    rw [hfc_acc] at hd
    rcases hc_acc_within da hd with ⟨_, hst⟩ | ⟨hf, _⟩
    · exact hst
    · exact absurd hw (by simp [hf])
  cases htwo : GetPendingBalanceToWithdrawForBuilder.twoPhaseOutcome m7 ca with
  | none =>
    rw [htwo] at hfc_res
    rcases hfc_res with ⟨hfc_x0, hfc_mem⟩
    have hpo_none : GetBuilderBidLimit.pendingOutcome m a = none := by rw [← htwo_eq, htwo]
    let s8 := e.prog.evalInst (i7 a.preset) fc
    have hs8_step := step_cbnz e.prog 0#5 (match a.preset with | .mainnet => 0x58#64 | .minimal => 0x48#64) fc
    have hnz : (fc.readReg64 (.gpr 0#5) == 0#64) = false := by
      change (fc.readReg64 (argReg 0) == 0#64) = false; rw [hfc_x0]; decide
    have hs8_pc : s8.pc = e.base + BitVec.ofNat 64 (4 * retBase a.preset) := by
      dsimp only [s8]; rw [hs8_step.1, hnz]; simp only [ite_true]
      rw [hfc_pc_28]; exact pc_cbnz_ret e.base a.preset
    have hs8_mem : s8.mem = s7.mem := by dsimp only [s8]; rw [hs8_step.2.1, hfc_mem]
    have hs8_st : s8.status = .Running := by dsimp only [s8]; rw [hs8_step.2.2.1]; exact hfc_st
    have hs8_sp : s8.sp = e.state.sp - 48#64 := by dsimp only [s8]; rw [hs8_step.2.2.2.1, hfc_sp_eq]
    obtain ⟨f, evs_ret, hwalk_ret, hf_pc, hf_sp, hf_st, hf_mem, hf_x0, _hf_x1, hf_x29, _hf_x30,
        hf_oth, hevs_ret_acc, hevs_ret_len, hevs_ret_ev, hsuffixFP, hsuffixPC⟩ :=
      eval_epilogue e m a cBase hprog hmke h48 hal hsp_perm s8 hs8_st hs8_pc hs8_sp
        (by rw [hs8_mem]; exact h7_perm) (by rw [hs8_mem]; exact h7_lazy)
        (by rw [hs8_mem]; exact h7_load_e)
        (by rw [hs8_mem]; exact h7_slot29) (by rw [hs8_mem]; exact h7_slot30)
    have hwalk_after : DWalk e.prog e.mkEvent 0 fc f (e.mkEvent (i7 a.preset) fc :: evs_ret) :=
      dwalk_step_nc_eq hfc_st (hf_fetch7 fc.mem (by rw [hfc_mem]; exact h7_load_e)) rfl rfl rfl hwalk_ret
    have hdb_false : dataBytes e false (evs_pro ++ evs_c ++ (e.mkEvent (i7 a.preset) fc :: evs_ret)) =
        observedWord e false a.builderIndexPtr ++ ((refNonStackAccesses m a).flatMap DataAccess.addresses).filter
          (fun p => !decide (stack e p) && !decide (image e p)) := by
      rw [dataBytes_append, dataBytes_append]
      have hdb_ret : dataBytes e false (e.mkEvent (i7 a.preset) fc :: evs_ret) = [] := by
        unfold dataBytes
        have hev7_acc : (e.mkEvent (i7 a.preset) fc).accesses = [] := by rw [hmke]; rfl
        rw [List.flatMap_cons, hev7_acc, List.nil_append, hevs_ret_acc]
        simp only [List.filter_cons, beq_self_eq_true, ite_true, List.filter_nil]
        rw [List.flatMap_cons, List.flatMap_cons, List.flatMap_nil, List.append_nil,
            List.filter_append, filter_dataAccess_stack_nil e _ (hslot_in_stack 48 (by omega) (by omega)),
            filter_dataAccess_stack_nil e _ (hslot_in_stack 40 (by omega) (by omega)), List.nil_append]
      rw [hdb_pro, hdb_ret, List.append_nil]
      congr 1
      unfold dataBytes refNonStackAccesses
      rw [hfc_acc, hpo_none, List.append_nil]
      unfold cExpectedAccesses
      rw [hw_cnt_eq, h1A_eq, h1O_eq]
      cases hwo : refWithdrawalsOutcome m a 0 0 (GetBuilderBidLimit.withdrawalsCount m a) with
      | none =>
        rw [List.cons_append, List.cons_append, List.cons_append]
        simp only [List.filter_cons, beq_self_eq_true, ite_true, List.filter_append, List.filter_nil]
        have hf_l1 : (refLoop1Accesses m a 0 0 (GetBuilderBidLimit.withdrawalsCount m a)).filter (fun a => a.write == false) =
            refLoop1Accesses m a 0 0 (GetBuilderBidLimit.withdrawalsCount m a) := by
          rw [List.filter_eq_self]; intro d hd
          rw [← h1A_eq, ← hw_cnt_eq] at hd
          have := (cLoop1Accesses_within m m7 ca a rfl rfl hagree_fixed7 hent 0 0
            (GetPendingBalanceToWithdrawForBuilder.partCount m7 ca) (by rw [hw_cnt_eq]; omega) d hd).1
          simp [this]
        rw [hf_l1]
        simp only [List.flatMap_cons, List.flatMap_append, List.flatMap_nil, List.append_nil, List.filter_append]
        dsimp only [ca, toPendingArgs]
        rw [filter_dataAccess_stack_nil e ⟨false, addr (e.state.sp.toNat - 32), 8⟩ (by
              rw [addr_sub32_eq e.state.sp h48]; exact hslot_in_stack 32 (by omega) (by omega)),
            List.nil_append]
        simp only [List.append_assoc]
      | some acc1 =>
        have hpc : GetPendingBalanceToWithdrawForBuilder.paymentsCount a.preset ≥ 1 := by
          cases a.preset <;> decide
        have hpo_none' : GetPendingBalanceToWithdrawForBuilder.paymentsLoopOutcome m7 ca acc1 0
            (GetPendingBalanceToWithdrawForBuilder.paymentsCount ca.preset) = none := by
          have htwo' := htwo
          unfold GetPendingBalanceToWithdrawForBuilder.twoPhaseOutcome at htwo'
          rw [hw_cnt_eq, h1O_eq, hwo] at htwo'
          dsimp only at htwo'
          cases hpo_c : GetPendingBalanceToWithdrawForBuilder.paymentsLoopOutcome m7 ca acc1 0
              (GetPendingBalanceToWithdrawForBuilder.paymentsCount ca.preset) with
          | none => rfl
          | some t => rw [hpo_c] at htwo'; simp at htwo'
        have h2A_eq := cLoop2Accesses_eq_ref m m7 ca a rfl rfl hbi_val7 hagree_fixed7
          acc1 0 (GetPendingBalanceToWithdrawForBuilder.paymentsCount a.preset - 1) (by omega)
        dsimp only [ca, toPendingArgs] at h2A_eq
        dsimp only [ca, toPendingArgs]
        rw [h2A_eq, List.cons_append, List.cons_append, List.cons_append]
        simp only [List.filter_cons, List.filter_append, List.filter_nil, beq_self_eq_true, ite_true]
        have hf_l1 : (refLoop1Accesses m a 0 0 (GetBuilderBidLimit.withdrawalsCount m a)).filter (fun a => a.write == false) =
            refLoop1Accesses m a 0 0 (GetBuilderBidLimit.withdrawalsCount m a) := by
          rw [List.filter_eq_self]; intro d hd
          rw [← h1A_eq, ← hw_cnt_eq] at hd
          have := (cLoop1Accesses_within m m7 ca a rfl rfl hagree_fixed7 hent 0 0
            (GetPendingBalanceToWithdrawForBuilder.partCount m7 ca) (by rw [hw_cnt_eq]; omega) d hd).1
          simp [this]
        have hf_l2 : (refLoop2Accesses m a acc1 0 (GetPendingBalanceToWithdrawForBuilder.paymentsCount a.preset - 1)).filter (fun a => a.write == false) =
            refLoop2Accesses m a acc1 0 (GetPendingBalanceToWithdrawForBuilder.paymentsCount a.preset - 1) := by
          rw [List.filter_eq_self]; intro d hd
          have h2A_eq' := cLoop2Accesses_eq_ref m m7 ca a rfl rfl hbi_val7 hagree_fixed7
            acc1 0 (GetPendingBalanceToWithdrawForBuilder.paymentsCount a.preset - 1) (by omega)
          rw [← h2A_eq'] at hd
          have := (cLoop2Accesses_within m m7 ca a rfl rfl hent acc1 0
            (GetPendingBalanceToWithdrawForBuilder.paymentsCount a.preset - 1) (by omega) d hd).1
          simp [this]
        rw [hf_l1, hf_l2]
        simp only [List.flatMap_cons, List.flatMap_append, List.flatMap_nil, List.append_nil, List.filter_append]
        have hpo_n := hpo_none'
        dsimp only [ca, toPendingArgs] at hpo_n
        rw [hpo_n]
        dsimp only
        rw [filter_dataAccess_stack_nil e ⟨false, addr (e.state.sp.toNat - 32), 8⟩ (by
              rw [addr_sub32_eq e.state.sp h48]; exact hslot_in_stack 32 (by omega) (by omega)),
            List.nil_append]
        simp only [List.filter_nil, List.flatMap_nil, List.append_nil, List.append_assoc]
    have hlen_eq : (evs_pro ++ evs_c ++ (e.mkEvent (i7 a.preset) fc :: evs_ret)).length = refExpectedSteps m a := by
      simp only [List.length_append, List.length_cons, hevs_pro_len, hevs_ret_len, hfc_len]
      unfold refExpectedSteps cExpectedSteps
      rw [hpo_none, hw_cnt_eq, h1S_eq, h1O_eq]
      cases hwo : refWithdrawalsOutcome m a 0 0 (GetBuilderBidLimit.withdrawalsCount m a) with
      | none => dsimp only [ca, toPendingArgs]; omega
      | some acc1 =>
        have hpc : GetPendingBalanceToWithdrawForBuilder.paymentsCount a.preset ≥ 1 := by
          cases a.preset <;> decide
        have hpo_none' : GetPendingBalanceToWithdrawForBuilder.paymentsLoopOutcome m7 ca acc1 0
            (GetPendingBalanceToWithdrawForBuilder.paymentsCount ca.preset) = none := by
          have htwo' := htwo
          unfold GetPendingBalanceToWithdrawForBuilder.twoPhaseOutcome at htwo'
          rw [hw_cnt_eq, h1O_eq, hwo] at htwo'
          dsimp only at htwo'
          cases hpo_c : GetPendingBalanceToWithdrawForBuilder.paymentsLoopOutcome m7 ca acc1 0
              (GetPendingBalanceToWithdrawForBuilder.paymentsCount ca.preset) with
          | none => rfl
          | some t => rw [hpo_c] at htwo'; simp at htwo'
        obtain ⟨h2S_eq, h2O_eq⟩ := cLoop2Steps_eq_ref m m7 ca a rfl rfl hbi_val7 hagree_fixed7
          acc1 0 (GetPendingBalanceToWithdrawForBuilder.paymentsCount a.preset - 1) (by omega)
        have hpc_eq : GetPendingBalanceToWithdrawForBuilder.paymentsCount a.preset - 1 + 1 =
            GetPendingBalanceToWithdrawForBuilder.paymentsCount a.preset := by omega
        rw [hpc_eq] at h2O_eq
        have hpo_none'' := hpo_none'
        rw [show ca.preset = a.preset from rfl] at hpo_none''
        rw [show ca.preset = a.preset from rfl]; dsimp only
        rw [h2S_eq, ← h2O_eq, hpo_none'']
        omega
    refine ⟨f, evs_pro ++ evs_c ++ (e.mkEvent (i7 a.preset) fc :: evs_ret),
      hwrap hwalk_after, ⟨?_, hsuffixFP.trans ((floatingStep (show s8 = e.prog.evalInst (i7 a.preset) fc from rfl)).trans (cFP.trans hproFP))⟩, ?_, ?_, hdb_false, ?_, ?_, ?_, hlen_eq, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨hf_pc, hf_sp, fun k hk1 hk2 => ?_, ?_⟩
      · by_cases h29 : k = 29
        · subst h29; exact hf_x29
        · change f.readReg64 (argReg k) = e.state.readReg64 (argReg k)
          rw [hf_oth k (by omega) (by omega)]
          change s8.readReg64 (.gpr (BitVec.ofNat 5 k)) = _
          dsimp only [s8]; rw [hs8_step.2.2.2.2.2 _]
          exact hfc_x1829.1 k hk1 (by omega)
      · change f.readReg64 (argReg 18) = e.state.readReg64 (argReg 18)
        rw [hf_oth 18 (by omega) (by omega)]
        change s8.readReg64 (.gpr 18#5) = _
        dsimp only [s8]; rw [hs8_step.2.2.2.2.2 _]
        exact hfc_x1829.2
    · intro p hpns _; rw [hf_mem, hs8_mem]; exact h7_out p hpns
    · intro _ p hp; rw [hf_mem, hs8_mem]; exact h7_out p (hout_stack p hp)
    · rw [dataBytes_append, dataBytes_append, hdb_pro_write, hdb_leaf_write]
      simp only [List.nil_append, externalWrite, expectedResult, hpo_none]
      refine dataBytes_true_eq_nil_of_stack e _ fun da hda hw => ?_
      have hev7_acc : (e.mkEvent (i7 a.preset) fc).accesses = [] := by rw [hmke]; rfl
      rw [List.flatMap_cons, hev7_acc, List.nil_append, hevs_ret_acc] at hda
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hda
      rcases hda with rfl | rfl <;> simp at hw
    · rw [calls_append, calls_append, hpro_calls, hc_calls, List.append_nil]
      have : calls e (e.mkEvent (i7 a.preset) fc :: evs_ret) = [] := by
        apply calls_eq_nil_of_all
        intro ev hev
        rcases List.mem_cons.mp hev with rfl | hev
        · rw [hmke]; rfl
        · exact (hevs_ret_ev ev hev).2
      rw [this, List.append_nil]
    · apply stackUse_le_of_all
      intro ev hev
      simp only [List.mem_append, List.mem_cons] at hev
      rcases hev with (hev | hev) | (rfl | hev)
      · exact hpro_low ev hev
      · exact hc_low ev hev
      · have : (e.mkEvent (i7 a.preset) fc).low = e.state.sp - 48#64 := by
          rw [hmke]; dsimp only [mkEvent]; rw [hfc_sp_eq]
        rw [this]
        have : e.state.sp - (e.state.sp - 48#64) = 48#64 := by bv_omega
        rw [this]; decide
      · exact (hevs_ret_ev ev hev).1
    · simp only [List.length_append, List.length_cons, hevs_pro_len, hevs_ret_len, hfc_len]
      unfold stepBound
      have : (match a.preset with | .mainnet => 33 | .minimal => 29) ≥ 12 := by
        cases a.preset <;> decide
      omega
    · change (f.readReg64 (.gpr 0#5)).toNat = GetBuilderBidLimit.expectedStatus m a
      rw [hf_x0]; dsimp only [s8]; rw [hs8_step.2.2.2.2.2 _]
      change (fc.readReg64 (argReg 0)).toNat = GetBuilderBidLimit.expectedStatus m a
      rw [hfc_x0]
      unfold GetBuilderBidLimit.expectedStatus GetBuilderBidLimit.expectedResult
      rw [hpo_none]
      rfl
    · intro limit hres
      unfold GetBuilderBidLimit.expectedResult at hres
      rw [hpo_none] at hres
      simp at hres
    · intro p hp; rw [hdb_false] at hp; exact hread_all p hp
    · refine ⟨cBase, _, hprog, hcall_reach, cControl, ?_⟩
      rw [List.map_append, List.map_append, hproPC, List.map_cons, eventPC e hmke, hfc_pc_28, hsuffixPC, hpo_none]
      rfl
  | some total =>
    rw [htwo] at hfc_res
    rcases hfc_res with ⟨htot_lt, hfc_x0, hfc_mem⟩
    have hpo_some : GetBuilderBidLimit.pendingOutcome m a = some total := by rw [← htwo_eq, htwo]
    let s8 := e.prog.evalInst (i7 a.preset) fc
    have hs8_step := step_cbnz e.prog 0#5 (match a.preset with | .mainnet => 0x58#64 | .minimal => 0x48#64) fc
    have hcb_f : ¬((fc.readReg64 (.gpr 0#5) == 0#64) = false) := by
      intro h; change (fc.readReg64 (argReg 0) == 0#64) = false at h; rw [hfc_x0] at h; simp at h
    have hs8_pc : s8.pc = e.base + BitVec.ofNat 64 (4 * 10) := by
      dsimp only [s8]; rw [hs8_step.1, ite_eq_right hcb_f]
      rw [hfc_pc_28, pc_step]
    have hs8_mem : s8.mem = s7.mem.write64 (e.state.sp - 24#64) (BitVec.ofNat 64 total) := by
      dsimp only [s8, ca, toPendingArgs] at hs8_step hfc_mem ⊢
      rw [hs8_step.2.1, hfc_mem, addr_sub24_eq e.state.sp h48]
    have hs8_st : s8.status = .Running := by dsimp only [s8]; rw [hs8_step.2.2.1]; exact hfc_st
    have hs8_sp : s8.sp = e.state.sp - 48#64 := by dsimp only [s8]; rw [hs8_step.2.2.2.1, hfc_sp_eq]
    have hs8_perm : ∀ p, s8.mem.perm p = e.state.mem.perm p := by
      intro p; rw [hs8_mem, perm_write64, h7_perm]
    have hs8_lazy : ∀ p, e.state.mem.isLazyFree p = false → s8.mem.isLazyFree p = false := by
      intro p hl; rw [hs8_mem]; exact isLazyFree_write64_false _ _ _ _ (h7_lazy p hl)
    have hs8_out : ∀ p, ¬stack e p → s8.mem.read8 p = m p := by
      intro p hns
      have hns' : ¬(e.state.sp.toNat - 48 ≤ p.toNat ∧ p.toNat < e.state.sp.toNat) := by
        simpa [stack, hstack_eq] using hns
      rw [hs8_mem, read8_write64_not_stack _ _ h48 (by omega) (by omega) _ p hns', h7_out p hns]
    have hs8_load : e.prog.CodeLoaded s8.mem := himg_mem s8.mem hs8_perm hs8_lazy hs8_out
    have hs8_st_mem : s8.mem.read64 (e.state.sp - 16#64) = addr a.state := by
      rw [hs8_mem, read64_write64_disjoint _ _ _ _
        (bv64_sub_slot_disj e.state.sp h48 16 24 (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega))),
        h7_slot_st]
    have hs8_bi_mem : s8.mem.read64 (e.state.sp - 32#64) = BitVec.ofNat 64 a.builderIndex := by
      rw [hs8_mem, read64_write64_disjoint _ _ _ _
        (bv64_sub_slot_disj e.state.sp h48 32 24 (by omega) (by omega) (by omega) (by omega) (Or.inr (by omega))),
        h7_slot_bi]
    have hs8_pend_mem : s8.mem.read64 (e.state.sp - 24#64) = BitVec.ofNat 64 total := by
      rw [hs8_mem, read64_write64]
    have hs8_x29_mem : s8.mem.read64 (e.state.sp - 48#64) = e.state.readReg64 (.gpr 29#5) := by
      rw [hs8_mem, read64_write64_disjoint _ _ _ _
        (bv64_sub_slot_disj e.state.sp h48 48 24 (by omega) (by omega) (by omega) (by omega) (Or.inr (by omega))),
        h7_slot29]
    have hs8_x30_mem : s8.mem.read64 (e.state.sp - 40#64) = e.state.readReg64 (.gpr 30#5) := by
      rw [hs8_mem, read64_write64_disjoint _ _ _ _
        (bv64_sub_slot_disj e.state.sp h48 40 24 (by omega) (by omega) (by omega) (by omega) (Or.inr (by omega))),
        h7_slot30]
    have hs8_out_mem : s8.mem.read64 (e.state.sp - 8#64) = addr a.out := by
      rw [hs8_mem, read64_write64_disjoint _ _ _ _
        (bv64_sub_slot_disj e.state.sp h48 8 24 (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega))),
        h7_slot_out]
    have hmid_res : ∀ (f : Arm64.State) (evs_mid : List Event)
        (hwalk_mid : DWalk e.prog e.mkEvent 0 s8 f evs_mid)
        (hf_pc : f.pc = e.state.readReg64 (.gpr 30#5))
        (hf_sp : f.sp = e.state.sp)
        (hf_st : f.status = .Running)
        (hf_mem : f.mem = s8.mem.write64 (addr a.out) (limitWord m a total))
        (hf_x0 : f.readReg64 (.gpr 0#5) = 0#64)
        (hf_x1 : f.readReg64 (.gpr 1#5) = BitVec.ofNat 64
          ((if total ≤ GetBuilderBidLimit.builderBalance m a
            then GetBuilderBidLimit.builderBalance m a - total else 0) / GetBuilderBidLimit.ethToGwei))
        (hf_x29 : f.readReg64 (.gpr 29#5) = e.state.readReg64 (.gpr 29#5))
        (_hf_x30 : f.readReg64 (.gpr 30#5) = e.state.readReg64 (.gpr 30#5))
        (hf_oth : ∀ k, 18 ≤ k → k ≤ 28 → f.readReg64 (argReg k) = s8.readReg64 (argReg k))
        (hevs_mid_acc : evs_mid.flatMap Event.accesses =
          [⟨false, e.state.sp - 16#64, 8⟩,
           ⟨false, e.state.sp - 32#64, 8⟩,
           ⟨false, addr (a.state + GetBuilderBidLimit.buildersOffset a.preset), 8⟩,
           ⟨false, addr (a.state + GetBuilderBidLimit.buildersCountOffset a.preset), 8⟩,
           ⟨false, addr (GetBuilderBidLimit.builderAddr m a a.builderIndex + GetBuilderBidLimit.builderBalanceOffset), 8⟩,
           ⟨false, e.state.sp - 24#64, 8⟩,
           ⟨false, e.state.sp - 8#64, 8⟩,
           ⟨true, addr a.out, 8⟩,
           ⟨false, e.state.sp - 48#64, 8⟩,
           ⟨false, e.state.sp - 40#64, 8⟩])
        (hevs_mid_len : evs_mid.length = (match a.preset with | .mainnet => 23 | .minimal => 19))
        (hevs_mid_ev : ∀ ev ∈ evs_mid, (e.state.sp - ev.low).toNat ≤ 48 ∧ ev.target = none)
        (hsuffixFP : floatingState f = floatingState s8)
        (hsuffixPC : evs_mid.map Event.pc = wordPCs e.base (List.range' 10 (match a.preset with | .mainnet => 23 | .minimal => 19))),
        ∃ f evs,
          DWalk e.prog e.mkEvent 0 e.state f evs ∧
          (Returned e f ∧ floatingState f = floatingState e.state) ∧
          (∀ p, ¬stack e p → ¬ABISpec.writable m a p → f.mem.read8 p = m p) ∧
      (GetBuilderBidLimit.expectedResult m a = .error Status.INVALID_OVERFLOW →
        ∀ p, ABISpec.writable m a p → f.mem.read8 p = m p) ∧
          dataBytes e false evs =
            observedWord e false a.builderIndexPtr ++ ((refNonStackAccesses m a).flatMap DataAccess.addresses).filter
              (fun p => !decide (stack e p) && !decide (image e p)) ∧
          dataBytes e true evs = externalWrite e m a ∧
          calls e evs = ["lantern_get_pending_balance_to_withdraw_for_builder"] ∧
          stackUse e evs ≤ 48 ∧
          evs.length = refExpectedSteps m a ∧
          evs.length ≤ stepBound m a ∧
          (f.readReg64 (argReg 0)).toNat = GetBuilderBidLimit.expectedStatus m a ∧
          (∀ limit, GetBuilderBidLimit.expectedResult m a = .ok limit →
            u64At f.mem.read8 a.out = limit) ∧
          (∀ p ∈ dataBytes e false evs, ABISpec.readable m a p) ∧ ControlParts e m a evs := by
      intro f evs_mid hwalk_mid hf_pc hf_sp hf_st hf_mem hf_x0 hf_x1 hf_x29 _hf_x30
        hf_oth hevs_mid_acc hevs_mid_len hevs_mid_ev hsuffixFP hsuffixPC
      have hwalk_after : DWalk e.prog e.mkEvent 0 fc f (e.mkEvent (i7 a.preset) fc :: evs_mid) :=
        dwalk_step_nc_eq hfc_st (hf_fetch7 fc.mem (by rw [← hs8_step.2.1]; exact hs8_load)) rfl rfl rfl hwalk_mid
      have hpc : GetPendingBalanceToWithdrawForBuilder.paymentsCount a.preset ≥ 1 := by
        cases a.preset <;> decide
      have hwo_some : ∃ acc1,
          refWithdrawalsOutcome m a 0 0 (GetBuilderBidLimit.withdrawalsCount m a) = some acc1 ∧
          GetPendingBalanceToWithdrawForBuilder.paymentsLoopOutcome m7 ca acc1 0
            (GetPendingBalanceToWithdrawForBuilder.paymentsCount ca.preset) = some total := by
        have htwo' := htwo
        unfold GetPendingBalanceToWithdrawForBuilder.twoPhaseOutcome at htwo'
        rw [hw_cnt_eq, h1O_eq] at htwo'
        cases hwo : refWithdrawalsOutcome m a 0 0 (GetBuilderBidLimit.withdrawalsCount m a) with
        | none => rw [hwo] at htwo'; simp at htwo'
        | some acc1 =>
          rw [hwo] at htwo'; dsimp only at htwo'
          exact ⟨acc1, rfl, htwo'⟩
      rcases hwo_some with ⟨acc1, hwo_eq, hpo_c_eq⟩
      have hdb_false : dataBytes e false (evs_pro ++ evs_c ++ (e.mkEvent (i7 a.preset) fc :: evs_mid)) =
          observedWord e false a.builderIndexPtr ++ ((refNonStackAccesses m a).flatMap DataAccess.addresses).filter
            (fun p => !decide (stack e p) && !decide (image e p)) := by
        rw [dataBytes_append, dataBytes_append]
        have hdb_c : dataBytes e false evs_c =
            (([({ write := false, address := addr (a.state + GetPendingBalanceToWithdrawForBuilder.builderPendingWithdrawalsOffset a.preset), bytes := 8 } : DataAccess),
               ({ write := false, address := addr (a.state + GetPendingBalanceToWithdrawForBuilder.builderPendingWithdrawalsCountOffset a.preset), bytes := 8 } : DataAccess)] ++
              refLoop1Accesses m a 0 0 (GetBuilderBidLimit.withdrawalsCount m a) ++
              refLoop2Accesses m a acc1 0 (GetPendingBalanceToWithdrawForBuilder.paymentsCount a.preset - 1)).flatMap
                DataAccess.addresses).filter
              (fun p => !decide (stack e p) && !decide (image e p)) := by
          unfold dataBytes
          rw [hfc_acc]
          unfold cExpectedAccesses
          rw [hw_cnt_eq, h1A_eq, h1O_eq, hwo_eq]; dsimp only
          have h2A_eq := cLoop2Accesses_eq_ref m m7 ca a rfl rfl hbi_val7 hagree_fixed7
            acc1 0 (GetPendingBalanceToWithdrawForBuilder.paymentsCount a.preset - 1) (by omega)
          dsimp only [ca, toPendingArgs] at h2A_eq
          dsimp only [ca, toPendingArgs]
          rw [h2A_eq, List.cons_append, List.cons_append, List.cons_append]
          simp only [List.filter_cons, List.filter_append, List.filter_nil, beq_self_eq_true, ite_true]
          have hf_l1 : (refLoop1Accesses m a 0 0 (GetBuilderBidLimit.withdrawalsCount m a)).filter (fun a => a.write == false) =
              refLoop1Accesses m a 0 0 (GetBuilderBidLimit.withdrawalsCount m a) := by
            rw [List.filter_eq_self]; intro d hd
            rw [← h1A_eq, ← hw_cnt_eq] at hd
            have := (cLoop1Accesses_within m m7 ca a rfl rfl hagree_fixed7 hent 0 0
              (GetPendingBalanceToWithdrawForBuilder.partCount m7 ca) (by rw [hw_cnt_eq]; omega) d hd).1
            simp [this]
          have hf_l2 : (refLoop2Accesses m a acc1 0 (GetPendingBalanceToWithdrawForBuilder.paymentsCount a.preset - 1)).filter (fun a => a.write == false) =
              refLoop2Accesses m a acc1 0 (GetPendingBalanceToWithdrawForBuilder.paymentsCount a.preset - 1) := by
            rw [List.filter_eq_self]; intro d hd
            rw [← h2A_eq] at hd
            have := (cLoop2Accesses_within m m7 ca a rfl rfl hent acc1 0
              (GetPendingBalanceToWithdrawForBuilder.paymentsCount a.preset - 1) (by omega) d hd).1
            simp [this]
          rw [hf_l1, hf_l2]
          have hpo_c'' := hpo_c_eq
          dsimp only [ca, toPendingArgs] at hpo_c''
          rw [hpo_c'']; dsimp only
          have hw_nil : List.filter (fun a : DataAccess => a.write == false)
              [{ write := true, address := addr (e.state.sp.toNat - 24), bytes := 8 }] = [] := rfl
          simp only [List.flatMap_cons, List.flatMap_append, List.flatMap_nil, List.append_nil, List.filter_append]
          rw [filter_dataAccess_stack_nil e ⟨false, addr (e.state.sp.toNat - 32), 8⟩ (by
                rw [addr_sub32_eq e.state.sp h48]; exact hslot_in_stack 32 (by omega) (by omega)),
              List.nil_append, hw_nil]
          simp only [List.flatMap_nil, List.filter_nil, List.append_nil, List.append_assoc]
        have hdb_mid : dataBytes e false (e.mkEvent (i7 a.preset) fc :: evs_mid) =
            (([⟨false, addr (a.state + GetBuilderBidLimit.buildersOffset a.preset), 8⟩,
               ⟨false, addr (a.state + GetBuilderBidLimit.buildersCountOffset a.preset), 8⟩,
               ⟨false, addr (GetBuilderBidLimit.builderAddr m a a.builderIndex + GetBuilderBidLimit.builderBalanceOffset), 8⟩].flatMap
                DataAccess.addresses).filter
              (fun p => !decide (stack e p) && !decide (image e p))) := by
          unfold dataBytes
          have hev7_acc : (e.mkEvent (i7 a.preset) fc).accesses = [] := by rw [hmke]; rfl
          rw [List.flatMap_cons, hev7_acc, List.nil_append, hevs_mid_acc]
          simp only [List.filter_cons, beq_self_eq_true, show (true == false) = false from rfl,
            Bool.false_eq_true, ite_true, ite_false, List.filter_nil, List.flatMap_cons,
            List.flatMap_nil, List.filter_append]
          rw [filter_dataAccess_stack_nil e ⟨false, e.state.sp - 16#64, 8⟩ (hslot_in_stack 16 (by omega) (by omega)),
              filter_dataAccess_stack_nil e ⟨false, e.state.sp - 32#64, 8⟩ (hslot_in_stack 32 (by omega) (by omega)),
              filter_dataAccess_stack_nil e ⟨false, e.state.sp - 24#64, 8⟩ (hslot_in_stack 24 (by omega) (by omega)),
              filter_dataAccess_stack_nil e ⟨false, e.state.sp - 8#64, 8⟩ (hslot_in_stack 8 (by omega) (by omega)),
              filter_dataAccess_stack_nil e ⟨false, e.state.sp - 48#64, 8⟩ (hslot_in_stack 48 (by omega) (by omega)),
              filter_dataAccess_stack_nil e ⟨false, e.state.sp - 40#64, 8⟩ (hslot_in_stack 40 (by omega) (by omega)),
              List.nil_append, List.append_nil]
          rfl
        rw [hdb_pro, hdb_c, hdb_mid, List.append_assoc]
        apply congrArg (List.append (observedWord e false a.builderIndexPtr))
        unfold refNonStackAccesses
        rw [hwo_eq, hpo_some]; dsimp only
        simp only [List.flatMap_append, List.filter_append, List.append_assoc]
      have hlen_eq : (evs_pro ++ evs_c ++ (e.mkEvent (i7 a.preset) fc :: evs_mid)).length = refExpectedSteps m a := by
        simp only [List.length_append, List.length_cons, hevs_pro_len, hevs_mid_len, hfc_len]
        unfold refExpectedSteps cExpectedSteps
        rw [hpo_some, hw_cnt_eq, h1S_eq, h1O_eq, hwo_eq]
        obtain ⟨h2S_eq, h2O_eq⟩ := cLoop2Steps_eq_ref m m7 ca a rfl rfl hbi_val7 hagree_fixed7
          acc1 0 (GetPendingBalanceToWithdrawForBuilder.paymentsCount a.preset - 1) (by omega)
        have hpc_eq : GetPendingBalanceToWithdrawForBuilder.paymentsCount a.preset - 1 + 1 =
            GetPendingBalanceToWithdrawForBuilder.paymentsCount a.preset := by omega
        rw [hpc_eq] at h2O_eq
        have hpo_c' := hpo_c_eq
        rw [show ca.preset = a.preset from rfl] at hpo_c'
        rw [show ca.preset = a.preset from rfl]; dsimp only
        rw [h2S_eq, ← h2O_eq, hpo_c']
        cases a.preset <;> dsimp only <;> omega
      refine ⟨f, evs_pro ++ evs_c ++ (e.mkEvent (i7 a.preset) fc :: evs_mid),
        hwrap hwalk_after, ⟨?_, hsuffixFP.trans ((floatingStep (show s8 = e.prog.evalInst (i7 a.preset) fc from rfl)).trans (cFP.trans hproFP))⟩, ?_, ?_, hdb_false, ?_, ?_, ?_, hlen_eq, ?_, ?_, ?_, ?_, ?_⟩
      · refine ⟨hf_pc, hf_sp, fun k hk1 hk2 => ?_, ?_⟩
        · by_cases h29 : k = 29
          · subst h29; exact hf_x29
          · change f.readReg64 (argReg k) = e.state.readReg64 (argReg k)
            rw [hf_oth k (by omega) (by omega)]
            change s8.readReg64 (.gpr (BitVec.ofNat 5 k)) = _
            dsimp only [s8]; rw [hs8_step.2.2.2.2.2 _]
            exact hfc_x1829.1 k hk1 (by omega)
        · change f.readReg64 (argReg 18) = e.state.readReg64 (argReg 18)
          rw [hf_oth 18 (by omega) (by omega)]
          change s8.readReg64 (.gpr 18#5) = _
          dsimp only [s8]; rw [hs8_step.2.2.2.2.2 _]
          exact hfc_x1829.2
      · intro p hpns hnot
        rw [hf_mem, read8_write64_outside _ _ habi.outFits _ _ hnot]
        exact hs8_out p hpns
      · intro h
        unfold expectedResult at h
        rw [hpo_some] at h
        cases h
      · rw [dataBytes_append, dataBytes_append, hdb_pro_write, hdb_leaf_write]
        simp only [List.nil_append, externalWrite, expectedResult, hpo_some]
        unfold dataBytes observedWord
        have hev7_acc : (e.mkEvent (i7 a.preset) fc).accesses = [] := by rw [hmke]; rfl
        rw [List.flatMap_cons, hev7_acc, List.nil_append, hevs_mid_acc]
        rfl
      · rw [calls_append, calls_append, hpro_calls, hc_calls, List.append_nil]
        have : calls e (e.mkEvent (i7 a.preset) fc :: evs_mid) = [] := by
          apply calls_eq_nil_of_all
          intro ev hev
          rcases List.mem_cons.mp hev with rfl | hev
          · rw [hmke]; rfl
          · exact (hevs_mid_ev ev hev).2
        rw [this, List.append_nil]
      · apply stackUse_le_of_all
        intro ev hev
        simp only [List.mem_append, List.mem_cons] at hev
        rcases hev with (hev | hev) | (rfl | hev)
        · exact hpro_low ev hev
        · exact hc_low ev hev
        · have : (e.mkEvent (i7 a.preset) fc).low = e.state.sp - 48#64 := by
            rw [hmke]; dsimp only [mkEvent]; rw [hfc_sp_eq]
          rw [this]
          have : e.state.sp - (e.state.sp - 48#64) = 48#64 := by bv_omega
          rw [this]; decide
        · exact (hevs_mid_ev ev hev).1
      · simp only [List.length_append, List.length_cons, hevs_pro_len, hevs_mid_len, hfc_len]
        unfold stepBound
        cases a.preset <;> dsimp only <;> omega
      · change (f.readReg64 (.gpr 0#5)).toNat = GetBuilderBidLimit.expectedStatus m a
        rw [hf_x0]
        unfold GetBuilderBidLimit.expectedStatus GetBuilderBidLimit.expectedResult
        rw [hpo_some]
        rfl
      · intro limit hres
        unfold GetBuilderBidLimit.expectedResult at hres
        rw [hpo_some] at hres
        simp only [Except.ok.injEq] at hres
        subst hres
        rw [← read64_toNat_eq_u64At f.mem f.mem.read8 (fun _ => rfl), hf_mem, read64_write64]
        unfold limitWord
        have hb : GetBuilderBidLimit.builderBalance m a < 2 ^ 64 :=
          GetBuilderBidLimit.u64At_lt m _
        have hl : (if total ≤ GetBuilderBidLimit.builderBalance m a then
            GetBuilderBidLimit.builderBalance m a - total else 0) / GetBuilderBidLimit.ethToGwei < 2^64 := by
          split <;> exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl]
        by_cases hle : total ≤ GetBuilderBidLimit.builderBalance m a
        · simp [hle]
        · rw [ite_eq_right hle, Nat.sub_eq_zero_of_le (by omega)]
      · intro p hp; rw [hdb_false] at hp; exact hread_all p hp
      · refine ⟨cBase, _, hprog, hcall_reach, cControl, ?_⟩
        rw [List.map_append, List.map_append, hproPC, List.map_cons, eventPC e hmke, hfc_pc_28, hsuffixPC, hpo_some]
        rfl
    cases hpr : a.preset
    · obtain ⟨f, evs_mid, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9, hm10, hm11, hm12, hm13, hm14⟩ :=
        eval_mid_mainnet e m a cBase hpr hent hprog hmke h48 hal hsp_perm
          (fun p hp => (hsp_apart p hp).2.1) hread_perm
          habi.outFits hout_write hout_code hout_stack hstack_eq htext_p
          s8 hs8_st hs8_pc hs8_sp hs8_perm hs8_lazy hs8_load hs8_out
          hs8_st_mem hs8_bi_mem total htot_lt hs8_pend_mem hs8_x29_mem hs8_out_mem hs8_x30_mem
      exact hmid_res f evs_mid hm0 hm1 hm2 hm3 hm4 hm5 hm6 hm7 hm8 hm9
        (by rw [hm10, hpr]) (by rw [hm11, hpr]) hm12 hm13 (by rw [hm14, hpr])
    · obtain ⟨f, evs_mid, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9, hm10, hm11, hm12, hm13, hm14⟩ :=
        eval_mid_minimal e m a cBase hpr hent hprog hmke h48 hal hsp_perm
          (fun p hp => (hsp_apart p hp).2.1) hread_perm
          habi.outFits hout_write hout_code hout_stack hstack_eq htext_p
          s8 hs8_st hs8_pc hs8_sp hs8_perm hs8_lazy hs8_load hs8_out
          hs8_st_mem hs8_bi_mem total htot_lt hs8_pend_mem hs8_x29_mem hs8_out_mem hs8_x30_mem
      exact hmid_res f evs_mid hm0 hm1 hm2 hm3 hm4 hm5 hm6 hm7 hm8 hm9
        (by rw [hm10, hpr]) (by rw [hm11, hpr]) hm12 hm13 (by rw [hm14, hpr])


private theorem expected_error {m : Lantern.Reference.Memory} {a : Args} {code : Nat}
    (h : expectedResult m a = .error code) : code = Status.INVALID_OVERFLOW := by
  unfold expectedResult at h
  split at h
  · cases h
  · exact (Except.error.inj h).symm

theorem return_limit :
    ∀ e m a f run limit, ABISpec.entry m a → machine.admissible e m a →
      machine.exec e f run → expectedResult m a = .ok limit →
      u64At f.mem.read8 a.out = limit := by
  intro e m a f run limit entry admitted ⟨evs, walk, _⟩ result
  obtain ⟨_, _, chosen, _, _, _, _, _, _, _, _, _, _, limitEq, _, _⟩ :=
    eval_fn e m a entry admitted
  obtain ⟨rfl, rfl⟩ := DWalk.unique walk chosen
  exact limitEq limit result

theorem equal : ABISpec.Equal .arm64 stepBound machine := by
  intro e m a entry admitted
  obtain ⟨f, evs, walk, returned, frame, rollback, _, writes, actualCalls, peak, _, steps, status, limit, reads, _⟩ :=
    eval_fn e m a entry admitted
  refine ⟨⟨f, project e f evs, evs, walk, rfl⟩, ?_⟩
  intro observed run ⟨trace, ran, projected⟩
  obtain ⟨rfl, rfl⟩ := DWalk.unique walk ran
  rw [projected]
  have keep (p : Lantern.Reference.Address) (hp : ABISpec.readable m a p) :
      f.mem.read8 p = m p :=
    frame p (fun hs => (admitted.1.2.stackApart p hs).2.1 hp) (entry.readable_apart hp)
  have statusEq : (project e f evs).status = expectedStatus m a := status
  have result : ABISpec.result m a (project e f evs).status (project e f evs).after := by
    change GetBuilderBidLimit.ABI.result m a (project e f evs).status f.mem.read8
    unfold GetBuilderBidLimit.ABI.result
    refine ⟨?_, ?_, ?_⟩
    · rw [statusEq]
      cases h : expectedResult m a with
      | ok n =>
          refine ⟨?_, limit n h⟩
          simp only [expectedStatus, h]
      | error code =>
          refine ⟨?_, ?_⟩
          · simp only [expectedStatus, h]
          · intro j hj
            have hs : expectedResult m a = .error Status.INVALID_OVERFLOW := by rw [h, expected_error h]
            simpa only [addr, BitVec.ofNat_add] using
              rollback hs _ (wordByteInside entry.outFits hj)
    · intro j hj
      have hp := keep (addr a.state + BitVec.ofNat 64 j) (Or.inl (by
        rw [show addr a.state + BitVec.ofNat 64 j = addr (a.state + j) from by simp [addr, BitVec.ofNat_add]]
        unfold Within addr
        have hfit := entry.stateFits
        unfold Fits at hfit
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        omega))
      simpa only [addr, BitVec.ofNat_add] using hp
    · intro j hj
      simpa only [addr, BitVec.ofNat_add] using
        keep _ (Or.inr (wordByteInside entry.indexFits hj))
  refine ⟨{ result := result
            writes := ?_
            reads := fun p hp => Or.inl (reads p hp)
            unchanged := fun p hw _ hs => frame p hs hw
            rollback := fun _ p hp => keep p (Or.inl hp)
            noFailedEffects := fun _ => rfl
            calls := ?_
            stack := peak
            steps := steps
            effects := rfl }, returned⟩
  · intro p hp
    change p ∈ dataBytes e true evs at hp
    rw [writes] at hp
    unfold externalWrite at hp
    split at hp
    · simp at hp
    · exact Or.inl (writeWordAllowed entry.outFits hp)
  · intro c hc
    change c ∈ calls e evs at hc
    rw [actualCalls, List.mem_singleton] at hc
    subst c
    simp [ABISpec, GetBuilderBidLimit.ABI.spec, GetBuilderBidLimit.spec]

theorem publicTrace : ABISpec.PublicTrace machine := by
  intro (e₁ : Env) (e₂ : Env) m₁ m₂ a f₁ f₂ r₁ r₂ he₁ he₂ ha₁ ha₂ same agree
    ⟨evs₁, walk₁, proj₁⟩ ⟨evs₂, walk₂, proj₂⟩
  obtain ⟨_, _, chosen₁, _, _, _, reads₁, writes₁, calls₁, _, len₁, _, _, _, _, _⟩ :=
    eval_fn e₁ m₁ a he₁ ha₁
  obtain ⟨_, _, chosen₂, _, _, _, reads₂, writes₂, calls₂, _, len₂, _, _, _, _, _⟩ :=
    eval_fn e₂ m₂ a he₂ ha₂
  obtain ⟨rfl, rfl⟩ := DWalk.unique walk₁ chosen₁
  obtain ⟨rfl, rfl⟩ := DWalk.unique walk₂ chosen₂
  rcases same.1 with ⟨hbase, htext, _, hstack, _, hsp, _⟩
  have samples := GetBuilderBidLimit.ABI.publicInputsAgree he₁ (fun p hp =>
    agree p (he₁.public_readable hp) (fun h => h hp))
  obtain ⟨readTrace, stepTrace, pending⟩ := referenceTrace_public m₁ m₂ a samples
  have filters : (fun p => !decide (stack e₁ p) && !decide (image e₁ p)) =
      (fun p => !decide (stack e₂ p) && !decide (image e₂ p)) := by
    funext p; simp only [stack, image, hbase, htext, hstack, hsp]
  have word (write : Bool) (ptr : Nat) : observedWord e₁ write ptr = observedWord e₂ write ptr := by
    unfold observedWord; rw [filters]
  have result : expectedResult m₁ a = expectedResult m₂ a := by
    unfold expectedResult; rw [pending, samples.balance]
  rw [proj₁, proj₂]
  dsimp only [project]
  refine ⟨?_, ?_, ?_, rfl, ?_⟩
  · rw [reads₁, reads₂, readTrace, filters, word]
  · rw [writes₁, writes₂]
    unfold externalWrite
    rw [result]
    split <;> first | rfl | exact word _ _
  · rw [calls₁, calls₂]
  · rw [len₁, len₂, stepTrace]

private theorem LeafControl.public {e₁ e₂ : Env} {m₁ m₂ : Lantern.Reference.Memory} {a : Args} {base : BitVec 64}
    {pcs₁ pcs₂ : List (BitVec 64)} (same : SamePublic e₁ e₂)
    (inputs : GetBuilderBidLimit.ABI.PublicInputsAgree m₁ m₂ a)
    (left : LeafControl e₁ m₁ a base pcs₁) (right : LeafControl e₂ m₂ a base pcs₂) : pcs₁ = pcs₂ := by
  rcases same with ⟨outerBase, _, _, _, _, outerSp, outerRegs⟩
  rcases left with ⟨l₁, mem₁, _, _, ent₁, adm₁, base₁, text₁, start₁, stack₁, pc₁, sp₁, ret₁, regs₁,
    ⟨idx₁, off₁, count₁, withdrawals₁, payments₁⟩, run₁, rfl⟩
  rcases right with ⟨l₂, mem₂, _, _, ent₂, adm₂, base₂, text₂, start₂, stack₂, pc₂, sp₂, ret₂, regs₂,
    ⟨idx₂, off₂, count₂, withdrawals₂, payments₂⟩, run₂, rfl⟩
  rw [← outerSp] at ent₂ adm₂ idx₂ off₂ count₂ withdrawals₂ payments₂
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
  apply Lantern.Proofs.ARM64.lantern_get_pending_balance_to_withdraw_for_builder.pcTrace_eq
    l₁ l₂ mem₁ mem₂ _ ent₁ ent₂ adm₁ adm₂ leafSame _ run₁ run₂
  refine ⟨idx₁.trans idx₂.symm, off₁.trans (inputs.pending.offset.trans off₂.symm),
    count₁.trans (inputs.pending.count.trans count₂.symm), ?_, ?_⟩
  · intro i hi
    rw [count₁] at hi
    have hi₂ : i < withdrawalsCount m₂ a := by
      rw [← (show withdrawalsCount m₁ a = withdrawalsCount m₂ a from inputs.pending.count)]
      exact hi
    obtain ⟨lhs₁, lhs₂⟩ := withdrawals₁ i hi
    obtain ⟨rhs₁, rhs₂⟩ := withdrawals₂ i hi₂
    obtain ⟨mid₁, mid₂⟩ := inputs.pending.withdrawals i hi
    exact ⟨lhs₁.trans (mid₁.trans rhs₁.symm), lhs₂.trans (mid₂.trans rhs₂.symm)⟩
  · intro i hi
    obtain ⟨lhs₁, lhs₂⟩ := payments₁ i hi
    obtain ⟨rhs₁, rhs₂⟩ := payments₂ i hi
    obtain ⟨mid₁, mid₂⟩ := inputs.pending.payments i hi
    exact ⟨lhs₁.trans (mid₁.trans rhs₁.symm), lhs₂.trans (mid₂.trans rhs₂.symm)⟩

private theorem calleePlacementUnique {e₁ e₂ : Env} {p : Preset} {c₁ c₂ : BitVec 64}
    (sameBase : e₁.base = e₂.base) (sameProg : e₁.prog = e₂.prog) (loaded : e₁.prog.CodeLoaded e₁.state.mem)
    (first : e₁.prog = Arm64.Program.ofWords e₁.base (linkedWords p e₁.base c₁))
    (second : e₂.prog = Arm64.Program.ofWords e₂.base (linkedWords p e₂.base c₂))
    (reach₁ : CallReach (e₁.base + 32#64) c₁) (reach₂ : CallReach (e₂.base + 32#64) c₂) : c₁ = c₂ := by
  have loaded₂ : e₂.prog.CodeLoaded e₁.state.mem := sameProg ▸ loaded
  have call₁ := fetch_caller_bl (first ▸ loaded)
  have call₂ := fetch_caller_bl (second ▸ loaded₂)
  rw [← first] at call₁
  rw [← second, ← sameBase, ← sameProg, call₁] at call₂
  have displacement := Arm64.Instr.bl.inj (Option.some.inj call₂)
  unfold CallReach at reach₁ reach₂
  rw [← sameBase] at reach₂
  rw [← reach₁, ← reach₂, displacement]

/-- Retired instruction addresses from a complete, actual linked ARM64 walk. -/
def controlExecution (e : Env) (f : Arm64.State) (pcs : List Lantern.Reference.Address) : Prop :=
  ∃ evs, DWalk e.prog e.mkEvent 0 e.state f evs ∧ pcs = evs.map Event.pc

theorem controlTrace : GetBuilderBidLimit.ABI.ControlTrace machine controlExecution := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ adm₁ adm₂ same agrees
    ⟨trace₁, exec₁, hpcs₁⟩ ⟨trace₂, exec₂, hpcs₂⟩
  obtain ⟨_, _, actual₁, _, _, _, _, _, _, _, _, _, _, _, _, base₁, leaf₁, prog₁, reach₁, split₁, shape₁⟩ :=
    eval_fn e₁ m₁ a he₁ adm₁
  obtain ⟨_, _, actual₂, _, _, _, _, _, _, _, _, _, _, _, _, base₂, leaf₂, prog₂, reach₂, split₂, shape₂⟩ :=
    eval_fn e₂ m₂ a he₂ adm₂
  obtain ⟨_, rfl⟩ := DWalk.unique exec₁ actual₁
  obtain ⟨_, rfl⟩ := DWalk.unique exec₂ actual₂
  have placement := calleePlacementUnique same.1.1 same.2 adm₁.1.2.loaded prog₁ prog₂ reach₁ reach₂
  rw [← placement] at split₂
  have inputs := GetBuilderBidLimit.ABI.publicInputsAgree he₁ (fun p hp =>
    agrees p (he₁.public_readable hp) (fun h => h hp))
  obtain ⟨_, _, pending⟩ := referenceTrace_public m₁ m₂ a inputs
  rw [hpcs₁, hpcs₂, shape₁, shape₂, same.1.1, LeafControl.public same.1 inputs split₁ split₂, pending]

private def wBase : BitVec 64 := 0x10000#64
private def wcBase : BitVec 64 := 0x20000#64
private def wSp : BitVec 64 := 0x30000#64
private def wState : Nat := 0x100000
private def wMinBytes : Nat := GetBuilderBidLimit.ABI.fixedStateBytes .minimal
private def wArgs : Args := ⟨.minimal, wState, 0, 0x120000, 0x120008, 0x5000⟩
private def wProg : Arm64.Program := Arm64.Program.ofWords wBase (linkedWords .minimal wBase wcBase)
private def wcProg : Arm64.Program := Arm64.Program.ofWords wcBase (cPresetWords .minimal).toList

private def wWriteU64 (off val : Nat) (p : BitVec 64) : Option (BitVec 8) :=
  if _h : off ≤ p.toNat ∧ p.toNat < off + 8 then
    some (BitVec.ofNat 8 (val >>> (8 * (p.toNat - off))))
  else none

private def wMem : Arm64.Memory :=
  { cells := fun p =>
      if _h : wBase.toNat ≤ p.toNat ∧ p.toNat < wBase.toNat + wProg.code.length then
        some (some Perm.rx, wProg.code[p.toNat - wBase.toNat]'(by omega))
      else if _h2 : wcBase.toNat ≤ p.toNat ∧ p.toNat < wcBase.toNat + wcProg.code.length then
        some (some Perm.rx, wcProg.code[p.toNat - wcBase.toNat]'(by omega))
      else if let some b := wWriteU64 (wState + GetBuilderBidLimit.buildersOffset .minimal) wMinBytes p then
        some (some Perm.rw, b)
      else if let some b := wWriteU64 (wState + GetBuilderBidLimit.buildersCountOffset .minimal) 1 p then
        some (some Perm.rw, b)
      else if let some b := wWriteU64 (wState + GetBuilderBidLimit.builderPendingWithdrawalsOffset .minimal) 0x4100 p then
        some (some Perm.rw, b)
      else if let some b := wWriteU64 wState 0x4100 p then
        some (some Perm.rw, b)
      else
        some (some Perm.rw, 0#8) }

private def wStateArm : Arm64.State :=
  ((({ sp := wSp, pc := wBase, mem := wMem : Arm64.State }.writeReg64
    (argReg 0) (addr wArgs.state)).writeReg64 (argReg 1) (addr wArgs.builderIndexPtr)).writeReg64
      (argReg 2) (addr wArgs.out))

private def wEnv : Env :=
  { state := wStateArm
    prog := wProg
    base := wBase
    textBytes := 4 * (presetWords .minimal).size
    calleeName := fun pc =>
      if pc = wcBase then "lantern_get_pending_balance_to_withdraw_for_builder" else ""
    mkEvent := mkEvent
    stackBytes := 48
    entryOffset := 0 }

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2500000 in
theorem nonVacuity : ∃ e m a, ABISpec.entry m a ∧ machine.admissible e m a := by
  have hw_base : wBase.toNat = 0x10000 := rfl
  have hwc_base : wcBase.toNat = 0x20000 := rfl
  have hwsp : wSp.toNat = 0x30000 := rfl
  have hprog_len : wProg.code.length = 116 := by decide
  have hcprog_len : wcProg.code.length = 128 := by decide
  have bOff : buildersPartOffset wMem.read8 wArgs = 0x3948 := by decide +kernel
  have nBuilders : buildersCount wMem.read8 wArgs = 1 := by decide +kernel
  have wOff : withdrawalsPartOffset wMem.read8 wArgs = 0x4100 := by decide +kernel
  have nWithdrawals : withdrawalsCount wMem.read8 wArgs = 0 := by decide +kernel
  have logical : u64At wMem.read8 wArgs.state = 0x4100 := by decide +kernel
  have hload_w : wProg.CodeLoaded wMem := by
    unfold Arm64.Program.CodeLoaded
    refine ⟨by decide, by rw [hprog_len]; decide, fun i hi => ?_⟩
    have hlen_lt : i < 116 := by rw [← hprog_len]; exact hi
    have ha_toNat : (wProg.base + BitVec.ofNat 64 i).toNat = wBase.toNat + i := by
      change (wBase + BitVec.ofNat 64 i).toNat = wBase.toNat + i
      rw [BitVec.toNat_add, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
          Nat.mod_eq_of_lt (by simp [wBase]; omega)]
    have hc1 : wBase.toNat ≤ (wProg.base + BitVec.ofNat 64 i).toNat ∧
        (wProg.base + BitVec.ofNat 64 i).toNat < wBase.toNat + wProg.code.length := by
      rw [ha_toNat, hprog_len]; simp [wBase]; omega
    change wMem.read8 (wProg.base + BitVec.ofNat 64 i) = wProg.code[i] ∧
      wMem.perm (wProg.base + BitVec.ofNat 64 i) = some Perm.rx ∧
      wMem.isLazyFree (wProg.base + BitVec.ofNat 64 i) = false
    have hel : ∀ (a b : Nat) (ha : a < wProg.code.length) (hb : b < wProg.code.length),
        a = b → wProg.code[a]'ha = wProg.code[b]'hb := fun _ _ _ _ h => by subst h; rfl
    have hidx_eq : (wProg.base + BitVec.ofNat 64 i).toNat - wBase.toNat = i := by rw [ha_toNat]; omega
    dsimp only [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, wMem]
    rw [dite_eq_left_of_eq_true (eq_true hc1)]
    exact ⟨hel _ _ _ _ hidx_eq, rfl, rfl⟩
  have hload_wc : wcProg.CodeLoaded wMem := by
    unfold Arm64.Program.CodeLoaded
    refine ⟨by decide, by rw [hcprog_len]; decide, fun i hi => ?_⟩
    have ha_toNat : (wcProg.base + BitVec.ofNat 64 i).toNat = wcBase.toNat + i := by
      change (wcBase + BitVec.ofNat 64 i).toNat = wcBase.toNat + i
      rw [BitVec.toNat_add, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
          Nat.mod_eq_of_lt (by rw [hwc_base]; rw [hcprog_len] at hi; omega)]
    have hdisj1 : ¬(wBase.toNat ≤ (wcProg.base + BitVec.ofNat 64 i).toNat ∧
        (wcProg.base + BitVec.ofNat 64 i).toNat < wBase.toNat + wProg.code.length) := by
      rw [ha_toNat, hprog_len, hw_base, hwc_base]; omega
    have hc2 : wcBase.toNat ≤ (wcProg.base + BitVec.ofNat 64 i).toNat ∧
        (wcProg.base + BitVec.ofNat 64 i).toNat < wcBase.toNat + wcProg.code.length := by
      rw [ha_toNat]; exact ⟨Nat.le_add_right _ _, by omega⟩
    change wMem.read8 (wcProg.base + BitVec.ofNat 64 i) = wcProg.code[i] ∧
      wMem.perm (wcProg.base + BitVec.ofNat 64 i) = some Perm.rx ∧
      wMem.isLazyFree (wcProg.base + BitVec.ofNat 64 i) = false
    have hel : ∀ (a b : Nat) (ha : a < wcProg.code.length) (hb : b < wcProg.code.length),
        a = b → wcProg.code[a]'ha = wcProg.code[b]'hb := fun _ _ _ _ h => by subst h; rfl
    have hidx_eq : (wcProg.base + BitVec.ofNat 64 i).toNat - wcBase.toNat = i := by rw [ha_toNat]; omega
    dsimp only [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, wMem]
    rw [dite_eq_right_of_eq_false (eq_false hdisj1), dite_eq_left_of_eq_true (eq_true hc2)]
    exact ⟨hel _ _ _ _ hidx_eq, rfl, rfl⟩
  have hnot_code_rw : ∀ p : BitVec 64,
      ¬(wBase.toNat ≤ p.toNat ∧ p.toNat < wBase.toNat + wProg.code.length) →
      ¬(wcBase.toNat ≤ p.toNat ∧ p.toNat < wcBase.toNat + wcProg.code.length) →
      wMem.canRead p 1 = true ∧ wMem.canWrite p 1 = true := by
    intro p h1 h2
    have hcell : ∃ b, wMem.cells p = some (some Perm.rw, b) := by
      dsimp only [wMem]; simp only [h1, h2, ↓reduceDIte]
      cases wWriteU64 (wState + GetBuilderBidLimit.buildersOffset .minimal) wMinBytes p with
      | some b => exact ⟨b, rfl⟩
      | none =>
        cases wWriteU64 (wState + GetBuilderBidLimit.buildersCountOffset .minimal) 1 p with
        | some b => exact ⟨b, rfl⟩
        | none =>
          cases wWriteU64 (wState + GetBuilderBidLimit.builderPendingWithdrawalsOffset .minimal) 0x4100 p with
          | some b => exact ⟨b, rfl⟩
          | none =>
            cases wWriteU64 wState 0x4100 p with
            | some b => exact ⟨b, rfl⟩
            | none => exact ⟨0#8, rfl⟩
    rcases hcell with ⟨b, hb⟩
    have hp : wMem.perm p = some Perm.rw := by simp [Arm64.Memory.perm, hb]; decide
    have hl : wMem.isLazyFree p = false := by simp [Arm64.Memory.isLazyFree, hb]; decide
    refine ⟨?_, ?_⟩
    · simp [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree, hp, hl]; decide
    · simp [Arm64.Memory.canWrite, Arm64.Memory.allPerm, hp]; decide
  have hrw (p : BitVec 64) (lower : 0x100000 ≤ p.toNat) :
      wMem.canRead p 1 = true ∧ wMem.canWrite p 1 = true :=
    hnot_code_rw p (by rw [hw_base, hprog_len]; omega) (by rw [hwc_base, hcprog_len]; omega)
  have hstack (p : BitVec 64) (hp : stack wEnv p) :
      0x30000 - 48 ≤ p.toNat ∧ p.toNat < 0x30000 := hp
  have hread (p : BitVec 64) (hp : ABISpec.readable wMem.read8 wArgs p) : 0x100000 ≤ p.toNat := by
    rcases hp with h | h
    · exact h.1
    · change 0x120000 ≤ p.toNat ∧ p.toNat < 0x120000 + 8 at h; omega
  have hwrite (p : BitVec 64) (hp : ABISpec.writable wMem.read8 wArgs p) : 0x100000 ≤ p.toNat := by
    change 0x120008 ≤ p.toNat ∧ p.toNat < 0x120008 + 8 at hp; omega
  refine ⟨wEnv, wMem.read8, wArgs, ?_, ?_⟩
  · refine ⟨by decide, by unfold Fits; decide, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by unfold Fits; decide,
      by decide +kernel, ?_, by decide, by unfold Fits; decide, by unfold Apart; decide, by unfold Apart; decide⟩
    · rw [bOff] <;> decide
    · rw [bOff] <;> decide
    · rw [bOff, nBuilders, wOff] <;> decide
    · rw [wOff] <;> decide
    · rw [wOff, nWithdrawals, logical] <;> decide
    · rw [logical] <;> decide
    · rw [nBuilders] <;> decide
  · refine ⟨⟨⟨⟨none, .minimal, some .gloas, 1⟩, by decide, rfl, rfl, rfl⟩, ?_⟩, ?_⟩
    · refine ⟨hload_w, by decide, rfl, rfl, fun _ => rfl, by decide, ?_, ?_, by decide,
        rfl, by decide, ?_, ?_, ?_, fun p hp => (hrw p (hread p hp)).1, fun p hp => hrw p (hwrite p hp)⟩
      · intro i hi
        change i < 3 at hi
        rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;> rfl
      · intro n hn
        change n ∈ [wState, 0x120000, 0x120008] at hn
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
        rcases hn with rfl | rfl | rfl <;> decide
      · intro p hp
        have hs := hstack p hp
        refine ⟨?_, fun hr => by have := hread p hr; omega, fun hw => by have := hwrite p hw; omega⟩
        change ¬(0x10000 ≤ p.toNat ∧ p.toNat < 0x10000 + 116)
        omega
      · intro p hp
        have hw := hwrite p hp
        change ¬(0x10000 ≤ p.toNat ∧ p.toNat < 0x10000 + 116)
        omega
      · intro p hp
        have hs := hstack p hp
        exact hnot_code_rw p (by rw [hw_base, hprog_len]; omega) (by rw [hwc_base, hcprog_len]; omega)
    · refine ⟨wcBase, rfl, rfl, by unfold CallReach callImm; decide, by decide, hload_wc, ?_⟩
      intro p hp hs
      have hn := hstack p hs
      change 0x20000 ≤ p.toNat ∧ p.toNat < 0x20000 + 128 at hp
      omega

end Lantern.ARM64.lantern_get_builder_bid_limit
