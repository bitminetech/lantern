import LanternReference.ActiveInputs
import LanternReference.ComputeEpochAtSlot
import LanternReference.GetCurrentEpoch
import LanternReference.GetTotalActiveBalance
import LanternModels.ARM64.lantern_compute_epoch_at_slotImage
import LanternModels.ARM64.lantern_get_current_epochImage
import LanternModels.ARM64.lantern_get_total_active_balanceImage
import LanternProofs.ARM64.Contract
import LanternProofs.ARM64.Helpers
import LanternProofs.ARM64.lantern_compute_epoch_at_slot.Equal
import LanternProofs.ARM64.lantern_get_current_epoch.Equal

/-!
ARM64 (`Armv8.0-A`, AAPCS64) `equal`, `publicTrace`, and `nonVacuity` proofs for
`lantern_get_total_active_balance` (`<fork>.o`, all 8 forks × `mainnet`/`minimal`),
composing `Lantern.ARM64.lantern_get_current_epoch.equal` across the `bl` at `+0x14`.
-/
namespace Lantern.Proofs.ARM64.lantern_get_total_active_balance

open Arm64
open Lantern.Models
open Lantern.Models.ARM64
open Lantern.Models.ARM64.lantern_get_total_active_balance
open Lantern.Reference
open Lantern.Reference.GetTotalActiveBalance
open Lantern.Contract
open Lantern.Proofs.ARM64.Contract
open Lantern.Proofs.ARM64.Helpers
open Lantern.Proofs.ARM64.Helpers.Mem

abbrev spec := Lantern.Reference.GetTotalActiveBalance.spec
abbrev argsList := Lantern.Reference.GetTotalActiveBalance.argsList

def stepBound : Lantern.Reference.Memory → Args → Nat :=
  fun m a => 43 + 11 * validatorsCount m a

def mkEvent (inst : Arm64.Instr) (s : Arm64.State) : Event :=
  { pc := s.pc
    low := s.sp
    accesses := dataAccesses inst s
    target := match inst with
      | .bl offset => some (s.pc + offset)
      | .blr rn => some (s.readReg64 rn)
      | _ => none }

def presetWords : Preset → Array (BitVec 32)
  | .mainnet => words0
  | .minimal => words1

private theorem presetWords_size (p : Preset) :
    (presetWords p).size = match p with | .mainnet => 49 | .minimal => 45 := by
  cases p <;> decide

private theorem relocs_check :
    relocations0 = [⟨0x14, "lantern_get_current_epoch", "call"⟩] ∧
    relocations1 = [⟨0x14, "lantern_get_current_epoch", "call"⟩] :=
  ⟨rfl, rfl⟩

def linkedArr (p : Preset) (base c1Base : BitVec 64) : Array (BitVec 32) :=
  (presetWords p).set! 5 (blWord (callImm (base + 20#64) c1Base))

def linkedWords (p : Preset) (base c1Base : BitVec 64) : List (BitVec 32) :=
  (linkedArr p base c1Base).toList

private theorem linkedArr_size (p : Preset) (base c1Base : BitVec 64) :
    (linkedArr p base c1Base).size = (presetWords p).size := by
  simp only [linkedArr, Array.set!]; cases p <;> simp [presetWords_size]

abbrev c1LinkedArr := Lantern.Proofs.ARM64.lantern_get_current_epoch.linkedArr
abbrev c1CallImm := callImm
abbrev c1CallReach := CallReach
abbrev c3Words (p : Preset) := Lantern.ARM64.lantern_compute_epoch_at_slot.presetWords p

def LinkedAt (e : Contract.Env) (p : Preset) (c1Base c3Base : BitVec 64) : Prop :=
    e.prog = Arm64.Program.ofWords e.base (linkedWords p e.base c1Base) ∧
    CallReach (e.base + 20#64) c1Base ∧
    c1CallReach (c1Base + 12#64) c3Base ∧
    e.calleeName c1Base = "lantern_get_current_epoch" ∧
    e.calleeName c3Base = "lantern_compute_epoch_at_slot" ∧
    (Arm64.Program.ofWords c1Base (c1LinkedArr c1Base c3Base).toList).CodeLoaded e.state.mem ∧
    (Arm64.Program.ofWords c3Base (c3Words p).toList).CodeLoaded e.state.mem ∧
    (∀ addr, Within c1Base.toNat 24 addr → ¬Contract.stack e addr) ∧
    (∀ addr, Within c3Base.toNat 20 addr → ¬Contract.stack e addr) ∧
    Fits c1Base.toNat 24 ∧ Fits c3Base.toNat 20 ∧
    Apart e.base.toNat e.textBytes c1Base.toNat 24 ∧
    Apart e.base.toNat e.textBytes c3Base.toNat 20 ∧
    Apart c1Base.toNat 24 c3Base.toNat 20

def HasCalleePreset (e : Contract.Env) (p : Preset) : Prop :=
  e.textBytes = 4 * (presetWords p).size ∧
  e.entryOffset = 0 ∧
  e.mkEvent = mkEvent ∧
  ∃ c1Base c3Base : BitVec 64, LinkedAt e p c1Base c3Base

def fixEnv (e : Contract.Env) : Prop :=
  ∃ p : Preset, HasCalleePreset e p

def FullArgumentPlacement (e : Contract.Env) (a : Args) : Prop :=
  (∀ p, argumentByte a p → ¬Contract.stack e p) ∧
  (∀ p, Within a.state a.stateBytes p → e.state.mem.canRead p 1 = true) ∧
  (∀ p, Within a.scratch a.scratchBytes p →
    e.state.mem.canRead p 1 = true ∧ e.state.mem.canWrite p 1 = true)

def machine : Lantern.Contract.Machine Args :=
  let base := Lantern.Proofs.ARM64.Contract.machine spec argsList fixEnv
  { base with admissible := fun e m a => base.admissible e m a ∧ HasCalleePreset e a.preset ∧ FullArgumentPlacement e a }

/-! ### Decoded Instructions -/

@[reducible] private def i0  : Arm64.Instr := .stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp (-48#64))
@[reducible] private def i1  : Arm64.Instr := .addSubImm .W64 .ADD (.gpr 29#5) .sp 0#12 false
@[reducible] private def i2  : Arm64.Instr := .str .X64 (.gpr 2#5) (.Offset .sp 16#64)
@[reducible] private def i3  : Arm64.Instr := .stp .W64 (.gpr 0#5) (.gpr 1#5) (.Offset .sp 24#64)
@[reducible] private def i4  : Arm64.Instr := .addSubImm .W64 .ADD (.gpr 1#5) .sp 40#12 false
@[reducible] private def i6  : Arm64.Instr := .ldp .W64 false (.gpr 0#5) (.gpr 1#5) (.Offset .sp 24#64)
@[reducible] private def i7  : Arm64.Instr := .ldr .W64 .X64 false (.gpr 9#5) (.Offset (.gpr 1#5) 0#64)
@[reducible] private def i8  : Arm64.Instr := .addSubImm .W64 .SUB (.gpr 9#5) (.gpr 9#5) 8#12 false

@[reducible] private def im9  : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 16#5) 0x128#16 0
@[reducible] private def im10 : Arm64.Instr := .moveWide .W64 .MOVK (.gpr 16#5) 0x8#16 16
@[reducible] private def im11 : Arm64.Instr := .ldr .W64 .X64 false (.gpr 3#5) (.RegOffset (.gpr 0#5) (.gpr 16#5) .UXTX 0)
@[reducible] private def im12 : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 16#5) 0x130#16 0
@[reducible] private def im13 : Arm64.Instr := .moveWide .W64 .MOVK (.gpr 16#5) 0x8#16 16
@[reducible] private def im14 : Arm64.Instr := .ldr .W64 .X64 false (.gpr 4#5) (.RegOffset (.gpr 0#5) (.gpr 16#5) .UXTX 0)

@[reducible] private def in9  : Arm64.Instr := .ldr .W64 .X64 false (.gpr 3#5) (.Offset (.gpr 0#5) 0x1128#64)
@[reducible] private def in10 : Arm64.Instr := .ldr .W64 .X64 false (.gpr 4#5) (.Offset (.gpr 0#5) 0x1130#64)

private def chkBase : Preset → Nat
  | .mainnet => 15
  | .minimal => 11

@[reducible] private def sAddBase  : Arm64.Instr := .addSubShift .W64 .ADD (.gpr 3#5) (.gpr 0#5) (.gpr 3#5) .LSL 0
@[reducible] private def sUbfmReq  : Arm64.Instr := .bitfield .W64 .UBFM (.gpr 10#5) (.gpr 4#5) 61 60
@[reducible] private def sAddReq   : Arm64.Instr := .addSubImm .W64 .ADD (.gpr 10#5) (.gpr 10#5) 24#12 false
@[reducible] private def sCmpScr   : Arm64.Instr := .addSubShift .W64 .SUBS .xzr (.gpr 9#5) (.gpr 10#5) .LSL 0
@[reducible] private def sBccSmall : Arm64.Instr := .bCond .CC 0x6c#64
@[reducible] private def sLdrEpoch : Arm64.Instr := .ldr .W64 .X64 false (.gpr 8#5) (.Offset .sp 40#64)
@[reducible] private def sMovzAcc  : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 7#5) 0#16 0
@[reducible] private def sCbzEmpty : Arm64.Instr := .cbz .W64 false (.gpr 4#5) 0x30#64
@[reducible] private def sLdrAct   : Arm64.Instr := .ldr .W64 .X64 false (.gpr 9#5) (.Offset (.gpr 3#5) 0x68#64)
@[reducible] private def sLdrExit  : Arm64.Instr := .ldr .W64 .X64 false (.gpr 10#5) (.Offset (.gpr 3#5) 0x70#64)
@[reducible] private def sLdrEff   : Arm64.Instr := .ldr .W64 .X64 false (.gpr 11#5) (.Offset (.gpr 3#5) 0x50#64)
@[reducible] private def sCmpAct   : Arm64.Instr := .addSubShift .W64 .SUBS .xzr (.gpr 9#5) (.gpr 8#5) .LSL 0
@[reducible] private def sCcmpExit : Arm64.Instr := .condCompareReg .W64 true (.gpr 8#5) (.gpr 10#5) 0x2#4 .LS
@[reducible] private def sCselEff  : Arm64.Instr := .condSelect .W64 .CSEL (.gpr 11#5) (.gpr 11#5) .xzr .CC
@[reducible] private def sAddAcc   : Arm64.Instr := .addSubShift .W64 .ADDS (.gpr 7#5) (.gpr 7#5) (.gpr 11#5) .LSL 0
@[reducible] private def sBCarry : Arm64.Instr := .bCond .CS 52#64
@[reducible] private def sAddCur   : Arm64.Instr := .addSubImm .W64 .ADD (.gpr 3#5) (.gpr 3#5) 0x80#12 false
@[reducible] private def sSubsRem  : Arm64.Instr := .addSubImm .W64 .SUBS (.gpr 4#5) (.gpr 4#5) 1#12 false
@[reducible] private def sBneLoop  : Arm64.Instr := .bCond .NE 0xffffffffffffffd8#64
@[reducible] private def sMovzEbi  : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 8#5) 0xca00#16 0
@[reducible] private def sMovkEbi  : Arm64.Instr := .moveWide .W64 .MOVK (.gpr 8#5) 0x3b9a#16 16
@[reducible] private def sCmpEbi   : Arm64.Instr := .addSubShift .W64 .SUBS .xzr (.gpr 7#5) (.gpr 8#5) .LSL 0
@[reducible] private def sCselEbi  : Arm64.Instr := .condSelect .W64 .CSEL (.gpr 7#5) (.gpr 7#5) (.gpr 8#5) .HI
@[reducible] private def sLdrOut   : Arm64.Instr := .ldr .W64 .X64 false (.gpr 2#5) (.Offset .sp 16#64)
@[reducible] private def sStrOut   : Arm64.Instr := .str .X64 (.gpr 7#5) (.Offset (.gpr 2#5) 0#64)
@[reducible] private def sMov0     : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 0#5) 0#16 0
@[reducible] private def sLdpEpil  : Arm64.Instr := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp 48#64)
@[reducible] private def sRet      : Arm64.Instr := .ret (.gpr 30#5)
@[reducible] private def sMov1     : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 0#5) 1#16 0

@[reducible] private def sMov4 : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 0#5) 4#16 0

private theorem dec_p0 (p : Preset) : Arm64.decode ((presetWords p)[0]'(by cases p <;> decide)) = some i0 := by cases p <;> decide
private theorem dec_p1 (p : Preset) : Arm64.decode ((presetWords p)[1]'(by cases p <;> decide)) = some i1 := by cases p <;> decide
private theorem dec_p2 (p : Preset) : Arm64.decode ((presetWords p)[2]'(by cases p <;> decide)) = some i2 := by cases p <;> decide
private theorem dec_p3 (p : Preset) : Arm64.decode ((presetWords p)[3]'(by cases p <;> decide)) = some i3 := by cases p <;> decide
private theorem dec_p4 (p : Preset) : Arm64.decode ((presetWords p)[4]'(by cases p <;> decide)) = some i4 := by cases p <;> decide
private theorem dec_p6 (p : Preset) : Arm64.decode ((presetWords p)[6]'(by cases p <;> decide)) = some i6 := by cases p <;> decide
private theorem dec_p7 (p : Preset) : Arm64.decode ((presetWords p)[7]'(by cases p <;> decide)) = some i7 := by cases p <;> decide
private theorem dec_p8 (p : Preset) : Arm64.decode ((presetWords p)[8]'(by cases p <;> decide)) = some i8 := by cases p <;> decide

private theorem dec_m9  (p : Preset) (hp : p = .mainnet) : Arm64.decode (presetWords p)[9]!  = some im9  := by subst hp; decide
private theorem dec_m10 (p : Preset) (hp : p = .mainnet) : Arm64.decode (presetWords p)[10]! = some im10 := by subst hp; decide
private theorem dec_m11 (p : Preset) (hp : p = .mainnet) : Arm64.decode (presetWords p)[11]! = some im11 := by subst hp; decide
private theorem dec_m12 (p : Preset) (hp : p = .mainnet) : Arm64.decode (presetWords p)[12]! = some im12 := by subst hp; decide
private theorem dec_m13 (p : Preset) (hp : p = .mainnet) : Arm64.decode (presetWords p)[13]! = some im13 := by subst hp; decide
private theorem dec_m14 (p : Preset) (hp : p = .mainnet) : Arm64.decode (presetWords p)[14]! = some im14 := by subst hp; decide

private theorem dec_n9  (p : Preset) (hp : p = .minimal) : Arm64.decode (presetWords p)[9]!  = some in9  := by subst hp; decide
private theorem dec_n10 (p : Preset) (hp : p = .minimal) : Arm64.decode (presetWords p)[10]! = some in10 := by subst hp; decide

@[reducible] private def chkInstr : Nat → Arm64.Instr
  | 0 => sAddBase
  | 1 => sUbfmReq
  | 2 => sAddReq
  | 3 => sCmpScr
  | 4 => sBccSmall
  | 5 => sLdrEpoch
  | 6 => sMovzAcc
  | 7 => sCbzEmpty
  | 8 => sLdrAct
  | 9 => sLdrExit
  | 10 => sLdrEff
  | 11 => sCmpAct
  | 12 => sCcmpExit
  | 13 => sCselEff
  | 14 => sAddAcc
  | 15 => sBCarry
  | 16 => sAddCur
  | 17 => sSubsRem
  | 18 => sBneLoop
  | 19 => sMovzEbi
  | 20 => sMovkEbi
  | 21 => sCmpEbi
  | 22 => sCselEbi
  | 23 => sLdrOut
  | 24 => sStrOut
  | 25 => sMov0
  | 26 => sLdpEpil
  | 27 => sRet
  | 28 => sMov4
  | 29 => sLdpEpil
  | 30 => sRet
  | 31 => sMov1
  | 32 => sLdpEpil
  | _ => sRet

private theorem dec_chk_aux : ∀ (p : Preset) (j : Nat), j < 34 →
    Arm64.decode (presetWords p)[chkBase p + j]! = some (chkInstr j)
  | .mainnet, 0, _ => by decide  | .mainnet, 1, _ => by decide  | .mainnet, 2, _ => by decide
  | .mainnet, 3, _ => by decide  | .mainnet, 4, _ => by decide  | .mainnet, 5, _ => by decide
  | .mainnet, 6, _ => by decide  | .mainnet, 7, _ => by decide  | .mainnet, 8, _ => by decide
  | .mainnet, 9, _ => by decide  | .mainnet, 10, _ => by decide  | .mainnet, 11, _ => by decide
  | .mainnet, 12, _ => by decide  | .mainnet, 13, _ => by decide  | .mainnet, 14, _ => by decide
  | .mainnet, 15, _ => by decide  | .mainnet, 16, _ => by decide  | .mainnet, 17, _ => by decide
  | .mainnet, 18, _ => by decide  | .mainnet, 19, _ => by decide  | .mainnet, 20, _ => by decide
  | .mainnet, 21, _ => by decide  | .mainnet, 22, _ => by decide  | .mainnet, 23, _ => by decide
  | .mainnet, 24, _ => by decide  | .mainnet, 25, _ => by decide  | .mainnet, 26, _ => by decide
  | .mainnet, 27, _ => by decide  | .mainnet, 28, _ => by decide  | .mainnet, 29, _ => by decide
  | .mainnet, 30, _ => by decide  | .mainnet, 31, _ => by decide  | .mainnet, 32, _ => by decide
  | .mainnet, 33, _ => by decide
  | .minimal, 0, _ => by decide  | .minimal, 1, _ => by decide  | .minimal, 2, _ => by decide
  | .minimal, 3, _ => by decide  | .minimal, 4, _ => by decide  | .minimal, 5, _ => by decide
  | .minimal, 6, _ => by decide  | .minimal, 7, _ => by decide  | .minimal, 8, _ => by decide
  | .minimal, 9, _ => by decide  | .minimal, 10, _ => by decide  | .minimal, 11, _ => by decide
  | .minimal, 12, _ => by decide  | .minimal, 13, _ => by decide  | .minimal, 14, _ => by decide
  | .minimal, 15, _ => by decide  | .minimal, 16, _ => by decide  | .minimal, 17, _ => by decide
  | .minimal, 18, _ => by decide  | .minimal, 19, _ => by decide  | .minimal, 20, _ => by decide
  | .minimal, 21, _ => by decide  | .minimal, 22, _ => by decide  | .minimal, 23, _ => by decide
  | .minimal, 24, _ => by decide  | .minimal, 25, _ => by decide  | .minimal, 26, _ => by decide
  | .minimal, 27, _ => by decide  | .minimal, 28, _ => by decide  | .minimal, 29, _ => by decide
  | .minimal, 30, _ => by decide  | .minimal, 31, _ => by decide  | .minimal, 32, _ => by decide
  | .minimal, 33, _ => by decide
  | _, j + 34, hj => by omega

private theorem dec_chk (p : Preset) (j : Nat) (hj : j < 34) :
    Arm64.decode ((presetWords p)[chkBase p + j]'(by cases p <;> simp [chkBase, presetWords_size] <;> omega)) =
      some (chkInstr j) := by
  have h := dec_chk_aux p j hj
  rwa [getElem!_pos (presetWords p) (chkBase p + j) (by cases p <;> simp [chkBase, presetWords_size] <;> omega)] at h

/-! ### `bl` Word & Decoding + `DWalk` Lifting -/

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
    Arm64.decode (blWord imm) = some (.bl ((imm.signExtend 64) <<< 2)) := by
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
  unfold Arm64.decode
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
    rw [depthAfter_ret (0 + k) hisret, heval]
    simpa [Nat.zero_add] using hafter
  | d, s, t, _, k, hk, .step hrun hfetch hinner hrest, hafter => by
    have hfetch2 := (fetchMem_ofWords_eq base1 base2 w1 w2 s.mem s.pc).symm.trans hfetch
    have heval : ∀ instr, (Arm64.Program.ofWords base2 w2).evalInst instr s =
        (Arm64.Program.ofWords base1 w1).evalInst instr s := fun _ => rfl
    dsimp only [List.cons_append]
    refine .step hrun hfetch2 (fun h => by omega) ?_
    have hinner' : ¬(isReturn _ = true ∧ d = 0) := fun h => hinner ⟨h.1, h.2⟩
    rw [depthAfter_shift _ d k hinner', heval]
    exact dwalk_compose_call hk hrest hafter

private theorem dwalk_dual_step {prog : Arm64.Program} {mkEv : Arm64.Instr → Arm64.State → Event}
    {inst : Arm64.Instr} {s t f : Arm64.State} {evs : List Event}
    (hrun : s.status = .Running)
    (hfetch : prog.fetchMem s.mem s.pc = some inst)
    (hnc : isCall inst = false) (hnr : isReturn inst = false)
    (ht_eq : t = prog.evalInst inst s)
    (hrest : DWalk prog mkEv 0 t f evs) :
    DWalk prog mkEv 0 s f (mkEv inst s :: evs) := by
  refine .step hrun hfetch (fun h => Bool.false_ne_true (hnr.symm.trans h.1)) ?_
  have hda : depthAfter inst 0 = 0 := depthAfter_flat 0 hnr hnc
  rw [hda, ← ht_eq]; exact hrest

/-! ### BitVec, Memory & Permission Helpers -/

private theorem readReg64_advancePC (s : Arm64.State) (r : Arm64.Reg) :
    s.advancePC.readReg64 r = s.readReg64 r := rfl

private theorem readReg64_setPC (s : Arm64.State) (pc : BitVec 64) (r : Arm64.Reg) :
    (s.setPC pc).readReg64 r = s.readReg64 r := rfl

private theorem pc_step (base : BitVec 64) (k : Nat) :
    base + BitVec.ofNat 64 (4 * k) + 4#64 = base + BitVec.ofNat 64 (4 * (k + 1)) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 1

private theorem pc_jump (base : BitVec 64) (k off : Nat) :
    base + BitVec.ofNat 64 (4 * k) + BitVec.ofNat 64 (4 * off) =
      base + BitVec.ofNat 64 (4 * (k + off)) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_add]

private theorem pc_loop_back (base : BitVec 64) (cb : Nat) :
    base + BitVec.ofNat 64 (4 * (cb + 18)) + 0xffffffffffffffd8#64 =
      base + BitVec.ofNat 64 (4 * (cb + 8)) := by
  have h1 : BitVec.ofNat 64 (4 * (cb + 18)) = BitVec.ofNat 64 (4 * (cb + 8)) + 40#64 := by
    rw [show 4 * (cb + 18) = 4 * (cb + 8) + 40 from by omega, BitVec.ofNat_add]
  have h2 : (40#64 : BitVec 64) + 0xffffffffffffffd8#64 = 0#64 := by decide
  rw [BitVec.add_assoc, h1, BitVec.add_assoc, h2, BitVec.add_zero]

private theorem bv_sub_off_add_eq (sp : BitVec 64) (k j : Nat) (hk8 : 8 ≤ k) (hk : k ≤ 64) (hj : j < k)
    (h64 : 64 ≤ sp.toNat) :
    ((sp - BitVec.ofNat 64 k) + BitVec.ofNat 64 j).toNat = sp.toNat - k + j := by
  have hlt := sp.isLt
  have h1 : (sp - BitVec.ofNat 64 k).toNat = sp.toNat - k := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)]
    omega
  rw [BitVec.toNat_add, h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega)]

private theorem bv_sub_off_add_lt (sp : BitVec 64) (k j : Nat) (hk : 8 ≤ k ∧ k ≤ 64) (hj : j < 8)
    (hsp64 : 64 ≤ sp.toNat) :
    sp.toNat - 64 ≤ (sp - BitVec.ofNat 64 k + BitVec.ofNat 64 j).toNat ∧
      (sp - BitVec.ofNat 64 k + BitVec.ofNat 64 j).toNat < sp.toNat - 64 + 64 := by
  rw [bv_sub_off_add_eq sp k j hk.1 hk.2 (by omega) hsp64]
  omega

private theorem sp_sub48_toNat (sp : BitVec 64) (h64 : 64 ≤ sp.toNat) :
    (sp - 48#64).toNat = sp.toNat - 48 := by bv_omega

private theorem sp_sub8_toNat (sp : BitVec 64) (h64 : 64 ≤ sp.toNat) :
    (sp - 8#64).toNat = sp.toNat - 8 := by bv_omega

private theorem sp_sub_aligned8 (sp : BitVec 64) (k : Nat)
    (h16 : sp.toNat % 16 = 0) (_hk64 : k ≤ sp.toNat) (hk8 : k % 8 = 0) :
    (sp - BitVec.ofNat 64 k).toNat % 8 = 0 := by bv_omega

private theorem sp_sub48_aligned16 (sp : BitVec 64) (h16 : sp.toNat % 16 = 0) (_h64 : 64 ≤ sp.toNat) :
    (sp - 48#64).toNat % 16 = 0 := by bv_omega

private theorem sp_sub_fits8 (sp : BitVec 64) (k : Nat) (h64 : 64 ≤ sp.toNat) (hk : 8 ≤ k ∧ k ≤ 64) :
    Fits (sp - BitVec.ofNat 64 k).toNat 8 := by
  unfold Fits; have := sp.isLt; bv_omega

private theorem bv_sub48_add_8  (sp : BitVec 64) : sp - 48#64 + 8#64  = sp - 40#64 := by bv_omega
private theorem bv_sub48_add_16 (sp : BitVec 64) : sp - 48#64 + 16#64 = sp - 32#64 := by bv_omega
private theorem bv_sub48_add_24 (sp : BitVec 64) : sp - 48#64 + 24#64 = sp - 24#64 := by bv_omega
private theorem bv_sub48_add_32 (sp : BitVec 64) : sp - 48#64 + 32#64 = sp - 16#64 := by bv_omega
private theorem bv_sub48_add_40 (sp : BitVec 64) : sp - 48#64 + 40#64 = sp - 8#64  := by bv_omega
private theorem bv_sub48_add_48 (sp : BitVec 64) : sp - 48#64 + 48#64 = sp := by bv_omega
private theorem bv_sub16_add_8  (sp : BitVec 64) : sp - 16#64 + 8#64  = sp - 8#64  := by bv_omega
private theorem bv_sub_sub48_toNat (sp : BitVec 64) : (sp - (sp - 48#64)).toNat = 48 := by bv_omega
private theorem bv_sub_self_toNat (sp : BitVec 64) : (sp - sp).toNat = 0 := by bv_omega
private theorem bv_add_neg48_eq (sp : BitVec 64) : sp + (-48#64) = sp - 48#64 := by bv_omega
private theorem bv_add_u64_neg16_eq (sp : BitVec 64) : sp + 18446744073709551600#64 = sp - 16#64 := by bv_omega

private theorem bv64_add_128_eq (x : Nat) : addr x + 128#64 = addr (x + 128) := by
  simp only [addr]; rw [← BitVec.ofNat_add]

private theorem bv64_succ_sub_one (rem : Nat) (hlt : rem + 1 < 2 ^ 64) :
    BitVec.ofNat 64 (rem + 1) - 1#64 = BitVec.ofNat 64 rem := by
  apply BitVec.eq_of_toNat_eq
  have hle : (1#64 : BitVec 64) ≤ BitVec.ofNat 64 (rem + 1) := by
    rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    exact Nat.le_add_left 1 rem
  simp only [BitVec.toNat_sub_of_le hle, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega : rem < 2 ^ 64)]
  omega

private theorem bv_add_idx_toNat (base : BitVec 64) (idx n : Nat)
    (hfit : base.toNat + n ≤ 2 ^ 64) (hi : idx < n) :
    (base + BitVec.ofNat 64 idx).toNat = base.toNat + idx := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega)]

private theorem callReach_add {site target : BitVec 64} (h : CallReach site target) :
    site + (((callImm site target).signExtend 64) <<< 2) = target := by
  rw [h]; bv_omega

private theorem allPerm_w_at {m : Arm64.Memory} {base : BitVec 64} :
    ∀ (n k : Nat), k < n →
      m.allPerm (fun p => p.w && !p.x) base n = true →
      ∃ q, m.perm (base + BitVec.ofNat 64 k) = some q ∧ q.w = true ∧ q.x = false
  | 0, _, hk, _ => by omega
  | n + 1, 0, _, h => by
    simp only [Arm64.Memory.allPerm, Bool.and_eq_true] at h
    cases hp : m.perm base with
    | none => simp [hp] at h
    | some q =>
      simp only [hp, Bool.not_eq_true'] at h
      refine ⟨q, by simpa using hp, h.1.1, h.1.2⟩
  | n + 1, k + 1, hk, h => by
    simp only [Arm64.Memory.allPerm, Bool.and_eq_true] at h
    obtain ⟨q, hq1, hq2, hq3⟩ := allPerm_w_at n k (by omega) h.2
    refine ⟨q, ?_, hq2, hq3⟩
    have ha : base + BitVec.ofNat 64 (k + 1) = base + 1#64 + BitVec.ofNat 64 k := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rwa [ha]

private theorem canRead_of_perm_mono {m1 m2 : Arm64.Memory}
    (hp : ∀ p, m2.perm p = m1.perm p)
    (hl : ∀ p, m1.isLazyFree p = false → m2.isLazyFree p = false)
    (a : BitVec 64) (n : Nat) :
    m1.canRead a n = true → m2.canRead a n = true := by
  have hall : ∀ (f : Option Perm → Bool) (base : BitVec 64) (k : Nat),
      m2.allPerm f base k = m1.allPerm f base k := by
    intro f base k
    induction k generalizing base with
    | zero => rfl
    | succ k ih => simp [Arm64.Memory.allPerm, hp, ih]
  have hallL : ∀ (base : BitVec 64) (k : Nat),
      m1.allNoLazyFree base k = true → m2.allNoLazyFree base k = true := by
    intro base k h1
    induction k generalizing base with
    | zero => rfl
    | succ k ih =>
      simp only [Arm64.Memory.allNoLazyFree, Bool.and_eq_true, Bool.not_eq_true'] at h1 ⊢
      exact ⟨hl base h1.1, ih (base + 1#64) h1.2⟩
  intro h1
  simp only [Arm64.Memory.canRead, Bool.and_eq_true] at h1 ⊢
  exact ⟨(hall _ _ _).trans h1.1, hallL a n h1.2⟩

private theorem canWrite_of_perm_eq {m1 m2 : Arm64.Memory}
    (hp : ∀ p, m2.perm p = m1.perm p) (a : BitVec 64) (n : Nat) :
    m2.canWrite a n = m1.canWrite a n := by
  have hall : ∀ (f : Option Perm → Bool) (base : BitVec 64) (k : Nat),
      m2.allPerm f base k = m1.allPerm f base k := by
    intro f base k
    induction k generalizing base with
    | zero => rfl
    | succ k ih => simp [Arm64.Memory.allPerm, hp, ih]
  simp [Arm64.Memory.canWrite, hall]

private theorem codeLoaded_of_mem_eq {prog : Arm64.Program} {m1 m2 : Arm64.Memory}
    (h : prog.CodeLoaded m1)
    (hr : ∀ (i : Nat), i < prog.code.length →
      m2.read8 (prog.base + BitVec.ofNat 64 i) = m1.read8 (prog.base + BitVec.ofNat 64 i))
    (hp : ∀ p, m2.perm p = m1.perm p)
    (hl : ∀ p, m1.isLazyFree p = false → m2.isLazyFree p = false) :
    prog.CodeLoaded m2 := by
  rw [Arm64.Program.CodeLoaded] at h ⊢
  refine ⟨h.1, h.2.1, fun i hi => ?_⟩
  have hpt := h.2.2 i hi
  exact ⟨(hr i hi).trans hpt.1, (hp _).trans hpt.2.1, hl _ hpt.2.2⟩

private theorem read8_write64_ne_of_forall (m : Arm64.Memory) (a v p : BitVec 64)
    (h : ∀ k < 8, p ≠ a + BitVec.ofNat 64 k) :
    (m.write64 a v).read8 p = m.read8 p := by
  simp only [Arm64.Memory.write64]
  rw [read8_write8_ne _ _ (h 7 (by omega)), read8_write8_ne _ _ (h 6 (by omega)),
    read8_write8_ne _ _ (h 5 (by omega)), read8_write8_ne _ _ (h 4 (by omega)),
    read8_write8_ne _ _ (h 3 (by omega)), read8_write8_ne _ _ (h 2 (by omega)),
    read8_write8_ne _ _ (h 1 (by omega)), read8_write8_ne _ _ (by simpa using h 0 (by omega))]

private theorem read64_eq_of_read8_agree (m1 m2 : Arm64.Memory) (a : BitVec 64)
    (h : ∀ j < 8, m1.read8 (a + BitVec.ofNat 64 j) = m2.read8 (a + BitVec.ofNat 64 j)) :
    m1.read64 a = m2.read64 a := by
  unfold Arm64.Memory.read64
  rw [show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl, h 0 (by omega),
    show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, h 1 (by omega),
    show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl, h 2 (by omega),
    show (3#64 : BitVec 64) = BitVec.ofNat 64 3 from rfl, h 3 (by omega),
    show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, h 4 (by omega),
    show (5#64 : BitVec 64) = BitVec.ofNat 64 5 from rfl, h 5 (by omega),
    show (6#64 : BitVec 64) = BitVec.ofNat 64 6 from rfl, h 6 (by omega),
    show (7#64 : BitVec 64) = BitVec.ofNat 64 7 from rfl, h 7 (by omega)]

private theorem codeLoaded_write64_of_canWrite (prog : Arm64.Program) (m : Arm64.Memory)
    (a v : BitVec 64) (hload : prog.CodeLoaded m) (hcw : m.canWrite a 8 = true) :
    prog.CodeLoaded (m.write64 a v) := by
  refine codeLoaded_of_mem_eq hload ?_ (fun p => perm_write64 m a p v)
    (fun p hp => isLazyFree_write64_false m a p v hp)
  intro i hi
  apply read8_write64_ne_of_forall
  intro k hk heq
  have hload' := hload
  rw [Arm64.Program.CodeLoaded] at hload'
  have hrx := (hload'.2.2 i hi).2.1
  simp only [Arm64.Memory.canWrite] at hcw
  obtain ⟨q, hq1, _, hq3⟩ := allPerm_w_at 8 k hk hcw
  rw [← heq, hrx] at hq1
  cases hq1
  simp [Perm.rx] at hq3

private theorem read64_eq_u64At (mem : Arm64.Memory) (m : Lantern.Reference.Memory)
    (hm : ∀ p, mem.read8 p = m p) (a : Nat) :
    mem.read64 (addr a) = BitVec.ofNat 64 (u64At m a) := by
  apply BitVec.eq_of_toNat_eq
  rw [read64_toNat_eq_u64At mem m hm a, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (GetTotalActiveBalance.u64At_lt m a)]

private theorem read64_eq_of_agree (mem : Arm64.Memory) (m : Lantern.Reference.Memory)
    (a : Nat) (hfit : Fits a 8) (hagree : ∀ p, Within a 8 p → mem.read8 p = m p) :
    mem.read64 (addr a) = BitVec.ofNat 64 (u64At m a) := by
  apply BitVec.eq_of_toNat_eq
  have h1 : (mem.read64 (addr a)).toNat = u64At mem.read8 a :=
    read64_toNat_eq_u64At mem mem.read8 (fun _ => rfl) a
  rw [h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (GetTotalActiveBalance.u64At_lt m a)]
  have ha : ∀ j < 8, mem.read8 (BitVec.ofNat 64 (a + j)) = m (BitVec.ofNat 64 (a + j)) := fun j hj =>
    hagree _ (by unfold Within; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit; omega)]; omega)
  unfold u64At; simp only [readLE, byteAt, addr]
  have ha0 := ha 0 (by omega); simp only [Nat.add_zero] at ha0
  rw [ha0, ha 1 (by omega), ha 2 (by omega), ha 3 (by omega),
    ha 4 (by omega), ha 5 (by omega), ha 6 (by omega), ha 7 (by omega)]

private theorem readLE_eq_of_within (m1 m2 : Lantern.Reference.Memory) (a k : Nat)
    (h : ∀ j < k, m1 (BitVec.ofNat 64 (a + j)) = m2 (BitVec.ofNat 64 (a + j))) :
    readLE m1 a k = readLE m2 a k := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    unfold readLE byteAt
    have h0 : m1 (BitVec.ofNat 64 a) = m2 (BitVec.ofNat 64 a) := by simpa using h 0 (by omega)
    rw [h0]; congr 1
    rw [ih (a + 1) (fun j hj => by
      have := h (j + 1) (by omega)
      rwa [show a + 1 + j = a + (j + 1) from by omega])]

private theorem getCurrentEpoch_ref_eq_of_within (p : Preset) (m1 m2 : Lantern.Reference.Memory) (state : Nat)
    (hfit : Fits state (GetCurrentEpoch.beaconStateMinBytes p))
    (h : ∀ q : Lantern.Reference.Address, Within state (GetCurrentEpoch.beaconStateMinBytes p) q → m1 q = m2 q) :
    GetCurrentEpoch.ref p m1 state = GetCurrentEpoch.ref p m2 state := by
  unfold GetCurrentEpoch.ref GetCurrentEpoch.stateAt EthLib.Consensus.getCurrentEpoch
    EthLib.Consensus.computeEpochAtSlot
  have h48 : 56 ≤ GetCurrentEpoch.beaconStateMinBytes p := by cases p <;> decide
  have hu : u64At m1 (state + GetCurrentEpoch.beaconStateSlotOffset) =
      u64At m2 (state + GetCurrentEpoch.beaconStateSlotOffset) := by
    change u64At m1 (state + 48) = u64At m2 (state + 48)
    unfold u64At
    exact readLE_eq_of_within m1 m2 (state + 48) 8 fun j hj => by
      apply h; unfold Fits at hfit; unfold Within
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : state + 48 + j < 2 ^ 64)]; omega
  rw [hu]

private theorem within_state_field (a : Args) (hfit : Fits a.state (beaconStateMinBytes a.preset))
    {off : Nat} (hoff : off + 8 ≤ beaconStateMinBytes a.preset) (j : Nat) (hj : j < 8) :
    Within a.state (beaconStateMinBytes a.preset) (addr a.state + BitVec.ofNat 64 off + BitVec.ofNat 64 j) := by
  unfold Fits at hfit; unfold Within addr
  rw [← BitVec.ofNat_add, ← BitVec.ofNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : a.state + off + j < 2 ^ 64)]
  omega

private theorem within_validator_field (m : Lantern.Reference.Memory) (a : Args)
    (hfit_part : Fits (a.state + validatorsPartOffset m a) (validatorMemBytes * validatorsCount m a))
    {idx : Nat} (hidx : idx < validatorsCount m a)
    {off : Nat} (hoff : off + 8 ≤ validatorMemBytes) (j : Nat) (hj : j < 8) :
    Within (a.state + validatorsPartOffset m a) (validatorMemBytes * validatorsCount m a)
      (addr (validatorAddr m a idx + off) + BitVec.ofNat 64 j) := by
  unfold Fits at hfit_part; unfold Within validatorAddr validatorAddrAt validatorsPartOffset validatorMemBytes at *
  have hv1 : 128 * idx + 128 ≤ 128 * validatorsCount m a := by
    have : idx + 1 ≤ validatorsCount m a := hidx
    calc 128 * idx + 128 = 128 * (idx + 1) := by omega
      _ ≤ 128 * validatorsCount m a := Nat.mul_le_mul_left _ this
  rw [addr_add_nat _ j (by omega)]
  unfold addr
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem apart_of_stack_disj {a1 n1 a2 n2 : Nat} (hn1 : 0 < n1) (hn2 : 0 < n2)
    (hdisj : ∀ p : BitVec 64, Within a1 n1 p → ¬Within a2 n2 p)
    (hf1 : Fits a1 n1) (_hf2 : Fits a2 n2) :
    Apart a1 n1 a2 n2 := by
  unfold Apart; unfold Fits at hf1 _hf2
  by_cases h1 : a1 + n1 ≤ a2
  · exact Or.inl h1
  by_cases h2 : a2 + n2 ≤ a1
  · exact Or.inr h2
  exfalso
  have hlt : a1 < a2 + n2 ∧ a2 < a1 + n1 := by omega
  let p := BitVec.ofNat 64 (max a1 a2)
  have hp1 : Within a1 n1 p := by
    unfold Within p; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  have hp2 : Within a2 n2 p := by
    unfold Within p; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  exact hdisj p hp1 hp2

/-! ### Instruction Step Lemmas -/

private theorem subs64_c_eq (x y : BitVec 64) :
    (AddWithCarry64 x (~~~y) true).2.c = decide (y.toNat ≤ x.toNat) := by
  unfold AddWithCarry64; dsimp only
  change (1#65 + ((~~~y).setWidth 65 + x.setWidth 65)).msb = decide (y.toNat ≤ x.toNat)
  rw [BitVec.msb_eq_decide]
  have hx := x.isLt; have hy := y.isLt
  have hnot : (~~~y).toNat = 2 ^ 64 - 1 - y.toNat := BitVec.toNat_not
  have hy65 : ((~~~y).setWidth 65).toNat = 2 ^ 64 - 1 - y.toNat := by
    rw [BitVec.toNat_setWidth, hnot, Nat.mod_eq_of_lt (by omega)]
  have hx65 : (x.setWidth 65).toNat = x.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
  have hsum : (1#65 + ((~~~y).setWidth 65 + x.setWidth 65)).toNat =
      1 + (2 ^ 64 - 1 - y.toNat + x.toNat) := by
    rw [BitVec.toNat_add, BitVec.toNat_add, hy65, hx65, show (1#65 : BitVec 65).toNat = 1 from rfl]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [hsum]
  by_cases hle : y.toNat ≤ x.toNat <;> · simp [hle]; omega

private theorem subs64_z_eq (x y : BitVec 64) :
    (AddWithCarry64 x (~~~y) true).2.z = decide (x.toNat = y.toNat) := by
  unfold AddWithCarry64; dsimp only
  change ((1#65 + ((~~~y).setWidth 65 + x.setWidth 65)).truncate 64 == 0#64) = decide (x.toNat = y.toNat)
  have hx := x.isLt; have hy := y.isLt
  have hnot : (~~~y).toNat = 2 ^ 64 - 1 - y.toNat := BitVec.toNat_not
  have hy65 : ((~~~y).setWidth 65).toNat = 2 ^ 64 - 1 - y.toNat := by
    rw [BitVec.toNat_setWidth, hnot, Nat.mod_eq_of_lt (by omega)]
  have hx65 : (x.setWidth 65).toNat = x.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
  have hsum : (1#65 + ((~~~y).setWidth 65 + x.setWidth 65)).toNat =
      1 + (2 ^ 64 - 1 - y.toNat + x.toNat) := by
    rw [BitVec.toNat_add, BitVec.toNat_add, hy65, hx65, show (1#65 : BitVec 65).toNat = 1 from rfl]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  constructor
  · intro h
    have h0 : ((1#65 + ((~~~y).setWidth 65 + x.setWidth 65)).truncate 64).toNat = 0 := by rw [h]; rfl
    rw [BitVec.truncate, BitVec.toNat_setWidth, hsum] at h0
    omega
  · intro h
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.truncate, BitVec.toNat_setWidth, hsum, h, show (0#64 : BitVec 64).toNat = 0 from rfl]
    have : 1 + (2 ^ 64 - 1 - y.toNat + y.toNat) = 2 ^ 64 := by omega
    rw [this, Nat.mod_self]

private theorem addWithCarry64_sub_res (x y : BitVec 64) :
    (AddWithCarry64 x (~~~y) true).1 = x - y := by
  unfold AddWithCarry64; dsimp only
  apply BitVec.eq_of_toNat_eq
  have hx := x.isLt; have hy := y.isLt
  have hnot : (~~~y).toNat = 2 ^ 64 - 1 - y.toNat := BitVec.toNat_not
  have hy65 : ((~~~y).setWidth 65).toNat = 2 ^ 64 - 1 - y.toNat := by
    rw [BitVec.toNat_setWidth, hnot, Nat.mod_eq_of_lt (by omega)]
  have hx65 : (x.setWidth 65).toNat = x.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
  have hlt1 : 2 ^ 64 - 1 - y.toNat + x.toNat < 2 ^ 65 := by omega
  have hlt2 : 1 + (2 ^ 64 - 1 - y.toNat + x.toNat) < 2 ^ 65 := by omega
  rw [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_add, hy65, hx65,
    show (if true = true then 1#65 else 0#65).toNat = 1 from rfl,
    Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2, BitVec.toNat_sub]
  by_cases hle : y.toNat ≤ x.toNat
  · have hlt_diff : x.toNat - y.toNat < 2 ^ 64 := by omega
    have h1 : 1 + (2 ^ 64 - 1 - y.toNat + x.toNat) = 2 ^ 64 + (x.toNat - y.toNat) := by omega
    have h2 : 2 ^ 64 - y.toNat + x.toNat = 2 ^ 64 + (x.toNat - y.toNat) := by omega
    rw [h1, h2, Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt hlt_diff, Nat.mod_eq_of_lt hlt_diff]
  · have h1 : 1 + (2 ^ 64 - 1 - y.toNat + x.toNat) = 2 ^ 64 - y.toNat + x.toNat := by omega
    rw [h1, Nat.mod_eq_of_lt (by omega)]

private theorem addWithCarry64_sub_z (x y : BitVec 64) :
    (AddWithCarry64 x (~~~y) true).2.z = decide (x = y) := by
  rw [subs64_z_eq]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  exact ⟨fun h => BitVec.eq_of_toNat_eq h, fun h => congrArg BitVec.toNat h⟩

private theorem step_add_imm (prog : Arm64.Program) (s : Arm64.State)
    (rd rn : BitVec 5) (hrd : rd ≠ 31#5) (imm12 : BitVec 12) :
    let s' := prog.evalInst (.addSubImm .W64 .ADD (.gpr rd) (.gpr rn) imm12 false) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate = s.pstate ∧ s'.readReg64 (.gpr rd) = s.readReg64 (.gpr rn) + imm12.zeroExtend 64 ∧
    (∀ k : BitVec 5, k ≠ rd → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have heq : prog.evalInst (.addSubImm .W64 .ADD (.gpr rd) (.gpr rn) imm12 false) s =
      (s.writeReg64 (.gpr rd) (s.readReg64 (.gpr rn) + imm12.zeroExtend 64)).advancePC := by
    simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execAddSubImm, evalAddSub,
      Bool.false_eq_true, ite_false, addWithCarry64_false_res, Arm64.State.readReg, Arm64.State.writeReg]
  rw [heq]
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ hrd _

private theorem step_add_sp_imm (prog : Arm64.Program) (s : Arm64.State)
    (rd : BitVec 5) (hrd : rd ≠ 31#5) (imm12 : BitVec 12) :
    let s' := prog.evalInst (.addSubImm .W64 .ADD (.gpr rd) .sp imm12 false) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate = s.pstate ∧ s'.readReg64 (.gpr rd) = s.sp + imm12.zeroExtend 64 ∧
    (∀ k : BitVec 5, k ≠ rd → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have heq : prog.evalInst (.addSubImm .W64 .ADD (.gpr rd) .sp imm12 false) s =
      (s.writeReg64 (.gpr rd) (s.sp + imm12.zeroExtend 64)).advancePC := by
    simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execAddSubImm, evalAddSub,
      Bool.false_eq_true, ite_false, addWithCarry64_false_res, Arm64.State.readReg64, Arm64.State.readReg, Arm64.State.writeReg]
  rw [heq]
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ hrd _

private theorem step_sub_imm (prog : Arm64.Program) (s : Arm64.State)
    (rd rn : BitVec 5) (hrd : rd ≠ 31#5) (imm12 : BitVec 12) :
    let s' := prog.evalInst (.addSubImm .W64 .SUB (.gpr rd) (.gpr rn) imm12 false) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate = s.pstate ∧ s'.readReg64 (.gpr rd) = s.readReg64 (.gpr rn) - imm12.zeroExtend 64 ∧
    (∀ k : BitVec 5, k ≠ rd → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have heq : prog.evalInst (.addSubImm .W64 .SUB (.gpr rd) (.gpr rn) imm12 false) s =
      (s.writeReg64 (.gpr rd) (s.readReg64 (.gpr rn) - imm12.zeroExtend 64)).advancePC := by
    simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execAddSubImm, evalAddSub,
      Bool.false_eq_true, ite_false, ite_true, addWithCarry64_sub_res, Arm64.State.readReg, Arm64.State.writeReg]
  rw [heq]
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ hrd _

private theorem step_subs_imm (prog : Arm64.Program) (s : Arm64.State)
    (rd rn : BitVec 5) (hrd : rd ≠ 31#5) (imm12 : BitVec 12) :
    let s' := prog.evalInst (.addSubImm .W64 .SUBS (.gpr rd) (.gpr rn) imm12 false) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr rd) = s.readReg64 (.gpr rn) - imm12.zeroExtend 64 ∧
    s'.pstate.z = decide (s.readReg64 (.gpr rn) = imm12.zeroExtend 64) ∧
    (∀ k : BitVec 5, k ≠ rd → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have heq : prog.evalInst (.addSubImm .W64 .SUBS (.gpr rd) (.gpr rn) imm12 false) s =
      ((s.writeReg64 (.gpr rd) (s.readReg64 (.gpr rn) - imm12.zeroExtend 64)).setPState
        (AddWithCarry64 (s.readReg64 (.gpr rn)) (~~~(imm12.zeroExtend 64)) true).2).advancePC := by
    simp [Arm64.Program.evalInst, Arm64.execInstWithSvc, execAddSubImm, evalAddSub,
      addWithCarry64_sub_res, Arm64.State.readReg, Arm64.State.writeReg]
  rw [heq]
  refine ⟨rfl, rfl, rfl, rfl, ?_, addWithCarry64_sub_z _ _, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ hrd _

private theorem step_add_shift (prog : Arm64.Program) (s : Arm64.State)
    (rd rn rm : BitVec 5) (hrd : rd ≠ 31#5) :
    let s' := prog.evalInst (.addSubShift .W64 .ADD (.gpr rd) (.gpr rn) (.gpr rm) .LSL 0) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate = s.pstate ∧
    s'.readReg64 (.gpr rd) = s.readReg64 (.gpr rn) + s.readReg64 (.gpr rm) ∧
    (∀ k : BitVec 5, k ≠ rd → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have heq : prog.evalInst (.addSubShift .W64 .ADD (.gpr rd) (.gpr rn) (.gpr rm) .LSL 0) s =
      (s.writeReg64 (.gpr rd) (s.readReg64 (.gpr rn) + s.readReg64 (.gpr rm))).advancePC := by
    simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execAddSubShift, evalAddSub,
      shiftVal, shift64, Bool.false_eq_true, ite_false,
      addWithCarry64_false_res, Arm64.State.readReg, Arm64.State.writeReg]
    simp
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
    simp [Arm64.Program.evalInst, Arm64.execInstWithSvc, execAddSubShift, evalAddSub,
      shiftVal, shift64, addWithCarry64_false_res, Arm64.State.readReg, Arm64.State.writeReg]
  rw [heq]
  refine ⟨rfl, rfl, rfl, rfl, addWithCarry64_false_c _ _, ?_,
    fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ hrd _

private theorem bv64_mask61_shl3 (x : BitVec 64) :
    (x &&& 2305843009213693951#64) <<< 3 = x <<< 3 := by
  have hmask : ∀ k < 61, (2305843009213693951#64).getLsbD k = true := by decide
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and, hi, decide_true, Bool.true_and]
  by_cases h3 : i < 3
  · simp [h3]
  · simp [h3, hmask (i - 3) (by omega)]

private theorem step_ubfm_lsl3 (prog : Arm64.Program) (s : Arm64.State)
    (rd rn : BitVec 5) (hrd : rd ≠ 31#5) :
    let s' := prog.evalInst (.bitfield .W64 .UBFM (.gpr rd) (.gpr rn) 61 60) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate = s.pstate ∧
    s'.readReg64 (.gpr rd) = s.readReg64 (.gpr rn) <<< 3 ∧
    (∀ k : BitVec 5, k ≠ rd → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have hbit : evalBitfield .W64 .UBFM (s.readReg .W64 (.gpr rd)) (s.readReg .W64 (.gpr rn)) 61 60 =
      s.readReg64 (.gpr rn) <<< 3 := by
    simp [evalBitfield, Arm64.State.readReg, Arm64.State.readReg64]
    intro _; by_cases hrn : rn = 31#5 <;> simp [hrn, bv64_mask61_shl3]
  have heq : prog.evalInst (.bitfield .W64 .UBFM (.gpr rd) (.gpr rn) 61 60) s =
      (s.writeReg64 (.gpr rd) (s.readReg64 (.gpr rn) <<< 3)).advancePC := by
    simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execBitfield, hbit, Arm64.State.writeReg]
  rw [heq]
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ hrd _

private theorem step_movz (prog : Arm64.Program) (s : Arm64.State)
    (rd : BitVec 5) (hrd : rd ≠ 31#5) (imm16 : BitVec 16) :
    let s' := prog.evalInst (.moveWide .W64 .MOVZ (.gpr rd) imm16 0) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate = s.pstate ∧ s'.readReg64 (.gpr rd) = imm16.setWidth 64 ∧
    (∀ k : BitVec 5, k ≠ rd → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have heq : prog.evalInst (.moveWide .W64 .MOVZ (.gpr rd) imm16 0) s =
      (s.writeReg64 (.gpr rd) (imm16.setWidth 64)).advancePC := by
    simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execMoveWide,
      Arm64.State.writeReg]
    simp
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
    hcan, Bool.not_true, Bool.false_eq_true, ite_false, Arm64.State.writeReg,
    Arm64.State.advancePC]
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ hrt _

private theorem step_ldr_off (prog : Arm64.Program) (s : Arm64.State)
    (rt rn : BitVec 5) (hrt : rt ≠ 31#5)
    (off ea : BitVec 64) (hea : s.readReg64 (.gpr rn) + off = ea)
    (hcan : s.mem.canRead ea 8 = true) :
    let s' := prog.evalInst (.ldr .W64 .X64 false (.gpr rt) (.Offset (.gpr rn) off)) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate = s.pstate ∧ s'.readReg64 (.gpr rt) = s.mem.read64 ea ∧
    (∀ k : BitVec 5, k ≠ rt → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have hmode : evalAddrMode s (.Offset (.gpr rn) off) = (ea, none) := by
    dsimp only [evalAddrMode]; rw [hea]
  simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execLdr, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, hmode, MemWidth.bytes, Arm64.Memory.readSized,
    hcan, Bool.not_true, Bool.false_eq_true, ite_false, Arm64.State.writeReg,
    Arm64.State.advancePC]
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ hrt _

private theorem step_ldr_sp_off (prog : Arm64.Program) (s : Arm64.State)
    (rt : BitVec 5) (hrt : rt ≠ 31#5)
    (off ea : BitVec 64) (hea : s.sp + off = ea)
    (hspAl : checkAddrSPAligned s (.Offset .sp off) = true)
    (hcan : s.mem.canRead ea 8 = true) :
    let s' := prog.evalInst (.ldr .W64 .X64 false (.gpr rt) (.Offset .sp off)) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate = s.pstate ∧ s'.readReg64 (.gpr rt) = s.mem.read64 ea ∧
    (∀ k : BitVec 5, k ≠ rt → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have hmode : evalAddrMode s (.Offset .sp off) = (ea, none) := by
    dsimp only [evalAddrMode, Arm64.State.readReg64]; rw [hea]
  simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execLdr, hspAl, hmode, MemWidth.bytes,
    Arm64.Memory.readSized, hcan, Bool.not_true, Bool.false_eq_true, ite_false, Arm64.State.writeReg,
    Arm64.State.advancePC]
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ hrt _

private theorem step_str_off (prog : Arm64.Program) (s : Arm64.State)
    (rt rn : BitVec 5) (off ea : BitVec 64)
    (hea : s.readReg64 (.gpr rn) + off = ea) (hcan : s.mem.canWrite ea 8 = true) :
    let s' := prog.evalInst (.str .X64 (.gpr rt) (.Offset (.gpr rn) off)) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem.write64 ea (s.readReg64 (.gpr rt)) ∧
    s'.status = s.status ∧ s'.sp = s.sp ∧ s'.pstate = s.pstate ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have hmode : evalAddrMode s (.Offset (.gpr rn) off) = (ea, none) := by
    dsimp only [evalAddrMode]; rw [hea]
  have heq : prog.evalInst (.str .X64 (.gpr rt) (.Offset (.gpr rn) off)) s =
      (s.setMem (s.mem.write64 ea (s.readReg64 (.gpr rt)))).advancePC := by
    simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execStr, checkAddrSPAligned,
      checkRegSPAligned, AddrMode.baseReg, hmode, MemWidth.bytes, Arm64.Memory.writeSized,
      hcan, Bool.not_true, Bool.false_eq_true, ite_false]
  rw [heq]
  exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩

private theorem step_subs_xzr (prog : Arm64.Program) (s : Arm64.State) (rn rm : BitVec 5) :
    let s' := prog.evalInst (.addSubShift .W64 .SUBS .xzr (.gpr rn) (.gpr rm) .LSL 0) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate = (AddWithCarry64 (s.readReg64 (.gpr rn)) (~~~(s.readReg64 (.gpr rm))) true).2 ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have heq : prog.evalInst (.addSubShift .W64 .SUBS .xzr (.gpr rn) (.gpr rm) .LSL 0) s =
      (s.setPState (AddWithCarry64 (s.readReg64 (.gpr rn)) (~~~(s.readReg64 (.gpr rm))) true).2).advancePC := by
    simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execAddSubShift, evalAddSub,
      shiftVal, shift64, Nat.zero_mod, BitVec.shiftLeft_zero, ite_true,
      Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.writeReg64]
  rw [heq]
  exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩

private theorem step_ccmp_ls_reg (prog : Arm64.Program) (s : Arm64.State) (rn rm : BitVec 5) :
    let s' := prog.evalInst (.condCompareReg .W64 true (.gpr rn) (.gpr rm) 0x2#4 .LS) s
    let ps' := if ConditionHolds .LS s.pstate
      then (AddWithCarry64 (s.readReg64 (.gpr rn)) (~~~(s.readReg64 (.gpr rm))) true).2
      else PState.ofBits4 0x2#4
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate = ps' ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  by_cases hcond : ConditionHolds .LS s.pstate = true
  · have heq : prog.evalInst (.condCompareReg .W64 true (.gpr rn) (.gpr rm) 0x2#4 .LS) s =
        (s.setPState (AddWithCarry64 (s.readReg64 (.gpr rn)) (~~~(s.readReg64 (.gpr rm))) true).2).advancePC := by
      simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execCondCompare, hcond, ite_true,
        evalAddSub, Bool.false_eq_true, ite_false, Arm64.State.readReg]
    rw [heq]; simp only [hcond, ite_true]
    exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
  · have heq : prog.evalInst (.condCompareReg .W64 true (.gpr rn) (.gpr rm) 0x2#4 .LS) s =
        (s.setPState (PState.ofBits4 0x2#4)).advancePC := by
      simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execCondCompare, hcond, Bool.false_eq_true, ite_false]
    rw [heq]; simp only [hcond, Bool.false_eq_true, ite_false]
    exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩

private theorem active_csel_cc_cond (act exit ep : BitVec 64) :
    let ps1 := (AddWithCarry64 act (~~~ep) true).2
    let ps2 := if ConditionHolds .LS ps1 then (AddWithCarry64 ep (~~~exit) true).2 else PState.ofBits4 0x2#4
    ConditionHolds .CC ps2 = decide (act.toNat ≤ ep.toNat ∧ ep.toNat < exit.toNat) := by
  dsimp only
  have hls : ConditionHolds .LS (AddWithCarry64 act (~~~ep) true).2 = decide (act.toNat ≤ ep.toNat) := by
    simp only [ConditionHolds]
    rw [subs64_c_eq, subs64_z_eq]
    by_cases h1 : ep.toNat ≤ act.toNat <;> by_cases h2 : act.toNat = ep.toNat <;> simp [h1, h2] <;> omega
  rw [hls]
  by_cases h1 : act.toNat ≤ ep.toNat
  · simp only [h1, decide_true, ite_true, ConditionHolds]
    rw [subs64_c_eq]
    by_cases h2 : exit.toNat ≤ ep.toNat <;> simp [h2] <;> omega
  · simp only [h1, decide_false, Bool.false_eq_true, ite_false, ConditionHolds]
    have hof : (PState.ofBits4 0x2#4).c = true := by decide
    simp [hof]

private theorem step_csel_cc (prog : Arm64.Program) (s : Arm64.State)
    (rd : BitVec 5) (rn rm : Reg) (hrd : rd ≠ 31#5) :
    let s' := prog.evalInst (.condSelect .W64 .CSEL (.gpr rd) rn rm .CC) s
    let res := if ConditionHolds .CC s.pstate then s.readReg64 rn else s.readReg64 rm
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate = s.pstate ∧ s'.readReg64 (.gpr rd) = res ∧
    (∀ k : BitVec 5, k ≠ rd → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have heq : prog.evalInst (.condSelect .W64 .CSEL (.gpr rd) rn rm .CC) s =
      (s.writeReg64 (.gpr rd) (if ConditionHolds .CC s.pstate then s.readReg64 rn else s.readReg64 rm)).advancePC := by
    simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execCondSelect,
      Arm64.State.readReg, Arm64.State.writeReg]
  rw [heq]
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, fun k hk => ?_⟩
  · exact writeReg64_readReg64_same s rd hrd _
  · exact writeReg64_readReg64_diff s rd k _ hk

private theorem step_csel_hi (prog : Arm64.Program) (s : Arm64.State)
    (rd rn rm : BitVec 5) (hrd : rd ≠ 31#5) :
    let s' := prog.evalInst (.condSelect .W64 .CSEL (.gpr rd) (.gpr rn) (.gpr rm) .HI) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr rd) =
      (if (s.pstate.c && !s.pstate.z) then s.readReg64 (.gpr rn) else s.readReg64 (.gpr rm)) ∧
    (∀ k : BitVec 5, k ≠ rd → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have heq : prog.evalInst (.condSelect .W64 .CSEL (.gpr rd) (.gpr rn) (.gpr rm) .HI) s =
      (s.writeReg64 (.gpr rd)
        (if (s.pstate.c && !s.pstate.z) then s.readReg64 (.gpr rn) else s.readReg64 (.gpr rm))).advancePC := by
    simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execCondSelect, ConditionHolds,
      Arm64.State.readReg, Arm64.State.writeReg]; rfl
  rw [heq]
  refine ⟨rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ hrd _

private theorem step_cbz (prog : Arm64.Program) (s : Arm64.State) (rt : BitVec 5) (off : BitVec 64) :
    let s' := prog.evalInst (.cbz .W64 false (.gpr rt) off) s
    s'.pc = (if s.readReg64 (.gpr rt) == 0#64 then s.pc + off else s.pc + 4#64) ∧
    s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧ s'.pstate = s.pstate ∧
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

private theorem step_bcond (prog : Arm64.Program) (s : Arm64.State) (cond : CondCode) (off : BitVec 64) :
    let s' := prog.evalInst (.bCond cond off) s
    s'.pc = (if ConditionHolds cond s.pstate then s.pc + off else s.pc + 4#64) ∧
    s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧ s'.pstate = s.pstate ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  by_cases hc : ConditionHolds cond s.pstate = true
  · have heq : prog.evalInst (.bCond cond off) s = s.setPC (s.pc + off) := by
      simp [Arm64.Program.evalInst, Arm64.execInstWithSvc, hc]
    rw [heq]; simp only [hc, reduceIte]
    exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
  · have heq : prog.evalInst (.bCond cond off) s = s.advancePC := by
      simp [Arm64.Program.evalInst, Arm64.execInstWithSvc, hc]
    rw [heq]; simp only [hc, Bool.false_eq_true, reduceIte]
    exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩

private theorem cmp_hi_flag (x y : BitVec 64) :
    ((AddWithCarry64 x (~~~y) true).2.c && !((AddWithCarry64 x (~~~y) true).2.z)) =
      decide (y.toNat < x.toNat) := by
  rw [subs64_c_eq, subs64_z_eq]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
  omega

private theorem cmp_cc_flag (x y : BitVec 64) :
    ConditionHolds .CC (AddWithCarry64 x (~~~y) true).2 = decide (x.toNat < y.toNat) := by
  simp only [ConditionHolds]
  rw [subs64_c_eq]
  by_cases h : y.toNat ≤ x.toNat <;> simp [h] <;> omega

/-! ### Callee Trace Extraction (`c1`: `lantern_get_current_epoch`) -/


/-- The concrete instruction addresses of both calls and all branch paths. -/
def epochPCs (u v : BitVec 64) : List (BitVec 64) :=
  [u, u + 4#64, u + 8#64, u + 12#64] ++ [v, v + 4#64, v + 8#64, v + 12#64, v + 16#64] ++ [u + 16#64, u + 20#64]

def fieldsPCs (b : BitVec 64) : Preset → List (BitVec 64)
  | .mainnet => [b + 36#64, b + 40#64, b + 44#64, b + 48#64, b + 52#64, b + 56#64]
  | .minimal => [b + 36#64, b + 40#64]

def shortPCs (b : BitVec 64) (p : Preset) : List (BitVec 64) :=
  [b + BitVec.ofNat 64 (4 * (chkBase p + 31)),
    b + BitVec.ofNat 64 (4 * (chkBase p + 32)),
    b + BitVec.ofNat 64 (4 * (chkBase p + 33))]

def overflowPCs (b : BitVec 64) (p : Preset) : List (BitVec 64) :=
  [b + BitVec.ofNat 64 (4 * (chkBase p + 28)),
    b + BitVec.ofNat 64 (4 * (chkBase p + 29)),
    b + BitVec.ofNat 64 (4 * (chkBase p + 30))]

def okPCs (b : BitVec 64) (p : Preset) : List (BitVec 64) :=
  [b + BitVec.ofNat 64 (4 * (chkBase p + 19)),
    b + BitVec.ofNat 64 (4 * (chkBase p + 20)),
    b + BitVec.ofNat 64 (4 * (chkBase p + 21)),
    b + BitVec.ofNat 64 (4 * (chkBase p + 22)),
    b + BitVec.ofNat 64 (4 * (chkBase p + 23)),
    b + BitVec.ofNat 64 (4 * (chkBase p + 24)),
    b + BitVec.ofNat 64 (4 * (chkBase p + 25)),
    b + BitVec.ofNat 64 (4 * (chkBase p + 26)),
    b + BitVec.ofNat 64 (4 * (chkBase p + 27))]

def bodyPCs (b : BitVec 64) (p : Preset) : List (BitVec 64) :=
  [b + BitVec.ofNat 64 (4 * (chkBase p + 8)),
    b + BitVec.ofNat 64 (4 * (chkBase p + 9)),
    b + BitVec.ofNat 64 (4 * (chkBase p + 10)),
    b + BitVec.ofNat 64 (4 * (chkBase p + 11)),
    b + BitVec.ofNat 64 (4 * (chkBase p + 12)),
    b + BitVec.ofNat 64 (4 * (chkBase p + 13)),
    b + BitVec.ofNat 64 (4 * (chkBase p + 14)),
    b + BitVec.ofNat 64 (4 * (chkBase p + 15))]

def backPCs (b : BitVec 64) (p : Preset) : List (BitVec 64) :=
  [b + BitVec.ofNat 64 (4 * (chkBase p + 16)),
    b + BitVec.ofNat 64 (4 * (chkBase p + 17)),
    b + BitVec.ofNat 64 (4 * (chkBase p + 18))]

def testPCs (b : BitVec 64) (p : Preset) : List (BitVec 64) :=
  [b + BitVec.ofNat 64 (4 * (chkBase p + 0)),
    b + BitVec.ofNat 64 (4 * (chkBase p + 1)),
    b + BitVec.ofNat 64 (4 * (chkBase p + 2)),
    b + BitVec.ofNat 64 (4 * (chkBase p + 3)),
    b + BitVec.ofNat 64 (4 * (chkBase p + 4))]

def enterPCs (b : BitVec 64) (p : Preset) : List (BitVec 64) :=
  [b + BitVec.ofNat 64 (4 * (chkBase p + 5)),
    b + BitVec.ofNat 64 (4 * (chkBase p + 6)),
    b + BitVec.ofNat 64 (4 * (chkBase p + 7))]

/-- Each full iteration visits eleven instructions. An overflow branches out
    after eight and visits the three-instruction error return. -/
def iterationPCs (b : BitVec 64) (p : Preset) (ov : Bool) : Nat → List (BitVec 64)
  | 0 => okPCs b p
  | n+1 => bodyPCs b p ++
      (if ov && n == 0 then overflowPCs b p else backPCs b p ++ iterationPCs b p ov n)

theorem iterationPCs_more (b : BitVec 64) (p : Preset) (ov : Bool) {n : Nat} (hn : 0 < n) :
    iterationPCs b p ov (1+n) = bodyPCs b p ++ (backPCs b p ++ iterationPCs b p ov n) := by
  rw [Nat.add_comm, iterationPCs]
  simp [Nat.ne_of_gt hn]

def controlPCs (b u v : BitVec 64) (p : Preset) (short ov : Bool) (visits : Nat) : List (BitVec 64) :=
  [b,b+4#64,b+8#64,b+12#64,b+16#64,b+20#64] ++
    (epochPCs u v ++ ([b+24#64,b+28#64,b+32#64] ++ fieldsPCs b p ++ testPCs b p ++
      (if short then shortPCs b p else enterPCs b p ++ iterationPCs b p ov visits)))

set_option maxHeartbeats 800000 in
private theorem callee1_trace_info (p : Preset) {c1Base c3Base : BitVec 64}
    {s f : Arm64.State} {evs : List Event}
    (hc1Load : (Arm64.Program.ofWords c1Base (c1LinkedArr c1Base c3Base).toList).CodeLoaded s.mem)
    (hc3Load : (Arm64.Program.ofWords c3Base (c3Words p).toList).CodeLoaded s.mem)
    (hReach3 : c1CallReach (c1Base + 12#64) c3Base)
    (hpc : s.pc = c1Base)
    (hw : DWalk (Arm64.Program.ofWords c1Base (c1LinkedArr c1Base c3Base).toList)
      Lantern.Proofs.ARM64.lantern_get_current_epoch.mkEvent 0 s f evs) :
    (∀ q, f.mem.perm q = s.mem.perm q) ∧
    (∀ q, s.mem.isLazyFree q = false → f.mem.isLazyFree q = false) ∧
    evs.length = 11 ∧
    evs.map Event.pc = epochPCs c1Base c3Base ∧
    evs.map Event.target =
      [none, none, none, some c3Base, none, none, none, none, none, none, none] ∧
    (evs.flatMap Event.accesses).filter (fun da => da.write == false) =
      [{ write := false, address := s.readReg64 (argReg 0) + 48#64, bytes := 8 },
       { write := false, address := s.sp - 16#64, bytes := 8 },
       { write := false, address := s.sp - 8#64, bytes := 8 }] ∧
    (evs.flatMap Event.accesses).filter (fun da => da.write == true) =
      [{ write := true, address := s.sp - 16#64, bytes := 8 },
       { write := true, address := s.sp - 8#64, bytes := 8 },
       { write := true, address := s.readReg64 (argReg 1), bytes := 8 }] := by
  let prog1 := Arm64.Program.ofWords c1Base (c1LinkedArr c1Base c3Base).toList
  let prog3 := Arm64.Program.ofWords c3Base (c3Words p).toList
  let c1Arr := c1LinkedArr c1Base c3Base
  have hc1Arr_sz : c1Arr.size = 6 := rfl
  let ci0 : Arm64.Instr := .stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp (-16#64))
  let ci1 : Arm64.Instr := .addSubImm .W64 .ADD (.gpr 29#5) .sp 0#12 false
  let ci2 : Arm64.Instr := .addSubImm .W64 .ADD (.gpr 0#5) (.gpr 0#5) 48#12 false
  let ci3 : Arm64.Instr := .bl (((c1CallImm (c1Base + 12#64) c3Base).signExtend 64) <<< 2)
  let ci4 : Arm64.Instr := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp 16#64)
  let ci5 : Arm64.Instr := .ret (.gpr 30#5)
  have hdec0 : Arm64.decode (c1Arr[0]'(by rw [hc1Arr_sz]; omega)) = some ci0 := by
    change Arm64.decode Lantern.Models.ARM64.lantern_get_current_epoch.words0[0] = some ci0; decide
  have hdec1 : Arm64.decode (c1Arr[1]'(by rw [hc1Arr_sz]; omega)) = some ci1 := by
    change Arm64.decode Lantern.Models.ARM64.lantern_get_current_epoch.words0[1] = some ci1; decide
  have hdec2 : Arm64.decode (c1Arr[2]'(by rw [hc1Arr_sz]; omega)) = some ci2 := by
    change Arm64.decode Lantern.Models.ARM64.lantern_get_current_epoch.words0[2] = some ci2; decide
  have hdec3 : Arm64.decode (c1Arr[3]'(by rw [hc1Arr_sz]; omega)) = some ci3 := by
    change Arm64.decode (blWord (c1CallImm (c1Base + 12#64) c3Base)) = some ci3
    exact decode_blWord _
  have hdec4 : Arm64.decode (c1Arr[4]'(by rw [hc1Arr_sz]; omega)) = some ci4 := by
    change Arm64.decode Lantern.Models.ARM64.lantern_get_current_epoch.words0[4] = some ci4; decide
  have hdec5 : Arm64.decode (c1Arr[5]'(by rw [hc1Arr_sz]; omega)) = some ci5 := by
    change Arm64.decode Lantern.Models.ARM64.lantern_get_current_epoch.words0[5] = some ci5; decide
  have hf0 : prog1.fetchMem s.mem c1Base = Arm64.decode (c1Arr[0]'(by rw [hc1Arr_sz]; omega)) := by
    simpa [prog1, c1Arr] using fetch_word_at c1Base c1Arr s.mem hc1Load ⟨0, by rw [hc1Arr_sz]; omega⟩
  rcases hw with ⟨_, hfetch0, hisret0, _⟩ | ⟨_, hfetch0, _, hw1⟩
  · rw [hpc, hf0, hdec0] at hfetch0; cases hfetch0; simp [isReturn, ci0] at hisret0
  · rw [hpc, hf0, hdec0] at hfetch0; cases hfetch0
    let s1 := prog1.evalInst ci0 s
    have hstep1 : s1.status ≠ .Running ∨
        (s1.pc = c1Base + 4#64 ∧ s1.sp = s.sp - 16#64 ∧
         s1.readReg64 (.gpr 0#5) = s.readReg64 (.gpr 0#5) ∧
         s1.readReg64 (.gpr 1#5) = s.readReg64 (.gpr 1#5) ∧
         prog1.CodeLoaded s1.mem ∧ prog3.CodeLoaded s1.mem ∧
         (∀ q, s1.mem.perm q = s.mem.perm q) ∧
         (∀ q, s.mem.isLazyFree q = false → s1.mem.isLazyFree q = false)) := by
      dsimp only [s1, ci0, Arm64.Program.evalInst, execInstWithSvc, execStp, MemWidth.bytes]
      by_cases h1 : (!checkAddrSPAligned s (.PreIndex .sp (-16#64))) = true
      · left; simp only [h1, ↓reduceIte, State.setStatus]; intro h; cases h
      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
        have hea : evalAddrMode s (.PreIndex .sp (-16#64)) = (s.sp - 16#64, some (.sp, s.sp - 16#64)) := by
          simp only [evalAddrMode, State.readReg64]
          have : s.sp + (-16#64 : BitVec 64) = s.sp - 16#64 := by bv_omega
          rw [this]
        rw [hea]; dsimp only
        by_cases h2a : s.mem.canWrite (s.sp - 16#64) 8 = false
        · left; simp only [h2a, Bool.false_and, Bool.not_false, ↓reduceIte, State.setStatus]; intro h; cases h
        · by_cases h2b : s.mem.canWrite (s.sp - 16#64 + 8#64) 8 = false
          · left; simp only [h2b, Bool.and_false, Bool.not_false, ↓reduceIte, State.setStatus]; intro h; cases h
          · have hcwA : s.mem.canWrite (s.sp - 16#64) 8 = true := by
              cases h : s.mem.canWrite (s.sp - 16#64) 8 <;> simp_all
            have hcwB : s.mem.canWrite (s.sp - 16#64 + 8#64) 8 = true := by
              cases h : s.mem.canWrite (s.sp - 16#64 + 8#64) 8 <;> simp_all
            simp only [hcwA, hcwB, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            have hcwB' : (s.mem.write64 (s.sp - 16#64) (s.readReg64 (argReg 29))).canWrite (s.sp - 16#64 + 8#64) 8 = true := by
              rw [canWrite_of_perm_eq (fun q => perm_write64 _ _ q _)]; exact hcwB
            right
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · simp [State.advancePC, State.writeReg64, State.setMem, hpc]
            · simp [State.advancePC, State.writeReg64, State.setMem]
            · simp [State.advancePC, State.writeReg64, State.setMem, State.readReg64, RegFile.read]
            · simp [State.advancePC, State.writeReg64, State.setMem, State.readReg64, RegFile.read]
            · simp only [State.advancePC, State.writeReg64, State.setMem, Arm64.Memory.writeSized]
              exact codeLoaded_write64_of_canWrite prog1 _ _ _
                (codeLoaded_write64_of_canWrite prog1 s.mem _ _ hc1Load hcwA) hcwB'
            · simp only [State.advancePC, State.writeReg64, State.setMem, Arm64.Memory.writeSized]
              exact codeLoaded_write64_of_canWrite prog3 _ _ _
                (codeLoaded_write64_of_canWrite prog3 s.mem _ _ hc3Load hcwA) hcwB'
            · intro q; simp only [State.advancePC, State.writeReg64, State.setMem, Arm64.Memory.writeSized, perm_write64]
            · intro q hq; simp only [State.advancePC, State.writeReg64, State.setMem, Arm64.Memory.writeSized]
              exact isLazyFree_write64_false _ _ _ _ (isLazyFree_write64_false _ _ _ _ hq)
    rcases hstep1 with hnr1 | ⟨hs1_pc, hs1_sp, hs1_x0, hs1_x1, hs1_l1, hs1_l3, hs1_perm, hs1_lazy⟩
    · rcases hw1 with ⟨hrun1, _, _, _⟩ | ⟨hrun1, _, _, _⟩ <;> exact absurd hrun1 hnr1
    · have hf1 : prog1.fetchMem s1.mem (c1Base + 4#64) = Arm64.decode (c1Arr[1]'(by rw [hc1Arr_sz]; omega)) := by
        simpa [prog1, c1Arr] using fetch_word_at c1Base c1Arr s1.mem hs1_l1 ⟨1, by rw [hc1Arr_sz]; omega⟩
      rcases hw1 with ⟨_, hfetch1, hisret1, _⟩ | ⟨_, hfetch1, _, hw2⟩
      · rw [hs1_pc, hf1, hdec1] at hfetch1; cases hfetch1; simp [isReturn, ci1] at hisret1
      · rw [hs1_pc, hf1, hdec1] at hfetch1; cases hfetch1
        let s2 := prog1.evalInst ci1 s1
        have hs2_eq : s2 = (s1.writeReg64 (.gpr 29#5) s1.sp).advancePC := by
          dsimp only [s2, ci1, Arm64.Program.evalInst, execInstWithSvc, execAddSubImm]
          simp [State.readReg, State.readReg64, evalAddSub, addWithCarry64_false_res, State.writeReg]
        have hs2_mem : s2.mem = s1.mem := by rw [hs2_eq]; rfl
        have hs2_pc : s2.pc = c1Base + 8#64 := by rw [hs2_eq]; simp [State.advancePC, State.writeReg64, hs1_pc]; bv_omega
        have hs2_sp : s2.sp = s.sp - 16#64 := by rw [hs2_eq]; exact hs1_sp
        have hs2_x0 : s2.readReg64 (.gpr 0#5) = s.readReg64 (.gpr 0#5) := by
          rw [hs2_eq, readReg64_advancePC, writeReg64_readReg64_diff _ 29#5 0#5 _ (by decide)]; exact hs1_x0
        have hs2_x1 : s2.readReg64 (.gpr 1#5) = s.readReg64 (.gpr 1#5) := by
          rw [hs2_eq, readReg64_advancePC, writeReg64_readReg64_diff _ 29#5 1#5 _ (by decide)]; exact hs1_x1
        have hf2 : prog1.fetchMem s2.mem (c1Base + 8#64) = Arm64.decode (c1Arr[2]'(by rw [hc1Arr_sz]; omega)) := by
          rw [hs2_mem]; simpa [prog1, c1Arr] using fetch_word_at c1Base c1Arr s1.mem hs1_l1 ⟨2, by rw [hc1Arr_sz]; omega⟩
        rcases hw2 with ⟨_, hfetch2, hisret2, _⟩ | ⟨_, hfetch2, _, hw3⟩
        · rw [hs2_pc, hf2, hdec2] at hfetch2; cases hfetch2; simp [isReturn, ci2] at hisret2
        · rw [hs2_pc, hf2, hdec2] at hfetch2; cases hfetch2
          let s3 := prog1.evalInst ci2 s2
          have hs3_st := step_add_imm prog1 s2 0#5 0#5 (by decide) 48#12
          have hs3_mem : s3.mem = s1.mem := hs3_st.2.1.trans hs2_mem
          have hs3_pc : s3.pc = c1Base + 12#64 := by rw [hs3_st.1, hs2_pc]; bv_omega
          have hs3_sp : s3.sp = s.sp - 16#64 := hs3_st.2.2.2.1.trans hs2_sp
          have hs3_x0 : s3.readReg64 (.gpr 0#5) = s.readReg64 (.gpr 0#5) + 48#64 := by
            rw [hs3_st.2.2.2.2.2.1, hs2_x0]; rfl
          have hs3_x1 : s3.readReg64 (.gpr 1#5) = s.readReg64 (.gpr 1#5) :=
            (hs3_st.2.2.2.2.2.2 1#5 (by decide)).trans hs2_x1
          have hf3 : prog1.fetchMem s3.mem (c1Base + 12#64) = Arm64.decode (c1Arr[3]'(by rw [hc1Arr_sz]; omega)) := by
            rw [hs3_mem]; simpa [prog1, c1Arr] using fetch_word_at c1Base c1Arr s1.mem hs1_l1 ⟨3, by rw [hc1Arr_sz]; omega⟩
          rcases hw3 with ⟨_, hfetch3, hisret3, _⟩ | ⟨_, hfetch3, _, hw4⟩
          · rw [hs3_pc, hf3, hdec3] at hfetch3; cases hfetch3; simp [isReturn, ci3] at hisret3
          · rw [hs3_pc, hf3, hdec3] at hfetch3; cases hfetch3
            let s4 := prog1.evalInst ci3 s3
            have hs4_eq : s4 = (s3.writeReg64 (.gpr 30#5) (s3.pc + 4#64)).setPC
                (s3.pc + (((c1CallImm (c1Base + 12#64) c3Base).signExtend 64) <<< 2)) := rfl
            have hs4_mem : s4.mem = s1.mem := by rw [hs4_eq]; exact hs3_mem
            have hs4_pc : s4.pc = c3Base := by rw [hs4_eq]; simp only [State.setPC, hs3_pc]; exact callReach_add hReach3
            have hs4_sp : s4.sp = s.sp - 16#64 := by rw [hs4_eq]; exact hs3_sp
            have hs4_x1 : s4.readReg64 (.gpr 1#5) = s.readReg64 (.gpr 1#5) := by
              rw [hs4_eq, readReg64_setPC, writeReg64_readReg64_diff _ 30#5 1#5 _ (by decide)]; exact hs3_x1
            have hs4_lr : s4.readReg64 (.gpr 30#5) = c1Base + 16#64 := by
              rw [hs4_eq, readReg64_setPC, writeReg64_readReg64_same _ 30#5 (by decide), hs3_pc]; bv_omega
            have hc3_sz : (c3Words p).size = 5 := by cases p <;> rfl
            have hf_c3_0 : prog1.fetchMem s4.mem c3Base = Arm64.decode (c3Words p)[0]! := by
              rw [hs4_mem, fetchMem_ofWords_eq c1Base c3Base _ (c3Words p).toList]
              have h := fetch_word_at c3Base (c3Words p) s1.mem hs1_l3 ⟨0, by rw [hc3_sz]; omega⟩
              simpa [getElem!_pos (c3Words p) 0 (by rw [hc3_sz]; omega)] using h
            have hdec_c3_0 : Arm64.decode (c3Words p)[0]! = some Lantern.ARM64.lantern_compute_epoch_at_slot.inst0 :=
              Lantern.ARM64.lantern_compute_epoch_at_slot.decode_presetWord p 0 (by decide)
            cases hw4 with
            | step _ hfetch4 _ hw5 =>
              rw [hs4_pc, hf_c3_0, hdec_c3_0] at hfetch4; cases hfetch4
              let c3i0 := Lantern.ARM64.lantern_compute_epoch_at_slot.inst0
              let s5 := prog1.evalInst c3i0 s4
              have hstep5 : s5.status ≠ .Running ∨
                  (s5.mem = s1.mem ∧ s5.pc = c3Base + 4#64 ∧ s5.sp = s.sp - 16#64 ∧
                   s5.readReg64 (.gpr 1#5) = s.readReg64 (.gpr 1#5) ∧
                   s5.readReg64 (.gpr 30#5) = c1Base + 16#64) := by
                dsimp only [s5, c3i0, Lantern.ARM64.lantern_compute_epoch_at_slot.inst0,
                  Arm64.Program.evalInst, execInstWithSvc, execLdr]
                by_cases h1 : (!checkAddrSPAligned s4 (.Offset (.gpr 0#5) 0#64)) = true
                · left; simp [h1, State.setStatus]
                · simp only [h1, Bool.false_eq_true, ↓reduceIte]
                  by_cases h2 : (!s4.mem.canRead (evalAddrMode s4 (.Offset (.gpr 0#5) 0#64)).1 MemWidth.X64.bytes) = true
                  · left; simp [h2, State.setStatus]
                  · right; simp only [h2, Bool.false_eq_true, ↓reduceIte]
                    refine ⟨hs4_mem, ?_, hs4_sp, ?_, ?_⟩
                    · simp [evalAddrMode, State.advancePC, State.writeReg64, State.writeReg, hs4_pc]
                    · exact (readReg64_advancePC _ _).trans ((writeReg64_readReg64_diff s4 2#5 1#5 _ (by decide)).trans hs4_x1)
                    · exact (readReg64_advancePC _ _).trans ((writeReg64_readReg64_diff s4 2#5 30#5 _ (by decide)).trans hs4_lr)
              rcases hstep5 with hnr5 | ⟨hs5_mem, hs5_pc, hs5_sp, hs5_x1, hs5_lr⟩
              · rcases hw5 with ⟨hrun5, _, _, _⟩ | ⟨hrun5, _, _, _⟩ <;> exact absurd hrun5 hnr5
              · have hf_c3_1 : prog1.fetchMem s5.mem (c3Base + 4#64) = Arm64.decode (c3Words p)[1]! := by
                  rw [hs5_mem, fetchMem_ofWords_eq c1Base c3Base _ (c3Words p).toList]
                  have h := fetch_word_at c3Base (c3Words p) s1.mem hs1_l3 ⟨1, by rw [hc3_sz]; omega⟩
                  simpa [getElem!_pos (c3Words p) 1 (by rw [hc3_sz]; omega)] using h
                have hdec_c3_1 : Arm64.decode (c3Words p)[1]! = some (Lantern.ARM64.lantern_compute_epoch_at_slot.inst1 p) :=
                  Lantern.ARM64.lantern_compute_epoch_at_slot.decode_presetWord p 1 (by decide)
                cases hw5 with
                | step _ hfetch5 _ hw6 =>
                  rw [hs5_pc, hf_c3_1, hdec_c3_1] at hfetch5; cases hfetch5
                  let c3i1 := Lantern.ARM64.lantern_compute_epoch_at_slot.inst1 p
                  let s6 := prog1.evalInst c3i1 s5
                  have hs6_mem : s6.mem = s1.mem := by
                    dsimp only [s6, c3i1, Lantern.ARM64.lantern_compute_epoch_at_slot.inst1,
                      Arm64.Program.evalInst, execInstWithSvc, execBitfield]
                    cases p <;> simpa [State.advancePC, State.writeReg64, State.writeReg] using hs5_mem
                  have hs6_pc : s6.pc = c3Base + 8#64 := by
                    dsimp only [s6, c3i1, Lantern.ARM64.lantern_compute_epoch_at_slot.inst1,
                      Arm64.Program.evalInst, execInstWithSvc, execBitfield]
                    cases p <;> · simp [State.advancePC, State.writeReg64, State.writeReg, hs5_pc]; bv_omega
                  have hs6_sp : s6.sp = s.sp - 16#64 := by
                    dsimp only [s6, c3i1, Lantern.ARM64.lantern_compute_epoch_at_slot.inst1,
                      Arm64.Program.evalInst, execInstWithSvc, execBitfield]
                    cases p <;> simpa [State.advancePC, State.writeReg64, State.writeReg] using hs5_sp
                  have hs6_x1 : s6.readReg64 (.gpr 1#5) = s.readReg64 (.gpr 1#5) := by
                    dsimp only [s6, c3i1, Lantern.ARM64.lantern_compute_epoch_at_slot.inst1,
                      Arm64.Program.evalInst, execInstWithSvc, execBitfield]
                    cases p <;> exact (readReg64_advancePC _ _).trans ((writeReg64_readReg64_diff s5 2#5 1#5 _ (by decide)).trans hs5_x1)
                  have hs6_lr : s6.readReg64 (.gpr 30#5) = c1Base + 16#64 := by
                    dsimp only [s6, c3i1, Lantern.ARM64.lantern_compute_epoch_at_slot.inst1,
                      Arm64.Program.evalInst, execInstWithSvc, execBitfield]
                    cases p <;> exact (readReg64_advancePC _ _).trans ((writeReg64_readReg64_diff s5 2#5 30#5 _ (by decide)).trans hs5_lr)
                  have hf_c3_2 : prog1.fetchMem s6.mem (c3Base + 8#64) = Arm64.decode (c3Words p)[2]! := by
                    rw [hs6_mem, fetchMem_ofWords_eq c1Base c3Base _ (c3Words p).toList]
                    have h := fetch_word_at c3Base (c3Words p) s1.mem hs1_l3 ⟨2, by rw [hc3_sz]; omega⟩
                    simpa [getElem!_pos (c3Words p) 2 (by rw [hc3_sz]; omega)] using h
                  have hdec_c3_2 : Arm64.decode (c3Words p)[2]! = some Lantern.ARM64.lantern_compute_epoch_at_slot.inst2 :=
                    Lantern.ARM64.lantern_compute_epoch_at_slot.decode_presetWord p 2 (by decide)
                  cases hw6 with
                  | step _ hfetch6 _ hw7 =>
                    rw [hs6_pc, hf_c3_2, hdec_c3_2] at hfetch6; cases hfetch6
                    let c3i2 := Lantern.ARM64.lantern_compute_epoch_at_slot.inst2
                    let s7 := prog1.evalInst c3i2 s6
                    have hstep7 : s7.status ≠ .Running ∨
                        (s7.pc = c3Base + 12#64 ∧ s7.sp = s.sp - 16#64 ∧
                         s7.readReg64 (.gpr 30#5) = c1Base + 16#64 ∧
                         prog1.CodeLoaded s7.mem ∧ prog3.CodeLoaded s7.mem ∧
                         (∀ q, s7.mem.perm q = s1.mem.perm q) ∧
                         (∀ q, s1.mem.isLazyFree q = false → s7.mem.isLazyFree q = false)) := by
                      dsimp only [s7, c3i2, Lantern.ARM64.lantern_compute_epoch_at_slot.inst2,
                        Arm64.Program.evalInst, execInstWithSvc, execStr]
                      by_cases h1 : (!checkAddrSPAligned s6 (.Offset (.gpr 1#5) 0#64)) = true
                      · left; simp [h1, State.setStatus]
                      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
                        by_cases h2 : (!s6.mem.canWrite (evalAddrMode s6 (.Offset (.gpr 1#5) 0#64)).1 MemWidth.X64.bytes) = true
                        · left; simp [h2, State.setStatus]
                        · have hcw6 : s6.mem.canWrite (evalAddrMode s6 (.Offset (.gpr 1#5) 0#64)).1 8 = true := by
                            cases h : s6.mem.canWrite (evalAddrMode s6 (.Offset (.gpr 1#5) 0#64)).1 8 <;> simp_all [MemWidth.bytes]
                          simp only [h2, Bool.false_eq_true, ↓reduceIte]
                          right
                          refine ⟨?_, hs6_sp, hs6_lr, ?_, ?_, ?_, ?_⟩
                          · simp [evalAddrMode, State.advancePC, State.setMem, hs6_pc]; bv_omega
                          · simp only [State.advancePC, State.setMem, Arm64.Memory.writeSized, hs6_mem]
                            exact codeLoaded_write64_of_canWrite prog1 _ _ _ hs1_l1 (hs6_mem ▸ hcw6)
                          · simp only [State.advancePC, State.setMem, Arm64.Memory.writeSized, hs6_mem]
                            exact codeLoaded_write64_of_canWrite prog3 _ _ _ hs1_l3 (hs6_mem ▸ hcw6)
                          · intro q; simp only [State.advancePC, State.setMem, Arm64.Memory.writeSized, hs6_mem]
                            exact perm_write64 _ _ _ _
                          · intro q hq; simp only [State.advancePC, State.setMem, Arm64.Memory.writeSized, hs6_mem]
                            exact isLazyFree_write64_false _ _ _ _ hq
                    rcases hstep7 with hnr7 | ⟨hs7_pc, hs7_sp, hs7_lr, hs7_l1, hs7_l3, hs7_perm, hs7_lazy⟩
                    · rcases hw7 with ⟨hrun7, _, _, _⟩ | ⟨hrun7, _, _, _⟩ <;> exact absurd hrun7 hnr7
                    · have hf_c3_3 : prog1.fetchMem s7.mem (c3Base + 12#64) = Arm64.decode (c3Words p)[3]! := by
                        rw [fetchMem_ofWords_eq c1Base c3Base _ (c3Words p).toList]
                        have h := fetch_word_at c3Base (c3Words p) s7.mem hs7_l3 ⟨3, by rw [hc3_sz]; omega⟩
                        simpa [getElem!_pos (c3Words p) 3 (by rw [hc3_sz]; omega)] using h
                      have hdec_c3_3 : Arm64.decode (c3Words p)[3]! = some Lantern.ARM64.lantern_compute_epoch_at_slot.inst3 :=
                        Lantern.ARM64.lantern_compute_epoch_at_slot.decode_presetWord p 3 (by decide)
                      cases hw7 with
                      | step _ hfetch7 _ hw8 =>
                        rw [hs7_pc, hf_c3_3, hdec_c3_3] at hfetch7; cases hfetch7
                        let c3i3 := Lantern.ARM64.lantern_compute_epoch_at_slot.inst3
                        let s8 := prog1.evalInst c3i3 s7
                        have hs8_mem : s8.mem = s7.mem := rfl
                        have hs8_pc : s8.pc = c3Base + 16#64 := by
                          dsimp only [s8, c3i3, Lantern.ARM64.lantern_compute_epoch_at_slot.inst3,
                            Arm64.Program.evalInst, execInstWithSvc, execMoveWide]
                          simp only [State.advancePC, State.writeReg, State.writeReg64]
                          rw [hs7_pc]; bv_omega
                        have hs8_sp : s8.sp = s.sp - 16#64 := hs7_sp
                        have hs8_lr : s8.readReg64 (.gpr 30#5) = c1Base + 16#64 := by
                          dsimp only [s8, c3i3, Lantern.ARM64.lantern_compute_epoch_at_slot.inst3,
                            Arm64.Program.evalInst, execInstWithSvc, execMoveWide]
                          exact (readReg64_advancePC _ _).trans ((writeReg64_readReg64_diff s7 0#5 30#5 _ (by decide)).trans hs7_lr)
                        have hf_c3_4 : prog1.fetchMem s8.mem (c3Base + 16#64) = Arm64.decode (c3Words p)[4]! := by
                          rw [hs8_mem, fetchMem_ofWords_eq c1Base c3Base _ (c3Words p).toList]
                          have h := fetch_word_at c3Base (c3Words p) s7.mem hs7_l3 ⟨4, by rw [hc3_sz]; omega⟩
                          simpa [getElem!_pos (c3Words p) 4 (by rw [hc3_sz]; omega)] using h
                        have hdec_c3_4 : Arm64.decode (c3Words p)[4]! = some Lantern.ARM64.lantern_compute_epoch_at_slot.inst4 := by
                          cases p <;> decide
                        cases hw8 with
                        | step _ hfetch8 _ hw9 =>
                          rw [hs8_pc, hf_c3_4, hdec_c3_4] at hfetch8; cases hfetch8
                          let c3i4 := Lantern.ARM64.lantern_compute_epoch_at_slot.inst4
                          let s9 := prog1.evalInst c3i4 s8
                          have hs9_mem : s9.mem = s7.mem := hs8_mem
                          have hs9_pc : s9.pc = c1Base + 16#64 := by
                            dsimp only [s9, c3i4, Lantern.ARM64.lantern_compute_epoch_at_slot.inst4,
                              Arm64.Program.evalInst, execInstWithSvc]
                            exact hs8_lr
                          have hs9_sp : s9.sp = s.sp - 16#64 := hs8_sp
                          have hf4 : prog1.fetchMem s9.mem (c1Base + 16#64) = Arm64.decode (c1Arr[4]'(by rw [hc1Arr_sz]; omega)) := by
                            rw [hs9_mem]; simpa [prog1, c1Arr] using fetch_word_at c1Base c1Arr s7.mem hs7_l1 ⟨4, by rw [hc1Arr_sz]; omega⟩
                          rcases hw9 with ⟨_, hfetch9, hisret9, _⟩ | ⟨_, hfetch9, _, hw10⟩
                          · rw [hs9_pc, hf4, hdec4] at hfetch9; cases hfetch9; simp [isReturn, ci4] at hisret9
                          · rw [hs9_pc, hf4, hdec4] at hfetch9; cases hfetch9
                            let s10 := prog1.evalInst ci4 s9
                            have hstep10 : s10.status ≠ .Running ∨
                                (s10.mem = s7.mem ∧ s10.pc = c1Base + 20#64) := by
                              dsimp only [s10, ci4, Arm64.Program.evalInst, execInstWithSvc, execLdp, MemWidth.bytes]
                              by_cases h1 : (!checkAddrSPAligned s9 (.PostIndex .sp 16#64)) = true
                              · left; simp only [h1, ↓reduceIte, State.setStatus]; intro h; cases h
                              · simp only [h1, Bool.false_eq_true, ↓reduceIte]
                                have hea : evalAddrMode s9 (.PostIndex .sp 16#64) = (s.sp - 16#64, some (.sp, s.sp)) := by
                                  simp [evalAddrMode, State.readReg64, hs9_sp]; bv_omega
                                rw [hea]; dsimp only
                                by_cases h2a : s9.mem.canRead (s.sp - 16#64) 8 = false
                                · left; simp only [h2a, Bool.false_and, Bool.not_false, ↓reduceIte, State.setStatus]; intro h; cases h
                                · by_cases h2b : s9.mem.canRead (s.sp - 16#64 + 8#64) 8 = false
                                  · left; simp only [h2b, Bool.and_false, Bool.not_false, ↓reduceIte, State.setStatus]; intro h; cases h
                                  · have hcrA : s9.mem.canRead (s.sp - 16#64) 8 = true := by
                                      cases ht : s9.mem.canRead (s.sp - 16#64) 8 <;> simp_all
                                    have hcrB : s9.mem.canRead (s.sp - 16#64 + 8#64) 8 = true := by
                                      cases ht : s9.mem.canRead (s.sp - 16#64 + 8#64) 8 <;> simp_all
                                    right
                                    simp only [hcrA, hcrB, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                                    refine ⟨hs9_mem, ?_⟩
                                    simp only [State.advancePC, State.writeReg, State.writeReg64]
                                    rw [hs9_pc]; bv_omega
                            rcases hstep10 with hnr10 | ⟨hs10_mem, hs10_pc⟩
                            · rcases hw10 with ⟨hrun10, _, _, _⟩ | ⟨hrun10, _, _, _⟩ <;> exact absurd hrun10 hnr10
                            · have hf5 : prog1.fetchMem s10.mem (c1Base + 20#64) = Arm64.decode (c1Arr[5]'(by rw [hc1Arr_sz]; omega)) := by
                                rw [hs10_mem]; simpa [prog1, c1Arr] using fetch_word_at c1Base c1Arr s7.mem hs7_l1 ⟨5, by rw [hc1Arr_sz]; omega⟩
                              rcases hw10 with ⟨_, hfetch10, _, _⟩ | ⟨_, hfetch10, hinner10, _⟩
                              · rw [hs10_pc, hf5, hdec5] at hfetch10; cases hfetch10
                                refine ⟨?_, ?_, rfl, ?_, ?_, ?_, ?_⟩
                                · intro q
                                  change (prog1.evalInst ci5 s10).mem.perm q = s.mem.perm q
                                  rw [show (prog1.evalInst ci5 s10).mem = s10.mem from rfl, hs10_mem]
                                  exact (hs7_perm q).trans (hs1_perm q)
                                · intro q hq
                                  change (prog1.evalInst ci5 s10).mem.isLazyFree q = false
                                  rw [show (prog1.evalInst ci5 s10).mem = s10.mem from rfl, hs10_mem]
                                  exact hs7_lazy q (hs1_lazy q hq)
                                · let mkEv := Lantern.Proofs.ARM64.lantern_get_current_epoch.mkEvent
                                  change List.map Event.pc
                                    [mkEv ci0 s, mkEv ci1 s1, mkEv ci2 s2, mkEv ci3 s3,
                                     mkEv c3i0 s4, mkEv c3i1 s5, mkEv c3i2 s6, mkEv c3i3 s7, mkEv c3i4 s8,
                                     mkEv ci4 s9, mkEv ci5 s10] =
                                    epochPCs c1Base c3Base
                                  simp only [List.map_cons, List.map_nil, mkEv,
                                    Lantern.Proofs.ARM64.lantern_get_current_epoch.mkEvent, hpc,
                                    hs1_pc, hs2_pc, hs3_pc, hs4_pc, hs5_pc, hs6_pc, hs7_pc, hs8_pc,
                                    hs9_pc, hs10_pc, epochPCs, List.cons_append, List.nil_append]
                                · let mkEv := Lantern.Proofs.ARM64.lantern_get_current_epoch.mkEvent
                                  change List.map Event.target
                                    [mkEv ci0 s, mkEv ci1 s1, mkEv ci2 s2, mkEv ci3 s3,
                                     mkEv c3i0 s4, mkEv c3i1 s5, mkEv c3i2 s6, mkEv c3i3 s7, mkEv c3i4 s8,
                                     mkEv ci4 s9, mkEv ci5 s10] =
                                    [none, none, none, some c3Base, none, none, none, none, none, none, none]
                                  have h_tgt3 : (mkEv ci3 s3).target = some c3Base := by
                                    simp only [mkEv, Lantern.Proofs.ARM64.lantern_get_current_epoch.mkEvent, ci3, hs3_pc]
                                    exact congrArg some (callReach_add hReach3)
                                  have h_tgt_rest : (mkEv ci0 s).target = none ∧ (mkEv ci1 s1).target = none ∧
                                      (mkEv ci2 s2).target = none ∧ (mkEv c3i0 s4).target = none ∧
                                      (mkEv c3i1 s5).target = none ∧ (mkEv c3i2 s6).target = none ∧
                                      (mkEv c3i3 s7).target = none ∧ (mkEv c3i4 s8).target = none ∧
                                      (mkEv ci4 s9).target = none ∧ (mkEv ci5 s10).target = none := by
                                    cases p <;> refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
                                  simp [h_tgt3, h_tgt_rest]
                                · let mkEv := Lantern.Proofs.ARM64.lantern_get_current_epoch.mkEvent
                                  change List.filter (fun da => da.write == false) (List.flatMap Event.accesses
                                    [mkEv ci0 s, mkEv ci1 s1, mkEv ci2 s2, mkEv ci3 s3,
                                     mkEv c3i0 s4, mkEv c3i1 s5, mkEv c3i2 s6, mkEv c3i3 s7, mkEv c3i4 s8,
                                     mkEv ci4 s9, mkEv ci5 s10]) =
                                    [{ write := false, address := s.readReg64 (argReg 0) + 48#64, bytes := 8 },
                                     { write := false, address := s.sp - 16#64, bytes := 8 },
                                     { write := false, address := s.sp - 8#64, bytes := 8 }]
                                  have hs4_x0 : s4.readReg64 (.gpr 0#5) = s.readReg64 (.gpr 0#5) + 48#64 := by
                                    rw [hs4_eq, readReg64_setPC, writeReg64_readReg64_diff _ 30#5 0#5 _ (by decide)]; exact hs3_x0
                                  have hs9_sp' : s9.readReg64 .sp = s.sp - 16#64 := hs9_sp
                                  cases p <;> simp [mkEv, Lantern.Proofs.ARM64.lantern_get_current_epoch.mkEvent, dataAccesses, ci0, ci1, ci2, ci3,
                                    c3i0, Lantern.ARM64.lantern_compute_epoch_at_slot.inst0,
                                    c3i1, Lantern.ARM64.lantern_compute_epoch_at_slot.inst1,
                                    c3i2, Lantern.ARM64.lantern_compute_epoch_at_slot.inst2,
                                    c3i3, Lantern.ARM64.lantern_compute_epoch_at_slot.inst3,
                                    c3i4, Lantern.ARM64.lantern_compute_epoch_at_slot.inst4,
                                    ci4, ci5, evalAddrMode, Arm64.MemWidth.bytes,
                                    hs4_x0, hs9_sp', bv_sub16_add_8, argReg]
                                · let mkEv := Lantern.Proofs.ARM64.lantern_get_current_epoch.mkEvent
                                  change List.filter (fun da => da.write == true) (List.flatMap Event.accesses
                                    [mkEv ci0 s, mkEv ci1 s1, mkEv ci2 s2, mkEv ci3 s3,
                                     mkEv c3i0 s4, mkEv c3i1 s5, mkEv c3i2 s6, mkEv c3i3 s7, mkEv c3i4 s8,
                                     mkEv ci4 s9, mkEv ci5 s10]) =
                                    [{ write := true, address := s.sp - 16#64, bytes := 8 },
                                     { write := true, address := s.sp - 8#64, bytes := 8 },
                                     { write := true, address := s.readReg64 (argReg 1), bytes := 8 }]
                                  have hs_sp' : s.readReg64 .sp = s.sp := rfl
                                  cases p <;> simp [mkEv, Lantern.Proofs.ARM64.lantern_get_current_epoch.mkEvent, dataAccesses, ci0, ci1, ci2, ci3,
                                    c3i0, Lantern.ARM64.lantern_compute_epoch_at_slot.inst0,
                                    c3i1, Lantern.ARM64.lantern_compute_epoch_at_slot.inst1,
                                    c3i2, Lantern.ARM64.lantern_compute_epoch_at_slot.inst2,
                                    c3i3, Lantern.ARM64.lantern_compute_epoch_at_slot.inst3,
                                    c3i4, Lantern.ARM64.lantern_compute_epoch_at_slot.inst4,
                                    ci4, ci5, evalAddrMode, Arm64.MemWidth.bytes,
                                    hs_sp', bv_add_u64_neg16_eq, bv_sub16_add_8, hs6_x1, argReg]
                              · rw [hs10_pc, hf5, hdec5] at hfetch10; cases hfetch10
                                exact absurd ⟨by decide, rfl⟩ hinner10

/-! ### Loop & Tail Specifications -/

def iterReads (m : Lantern.Reference.Memory) (a : Args) (idx : Nat) : List DataAccess :=
  [⟨false, addr (validatorAddr m a idx + validatorActivationEpochOffset), 8⟩,
   ⟨false, addr (validatorAddr m a idx + validatorExitEpochOffset), 8⟩,
   ⟨false, addr (validatorAddr m a idx + validatorEffectiveBalanceOffset), 8⟩]

def loopReads (m : Lantern.Reference.Memory) (a : Args) (idx rem : Nat) : List DataAccess :=
  match rem with
  | 0 => []
  | rem' + 1 => iterReads m a idx ++ loopReads m a (idx + 1) rem'

private theorem loopReads_writes_empty (m : Lantern.Reference.Memory) (a : Args) :
    ∀ (rem idx : Nat) (da : DataAccess), da ∈ loopReads m a idx rem → da.write = false
  | 0, _, _, hd => by simp [loopReads] at hd
  | rem + 1, idx, da, hd => by
    simp only [loopReads, List.mem_append] at hd
    rcases hd with hd | hd
    · simp only [iterReads, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl <;> rfl
    · exact loopReads_writes_empty m a rem (idx + 1) da hd

private theorem loopReads_reads_subset (m : Lantern.Reference.Memory) (a : Args) :
    ∀ (rem idx : Nat) (da : DataAccess),
      idx + rem ≤ validatorsCount m a →
      Fits (a.state + validatorsPartOffset m a) (validatorMemBytes * validatorsCount m a) →
      da ∈ loopReads m a idx rem →
      ∀ p ∈ da.addresses, spec.readable m a p
  | 0, _, _, _, _, hd, _, _ => by simp [loopReads] at hd
  | rem + 1, idx, da, hbound, hfit_part, hd, p, hp => by
    simp only [loopReads, List.mem_append] at hd
    have hv : idx < validatorsCount m a := by omega
    rcases hd with hd | hd
    · simp only [iterReads, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl <;>
        · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
          rcases hp with ⟨j, hj, rfl⟩
          exact Or.inr (Or.inl (within_validator_field m a hfit_part hv (by decide) j hj))
    · exact loopReads_reads_subset m a rem (idx + 1) da (by omega) hfit_part hd p hp

private theorem fetch_at (e : Contract.Env) (p : Preset) (c1Base : BitVec 64) (mem : Arm64.Memory)
    (himg : e.prog = Arm64.Program.ofWords e.base (linkedWords p e.base c1Base))
    (hlod : e.prog.CodeLoaded mem) (k : Nat) (hk : k < (presetWords p).size) :
    e.prog.fetchMem mem (e.base + BitVec.ofNat 64 (4 * k)) =
      Arm64.decode ((linkedArr p e.base c1Base)[k]'(by rw [linkedArr_size]; exact hk)) := by
  rw [himg]
  exact fetch_word_at e.base (linkedArr p e.base c1Base) mem (himg ▸ hlod) ⟨k, by rw [linkedArr_size]; exact hk⟩

private theorem linkedArr_get_ne5 (p : Preset) (base c1Base : BitVec 64)
    (k : Nat) (hk : k < (presetWords p).size) (hne : k ≠ 5) :
    (linkedArr p base c1Base)[k]'(by rw [linkedArr_size]; exact hk) = (presetWords p)[k]'hk := by
  simp only [linkedArr, Array.set!]
  rw [Array.getElem_setIfInBounds_ne]; exact hne.symm

private theorem mem_stackUse_le_of_foldl {e : Contract.Env} {evs : List Event} {bound : Nat}
    (h : Contract.stackUse e evs ≤ bound) :
    ∀ ev ∈ evs, (e.state.sp - ev.low).toNat ≤ bound := by
  have aux : ∀ (l : List Event) (acc : Nat),
      (l.map fun ev => (e.state.sp - ev.low).toNat).foldl max acc ≤ bound →
      ∀ ev ∈ l, (e.state.sp - ev.low).toNat ≤ bound := by
    intro l acc hfold ev hev
    induction l generalizing acc with
    | nil => cases hev
    | cons x xs ih =>
      simp only [List.map_cons, List.foldl_cons] at hfold
      have hmax_le : ∀ (ys : List Nat) (a : Nat), a ≤ ys.foldl max a := by
        intro ys; induction ys with
        | nil => intro a; exact Nat.le_refl _
        | cons y ys ihy =>
          intro a; simp only [List.foldl_cons]
          exact Nat.le_trans (Nat.le_max_left a y) (ihy (max a y))
      rcases List.mem_cons.mp hev with rfl | hmem
      · exact Nat.le_trans (Nat.le_max_right acc _) (Nat.le_trans (hmax_le _ _) hfold)
      · exact ih _ hfold hmem
  exact aux evs 0 h

private theorem tail_err_eval (e : Contract.Env) (_m : Lantern.Reference.Memory) (a : Args)
    (c1Base : BitVec 64)
    (himg : e.prog = Arm64.Program.ofWords e.base (linkedWords a.preset e.base c1Base))
    (hmk : e.mkEvent = mkEvent)
    (s : Arm64.State)
    (hlod : e.prog.CodeLoaded s.mem)
    (hrun : s.status = .Running)
    (hpc : s.pc = e.base + BitVec.ofNat 64 (4 * (chkBase a.preset + 31)))
    (hsp : s.sp = e.state.sp - 48#64)
    (hsp16 : e.state.sp.toNat % 16 = 0)
    (hsp64 : 64 ≤ e.state.sp.toNat)
    (hcanR48 : s.mem.canRead (e.state.sp - 48#64) 8 = true)
    (hcanR40 : s.mem.canRead (e.state.sp - 40#64) 8 = true)
    (hread29 : s.mem.read64 (e.state.sp - 48#64) = e.state.readReg64 (argReg 29))
    (hread30 : s.mem.read64 (e.state.sp - 40#64) = e.state.readReg64 (argReg 30))
    (hcs : ∀ k, 19 ≤ k → k ≤ 28 → s.readReg64 (argReg k) = e.state.readReg64 (argReg k))
    (hx18 : s.readReg64 (argReg 18) = e.state.readReg64 (argReg 18)) :
    ∃ f evs,
      DWalk e.prog e.mkEvent 0 s f evs ∧
      evs.length = 3 ∧
      evs.map Event.pc = shortPCs e.base a.preset ∧
      (evs.flatMap Event.accesses).filter (fun da => da.write == true) = [] ∧
      (evs.flatMap Event.accesses).filter (fun da => da.write == false) =
        [{ write := false, address := e.state.sp - 48#64, bytes := 8 },
         { write := false, address := e.state.sp - 40#64, bytes := 8 }] ∧
      calls e evs = [] ∧
      stackUse e evs ≤ 48 ∧
      f.mem = s.mem ∧ f.status = .Running ∧ f.pc = ret e ∧ f.sp = e.state.sp ∧
      (∀ k, 19 ≤ k → k ≤ 29 → f.readReg64 (argReg k) = e.state.readReg64 (argReg k)) ∧
      f.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) ∧
      f.readReg64 (argReg 0) = BitVec.ofNat 64 Status.BUFFER_TOO_SMALL := by
  have hk27 : chkBase a.preset + 31 < (presetWords a.preset).size := by
    cases a.preset <;> simp [chkBase, presetWords_size]
  have hk28 : chkBase a.preset + 32 < (presetWords a.preset).size := by
    cases a.preset <;> simp [chkBase, presetWords_size]
  have hk29 : chkBase a.preset + 33 < (presetWords a.preset).size := by
    cases a.preset <;> simp [chkBase, presetWords_size]
  have hne27 : chkBase a.preset + 31 ≠ 5 := by cases a.preset <;> simp [chkBase]
  have hne28 : chkBase a.preset + 32 ≠ 5 := by cases a.preset <;> simp [chkBase]
  have hne29 : chkBase a.preset + 33 ≠ 5 := by cases a.preset <;> simp [chkBase]
  have hf27 : e.prog.fetchMem s.mem s.pc = some sMov1 := by
    rw [hpc, fetch_at e a.preset c1Base s.mem himg hlod _ hk27,
      linkedArr_get_ne5 a.preset e.base c1Base _ hk27 hne27]
    exact dec_chk a.preset 31 (by omega)
  let s1 := e.prog.evalInst sMov1 s
  have hs1_st := step_movz e.prog s 0#5 (by decide) 1#16
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (4 * (chkBase a.preset + 32)) := by
    rw [hs1_st.1, hpc]; exact pc_step e.base (chkBase a.preset + 31)
  have hs1_mem : s1.mem = s.mem := hs1_st.2.1
  have hs1_run : s1.status = .Running := hs1_st.2.2.1.trans hrun
  have hs1_sp : s1.sp = e.state.sp - 48#64 := hs1_st.2.2.2.1.trans hsp
  have hs1_x0 : s1.readReg64 (.gpr 0#5) = 1#64 := hs1_st.2.2.2.2.2.1
  have hs1_cs : ∀ k, 19 ≤ k → k ≤ 28 → s1.readReg64 (argReg k) = e.state.readReg64 (argReg k) := by
    intro k hk1 hk2
    have hne : BitVec.ofNat 5 k ≠ 0#5 := by
      intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this; omega
    exact (hs1_st.2.2.2.2.2.2 (BitVec.ofNat 5 k) hne).trans (hcs k hk1 hk2)
  have hs1_x18 : s1.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) :=
    (hs1_st.2.2.2.2.2.2 18#5 (by decide)).trans hx18
  have hf28 : e.prog.fetchMem s1.mem s1.pc = some sLdpEpil := by
    rw [hs1_mem, hs1_pc, fetch_at e a.preset c1Base s.mem himg hlod _ hk28,
      linkedArr_get_ne5 a.preset e.base c1Base _ hk28 hne28]
    exact dec_chk a.preset 32 (by omega)
  let s2 := e.prog.evalInst sLdpEpil s1
  have hspAl : checkAddrSPAligned s1 (.PostIndex .sp 48#64) = true := by
    unfold checkAddrSPAligned AddrMode.baseReg checkRegSPAligned
    apply beq_iff_eq.mpr; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (15#64 : BitVec 64).toNat = 2 ^ 4 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, hs1_sp]; exact sp_sub48_aligned16 e.state.sp hsp16 hsp64
  have hs2_eq : s2 = (((s1.writeReg64 .sp e.state.sp).writeReg64 (.gpr 29#5)
      (e.state.readReg64 (argReg 29))).writeReg64 (.gpr 30#5)
      (e.state.readReg64 (argReg 30))).advancePC := by
    dsimp only [s2, Arm64.Program.evalInst, execInstWithSvc, sLdpEpil, execLdp, MemWidth.bytes]
    have hea : evalAddrMode s1 (.PostIndex .sp 48#64) = (e.state.sp - 48#64, some (.sp, e.state.sp)) := by
      simp [evalAddrMode, State.readReg64, hs1_sp, bv_sub48_add_48]
    rw [hea]; dsimp only
    have hr1 : s1.mem.canRead (e.state.sp - 48#64) 8 = true := hs1_mem ▸ hcanR48
    have hr2 : s1.mem.canRead (e.state.sp - 48#64 + 8#64) 8 = true := by
      rw [hs1_mem, bv_sub48_add_8]; exact hcanR40
    have hd1 : s1.mem.read64 (e.state.sp - 48#64) = e.state.readReg64 (argReg 29) := hs1_mem ▸ hread29
    have hd2 : s1.mem.read64 (e.state.sp - 48#64 + 8#64) = e.state.readReg64 (argReg 30) := by
      rw [hs1_mem, bv_sub48_add_8]; exact hread30
    simp only [hspAl, hr1, hr2, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      Arm64.Memory.readSized, hd1, hd2]; rfl
  have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (4 * (chkBase a.preset + 33)) := by
    rw [hs2_eq]; simp only [State.advancePC, State.writeReg64]
    rw [hs1_pc]; exact pc_step e.base (chkBase a.preset + 32)
  have hs2_mem : s2.mem = s.mem := by rw [hs2_eq]; exact hs1_mem
  have hs2_run : s2.status = .Running := by rw [hs2_eq]; exact hs1_run
  have hs2_sp : s2.sp = e.state.sp := by rw [hs2_eq]; rfl
  have hs2_x0 : s2.readReg64 (.gpr 0#5) = 1#64 := by
    rw [hs2_eq, readReg64_advancePC, writeReg64_readReg64_diff _ 30#5 0#5 _ (by decide),
      writeReg64_readReg64_diff _ 29#5 0#5 _ (by decide)]; exact hs1_x0
  have hs2_x29 : s2.readReg64 (argReg 29) = e.state.readReg64 (argReg 29) := by
    dsimp only [argReg]
    rw [hs2_eq, readReg64_advancePC, writeReg64_readReg64_diff _ 30#5 29#5 _ (by decide)]
    exact writeReg64_readReg64_same _ 29#5 (by decide) _
  have hs2_x30 : s2.readReg64 (argReg 30) = e.state.readReg64 (argReg 30) := by
    dsimp only [argReg]
    rw [hs2_eq, readReg64_advancePC]; exact writeReg64_readReg64_same _ 30#5 (by decide) _
  have hs2_cs : ∀ k, 19 ≤ k → k ≤ 28 → s2.readReg64 (argReg k) = e.state.readReg64 (argReg k) := by
    intro k hk1 hk2
    have h30 : BitVec.ofNat 5 k ≠ 30#5 := by
      intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this; omega
    have h29 : BitVec.ofNat 5 k ≠ 29#5 := by
      intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this; omega
    dsimp only [argReg]
    rw [hs2_eq, readReg64_advancePC, writeReg64_readReg64_diff _ 30#5 (BitVec.ofNat 5 k) _ h30,
      writeReg64_readReg64_diff _ 29#5 (BitVec.ofNat 5 k) _ h29]
    exact hs1_cs k hk1 hk2
  have hs2_x18 : s2.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) := by
    dsimp only [argReg]
    rw [hs2_eq, readReg64_advancePC, writeReg64_readReg64_diff _ 30#5 18#5 _ (by decide),
      writeReg64_readReg64_diff _ 29#5 18#5 _ (by decide)]; exact hs1_x18
  have hf29 : e.prog.fetchMem s2.mem s2.pc = some sRet := by
    rw [hs2_mem, hs2_pc, fetch_at e a.preset c1Base s.mem himg hlod _ hk29,
      linkedArr_get_ne5 a.preset e.base c1Base _ hk29 hne29]
    exact dec_chk a.preset 33 (by omega)
  let s3 := e.prog.evalInst sRet s2
  have hs3_eq : s3 = s2.setPC (s2.readReg64 (.gpr 30#5)) := rfl
  have hwalk : DWalk e.prog e.mkEvent 0 s s3 [e.mkEvent sMov1 s, e.mkEvent sLdpEpil s1, e.mkEvent sRet s2] :=
    dwalk_dual_step hrun hf27 rfl rfl rfl
    (dwalk_dual_step hs1_run hf28 rfl rfl rfl
    (DWalk.last hs2_run hf29 rfl (by rw [show (e.prog.evalInst sRet s2).status = s2.status from rfl]; exact hs2_run)))
  have hev0 : e.mkEvent sMov1 s = ⟨s.pc, e.state.sp - 48#64, [], none⟩ := by
    rw [hmk]; dsimp only [mkEvent, sMov1, dataAccesses]; rw [hsp]
  have hev1 : e.mkEvent sLdpEpil s1 = ⟨s1.pc, e.state.sp - 48#64,
      [⟨false, e.state.sp - 48#64, 8⟩, ⟨false, e.state.sp - 40#64, 8⟩], none⟩ := by
    rw [hmk]
    simp only [mkEvent, dataAccesses, evalAddrMode, State.readReg64,
      hs1_sp, bv_sub48_add_8, Bool.false_eq_true, ↓reduceIte]
  have hev2 : e.mkEvent sRet s2 = ⟨s2.pc, e.state.sp, [], none⟩ := by
    rw [hmk]; dsimp only [mkEvent, sRet, dataAccesses]; rw [hs2_sp]
  refine ⟨s3, _, hwalk, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [List.map_cons, List.map_nil, hmk, mkEvent, shortPCs, hpc, hs1_pc, hs2_pc]
  · simp [hev0, hev1, hev2]
  · simp [hev0, hev1, hev2]
  · simp [calls, hev0, hev1, hev2]
  · apply stackUse_le_of_all
    intro ev hev
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl
    · rw [hev0]; simp only [bv_sub_sub48_toNat]; omega
    · rw [hev1]; simp only [bv_sub_sub48_toNat]; omega
    · rw [hev2]; simp only [bv_sub_self_toNat]; omega
  · rw [hs3_eq]; exact hs2_mem
  · rw [hs3_eq]; exact hs2_run
  · rw [hs3_eq]; simpa [State.setPC, argReg, ret] using hs2_x30
  · rw [hs3_eq]; exact hs2_sp
  · intro k hk1 hk2
    have hle : k ≤ 28 ∨ k = 29 := by omega
    rcases hle with hk28 | rfl
    · rw [hs3_eq, readReg64_setPC]; exact hs2_cs k hk1 hk28
    · rw [hs3_eq, readReg64_setPC]; exact hs2_x29
  · rw [hs3_eq, readReg64_setPC]; exact hs2_x18
  · dsimp only [argReg]; rw [hs3_eq, readReg64_setPC, hs2_x0]; rfl

private theorem tail_ov_eval (e : Contract.Env) (_m : Lantern.Reference.Memory) (a : Args)
    (c1Base : BitVec 64)
    (himg : e.prog = Arm64.Program.ofWords e.base (linkedWords a.preset e.base c1Base))
    (hmk : e.mkEvent = mkEvent)
    (s : Arm64.State)
    (hlod : e.prog.CodeLoaded s.mem)
    (hrun : s.status = .Running)
    (hpc : s.pc = e.base + BitVec.ofNat 64 (4 * (chkBase a.preset + 28)))
    (hsp : s.sp = e.state.sp - 48#64)
    (hsp16 : e.state.sp.toNat % 16 = 0)
    (hsp64 : 64 ≤ e.state.sp.toNat)
    (hcanR48 : s.mem.canRead (e.state.sp - 48#64) 8 = true)
    (hcanR40 : s.mem.canRead (e.state.sp - 40#64) 8 = true)
    (hread29 : s.mem.read64 (e.state.sp - 48#64) = e.state.readReg64 (argReg 29))
    (hread30 : s.mem.read64 (e.state.sp - 40#64) = e.state.readReg64 (argReg 30))
    (hcs : ∀ k, 19 ≤ k → k ≤ 28 → s.readReg64 (argReg k) = e.state.readReg64 (argReg k))
    (hx18 : s.readReg64 (argReg 18) = e.state.readReg64 (argReg 18)) :
    ∃ f evs,
      DWalk e.prog e.mkEvent 0 s f evs ∧
      evs.length = 3 ∧
      evs.map Event.pc = overflowPCs e.base a.preset ∧
      (evs.flatMap Event.accesses).filter (fun da => da.write == true) = [] ∧
      (evs.flatMap Event.accesses).filter (fun da => da.write == false) =
        [{ write := false, address := e.state.sp - 48#64, bytes := 8 },
         { write := false, address := e.state.sp - 40#64, bytes := 8 }] ∧
      calls e evs = [] ∧
      stackUse e evs ≤ 48 ∧
      f.mem = s.mem ∧ f.status = .Running ∧ f.pc = ret e ∧ f.sp = e.state.sp ∧
      (∀ k, 19 ≤ k → k ≤ 29 → f.readReg64 (argReg k) = e.state.readReg64 (argReg k)) ∧
      f.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) ∧
      f.readReg64 (argReg 0) = BitVec.ofNat 64 Status.INVALID_OVERFLOW := by
  have hk27 : chkBase a.preset + 28 < (presetWords a.preset).size := by
    cases a.preset <;> simp [chkBase, presetWords_size]
  have hk28 : chkBase a.preset + 29 < (presetWords a.preset).size := by
    cases a.preset <;> simp [chkBase, presetWords_size]
  have hk29 : chkBase a.preset + 30 < (presetWords a.preset).size := by
    cases a.preset <;> simp [chkBase, presetWords_size]
  have hne27 : chkBase a.preset + 28 ≠ 5 := by cases a.preset <;> simp [chkBase]
  have hne28 : chkBase a.preset + 29 ≠ 5 := by cases a.preset <;> simp [chkBase]
  have hne29 : chkBase a.preset + 30 ≠ 5 := by cases a.preset <;> simp [chkBase]
  have hf27 : e.prog.fetchMem s.mem s.pc = some sMov4 := by
    rw [hpc, fetch_at e a.preset c1Base s.mem himg hlod _ hk27,
      linkedArr_get_ne5 a.preset e.base c1Base _ hk27 hne27]
    exact dec_chk a.preset 28 (by omega)
  let s1 := e.prog.evalInst sMov4 s
  have hs1_st := step_movz e.prog s 0#5 (by decide) 4#16
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (4 * (chkBase a.preset + 29)) := by
    rw [hs1_st.1, hpc]; exact pc_step e.base (chkBase a.preset + 28)
  have hs1_mem : s1.mem = s.mem := hs1_st.2.1
  have hs1_run : s1.status = .Running := hs1_st.2.2.1.trans hrun
  have hs1_sp : s1.sp = e.state.sp - 48#64 := hs1_st.2.2.2.1.trans hsp
  have hs1_x0 : s1.readReg64 (.gpr 0#5) = 4#64 := hs1_st.2.2.2.2.2.1
  have hs1_cs : ∀ k, 19 ≤ k → k ≤ 28 → s1.readReg64 (argReg k) = e.state.readReg64 (argReg k) := by
    intro k hk1 hk2
    have hne : BitVec.ofNat 5 k ≠ 0#5 := by
      intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this; omega
    exact (hs1_st.2.2.2.2.2.2 (BitVec.ofNat 5 k) hne).trans (hcs k hk1 hk2)
  have hs1_x18 : s1.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) :=
    (hs1_st.2.2.2.2.2.2 18#5 (by decide)).trans hx18
  have hf28 : e.prog.fetchMem s1.mem s1.pc = some sLdpEpil := by
    rw [hs1_mem, hs1_pc, fetch_at e a.preset c1Base s.mem himg hlod _ hk28,
      linkedArr_get_ne5 a.preset e.base c1Base _ hk28 hne28]
    exact dec_chk a.preset 29 (by omega)
  let s2 := e.prog.evalInst sLdpEpil s1
  have hspAl : checkAddrSPAligned s1 (.PostIndex .sp 48#64) = true := by
    unfold checkAddrSPAligned AddrMode.baseReg checkRegSPAligned
    apply beq_iff_eq.mpr; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (15#64 : BitVec 64).toNat = 2 ^ 4 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, hs1_sp]; exact sp_sub48_aligned16 e.state.sp hsp16 hsp64
  have hs2_eq : s2 = (((s1.writeReg64 .sp e.state.sp).writeReg64 (.gpr 29#5)
      (e.state.readReg64 (argReg 29))).writeReg64 (.gpr 30#5)
      (e.state.readReg64 (argReg 30))).advancePC := by
    dsimp only [s2, Arm64.Program.evalInst, execInstWithSvc, sLdpEpil, execLdp, MemWidth.bytes]
    have hea : evalAddrMode s1 (.PostIndex .sp 48#64) = (e.state.sp - 48#64, some (.sp, e.state.sp)) := by
      simp [evalAddrMode, State.readReg64, hs1_sp, bv_sub48_add_48]
    rw [hea]; dsimp only
    have hr1 : s1.mem.canRead (e.state.sp - 48#64) 8 = true := hs1_mem ▸ hcanR48
    have hr2 : s1.mem.canRead (e.state.sp - 48#64 + 8#64) 8 = true := by
      rw [hs1_mem, bv_sub48_add_8]; exact hcanR40
    have hd1 : s1.mem.read64 (e.state.sp - 48#64) = e.state.readReg64 (argReg 29) := hs1_mem ▸ hread29
    have hd2 : s1.mem.read64 (e.state.sp - 48#64 + 8#64) = e.state.readReg64 (argReg 30) := by
      rw [hs1_mem, bv_sub48_add_8]; exact hread30
    simp only [hspAl, hr1, hr2, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      Arm64.Memory.readSized, hd1, hd2]; rfl
  have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (4 * (chkBase a.preset + 30)) := by
    rw [hs2_eq]; simp only [State.advancePC, State.writeReg64]
    rw [hs1_pc]; exact pc_step e.base (chkBase a.preset + 29)
  have hs2_mem : s2.mem = s.mem := by rw [hs2_eq]; exact hs1_mem
  have hs2_run : s2.status = .Running := by rw [hs2_eq]; exact hs1_run
  have hs2_sp : s2.sp = e.state.sp := by rw [hs2_eq]; rfl
  have hs2_x0 : s2.readReg64 (.gpr 0#5) = 4#64 := by
    rw [hs2_eq, readReg64_advancePC, writeReg64_readReg64_diff _ 30#5 0#5 _ (by decide),
      writeReg64_readReg64_diff _ 29#5 0#5 _ (by decide)]; exact hs1_x0
  have hs2_x29 : s2.readReg64 (argReg 29) = e.state.readReg64 (argReg 29) := by
    dsimp only [argReg]
    rw [hs2_eq, readReg64_advancePC, writeReg64_readReg64_diff _ 30#5 29#5 _ (by decide)]
    exact writeReg64_readReg64_same _ 29#5 (by decide) _
  have hs2_x30 : s2.readReg64 (argReg 30) = e.state.readReg64 (argReg 30) := by
    dsimp only [argReg]
    rw [hs2_eq, readReg64_advancePC]; exact writeReg64_readReg64_same _ 30#5 (by decide) _
  have hs2_cs : ∀ k, 19 ≤ k → k ≤ 28 → s2.readReg64 (argReg k) = e.state.readReg64 (argReg k) := by
    intro k hk1 hk2
    have h30 : BitVec.ofNat 5 k ≠ 30#5 := by
      intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this; omega
    have h29 : BitVec.ofNat 5 k ≠ 29#5 := by
      intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this; omega
    dsimp only [argReg]
    rw [hs2_eq, readReg64_advancePC, writeReg64_readReg64_diff _ 30#5 (BitVec.ofNat 5 k) _ h30,
      writeReg64_readReg64_diff _ 29#5 (BitVec.ofNat 5 k) _ h29]
    exact hs1_cs k hk1 hk2
  have hs2_x18 : s2.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) := by
    dsimp only [argReg]
    rw [hs2_eq, readReg64_advancePC, writeReg64_readReg64_diff _ 30#5 18#5 _ (by decide),
      writeReg64_readReg64_diff _ 29#5 18#5 _ (by decide)]; exact hs1_x18
  have hf29 : e.prog.fetchMem s2.mem s2.pc = some sRet := by
    rw [hs2_mem, hs2_pc, fetch_at e a.preset c1Base s.mem himg hlod _ hk29,
      linkedArr_get_ne5 a.preset e.base c1Base _ hk29 hne29]
    exact dec_chk a.preset 30 (by omega)
  let s3 := e.prog.evalInst sRet s2
  have hs3_eq : s3 = s2.setPC (s2.readReg64 (.gpr 30#5)) := rfl
  have hwalk : DWalk e.prog e.mkEvent 0 s s3 [e.mkEvent sMov4 s, e.mkEvent sLdpEpil s1, e.mkEvent sRet s2] :=
    dwalk_dual_step hrun hf27 rfl rfl rfl
    (dwalk_dual_step hs1_run hf28 rfl rfl rfl
    (DWalk.last hs2_run hf29 rfl (by rw [show (e.prog.evalInst sRet s2).status = s2.status from rfl]; exact hs2_run)))
  have hev0 : e.mkEvent sMov4 s = ⟨s.pc, e.state.sp - 48#64, [], none⟩ := by
    rw [hmk]; dsimp only [mkEvent, sMov4, dataAccesses]; rw [hsp]
  have hev1 : e.mkEvent sLdpEpil s1 = ⟨s1.pc, e.state.sp - 48#64,
      [⟨false, e.state.sp - 48#64, 8⟩, ⟨false, e.state.sp - 40#64, 8⟩], none⟩ := by
    rw [hmk]
    simp only [mkEvent, dataAccesses, evalAddrMode, State.readReg64,
      hs1_sp, bv_sub48_add_8, Bool.false_eq_true, ↓reduceIte]
  have hev2 : e.mkEvent sRet s2 = ⟨s2.pc, e.state.sp, [], none⟩ := by
    rw [hmk]; dsimp only [mkEvent, sRet, dataAccesses]; rw [hs2_sp]
  refine ⟨s3, _, hwalk, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [List.map_cons, List.map_nil, hmk, mkEvent, overflowPCs, hpc, hs1_pc, hs2_pc]
  · simp [hev0, hev1, hev2]
  · simp [hev0, hev1, hev2]
  · simp [calls, hev0, hev1, hev2]
  · apply stackUse_le_of_all
    intro ev hev
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl
    · rw [hev0]; simp only [bv_sub_sub48_toNat]; omega
    · rw [hev1]; simp only [bv_sub_sub48_toNat]; omega
    · rw [hev2]; simp only [bv_sub_self_toNat]; omega
  · rw [hs3_eq]; exact hs2_mem
  · rw [hs3_eq]; exact hs2_run
  · rw [hs3_eq]; simpa [State.setPC, argReg, ret] using hs2_x30
  · rw [hs3_eq]; exact hs2_sp
  · intro k hk1 hk2
    have hle : k ≤ 28 ∨ k = 29 := by omega
    rcases hle with hk28 | rfl
    · rw [hs3_eq, readReg64_setPC]; exact hs2_cs k hk1 hk28
    · rw [hs3_eq, readReg64_setPC]; exact hs2_x29
  · rw [hs3_eq, readReg64_setPC]; exact hs2_x18
  · dsimp only [argReg]; rw [hs3_eq, readReg64_setPC, hs2_x0]; rfl

private theorem tail_ok_eval (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (c1Base : BitVec 64)
    (himg : e.prog = Arm64.Program.ofWords e.base (linkedWords a.preset e.base c1Base))
    (hmk : e.mkEvent = mkEvent)
    (hstackApart : ∀ p, spec.writable m a p → ¬Contract.stack e p)
    (hfit_out : Fits a.out 8)
    (hstkBytes : e.stackBytes = 64)
    (hnoOv : sumActiveBalances m a < 2 ^ 64)
    (s : Arm64.State)
    (hlod : e.prog.CodeLoaded s.mem)
    (hrun : s.status = .Running)
    (hpc : s.pc = e.base + BitVec.ofNat 64 (4 * (chkBase a.preset + 19)))
    (hsp : s.sp = e.state.sp - 48#64)
    (hsp16 : e.state.sp.toNat % 16 = 0)
    (hsp64 : 64 ≤ e.state.sp.toNat)
    (hx7 : s.readReg64 (.gpr 7#5) = BitVec.ofNat 64 (sumActiveBalances m a))
    (hcanR_sp32 : s.mem.canRead (e.state.sp - 32#64) 8 = true)
    (hread_out : s.mem.read64 (e.state.sp - 32#64) = addr a.out)
    (hcanW_out : s.mem.canWrite (addr a.out) 8 = true)
    (hcanR48 : s.mem.canRead (e.state.sp - 48#64) 8 = true)
    (hcanR40 : s.mem.canRead (e.state.sp - 40#64) 8 = true)
    (hread29 : s.mem.read64 (e.state.sp - 48#64) = e.state.readReg64 (argReg 29))
    (hread30 : s.mem.read64 (e.state.sp - 40#64) = e.state.readReg64 (argReg 30))
    (hcs : ∀ k, 19 ≤ k → k ≤ 28 → s.readReg64 (argReg k) = e.state.readReg64 (argReg k))
    (hx18 : s.readReg64 (argReg 18) = e.state.readReg64 (argReg 18)) :
    ∃ f evs,
      DWalk e.prog e.mkEvent 0 s f evs ∧
      evs.length = 9 ∧
      evs.map Event.pc = okPCs e.base a.preset ∧
      (evs.flatMap Event.accesses).filter (fun da => da.write == true) = [⟨true, addr a.out, 8⟩] ∧
      (evs.flatMap Event.accesses).filter (fun da => da.write == false) =
        [{ write := false, address := e.state.sp - 32#64, bytes := 8 },
         { write := false, address := e.state.sp - 48#64, bytes := 8 },
         { write := false, address := e.state.sp - 40#64, bytes := 8 }] ∧
      calls e evs = [] ∧
      stackUse e evs ≤ 48 ∧
      f.mem = s.mem.write64 (addr a.out) (BitVec.ofNat 64 (expectedTotalActiveBalance m a)) ∧
      f.status = .Running ∧ f.pc = ret e ∧ f.sp = e.state.sp ∧
      (∀ k, 19 ≤ k → k ≤ 29 → f.readReg64 (argReg k) = e.state.readReg64 (argReg k)) ∧
      f.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) ∧
      f.readReg64 (argReg 0) = 0#64 := by
  have hk_lt : ∀ j, 19 ≤ j → j ≤ 27 → chkBase a.preset + j < (presetWords a.preset).size := by
    intro j hj1 hj2; cases a.preset <;> simp [chkBase, presetWords_size] <;> omega
  have hne_5 : ∀ j, 19 ≤ j → j ≤ 27 → chkBase a.preset + j ≠ 5 := by
    intro j hj1 hj2; cases a.preset <;> simp [chkBase] <;> omega
  have hstackIn8 : ∀ k : Nat, 8 ≤ k → k ≤ 64 → ∀ j < 8,
      Contract.stack e (e.state.sp - BitVec.ofNat 64 k + BitVec.ofNat 64 j) := by
    intro k hk1 hk2 j hj; unfold Contract.stack; rw [hstkBytes]
    have h := bv_sub_off_add_lt e.state.sp k j ⟨hk1, hk2⟩ hj hsp64; exact ⟨h.1, by omega⟩
  have within_of_add : ∀ {k : Nat}, k < 8 → Within a.out 8 (addr a.out + BitVec.ofNat 64 k) := by
    intro k hk; unfold Within; rw [addr_add_nat a.out k (by unfold Fits at hfit_out; omega)]
    unfold addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit_out; omega)]; omega
  -- +18: movz x8, #0xca00
  have hf18 : e.prog.fetchMem s.mem s.pc = some sMovzEbi := by
    rw [hpc, fetch_at e a.preset c1Base s.mem himg hlod _ (hk_lt 19 (by omega) (by omega)),
      linkedArr_get_ne5 a.preset e.base c1Base _ (hk_lt 19 (by omega) (by omega)) (hne_5 19 (by omega) (by omega))]
    exact dec_chk a.preset 19 (by omega)
  let s1 := e.prog.evalInst sMovzEbi s
  have hs1_st := step_movz e.prog s 8#5 (by decide) 0xca00#16
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (4 * (chkBase a.preset + 20)) := by
    rw [hs1_st.1, hpc]; exact pc_step e.base (chkBase a.preset + 19)
  have hs1_mem : s1.mem = s.mem := hs1_st.2.1
  have hs1_run : s1.status = .Running := hs1_st.2.2.1.trans hrun
  have hs1_sp : s1.sp = e.state.sp - 48#64 := hs1_st.2.2.2.1.trans hsp
  have hs1_x7 : s1.readReg64 (.gpr 7#5) = BitVec.ofNat 64 (sumActiveBalances m a) :=
    (hs1_st.2.2.2.2.2.2 7#5 (by decide)).trans hx7
  -- +19: movk x8, #0x3b9a, lsl #16
  have hf19 : e.prog.fetchMem s1.mem s1.pc = some sMovkEbi := by
    rw [hs1_mem, hs1_pc, fetch_at e a.preset c1Base s.mem himg hlod _ (hk_lt 20 (by omega) (by omega)),
      linkedArr_get_ne5 a.preset e.base c1Base _ (hk_lt 20 (by omega) (by omega)) (hne_5 20 (by omega) (by omega))]
    exact dec_chk a.preset 20 (by omega)
  let s2 := e.prog.evalInst sMovkEbi s1
  have hs2_st := step_movk16 e.prog s1 8#5 (by decide) 0x3b9a#16
  have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (4 * (chkBase a.preset + 21)) := by
    rw [hs2_st.1, hs1_pc]; exact pc_step e.base (chkBase a.preset + 20)
  have hs2_mem : s2.mem = s.mem := hs2_st.2.1.trans hs1_mem
  have hs2_run : s2.status = .Running := hs2_st.2.2.1.trans hs1_run
  have hs2_sp : s2.sp = e.state.sp - 48#64 := hs2_st.2.2.2.1.trans hs1_sp
  have hs2_x8 : s2.readReg64 (.gpr 8#5) = BitVec.ofNat 64 effectiveBalanceIncrement := by
    rw [hs2_st.2.2.2.2.2.1, hs1_st.2.2.2.2.2.1]; rfl
  have hs2_x7 : s2.readReg64 (.gpr 7#5) = BitVec.ofNat 64 (sumActiveBalances m a) :=
    (hs2_st.2.2.2.2.2.2 7#5 (by decide)).trans hs1_x7
  -- +20: subs xzr, x7, x8
  have hf20 : e.prog.fetchMem s2.mem s2.pc = some sCmpEbi := by
    rw [hs2_mem, hs2_pc, fetch_at e a.preset c1Base s.mem himg hlod _ (hk_lt 21 (by omega) (by omega)),
      linkedArr_get_ne5 a.preset e.base c1Base _ (hk_lt 21 (by omega) (by omega)) (hne_5 21 (by omega) (by omega))]
    exact dec_chk a.preset 21 (by omega)
  let s3 := e.prog.evalInst sCmpEbi s2
  have hs3_st := step_subs_xzr e.prog s2 7#5 8#5
  have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (4 * (chkBase a.preset + 22)) := by
    rw [hs3_st.1, hs2_pc]; exact pc_step e.base (chkBase a.preset + 21)
  have hs3_mem : s3.mem = s.mem := hs3_st.2.1.trans hs2_mem
  have hs3_run : s3.status = .Running := hs3_st.2.2.1.trans hs2_run
  have hs3_sp : s3.sp = e.state.sp - 48#64 := hs3_st.2.2.2.1.trans hs2_sp
  have hs3_x7 : s3.readReg64 (.gpr 7#5) = BitVec.ofNat 64 (sumActiveBalances m a) :=
    (hs3_st.2.2.2.2.2 7#5).trans hs2_x7
  -- +21: csel x7, x7, x8, hi
  have hf21 : e.prog.fetchMem s3.mem s3.pc = some sCselEbi := by
    rw [hs3_mem, hs3_pc, fetch_at e a.preset c1Base s.mem himg hlod _ (hk_lt 22 (by omega) (by omega)),
      linkedArr_get_ne5 a.preset e.base c1Base _ (hk_lt 22 (by omega) (by omega)) (hne_5 22 (by omega) (by omega))]
    exact dec_chk a.preset 22 (by omega)
  let s4 := e.prog.evalInst sCselEbi s3
  have hs4_st := step_csel_hi e.prog s3 7#5 7#5 8#5 (by decide)
  have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (4 * (chkBase a.preset + 23)) := by
    rw [hs4_st.1, hs3_pc]; exact pc_step e.base (chkBase a.preset + 22)
  have hs4_mem : s4.mem = s.mem := hs4_st.2.1.trans hs3_mem
  have hs4_run : s4.status = .Running := hs4_st.2.2.1.trans hs3_run
  have hs4_sp : s4.sp = e.state.sp - 48#64 := hs4_st.2.2.2.1.trans hs3_sp
  have hs4_x7 : s4.readReg64 (.gpr 7#5) = BitVec.ofNat 64 (expectedTotalActiveBalance m a) := by
    have hs3_x8 : s3.readReg64 (.gpr 8#5) = BitVec.ofNat 64 effectiveBalanceIncrement :=
      (hs3_st.2.2.2.2.2 8#5).trans hs2_x8
    rw [hs4_st.2.2.2.2.1, hs3_st.2.2.2.2.1, hs2_x7, hs2_x8, hs3_x7, hs3_x8, cmp_hi_flag]
    have hebi_lt : effectiveBalanceIncrement < 2 ^ 64 := by decide
    have h7t : (BitVec.ofNat 64 (sumActiveBalances m a)).toNat = sumActiveBalances m a := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnoOv]
    have h8t : (BitVec.ofNat 64 effectiveBalanceIncrement).toNat = effectiveBalanceIncrement := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hebi_lt]
    rw [h7t, h8t]; unfold expectedTotalActiveBalance
    by_cases hgt : effectiveBalanceIncrement < sumActiveBalances m a
    · simp only [hgt, decide_true, ↓reduceIte]; rw [Nat.max_eq_right (by omega)]
    · simp only [hgt, decide_false, Bool.false_eq_true, ↓reduceIte]; rw [Nat.max_eq_left (by omega)]
  -- +22: ldr x2, [sp, #0x10]
  have hf22 : e.prog.fetchMem s4.mem s4.pc = some sLdrOut := by
    rw [hs4_mem, hs4_pc, fetch_at e a.preset c1Base s.mem himg hlod _ (hk_lt 23 (by omega) (by omega)),
      linkedArr_get_ne5 a.preset e.base c1Base _ (hk_lt 23 (by omega) (by omega)) (hne_5 23 (by omega) (by omega))]
    exact dec_chk a.preset 23 (by omega)
  let s5 := e.prog.evalInst sLdrOut s4
  have hspAl22 : checkAddrSPAligned s4 (.Offset .sp 16#64) = true := by
    unfold checkAddrSPAligned AddrMode.baseReg checkRegSPAligned
    apply beq_iff_eq.mpr; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (15#64 : BitVec 64).toNat = 2 ^ 4 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, hs4_sp]; exact sp_sub48_aligned16 e.state.sp hsp16 hsp64
  have hs5_eq : s5 = (s4.writeReg64 (.gpr 2#5) (addr a.out)).advancePC := by
    dsimp only [s5, Arm64.Program.evalInst, execInstWithSvc, sLdrOut, execLdr, MemWidth.bytes]
    have hea : evalAddrMode s4 (.Offset .sp 16#64) = (e.state.sp - 32#64, none) := by
      simp [evalAddrMode, State.readReg64, hs4_sp, bv_sub48_add_16]
    rw [hea, hs4_mem]
    simp only [hspAl22, hcanR_sp32, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      Arm64.Memory.readSized, hread_out, Arm64.State.writeReg]
  have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 (4 * (chkBase a.preset + 24)) := by
    rw [hs5_eq]; simp only [State.advancePC, State.writeReg64, hs4_pc]; exact pc_step e.base (chkBase a.preset + 23)
  have hs5_mem : s5.mem = s.mem := by rw [hs5_eq]; exact hs4_mem
  have hs5_run : s5.status = .Running := by rw [hs5_eq]; exact hs4_run
  have hs5_sp : s5.sp = e.state.sp - 48#64 := by rw [hs5_eq]; exact hs4_sp
  have hs5_x2 : s5.readReg64 (.gpr 2#5) = addr a.out := by
    rw [hs5_eq, readReg64_advancePC]; exact writeReg64_readReg64_same _ 2#5 (by decide) _
  have hs5_x7 : s5.readReg64 (.gpr 7#5) = BitVec.ofNat 64 (expectedTotalActiveBalance m a) := by
    rw [hs5_eq, readReg64_advancePC, writeReg64_readReg64_diff _ 2#5 7#5 _ (by decide)]; exact hs4_x7
  -- +23: str x7, [x2]
  have hf23 : e.prog.fetchMem s5.mem s5.pc = some sStrOut := by
    rw [hs5_mem, hs5_pc, fetch_at e a.preset c1Base s.mem himg hlod _ (hk_lt 24 (by omega) (by omega)),
      linkedArr_get_ne5 a.preset e.base c1Base _ (hk_lt 24 (by omega) (by omega)) (hne_5 24 (by omega) (by omega))]
    exact dec_chk a.preset 24 (by omega)
  let s6 := e.prog.evalInst sStrOut s5
  have hs6_st := step_str_off e.prog s5 7#5 2#5 0#64 (addr a.out)
    (by rw [hs5_x2, BitVec.add_zero]) (hs5_mem ▸ hcanW_out)
  have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 (4 * (chkBase a.preset + 25)) := by
    rw [hs6_st.1, hs5_pc]; exact pc_step e.base (chkBase a.preset + 24)
  have hs6_mem : s6.mem = s.mem.write64 (addr a.out) (BitVec.ofNat 64 (expectedTotalActiveBalance m a)) := by
    rw [hs6_st.2.1, hs5_mem, hs5_x7]
  have hs6_run : s6.status = .Running := hs6_st.2.2.1.trans hs5_run
  have hs6_sp : s6.sp = e.state.sp - 48#64 := hs6_st.2.2.2.1.trans hs5_sp
  have hload6 : e.prog.CodeLoaded s6.mem := by
    rw [hs6_mem]; exact codeLoaded_write64_of_canWrite e.prog s.mem (addr a.out) _ hlod hcanW_out
  -- +24: movz x0, #0
  have hf24 : e.prog.fetchMem s6.mem s6.pc = some sMov0 := by
    rw [hs6_pc, fetch_at e a.preset c1Base s6.mem himg hload6 _ (hk_lt 25 (by omega) (by omega)),
      linkedArr_get_ne5 a.preset e.base c1Base _ (hk_lt 25 (by omega) (by omega)) (hne_5 25 (by omega) (by omega))]
    exact dec_chk a.preset 25 (by omega)
  let s7 := e.prog.evalInst sMov0 s6
  have hs7_st := step_movz e.prog s6 0#5 (by decide) 0#16
  have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 (4 * (chkBase a.preset + 26)) := by
    rw [hs7_st.1, hs6_pc]; exact pc_step e.base (chkBase a.preset + 25)
  have hs7_mem : s7.mem = s6.mem := hs7_st.2.1
  have hs7_run : s7.status = .Running := hs7_st.2.2.1.trans hs6_run
  have hs7_sp : s7.sp = e.state.sp - 48#64 := hs7_st.2.2.2.1.trans hs6_sp
  have hs7_x0 : s7.readReg64 (.gpr 0#5) = 0#64 := hs7_st.2.2.2.2.2.1
  have hcs_reg : ∀ k : BitVec 5, k ≠ 2#5 → k ≠ 7#5 → k ≠ 8#5 → k ≠ 0#5 →
      s7.readReg64 (.gpr k) = s.readReg64 (.gpr k) := by
    intro k hk2 hk7 hk8 hk0
    have ha := hs7_st.2.2.2.2.2.2 k hk0
    have hb := hs6_st.2.2.2.2.2 k
    have hc : s5.readReg64 (.gpr k) = s4.readReg64 (.gpr k) := by
      rw [hs5_eq, readReg64_advancePC, writeReg64_readReg64_diff _ 2#5 k _ hk2]
    have hd := hs4_st.2.2.2.2.2 k hk7
    have he := hs3_st.2.2.2.2.2 k
    have hf := hs2_st.2.2.2.2.2.2 k hk8
    have hg := hs1_st.2.2.2.2.2.2 k hk8
    exact ha.trans (hb.trans (hc.trans (hd.trans (he.trans (hf.trans hg)))))
  have hs7_cs : ∀ k, 19 ≤ k → k ≤ 28 → s7.readReg64 (argReg k) = e.state.readReg64 (argReg k) := by
    intro k hk1 hk2
    have hne : ∀ n, n < 19 → BitVec.ofNat 5 k ≠ BitVec.ofNat 5 n := fun n hn heq => by
      have := congrArg BitVec.toNat heq; simp [BitVec.toNat_ofNat] at this; omega
    exact (hcs_reg (BitVec.ofNat 5 k) (hne 2 (by omega)) (hne 7 (by omega)) (hne 8 (by omega)) (hne 0 (by omega))).trans (hcs k hk1 hk2)
  have hs7_x18 : s7.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) :=
    (hcs_reg 18#5 (by decide) (by decide) (by decide) (by decide)).trans hx18
  -- +25: ldp x29, x30, [sp], #0x30
  have hf25 : e.prog.fetchMem s7.mem s7.pc = some sLdpEpil := by
    rw [hs7_mem, hs7_pc, fetch_at e a.preset c1Base s6.mem himg hload6 _ (hk_lt 26 (by omega) (by omega)),
      linkedArr_get_ne5 a.preset e.base c1Base _ (hk_lt 26 (by omega) (by omega)) (hne_5 26 (by omega) (by omega))]
    exact dec_chk a.preset 26 (by omega)
  let s8 := e.prog.evalInst sLdpEpil s7
  have hspAl25 : checkAddrSPAligned s7 (.PostIndex .sp 48#64) = true := by
    unfold checkAddrSPAligned AddrMode.baseReg checkRegSPAligned
    apply beq_iff_eq.mpr; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (15#64 : BitVec 64).toNat = 2 ^ 4 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, hs7_sp]; exact sp_sub48_aligned16 e.state.sp hsp16 hsp64
  have hmem7_cr48 : s7.mem.canRead (e.state.sp - 48#64) 8 = true := by
    rw [hs7_mem, hs6_mem]
    exact canRead_of_perm_mono (fun p => perm_write64 _ _ p _) (fun p hp => isLazyFree_write64_false _ _ p _ hp) _ _ hcanR48
  have hmem7_cr40 : s7.mem.canRead (e.state.sp - 40#64) 8 = true := by
    rw [hs7_mem, hs6_mem]
    exact canRead_of_perm_mono (fun p => perm_write64 _ _ p _) (fun p hp => isLazyFree_write64_false _ _ p _ hp) _ _ hcanR40
  have hmem7_r29 : s7.mem.read64 (e.state.sp - 48#64) = e.state.readReg64 (argReg 29) := by
    rw [← hread29, hs7_mem, hs6_mem]
    apply read64_eq_of_read8_agree; intro j hj
    apply read8_write64_ne_of_forall; intro k hk heq
    have hstk := hstackIn8 48 (by omega) (by omega) j hj
    rw [heq] at hstk; exact hstackApart _ (within_of_add hk) hstk
  have hmem7_r30 : s7.mem.read64 (e.state.sp - 40#64) = e.state.readReg64 (argReg 30) := by
    rw [← hread30, hs7_mem, hs6_mem]
    apply read64_eq_of_read8_agree; intro j hj
    apply read8_write64_ne_of_forall; intro k hk heq
    have hstk := hstackIn8 40 (by omega) (by omega) j hj
    rw [heq] at hstk; exact hstackApart _ (within_of_add hk) hstk
  have hs8_eq : s8 = (((s7.writeReg64 .sp e.state.sp).writeReg64 (.gpr 29#5)
      (e.state.readReg64 (argReg 29))).writeReg64 (.gpr 30#5)
      (e.state.readReg64 (argReg 30))).advancePC := by
    dsimp only [s8, Arm64.Program.evalInst, execInstWithSvc, sLdpEpil, execLdp, MemWidth.bytes]
    have hea : evalAddrMode s7 (.PostIndex .sp 48#64) = (e.state.sp - 48#64, some (.sp, e.state.sp)) := by
      simp [evalAddrMode, State.readReg64, hs7_sp, bv_sub48_add_48]
    rw [hea]; dsimp only
    have hr2 : s7.mem.canRead (e.state.sp - 48#64 + 8#64) 8 = true := by
      rw [bv_sub48_add_8]; exact hmem7_cr40
    have hd2 : s7.mem.read64 (e.state.sp - 48#64 + 8#64) = e.state.readReg64 (argReg 30) := by
      rw [bv_sub48_add_8]; exact hmem7_r30
    simp only [hspAl25, hmem7_cr48, hr2, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      Arm64.Memory.readSized, hmem7_r29, hd2]; rfl
  have hs8_pc : s8.pc = e.base + BitVec.ofNat 64 (4 * (chkBase a.preset + 27)) := by
    rw [hs8_eq]; simp only [State.advancePC, State.writeReg64]
    rw [hs7_pc]; exact pc_step e.base (chkBase a.preset + 26)
  have hs8_mem : s8.mem = s7.mem := by rw [hs8_eq]; rfl
  have hs8_run : s8.status = .Running := by rw [hs8_eq]; exact hs7_run
  have hs8_sp : s8.sp = e.state.sp := by rw [hs8_eq]; rfl
  have hs8_x0 : s8.readReg64 (.gpr 0#5) = 0#64 := by
    rw [hs8_eq, readReg64_advancePC, writeReg64_readReg64_diff _ 30#5 0#5 _ (by decide),
      writeReg64_readReg64_diff _ 29#5 0#5 _ (by decide)]; exact hs7_x0
  have hs8_x29 : s8.readReg64 (argReg 29) = e.state.readReg64 (argReg 29) := by
    dsimp only [argReg]
    rw [hs8_eq, readReg64_advancePC, writeReg64_readReg64_diff _ 30#5 29#5 _ (by decide)]
    exact writeReg64_readReg64_same _ 29#5 (by decide) _
  have hs8_x30 : s8.readReg64 (argReg 30) = e.state.readReg64 (argReg 30) := by
    dsimp only [argReg]
    rw [hs8_eq, readReg64_advancePC]; exact writeReg64_readReg64_same _ 30#5 (by decide) _
  have hs8_cs : ∀ k, 19 ≤ k → k ≤ 28 → s8.readReg64 (argReg k) = e.state.readReg64 (argReg k) := by
    intro k hk1 hk2
    have h30 : BitVec.ofNat 5 k ≠ 30#5 := by
      intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this; omega
    have h29 : BitVec.ofNat 5 k ≠ 29#5 := by
      intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this; omega
    dsimp only [argReg]
    rw [hs8_eq, readReg64_advancePC, writeReg64_readReg64_diff _ 30#5 (BitVec.ofNat 5 k) _ h30,
      writeReg64_readReg64_diff _ 29#5 (BitVec.ofNat 5 k) _ h29]
    exact hs7_cs k hk1 hk2
  have hs8_x18 : s8.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) := by
    dsimp only [argReg]
    rw [hs8_eq, readReg64_advancePC, writeReg64_readReg64_diff _ 30#5 18#5 _ (by decide),
      writeReg64_readReg64_diff _ 29#5 18#5 _ (by decide)]; exact hs7_x18
  have hf26 : e.prog.fetchMem s8.mem s8.pc = some sRet := by
    rw [hs8_mem, hs7_mem, hs8_pc, fetch_at e a.preset c1Base s6.mem himg hload6 _ (hk_lt 27 (by omega) (by omega)),
      linkedArr_get_ne5 a.preset e.base c1Base _ (hk_lt 27 (by omega) (by omega)) (hne_5 27 (by omega) (by omega))]
    exact dec_chk a.preset 27 (by omega)
  let s9 := e.prog.evalInst sRet s8
  have hs9_eq : s9 = s8.setPC (s8.readReg64 (.gpr 30#5)) := rfl
  have hwalk : DWalk e.prog e.mkEvent 0 s s9
      [e.mkEvent sMovzEbi s, e.mkEvent sMovkEbi s1, e.mkEvent sCmpEbi s2, e.mkEvent sCselEbi s3,
       e.mkEvent sLdrOut s4, e.mkEvent sStrOut s5, e.mkEvent sMov0 s6, e.mkEvent sLdpEpil s7,
       e.mkEvent sRet s8] :=
    dwalk_dual_step hrun hf18 rfl rfl rfl
    (dwalk_dual_step hs1_run hf19 rfl rfl rfl
    (dwalk_dual_step hs2_run hf20 rfl rfl rfl
    (dwalk_dual_step hs3_run hf21 rfl rfl rfl
    (dwalk_dual_step hs4_run hf22 rfl rfl rfl
    (dwalk_dual_step hs5_run hf23 rfl rfl rfl
    (dwalk_dual_step hs6_run hf24 rfl rfl rfl
    (dwalk_dual_step hs7_run hf25 rfl rfl rfl
    (DWalk.last hs8_run hf26 rfl (by rw [show (e.prog.evalInst sRet s8).status = s8.status from rfl]; exact hs8_run)))))))))
  have hev0 : e.mkEvent sMovzEbi s  = ⟨s.pc,  e.state.sp - 48#64, [], none⟩ := by rw [hmk]; dsimp only [mkEvent, sMovzEbi, dataAccesses]; rw [hsp]
  have hev1 : e.mkEvent sMovkEbi s1 = ⟨s1.pc, e.state.sp - 48#64, [], none⟩ := by rw [hmk]; dsimp only [mkEvent, sMovkEbi, dataAccesses]; rw [hs1_sp]
  have hev2 : e.mkEvent sCmpEbi  s2 = ⟨s2.pc, e.state.sp - 48#64, [], none⟩ := by rw [hmk]; dsimp only [mkEvent, sCmpEbi, dataAccesses]; rw [hs2_sp]
  have hev3 : e.mkEvent sCselEbi s3 = ⟨s3.pc, e.state.sp - 48#64, [], none⟩ := by rw [hmk]; dsimp only [mkEvent, sCselEbi, dataAccesses]; rw [hs3_sp]
  have hev4 : e.mkEvent sLdrOut s4 = ⟨s4.pc, e.state.sp - 48#64,
      [⟨false, e.state.sp - 32#64, 8⟩], none⟩ := by
    rw [hmk]; dsimp only [mkEvent, sLdrOut, dataAccesses, evalAddrMode, State.readReg64, MemWidth.bytes]
    rw [hs4_sp, bv_sub48_add_16]
  have hev5 : e.mkEvent sStrOut s5 = ⟨s5.pc, e.state.sp - 48#64,
      [⟨true, addr a.out, 8⟩], none⟩ := by
    rw [hmk]; dsimp only [mkEvent, sStrOut, dataAccesses, evalAddrMode, MemWidth.bytes]
    rw [hs5_sp, hs5_x2, BitVec.add_zero]
  have hev6 : e.mkEvent sMov0 s6 = ⟨s6.pc, e.state.sp - 48#64, [], none⟩ := by rw [hmk]; dsimp only [mkEvent, sMov0, dataAccesses]; rw [hs6_sp]
  have hev7 : e.mkEvent sLdpEpil s7 = ⟨s7.pc, e.state.sp - 48#64,
      [⟨false, e.state.sp - 48#64, 8⟩, ⟨false, e.state.sp - 40#64, 8⟩], none⟩ := by
    rw [hmk]
    simp only [mkEvent, dataAccesses, evalAddrMode, State.readReg64,
      hs7_sp, bv_sub48_add_8, Bool.false_eq_true, ↓reduceIte]
  have hev8 : e.mkEvent sRet s8 = ⟨s8.pc, e.state.sp, [], none⟩ := by rw [hmk]; dsimp only [mkEvent, sRet, dataAccesses]; rw [hs8_sp]
  refine ⟨s9, _, hwalk, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [List.map_cons, List.map_nil, hmk, mkEvent, okPCs, hpc, hs1_pc, hs2_pc, hs3_pc, hs4_pc, hs5_pc, hs6_pc, hs7_pc, hs8_pc]
  · simp [hev0, hev1, hev2, hev3, hev4, hev5, hev6, hev7, hev8]
  · simp [hev0, hev1, hev2, hev3, hev4, hev5, hev6, hev7, hev8]
  · simp [calls, hev0, hev1, hev2, hev3, hev4, hev5, hev6, hev7, hev8]
  · apply stackUse_le_of_all
    intro ev hev
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hev0]; simp only [bv_sub_sub48_toNat]; omega
    · rw [hev1]; simp only [bv_sub_sub48_toNat]; omega
    · rw [hev2]; simp only [bv_sub_sub48_toNat]; omega
    · rw [hev3]; simp only [bv_sub_sub48_toNat]; omega
    · rw [hev4]; simp only [bv_sub_sub48_toNat]; omega
    · rw [hev5]; simp only [bv_sub_sub48_toNat]; omega
    · rw [hev6]; simp only [bv_sub_sub48_toNat]; omega
    · rw [hev7]; simp only [bv_sub_sub48_toNat]; omega
    · rw [hev8]; simp only [bv_sub_self_toNat]; omega
  · rw [hs9_eq]; dsimp only [State.setPC]; rw [hs8_mem, hs7_mem, hs6_mem]
  · rw [hs9_eq]; exact hs8_run
  · rw [hs9_eq]; simpa [State.setPC, argReg, ret] using hs8_x30
  · rw [hs9_eq]; exact hs8_sp
  · intro k hk1 hk2
    have hle : k ≤ 28 ∨ k = 29 := by omega
    rcases hle with hk28 | rfl
    · rw [hs9_eq, readReg64_setPC]; exact hs8_cs k hk1 hk28
    · rw [hs9_eq, readReg64_setPC]; exact hs8_x29
  · rw [hs9_eq, readReg64_setPC]; exact hs8_x18
  · dsimp only [argReg]; rw [hs9_eq, readReg64_setPC, hs8_x0]

set_option maxHeartbeats 800000 in

def overflows (m : Lantern.Reference.Memory) (a : Args) : Prop :=
  2 ^ 64 ≤ sumActiveBalances m a

instance (m : Lantern.Reference.Memory) (a : Args) : Decidable (overflows m a) := by
  unfold overflows
  infer_instance

private theorem visit_pos (m : Lantern.Reference.Memory) (a : Args) (i acc n : Nat) :
    0 < checkedVisits m a i acc (n+1) := by
  have aux (next : Nat) : 0 < (if 2^64 ≤ next then 1 else 1 + checkedVisits m a (i+1) next n) := by
    split <;> omega
  exact aux (acc + if isActiveAt m a i then validatorEffectiveBalance m a i else 0)

set_option maxHeartbeats 1800000 in
private theorem loop_eval (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (c1Base : BitVec 64)
    (himg : e.prog = Arm64.Program.ofWords e.base (linkedWords a.preset e.base c1Base))
    (hmk : e.mkEvent = mkEvent)
    (hfit_part : Fits (a.state + validatorsPartOffset m a) (validatorMemBytes * validatorsCount m a))
    (hcanR_val : ∀ p, Within (a.state + validatorsPartOffset m a) (validatorMemBytes * validatorsCount m a) p →
      e.state.mem.canRead p 1 = true)
    (fc1_mem : Arm64.Memory)
    (hlod : e.prog.CodeLoaded fc1_mem)
    (hperm : ∀ p, fc1_mem.perm p = e.state.mem.perm p)
    (hlazy : ∀ p, e.state.mem.isLazyFree p = false → fc1_mem.isLazyFree p = false)
    (hfc1_val : ∀ p, Within (a.state + validatorsPartOffset m a) (validatorMemBytes * validatorsCount m a) p →
      fc1_mem.read8 p = m p)
    (htail : ¬ overflows m a → ∀ st,
      st.status = .Running →
      st.pc = e.base + BitVec.ofNat 64 (4 * (chkBase a.preset + 19)) →
      st.mem = fc1_mem →
      st.sp = e.state.sp - 48#64 →
      st.readReg64 (.gpr 7#5) = BitVec.ofNat 64 (sumActiveBalances m a) →
      (∀ k, 19 ≤ k → k ≤ 28 → st.readReg64 (argReg k) = e.state.readReg64 (argReg k)) →
      st.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) →
      ∃ fFinal evsTail,
        DWalk e.prog e.mkEvent 0 st fFinal evsTail ∧
        evsTail.length = 9 ∧
        evsTail.map Event.pc = okPCs e.base a.preset ∧
        (evsTail.flatMap Event.accesses).filter (fun da => da.write == true) = [⟨true, addr a.out, 8⟩] ∧
        (evsTail.flatMap Event.accesses).filter (fun da => da.write == false) =
          [{ write := false, address := e.state.sp - 32#64, bytes := 8 },
           { write := false, address := e.state.sp - 48#64, bytes := 8 },
           { write := false, address := e.state.sp - 40#64, bytes := 8 }] ∧
        calls e evsTail = [] ∧
        stackUse e evsTail ≤ 48 ∧
        fFinal.mem = fc1_mem.write64 (addr a.out) (BitVec.ofNat 64 (expectedTotalActiveBalance m a)) ∧
        fFinal.status = .Running ∧ fFinal.pc = ret e ∧ fFinal.sp = e.state.sp ∧
        (∀ k, 19 ≤ k → k ≤ 29 → fFinal.readReg64 (argReg k) = e.state.readReg64 (argReg k)) ∧
        fFinal.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) ∧
        fFinal.readReg64 (argReg 0) = 0#64)
    (hoverflowTail : ∀ st,
      st.status = .Running →
      st.pc = e.base + BitVec.ofNat 64 (4 * (chkBase a.preset + 28)) →
      st.mem = fc1_mem →
      st.sp = e.state.sp - 48#64 →
      (∀ k, 19 ≤ k → k ≤ 28 → st.readReg64 (argReg k) = e.state.readReg64 (argReg k)) →
      st.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) →
      ∃ fFinal evsTail,
        DWalk e.prog e.mkEvent 0 st fFinal evsTail ∧
        evsTail.length = 3 ∧
        evsTail.map Event.pc = overflowPCs e.base a.preset ∧
        (evsTail.flatMap Event.accesses).filter (fun da => da.write == true) = [] ∧
        (evsTail.flatMap Event.accesses).filter (fun da => da.write == false) =
          [{ write := false, address := e.state.sp - 48#64, bytes := 8 },
           { write := false, address := e.state.sp - 40#64, bytes := 8 }] ∧
        calls e evsTail = [] ∧
        stackUse e evsTail ≤ 48 ∧
        fFinal.mem = fc1_mem ∧
        fFinal.status = .Running ∧ fFinal.pc = ret e ∧ fFinal.sp = e.state.sp ∧
        (∀ k, 19 ≤ k → k ≤ 29 → fFinal.readReg64 (argReg k) = e.state.readReg64 (argReg k)) ∧
        fFinal.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) ∧
        fFinal.readReg64 (argReg 0) = BitVec.ofNat 64 Status.INVALID_OVERFLOW) :
    ∀ rem idx acc (s : Arm64.State),
      idx + (rem + 1) ≤ validatorsCount m a →
      acc + sumActiveBalancesRem m a (rem + 1) idx = sumActiveBalances m a →
      acc < 2 ^ 64 →
      s.status = .Running →
      s.pc = e.base + BitVec.ofNat 64 (4 * (chkBase a.preset + 8)) →
      s.mem = fc1_mem →
      s.sp = e.state.sp - 48#64 →
      s.readReg64 (.gpr 3#5) = addr (validatorAddr m a idx) →
      s.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (rem + 1) →
      s.readReg64 (.gpr 7#5) = BitVec.ofNat 64 acc →
      s.readReg64 (.gpr 8#5) = BitVec.ofNat 64 (currentEpoch m a) →
      (∀ k, 19 ≤ k → k ≤ 28 → s.readReg64 (argReg k) = e.state.readReg64 (argReg k)) →
      s.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) →
      ∃ fFinal evs,
        DWalk e.prog e.mkEvent 0 s fFinal evs ∧
        evs.length = 11 * checkedVisits m a idx acc (rem + 1) + (if overflows m a then 0 else 9) ∧
        evs.map Event.pc = iterationPCs e.base a.preset (decide (overflows m a))
          (checkedVisits m a idx acc (rem + 1)) ∧
        (evs.flatMap Event.accesses).filter (fun da => da.write == true) =
          (if overflows m a then [] else [⟨true, addr a.out, 8⟩]) ∧
        (evs.flatMap Event.accesses).filter (fun da => da.write == false) =
          loopReads m a idx (checkedVisits m a idx acc (rem + 1)) ++
          (if overflows m a then [] else [⟨false, e.state.sp - 32#64, 8⟩]) ++
          [{ write := false, address := e.state.sp - 48#64, bytes := 8 },
           { write := false, address := e.state.sp - 40#64, bytes := 8 }] ∧
        calls e evs = [] ∧
        stackUse e evs ≤ 48 ∧
        fFinal.mem = (if overflows m a then fc1_mem
          else fc1_mem.write64 (addr a.out) (BitVec.ofNat 64 (expectedTotalActiveBalance m a))) ∧
        fFinal.status = .Running ∧ fFinal.pc = ret e ∧ fFinal.sp = e.state.sp ∧
        (∀ k, 19 ≤ k → k ≤ 29 → fFinal.readReg64 (argReg k) = e.state.readReg64 (argReg k)) ∧
        fFinal.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) ∧
        fFinal.readReg64 (argReg 0) = (if overflows m a then BitVec.ofNat 64 Status.INVALID_OVERFLOW else 0#64) := by
  intro rem
  induction rem with
  | zero =>
    intro idx acc s hbound hsum haccLt hrun hpc hmem hs_sp hx3 hx4 hx7 hx8 hcs hx18
    have hk_lt : ∀ j, 8 ≤ j → j ≤ 18 → chkBase a.preset + j < (presetWords a.preset).size := by
      intro j hj1 hj2; cases a.preset <;> simp [chkBase, presetWords_size] <;> omega
    have hne_5 : ∀ j, 8 ≤ j → j ≤ 18 → chkBase a.preset + j ≠ 5 := by
      intro j hj1 hj2; cases a.preset <;> simp [chkBase] <;> omega
    have hidx : idx < validatorsCount m a := by omega
    have hcanR_val_field : ∀ off, off + 8 ≤ validatorMemBytes →
        s.mem.canRead (addr (validatorAddr m a idx + off)) 8 = true := by
      intro off hoff; rw [hmem]
      exact canRead_of_perm_mono hperm hlazy _ _ (canRead8_of_canRead1 _ _ fun j hj =>
        hcanR_val _ (within_validator_field m a hfit_part hidx hoff j hj))
    have hread_val_field : ∀ off, off + 8 ≤ validatorMemBytes →
        s.mem.read64 (addr (validatorAddr m a idx + off)) = BitVec.ofNat 64 (u64At m (validatorAddr m a idx + off)) := by
      intro off hoff; unfold validatorMemBytes at hoff; rw [hmem]
      refine read64_eq_of_agree fc1_mem m _ (by
        have hf := hfit_part
        unfold Fits validatorsPartOffset validatorMemBytes at hf
        unfold validatorsPartOffsetAt at hf
        unfold Fits validatorAddr validatorAddrAt validatorsPartOffsetAt validatorMemBytes
        have hv1 : 128 * idx + 128 ≤ 128 * validatorsCount m a := by
          have : idx + 1 ≤ validatorsCount m a := hidx
          calc 128 * idx + 128 = 128 * (idx + 1) := by omega
            _ ≤ 128 * validatorsCount m a := Nat.mul_le_mul_left _ this
        omega) (fun p hp => by
        refine hfc1_val p ?_
        have hf := hfit_part
        unfold Fits validatorsPartOffset validatorMemBytes at hf
        unfold validatorsPartOffsetAt at hf
        unfold Within validatorAddr validatorAddrAt validatorsPartOffsetAt validatorMemBytes at hp
        unfold Within validatorsPartOffset validatorMemBytes
        unfold validatorsPartOffsetAt
        have hv1 : 128 * idx + 128 ≤ 128 * validatorsCount m a := by
          have : idx + 1 ≤ validatorsCount m a := hidx
          calc 128 * idx + 128 = 128 * (idx + 1) := by omega
            _ ≤ 128 * validatorsCount m a := Nat.mul_le_mul_left _ this
        omega)
    have hva_fit : ∀ off, off + 8 ≤ validatorMemBytes →
        addr (validatorAddr m a idx) + BitVec.ofNat 64 off = addr (validatorAddr m a idx + off) := by
      intro off hoff; unfold validatorMemBytes at hoff
      have hf := hfit_part
      unfold Fits validatorsPartOffset validatorMemBytes at hf
      unfold validatorsPartOffsetAt at hf
      unfold validatorAddr validatorAddrAt validatorsPartOffsetAt validatorMemBytes
      have hv1 : 128 * idx + 128 ≤ 128 * validatorsCount m a := by
        have : idx + 1 ≤ validatorsCount m a := hidx
        calc 128 * idx + 128 = 128 * (idx + 1) := by omega
          _ ≤ 128 * validatorsCount m a := Nat.mul_le_mul_left _ this
      exact addr_add_nat _ _ (by omega)
    have hf8 : e.prog.fetchMem s.mem s.pc = some sLdrAct := by
      rw [hpc, hmem, fetch_at e a.preset c1Base fc1_mem himg hlod _ (hk_lt 8 (by omega) (by omega)),
        linkedArr_get_ne5 a.preset e.base c1Base _ (hk_lt 8 (by omega) (by omega)) (hne_5 8 (by omega) (by omega))]
      exact dec_chk a.preset 8 (by omega)
    let s1 := e.prog.evalInst sLdrAct s
    have hs1_st := step_ldr_off e.prog s 9#5 3#5 (by decide) 0x68#64 (addr (validatorAddr m a idx + 0x68))
      (by rw [hx3]; exact hva_fit 0x68 (by unfold validatorMemBytes; omega)) (hcanR_val_field 0x68 (by unfold validatorMemBytes; omega))
    have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (4 * (chkBase a.preset + 9)) := by rw [hs1_st.1, hpc]; exact pc_step e.base (chkBase a.preset + 8)
    have hs1_mem : s1.mem = fc1_mem := hs1_st.2.1.trans hmem
    have hs1_run : s1.status = .Running := hs1_st.2.2.1.trans hrun
    have hs1_sp : s1.sp = e.state.sp - 48#64 := hs1_st.2.2.2.1.trans hs_sp
    have hs1_x9 : s1.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (validatorActivationEpoch m a idx) :=
      hs1_st.2.2.2.2.2.1.trans (hread_val_field 0x68 (by unfold validatorMemBytes; omega))
    have hf9 : e.prog.fetchMem s1.mem s1.pc = some sLdrExit := by
      rw [hs1_mem, hs1_pc, fetch_at e a.preset c1Base fc1_mem himg hlod _ (hk_lt 9 (by omega) (by omega)),
        linkedArr_get_ne5 a.preset e.base c1Base _ (hk_lt 9 (by omega) (by omega)) (hne_5 9 (by omega) (by omega))]
      exact dec_chk a.preset 9 (by omega)
    let s2 := e.prog.evalInst sLdrExit s1
    have hs2_st := step_ldr_off e.prog s1 10#5 3#5 (by decide) 0x70#64 (addr (validatorAddr m a idx + 0x70))
      (by rw [hs1_st.2.2.2.2.2.2 3#5 (by decide), hx3]; exact hva_fit 0x70 (by unfold validatorMemBytes; omega))
      (hs1_mem ▸ hmem ▸ hcanR_val_field 0x70 (by unfold validatorMemBytes; omega))
    have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (4 * (chkBase a.preset + 10)) := by rw [hs2_st.1, hs1_pc]; exact pc_step e.base (chkBase a.preset + 9)
    have hs2_mem : s2.mem = fc1_mem := hs2_st.2.1.trans hs1_mem
    have hs2_run : s2.status = .Running := hs2_st.2.2.1.trans hs1_run
    have hs2_sp : s2.sp = e.state.sp - 48#64 := hs2_st.2.2.2.1.trans hs1_sp
    have hs2_x10 : s2.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (validatorExitEpoch m a idx) :=
      hs2_st.2.2.2.2.2.1.trans (hs1_mem ▸ hmem ▸ hread_val_field 0x70 (by unfold validatorMemBytes; omega))
    have hf10 : e.prog.fetchMem s2.mem s2.pc = some sLdrEff := by
      rw [hs2_mem, hs2_pc, fetch_at e a.preset c1Base fc1_mem himg hlod _ (hk_lt 10 (by omega) (by omega)),
        linkedArr_get_ne5 a.preset e.base c1Base _ (hk_lt 10 (by omega) (by omega)) (hne_5 10 (by omega) (by omega))]
      exact dec_chk a.preset 10 (by omega)
    let s3 := e.prog.evalInst sLdrEff s2
    have hs3_st := step_ldr_off e.prog s2 11#5 3#5 (by decide) 0x50#64 (addr (validatorAddr m a idx + 0x50))
      (by rw [hs2_st.2.2.2.2.2.2 3#5 (by decide), hs1_st.2.2.2.2.2.2 3#5 (by decide), hx3]; exact hva_fit 0x50 (by unfold validatorMemBytes; omega))
      (hs2_mem ▸ hmem ▸ hcanR_val_field 0x50 (by unfold validatorMemBytes; omega))
    have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (4 * (chkBase a.preset + 11)) := by rw [hs3_st.1, hs2_pc]; exact pc_step e.base (chkBase a.preset + 10)
    have hs3_mem : s3.mem = fc1_mem := hs3_st.2.1.trans hs2_mem
    have hs3_run : s3.status = .Running := hs3_st.2.2.1.trans hs2_run
    have hs3_sp : s3.sp = e.state.sp - 48#64 := hs3_st.2.2.2.1.trans hs2_sp
    have hs3_x11 : s3.readReg64 (.gpr 11#5) = BitVec.ofNat 64 (validatorEffectiveBalance m a idx) :=
      hs3_st.2.2.2.2.2.1.trans (hs2_mem ▸ hmem ▸ hread_val_field 0x50 (by unfold validatorMemBytes; omega))
    have hs3_x8 : s3.readReg64 (.gpr 8#5) = BitVec.ofNat 64 (currentEpoch m a) :=
      (hs3_st.2.2.2.2.2.2 8#5 (by decide)).trans ((hs2_st.2.2.2.2.2.2 8#5 (by decide)).trans ((hs1_st.2.2.2.2.2.2 8#5 (by decide)).trans hx8))
    have hs3_x9 : s3.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (validatorActivationEpoch m a idx) :=
      (hs3_st.2.2.2.2.2.2 9#5 (by decide)).trans ((hs2_st.2.2.2.2.2.2 9#5 (by decide)).trans hs1_x9)
    have hs3_x10 : s3.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (validatorExitEpoch m a idx) :=
      (hs3_st.2.2.2.2.2.2 10#5 (by decide)).trans hs2_x10
    have hf11 : e.prog.fetchMem s3.mem s3.pc = some sCmpAct := by
      rw [hs3_mem, hs3_pc, fetch_at e a.preset c1Base fc1_mem himg hlod _ (hk_lt 11 (by omega) (by omega)),
        linkedArr_get_ne5 a.preset e.base c1Base _ (hk_lt 11 (by omega) (by omega)) (hne_5 11 (by omega) (by omega))]
      exact dec_chk a.preset 11 (by omega)
    let s4 := e.prog.evalInst sCmpAct s3
    have hs4_st := step_subs_xzr e.prog s3 9#5 8#5
    have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (4 * (chkBase a.preset + 12)) := by rw [hs4_st.1, hs3_pc]; exact pc_step e.base (chkBase a.preset + 11)
    have hs4_mem : s4.mem = fc1_mem := hs4_st.2.1.trans hs3_mem
    have hs4_run : s4.status = .Running := hs4_st.2.2.1.trans hs3_run
    have hs4_sp : s4.sp = e.state.sp - 48#64 := hs4_st.2.2.2.1.trans hs3_sp
    have hf12 : e.prog.fetchMem s4.mem s4.pc = some sCcmpExit := by
      rw [hs4_mem, hs4_pc, fetch_at e a.preset c1Base fc1_mem himg hlod _ (hk_lt 12 (by omega) (by omega)),
        linkedArr_get_ne5 a.preset e.base c1Base _ (hk_lt 12 (by omega) (by omega)) (hne_5 12 (by omega) (by omega))]
      exact dec_chk a.preset 12 (by omega)
    let s5 := e.prog.evalInst sCcmpExit s4
    have hs5_st := step_ccmp_ls_reg e.prog s4 8#5 10#5
    have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 (4 * (chkBase a.preset + 13)) := by rw [hs5_st.1, hs4_pc]; exact pc_step e.base (chkBase a.preset + 12)
    have hs5_mem : s5.mem = fc1_mem := hs5_st.2.1.trans hs4_mem
    have hs5_run : s5.status = .Running := hs5_st.2.2.1.trans hs4_run
    have hs5_sp : s5.sp = e.state.sp - 48#64 := hs5_st.2.2.2.1.trans hs4_sp
    have hs5_cond : ConditionHolds .CC s5.pstate = isActiveAt m a idx := by
      rw [hs5_st.2.2.2.2.1, hs4_st.2.2.2.2.1, hs4_st.2.2.2.2.2 8#5, hs4_st.2.2.2.2.2 10#5,
        hs3_x9, hs3_x8, hs3_x10, active_csel_cc_cond]
      have hact_lt : validatorActivationEpoch m a idx < 2 ^ 64 := GetTotalActiveBalance.u64At_lt m _
      have hex_lt : validatorExitEpoch m a idx < 2 ^ 64 := GetTotalActiveBalance.u64At_lt m _
      have hce_lt : currentEpoch m a < 2 ^ 64 := currentEpoch_lt m a
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hact_lt,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt hce_lt,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt hex_lt]; rfl
    have hf13 : e.prog.fetchMem s5.mem s5.pc = some sCselEff := by
      rw [hs5_mem, hs5_pc, fetch_at e a.preset c1Base fc1_mem himg hlod _ (hk_lt 13 (by omega) (by omega)),
        linkedArr_get_ne5 a.preset e.base c1Base _ (hk_lt 13 (by omega) (by omega)) (hne_5 13 (by omega) (by omega))]
      exact dec_chk a.preset 13 (by omega)
    let s6 := e.prog.evalInst sCselEff s5
    have hs6_st := step_csel_cc e.prog s5 11#5 (.gpr 11#5) .xzr (by decide)
    have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 (4 * (chkBase a.preset + 14)) := by rw [hs6_st.1, hs5_pc]; exact pc_step e.base (chkBase a.preset + 13)
    have hs6_mem : s6.mem = fc1_mem := hs6_st.2.1.trans hs5_mem
    have hs6_run : s6.status = .Running := hs6_st.2.2.1.trans hs5_run
    have hs6_sp : s6.sp = e.state.sp - 48#64 := hs6_st.2.2.2.1.trans hs5_sp
    have hs6_x11 : s6.readReg64 (.gpr 11#5) =
        BitVec.ofNat 64 (if isActiveAt m a idx then validatorEffectiveBalance m a idx else 0) := by
      rw [hs6_st.2.2.2.2.2.1, hs5_cond, hs5_st.2.2.2.2.2 11#5, hs4_st.2.2.2.2.2 11#5, hs3_x11]
      change (if isActiveAt m a idx then BitVec.ofNat 64 (validatorEffectiveBalance m a idx) else 0#64) = _
      by_cases ha : isActiveAt m a idx <;> simp [ha]
    have hf14 : e.prog.fetchMem s6.mem s6.pc = some sAddAcc := by
      rw [hs6_mem, hs6_pc, fetch_at e a.preset c1Base fc1_mem himg hlod _ (hk_lt 14 (by omega) (by omega)),
        linkedArr_get_ne5 a.preset e.base c1Base _ (hk_lt 14 (by omega) (by omega)) (hne_5 14 (by omega) (by omega))]
      exact dec_chk a.preset 14 (by omega)
    let sa := e.prog.evalInst sAddAcc s6
    have ha_st := step_adds_shift e.prog s6 7#5 7#5 11#5 (by decide)
    have ha_pc : sa.pc = e.base + BitVec.ofNat 64 (4 * (chkBase a.preset + 15)) := by
      rw [ha_st.1, hs6_pc]; exact pc_step e.base (chkBase a.preset + 14)
    have ha_mem : sa.mem = fc1_mem := ha_st.2.1.trans hs6_mem
    have ha_run : sa.status = .Running := ha_st.2.2.1.trans hs6_run
    have ha_sp : sa.sp = e.state.sp - 48#64 := ha_st.2.2.2.1.trans hs6_sp
    have h6_7 : s6.readReg64 (.gpr 7#5) = BitVec.ofNat 64 acc :=
      (hs6_st.2.2.2.2.2.2 7#5 (by decide)).trans
        ((hs5_st.2.2.2.2.2 7#5).trans ((hs4_st.2.2.2.2.2 7#5).trans
        ((hs3_st.2.2.2.2.2.2 7#5 (by decide)).trans ((hs2_st.2.2.2.2.2.2 7#5 (by decide)).trans
        ((hs1_st.2.2.2.2.2.2 7#5 (by decide)).trans hx7)))))
    have hcontrib : (if isActiveAt m a idx then validatorEffectiveBalance m a idx else 0) < 2 ^ 64 := by
      split
      · exact GetTotalActiveBalance.u64At_lt m _
      · decide
    let acc' := acc + (if isActiveAt m a idx then validatorEffectiveBalance m a idx else 0)
    have hcarry : ConditionHolds .CS sa.pstate = decide (2 ^ 64 ≤ acc') := by
      change sa.pstate.c = _
      rw [ha_st.2.2.2.2.1, h6_7, hs6_x11, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt haccLt, Nat.mod_eq_of_lt hcontrib]
    have hfCarry : e.prog.fetchMem sa.mem sa.pc = some sBCarry := by
      rw [ha_mem, ha_pc, fetch_at e a.preset c1Base fc1_mem himg hlod _ (hk_lt 15 (by omega) (by omega)),
        linkedArr_get_ne5 a.preset e.base c1Base _ (hk_lt 15 (by omega) (by omega)) (hne_5 15 (by omega) (by omega))]
      exact dec_chk a.preset 15 (by omega)
    let s7 := e.prog.evalInst sBCarry sa
    have hb_st := step_bcond e.prog sa .CS 52#64
    have hs7_mem : s7.mem = fc1_mem := hb_st.2.1.trans ha_mem
    have hs7_run : s7.status = .Running := hb_st.2.2.1.trans ha_run
    have hs7_sp : s7.sp = e.state.sp - 48#64 := hb_st.2.2.2.1.trans ha_sp
    have hev0 : e.mkEvent sLdrAct s = ⟨s.pc, e.state.sp - 48#64,
        [⟨false, addr (validatorAddr m a idx + 0x68), 8⟩], none⟩ := by
      rw [hmk]; dsimp only [mkEvent, sLdrAct, dataAccesses, evalAddrMode, MemWidth.bytes]
      rw [hs_sp, hx3, hva_fit 0x68 (by unfold validatorMemBytes; omega)]
    have hev1 : e.mkEvent sLdrExit s1 = ⟨s1.pc, e.state.sp - 48#64,
        [⟨false, addr (validatorAddr m a idx + 0x70), 8⟩], none⟩ := by
      rw [hmk]; dsimp only [mkEvent, sLdrExit, dataAccesses, evalAddrMode, MemWidth.bytes]
      rw [hs1_sp, hs1_st.2.2.2.2.2.2 3#5 (by decide), hx3, hva_fit 0x70 (by unfold validatorMemBytes; omega)]
    have hev2 : e.mkEvent sLdrEff s2 = ⟨s2.pc, e.state.sp - 48#64,
        [⟨false, addr (validatorAddr m a idx + 0x50), 8⟩], none⟩ := by
      rw [hmk]; dsimp only [mkEvent, sLdrEff, dataAccesses, evalAddrMode, MemWidth.bytes]
      rw [hs2_sp, hs2_st.2.2.2.2.2.2 3#5 (by decide), hs1_st.2.2.2.2.2.2 3#5 (by decide), hx3,
        hva_fit 0x50 (by unfold validatorMemBytes; omega)]
    have hev3 : e.mkEvent sCmpAct s3 = ⟨s3.pc, e.state.sp - 48#64, [], none⟩ := by rw [hmk]; dsimp only [mkEvent, sCmpAct, dataAccesses]; rw [hs3_sp]
    have hev4 : e.mkEvent sCcmpExit s4 = ⟨s4.pc, e.state.sp - 48#64, [], none⟩ := by rw [hmk]; dsimp only [mkEvent, sCcmpExit, dataAccesses]; rw [hs4_sp]
    have hev5 : e.mkEvent sCselEff s5 = ⟨s5.pc, e.state.sp - 48#64, [], none⟩ := by rw [hmk]; dsimp only [mkEvent, sCselEff, dataAccesses]; rw [hs5_sp]
    have hev6 : e.mkEvent sAddAcc s6 = ⟨s6.pc, e.state.sp - 48#64, [], none⟩ := by rw [hmk]; dsimp only [mkEvent, sAddAcc, dataAccesses]; rw [hs6_sp]
    have hevCarry : e.mkEvent sBCarry sa = ⟨sa.pc, e.state.sp - 48#64, [], none⟩ := by
      rw [hmk]; dsimp only [mkEvent, sBCarry, dataAccesses]; rw [ha_sp]
    by_cases hOvNext : 2 ^ 64 ≤ acc'
    · have hOv : overflows m a := by
        unfold overflows
        rw [sumActiveBalancesRem] at hsum
        dsimp only [acc'] at hOvNext
        omega
      have hv : checkedVisits m a idx acc 1 = 1 := by
        rw [checkedVisits, ite_eq_left hOvNext]
      have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 (4 * (chkBase a.preset + 28)) := by
        rw [hb_st.1, hcarry, decide_eq_true hOvNext, ite_eq_left rfl, ha_pc]
        rw [show (52#64 : BitVec 64) = BitVec.ofNat 64 (4 * 13) from rfl]
        exact pc_jump e.base (chkBase a.preset + 15) 13
      have hs7_keep : ∀ k : BitVec 5, k ≠ 7#5 → k ≠ 9#5 → k ≠ 10#5 → k ≠ 11#5 →
          s7.readReg64 (.gpr k) = s.readReg64 (.gpr k) := by
        intro k hk7 hk9 hk10 hk11
        exact (hb_st.2.2.2.2.2 k).trans ((ha_st.2.2.2.2.2.2 k hk7).trans
          ((hs6_st.2.2.2.2.2.2 k hk11).trans ((hs5_st.2.2.2.2.2 k).trans ((hs4_st.2.2.2.2.2 k).trans
          ((hs3_st.2.2.2.2.2.2 k hk11).trans ((hs2_st.2.2.2.2.2.2 k hk10).trans
          (hs1_st.2.2.2.2.2.2 k hk9)))))))
      have hs7_cs : ∀ k, 19 ≤ k → k ≤ 28 → s7.readReg64 (argReg k) = e.state.readReg64 (argReg k) := by
        intro k hk1 hk2
        have hne : ∀ n, n < 19 → BitVec.ofNat 5 k ≠ BitVec.ofNat 5 n := fun n hn heq => by
          have := congrArg BitVec.toNat heq; simp [BitVec.toNat_ofNat] at this; omega
        exact (hs7_keep _ (hne 7 (by omega)) (hne 9 (by omega)) (hne 10 (by omega))
          (hne 11 (by omega))).trans (hcs k hk1 hk2)
      have hs7_x18 : s7.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) :=
        (hs7_keep 18#5 (by decide) (by decide) (by decide) (by decide)).trans hx18
      obtain ⟨fFinal, evsTail, hwalk_tl, hlen_tl, hpc_tl, hw_tl, hr_tl, hcalls_tl, hstk_tl,
          hf_mem, hf_run, hf_pc, hf_sp, hf_cs, hf_x18, hf_x0⟩ :=
        hoverflowTail s7 hs7_run hs7_pc hs7_mem hs7_sp hs7_cs hs7_x18
      have hwalk : DWalk e.prog e.mkEvent 0 s fFinal
          (e.mkEvent sLdrAct s :: e.mkEvent sLdrExit s1 :: e.mkEvent sLdrEff s2 ::
            e.mkEvent sCmpAct s3 :: e.mkEvent sCcmpExit s4 :: e.mkEvent sCselEff s5 ::
            e.mkEvent sAddAcc s6 :: e.mkEvent sBCarry sa :: evsTail) :=
        dwalk_dual_step hrun hf8 rfl rfl rfl
        (dwalk_dual_step hs1_run hf9 rfl rfl rfl
        (dwalk_dual_step hs2_run hf10 rfl rfl rfl
        (dwalk_dual_step hs3_run hf11 rfl rfl rfl
        (dwalk_dual_step hs4_run hf12 rfl rfl rfl
        (dwalk_dual_step hs5_run hf13 rfl rfl rfl
        (dwalk_dual_step hs6_run hf14 rfl rfl rfl
        (dwalk_dual_step ha_run hfCarry rfl rfl rfl hwalk_tl)))))))
      simp only [hv, hOv, ↓reduceIte, Nat.add_zero]
      refine ⟨fFinal, _, hwalk, ?_, ?_, ?_, ?_, ?_, ?_, hf_mem, hf_run, hf_pc, hf_sp, hf_cs, hf_x18, hf_x0⟩
      · simp only [List.length_cons, hlen_tl]
      · simp only [List.map_cons, hmk, mkEvent, hpc, hs1_pc, hs2_pc, hs3_pc, hs4_pc, hs5_pc,
          hs6_pc, ha_pc, hpc_tl, bodyPCs, List.cons_append, List.nil_append, iterationPCs, decide_true]
        rfl
      · simp only [List.flatMap_cons, hev0, hev1, hev2, hev3, hev4, hev5, hev6, hevCarry,
          List.filter_append, List.filter_cons, List.filter_nil, show (false == true) = false from rfl,
          Bool.false_eq_true, ite_false, List.nil_append, hw_tl]
      · simp only [List.flatMap_cons, hev0, hev1, hev2, hev3, hev4, hev5, hev6, hevCarry,
          List.filter_append, List.filter_cons, List.filter_nil, beq_self_eq_true, ite_true,
          List.nil_append, hr_tl, loopReads, iterReads]
        rfl
      · simp only [calls, hev0, hev1, hev2, hev3, hev4, hev5, hev6, hevCarry] at hcalls_tl ⊢
        exact hcalls_tl
      · apply stackUse_le_of_all; intro ev hev
        simp only [List.mem_cons] at hev
        rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hev_tl
        · rw [hev0]; simp only [bv_sub_sub48_toNat]; omega
        · rw [hev1]; simp only [bv_sub_sub48_toNat]; omega
        · rw [hev2]; simp only [bv_sub_sub48_toNat]; omega
        · rw [hev3]; simp only [bv_sub_sub48_toNat]; omega
        · rw [hev4]; simp only [bv_sub_sub48_toNat]; omega
        · rw [hev5]; simp only [bv_sub_sub48_toNat]; omega
        · rw [hev6]; simp only [bv_sub_sub48_toNat]; omega
        · rw [hevCarry]; simp only [bv_sub_sub48_toNat]; omega
        · exact mem_stackUse_le_of_foldl hstk_tl ev hev_tl
    · have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 (4 * (chkBase a.preset + 16)) := by
        rw [hb_st.1, hcarry, decide_eq_false hOvNext, ite_eq_right (by decide : ¬false = true), ha_pc]
        exact pc_step e.base (chkBase a.preset + 15)
      have hs7_res : s7.readReg64 (.gpr 7#5) =
          s6.readReg64 (.gpr 7#5) + s6.readReg64 (.gpr 11#5) :=
        (hb_st.2.2.2.2.2 _).trans ha_st.2.2.2.2.2.1
      have hs7_keep : ∀ k : BitVec 5, k ≠ 7#5 → s7.readReg64 (.gpr k) = s6.readReg64 (.gpr k) :=
        fun k hk => (hb_st.2.2.2.2.2 k).trans (ha_st.2.2.2.2.2.2 k hk)
      have hs7_x7 : s7.readReg64 (.gpr 7#5) = BitVec.ofNat 64 (sumActiveBalances m a) := by
        rw [hs7_res, h6_7, hs6_x11, ← BitVec.ofNat_add]
        have hstep_sum : acc + (if isActiveAt m a idx then validatorEffectiveBalance m a idx else 0) = sumActiveBalances m a := by
          simpa [sumActiveBalancesRem] using hsum
        rw [hstep_sum]
      have hf15 : e.prog.fetchMem s7.mem s7.pc = some sAddCur := by
        rw [hs7_mem, hs7_pc, fetch_at e a.preset c1Base fc1_mem himg hlod _ (hk_lt 16 (by omega) (by omega)),
          linkedArr_get_ne5 a.preset e.base c1Base _ (hk_lt 16 (by omega) (by omega)) (hne_5 16 (by omega) (by omega))]
        exact dec_chk a.preset 16 (by omega)
      let s8 := e.prog.evalInst sAddCur s7
      have hs8_st := step_add_imm e.prog s7 3#5 3#5 (by decide) 0x80#12
      have hs8_pc : s8.pc = e.base + BitVec.ofNat 64 (4 * (chkBase a.preset + 17)) := by rw [hs8_st.1, hs7_pc]; exact pc_step e.base (chkBase a.preset + 16)
      have hs8_mem : s8.mem = fc1_mem := hs8_st.2.1.trans hs7_mem
      have hs8_run : s8.status = .Running := hs8_st.2.2.1.trans hs7_run
      have hs8_sp : s8.sp = e.state.sp - 48#64 := hs8_st.2.2.2.1.trans hs7_sp
      have hf16 : e.prog.fetchMem s8.mem s8.pc = some sSubsRem := by
        rw [hs8_mem, hs8_pc, fetch_at e a.preset c1Base fc1_mem himg hlod _ (hk_lt 17 (by omega) (by omega)),
          linkedArr_get_ne5 a.preset e.base c1Base _ (hk_lt 17 (by omega) (by omega)) (hne_5 17 (by omega) (by omega))]
        exact dec_chk a.preset 17 (by omega)
      let s9 := e.prog.evalInst sSubsRem s8
      have hs9_st := step_subs_imm e.prog s8 4#5 4#5 (by decide) 1#12
      have hs9_pc : s9.pc = e.base + BitVec.ofNat 64 (4 * (chkBase a.preset + 18)) := by rw [hs9_st.1, hs8_pc]; exact pc_step e.base (chkBase a.preset + 17)
      have hs9_mem : s9.mem = fc1_mem := hs9_st.2.1.trans hs8_mem
      have hs9_run : s9.status = .Running := hs9_st.2.2.1.trans hs8_run
      have hs9_sp : s9.sp = e.state.sp - 48#64 := hs9_st.2.2.2.1.trans hs8_sp
      have hs8_x4 : s8.readReg64 (.gpr 4#5) = 1#64 :=
        (hs8_st.2.2.2.2.2.2 4#5 (by decide)).trans ((hs7_keep 4#5 (by decide)).trans
          ((hs6_st.2.2.2.2.2.2 4#5 (by intro h; cases h)).trans ((hs5_st.2.2.2.2.2 4#5).trans
          ((hs4_st.2.2.2.2.2 4#5).trans ((hs3_st.2.2.2.2.2.2 4#5 (by decide)).trans
          ((hs2_st.2.2.2.2.2.2 4#5 (by decide)).trans ((hs1_st.2.2.2.2.2.2 4#5 (by decide)).trans hx4)))))))
      have hs9_z : s9.pstate.z = true := by rw [hs9_st.2.2.2.2.2.1, hs8_x4]; decide
      have hf17 : e.prog.fetchMem s9.mem s9.pc = some sBneLoop := by
        rw [hs9_mem, hs9_pc, fetch_at e a.preset c1Base fc1_mem himg hlod _ (hk_lt 18 (by omega) (by omega)),
          linkedArr_get_ne5 a.preset e.base c1Base _ (hk_lt 18 (by omega) (by omega)) (hne_5 18 (by omega) (by omega))]
        exact dec_chk a.preset 18 (by omega)
      let s10 := e.prog.evalInst sBneLoop s9
      have hs10_st := step_bcond e.prog s9 .NE 0xffffffffffffffd8#64
      have hcond17 : ConditionHolds .NE s9.pstate = false := by simp [ConditionHolds, hs9_z]
      have hs10_pc : s10.pc = e.base + BitVec.ofNat 64 (4 * (chkBase a.preset + 19)) := by
        rw [hs10_st.1]; simp only [hcond17, Bool.false_eq_true, ite_false]; rw [hs9_pc]; exact pc_step e.base (chkBase a.preset + 18)
      have hs10_mem : s10.mem = fc1_mem := hs10_st.2.1.trans hs9_mem
      have hs10_run : s10.status = .Running := hs10_st.2.2.1.trans hs9_run
      have hs10_sp : s10.sp = e.state.sp - 48#64 := hs10_st.2.2.2.1.trans hs9_sp
      have hreg_pre9 : ∀ k : BitVec 5, k ≠ 3#5 → k ≠ 4#5 → k ≠ 7#5 → k ≠ 9#5 → k ≠ 10#5 → k ≠ 11#5 →
          s10.readReg64 (.gpr k) = s.readReg64 (.gpr k) := by
        intro k hk3 hk4 hk7 hk9 hk10 hk11
        exact (hs10_st.2.2.2.2.2 k).trans ((hs9_st.2.2.2.2.2.2 k hk4).trans ((hs8_st.2.2.2.2.2.2 k hk3).trans
          ((hs7_keep k hk7).trans ((hs6_st.2.2.2.2.2.2 k hk11).trans
          ((hs5_st.2.2.2.2.2 k).trans ((hs4_st.2.2.2.2.2 k).trans ((hs3_st.2.2.2.2.2.2 k hk11).trans
          ((hs2_st.2.2.2.2.2.2 k hk10).trans (hs1_st.2.2.2.2.2.2 k hk9)))))))))
      have hs10_x7 : s10.readReg64 (.gpr 7#5) = BitVec.ofNat 64 (sumActiveBalances m a) :=
        (hs10_st.2.2.2.2.2 7#5).trans ((hs9_st.2.2.2.2.2.2 7#5 (by decide)).trans ((hs8_st.2.2.2.2.2.2 7#5 (by decide)).trans hs7_x7))
      have hs10_cs : ∀ k, 19 ≤ k → k ≤ 28 → s10.readReg64 (argReg k) = e.state.readReg64 (argReg k) := by
        intro k hk1 hk2
        have hne : ∀ n, n < 19 → BitVec.ofNat 5 k ≠ BitVec.ofNat 5 n := fun n hn heq => by
          have := congrArg BitVec.toNat heq; simp [BitVec.toNat_ofNat] at this; omega
        exact (hreg_pre9 _ (hne 3 (by omega)) (hne 4 (by omega)) (hne 7 (by omega)) (hne 9 (by omega))
          (hne 10 (by omega)) (hne 11 (by omega))).trans (hcs k hk1 hk2)
      have hs10_x18 : s10.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) :=
        (hreg_pre9 18#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx18
      have hOv : ¬ overflows m a := by
        unfold overflows
        rw [sumActiveBalancesRem, sumActiveBalancesRem, Nat.add_zero] at hsum
        exact hsum ▸ hOvNext
      obtain ⟨fFinal, evsTail, hwalk_tl, hlen_tl, hpc_tl, hw_tl, hr_tl, hcalls_tl, hstk_tl,
          hf_mem, hf_run, hf_pc, hf_sp, hf_cs, hf_x18, hf_x0⟩ :=
        htail hOv s10 hs10_run hs10_pc hs10_mem hs10_sp hs10_x7 hs10_cs hs10_x18
      have hwalk : DWalk e.prog e.mkEvent 0 s fFinal
          (e.mkEvent sLdrAct s :: e.mkEvent sLdrExit s1 :: e.mkEvent sLdrEff s2 ::
            e.mkEvent sCmpAct s3 :: e.mkEvent sCcmpExit s4 :: e.mkEvent sCselEff s5 ::
            e.mkEvent sAddAcc s6 :: e.mkEvent sBCarry sa :: e.mkEvent sAddCur s7 :: e.mkEvent sSubsRem s8 ::
            e.mkEvent sBneLoop s9 :: _) :=
        dwalk_dual_step hrun hf8 rfl rfl rfl
        (dwalk_dual_step hs1_run hf9 rfl rfl rfl
        (dwalk_dual_step hs2_run hf10 rfl rfl rfl
        (dwalk_dual_step hs3_run hf11 rfl rfl rfl
        (dwalk_dual_step hs4_run hf12 rfl rfl rfl
        (dwalk_dual_step hs5_run hf13 rfl rfl rfl
        (dwalk_dual_step hs6_run hf14 rfl rfl rfl
        (dwalk_dual_step ha_run hfCarry rfl rfl rfl
        (dwalk_dual_step hs7_run hf15 rfl rfl rfl
        (dwalk_dual_step hs8_run hf16 rfl rfl rfl
        (dwalk_dual_step hs9_run hf17 rfl rfl rfl hwalk_tl))))))))))
      have hev7 : e.mkEvent sAddCur s7 = ⟨s7.pc, e.state.sp - 48#64, [], none⟩ := by rw [hmk]; dsimp only [mkEvent, sAddCur, dataAccesses]; rw [hs7_sp]
      have hev8 : e.mkEvent sSubsRem s8 = ⟨s8.pc, e.state.sp - 48#64, [], none⟩ := by rw [hmk]; dsimp only [mkEvent, sSubsRem, dataAccesses]; rw [hs8_sp]
      have hev9 : e.mkEvent sBneLoop s9 = ⟨s9.pc, e.state.sp - 48#64, [], none⟩ := by rw [hmk]; dsimp only [mkEvent, sBneLoop, dataAccesses]; rw [hs9_sp]
      have hv : checkedVisits m a idx acc 1 = 1 := by
        rw [checkedVisits, ite_eq_right hOvNext, checkedVisits]
      simp only [hv, hOv, ↓reduceIte]
      refine ⟨fFinal, _, hwalk, ?_, ?_, ?_, ?_, ?_, ?_, hf_mem, hf_run, hf_pc, hf_sp, hf_cs, hf_x18, hf_x0⟩
      · simp only [List.length_cons, hlen_tl]
      · simp only [List.map_cons, hmk, mkEvent, hpc, hs1_pc, hs2_pc, hs3_pc, hs4_pc, hs5_pc,
          hs6_pc, ha_pc, hpc_tl, bodyPCs, List.cons_append, List.nil_append, iterationPCs, decide_false,
          hs7_pc, hs8_pc, hs9_pc, backPCs]
        rfl
      · simp only [List.flatMap_cons, hev0, hev1, hev2, hev3, hev4, hev5, hev6, hevCarry, hev7, hev8, hev9,
          List.filter_append, List.filter_cons, List.filter_nil, show (false == true) = false from rfl,
          Bool.false_eq_true, ite_false, List.nil_append, hw_tl]
      · simp only [List.flatMap_cons, hev0, hev1, hev2, hev3, hev4, hev5, hev6, hevCarry, hev7, hev8, hev9,
          List.filter_append, List.filter_cons, List.filter_nil, beq_self_eq_true, ite_true,
          List.nil_append, hr_tl, loopReads, iterReads]
        rfl
      · simp only [calls, hev0, hev1, hev2, hev3, hev4, hev5, hev6, hevCarry, hev7, hev8, hev9] at hcalls_tl ⊢
        exact hcalls_tl
      · apply stackUse_le_of_all; intro ev hev
        simp only [List.mem_cons] at hev
        rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hev_tl
        · rw [hev0]; simp only [bv_sub_sub48_toNat]; omega
        · rw [hev1]; simp only [bv_sub_sub48_toNat]; omega
        · rw [hev2]; simp only [bv_sub_sub48_toNat]; omega
        · rw [hev3]; simp only [bv_sub_sub48_toNat]; omega
        · rw [hev4]; simp only [bv_sub_sub48_toNat]; omega
        · rw [hev5]; simp only [bv_sub_sub48_toNat]; omega
        · rw [hev6]; simp only [bv_sub_sub48_toNat]; omega
        · rw [hevCarry]; simp only [bv_sub_sub48_toNat]; omega
        · rw [hev7]; simp only [bv_sub_sub48_toNat]; omega
        · rw [hev8]; simp only [bv_sub_sub48_toNat]; omega
        · rw [hev9]; simp only [bv_sub_sub48_toNat]; omega
        · exact mem_stackUse_le_of_foldl hstk_tl ev hev_tl
  | succ rem' ih =>
    intro idx acc s hbound hsum haccLt hrun hpc hmem hs_sp hx3 hx4 hx7 hx8 hcs hx18
    have hk_lt : ∀ j, 8 ≤ j → j ≤ 18 → chkBase a.preset + j < (presetWords a.preset).size := by
      intro j hj1 hj2; cases a.preset <;> simp [chkBase, presetWords_size] <;> omega
    have hne_5 : ∀ j, 8 ≤ j → j ≤ 18 → chkBase a.preset + j ≠ 5 := by
      intro j hj1 hj2; cases a.preset <;> simp [chkBase] <;> omega
    have hidx : idx < validatorsCount m a := by omega
    have hcanR_val_field : ∀ off, off + 8 ≤ validatorMemBytes →
        s.mem.canRead (addr (validatorAddr m a idx + off)) 8 = true := by
      intro off hoff; rw [hmem]
      exact canRead_of_perm_mono hperm hlazy _ _ (canRead8_of_canRead1 _ _ fun j hj =>
        hcanR_val _ (within_validator_field m a hfit_part hidx hoff j hj))
    have hread_val_field : ∀ off, off + 8 ≤ validatorMemBytes →
        s.mem.read64 (addr (validatorAddr m a idx + off)) = BitVec.ofNat 64 (u64At m (validatorAddr m a idx + off)) := by
      intro off hoff; unfold validatorMemBytes at hoff; rw [hmem]
      refine read64_eq_of_agree fc1_mem m _ (by
        have hf := hfit_part
        unfold Fits validatorsPartOffset validatorMemBytes at hf
        unfold validatorsPartOffsetAt at hf
        unfold Fits validatorAddr validatorAddrAt validatorsPartOffsetAt validatorMemBytes
        have hv1 : 128 * idx + 128 ≤ 128 * validatorsCount m a := by
          have : idx + 1 ≤ validatorsCount m a := hidx
          calc 128 * idx + 128 = 128 * (idx + 1) := by omega
            _ ≤ 128 * validatorsCount m a := Nat.mul_le_mul_left _ this
        omega) (fun p hp => by
        refine hfc1_val p ?_
        have hf := hfit_part
        unfold Fits validatorsPartOffset validatorMemBytes at hf
        unfold validatorsPartOffsetAt at hf
        unfold Within validatorAddr validatorAddrAt validatorsPartOffsetAt validatorMemBytes at hp
        unfold Within validatorsPartOffset validatorMemBytes
        unfold validatorsPartOffsetAt
        have hv1 : 128 * idx + 128 ≤ 128 * validatorsCount m a := by
          have : idx + 1 ≤ validatorsCount m a := hidx
          calc 128 * idx + 128 = 128 * (idx + 1) := by omega
            _ ≤ 128 * validatorsCount m a := Nat.mul_le_mul_left _ this
        omega)
    have hva_fit : ∀ off, off + 8 ≤ validatorMemBytes →
        addr (validatorAddr m a idx) + BitVec.ofNat 64 off = addr (validatorAddr m a idx + off) := by
      intro off hoff; unfold validatorMemBytes at hoff
      have hf := hfit_part
      unfold Fits validatorsPartOffset validatorMemBytes at hf
      unfold validatorsPartOffsetAt at hf
      unfold validatorAddr validatorAddrAt validatorsPartOffsetAt validatorMemBytes
      have hv1 : 128 * idx + 128 ≤ 128 * validatorsCount m a := by
        have : idx + 1 ≤ validatorsCount m a := hidx
        calc 128 * idx + 128 = 128 * (idx + 1) := by omega
          _ ≤ 128 * validatorsCount m a := Nat.mul_le_mul_left _ this
      exact addr_add_nat _ _ (by omega)
    have hf8 : e.prog.fetchMem s.mem s.pc = some sLdrAct := by
      rw [hpc, hmem, fetch_at e a.preset c1Base fc1_mem himg hlod _ (hk_lt 8 (by omega) (by omega)),
        linkedArr_get_ne5 a.preset e.base c1Base _ (hk_lt 8 (by omega) (by omega)) (hne_5 8 (by omega) (by omega))]
      exact dec_chk a.preset 8 (by omega)
    let s1 := e.prog.evalInst sLdrAct s
    have hs1_st := step_ldr_off e.prog s 9#5 3#5 (by decide) 0x68#64 (addr (validatorAddr m a idx + 0x68))
      (by rw [hx3]; exact hva_fit 0x68 (by unfold validatorMemBytes; omega)) (hcanR_val_field 0x68 (by unfold validatorMemBytes; omega))
    have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (4 * (chkBase a.preset + 9)) := by rw [hs1_st.1, hpc]; exact pc_step e.base (chkBase a.preset + 8)
    have hs1_mem : s1.mem = fc1_mem := hs1_st.2.1.trans hmem
    have hs1_run : s1.status = .Running := hs1_st.2.2.1.trans hrun
    have hs1_sp : s1.sp = e.state.sp - 48#64 := hs1_st.2.2.2.1.trans hs_sp
    have hs1_x9 : s1.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (validatorActivationEpoch m a idx) :=
      hs1_st.2.2.2.2.2.1.trans (hread_val_field 0x68 (by unfold validatorMemBytes; omega))
    have hf9 : e.prog.fetchMem s1.mem s1.pc = some sLdrExit := by
      rw [hs1_mem, hs1_pc, fetch_at e a.preset c1Base fc1_mem himg hlod _ (hk_lt 9 (by omega) (by omega)),
        linkedArr_get_ne5 a.preset e.base c1Base _ (hk_lt 9 (by omega) (by omega)) (hne_5 9 (by omega) (by omega))]
      exact dec_chk a.preset 9 (by omega)
    let s2 := e.prog.evalInst sLdrExit s1
    have hs2_st := step_ldr_off e.prog s1 10#5 3#5 (by decide) 0x70#64 (addr (validatorAddr m a idx + 0x70))
      (by rw [hs1_st.2.2.2.2.2.2 3#5 (by decide), hx3]; exact hva_fit 0x70 (by unfold validatorMemBytes; omega))
      (hs1_mem ▸ hmem ▸ hcanR_val_field 0x70 (by unfold validatorMemBytes; omega))
    have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (4 * (chkBase a.preset + 10)) := by rw [hs2_st.1, hs1_pc]; exact pc_step e.base (chkBase a.preset + 9)
    have hs2_mem : s2.mem = fc1_mem := hs2_st.2.1.trans hs1_mem
    have hs2_run : s2.status = .Running := hs2_st.2.2.1.trans hs1_run
    have hs2_sp : s2.sp = e.state.sp - 48#64 := hs2_st.2.2.2.1.trans hs1_sp
    have hs2_x10 : s2.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (validatorExitEpoch m a idx) :=
      hs2_st.2.2.2.2.2.1.trans (hs1_mem ▸ hmem ▸ hread_val_field 0x70 (by unfold validatorMemBytes; omega))
    have hf10 : e.prog.fetchMem s2.mem s2.pc = some sLdrEff := by
      rw [hs2_mem, hs2_pc, fetch_at e a.preset c1Base fc1_mem himg hlod _ (hk_lt 10 (by omega) (by omega)),
        linkedArr_get_ne5 a.preset e.base c1Base _ (hk_lt 10 (by omega) (by omega)) (hne_5 10 (by omega) (by omega))]
      exact dec_chk a.preset 10 (by omega)
    let s3 := e.prog.evalInst sLdrEff s2
    have hs3_st := step_ldr_off e.prog s2 11#5 3#5 (by decide) 0x50#64 (addr (validatorAddr m a idx + 0x50))
      (by rw [hs2_st.2.2.2.2.2.2 3#5 (by decide), hs1_st.2.2.2.2.2.2 3#5 (by decide), hx3]; exact hva_fit 0x50 (by unfold validatorMemBytes; omega))
      (hs2_mem ▸ hmem ▸ hcanR_val_field 0x50 (by unfold validatorMemBytes; omega))
    have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (4 * (chkBase a.preset + 11)) := by rw [hs3_st.1, hs2_pc]; exact pc_step e.base (chkBase a.preset + 10)
    have hs3_mem : s3.mem = fc1_mem := hs3_st.2.1.trans hs2_mem
    have hs3_run : s3.status = .Running := hs3_st.2.2.1.trans hs2_run
    have hs3_sp : s3.sp = e.state.sp - 48#64 := hs3_st.2.2.2.1.trans hs2_sp
    have hs3_x11 : s3.readReg64 (.gpr 11#5) = BitVec.ofNat 64 (validatorEffectiveBalance m a idx) :=
      hs3_st.2.2.2.2.2.1.trans (hs2_mem ▸ hmem ▸ hread_val_field 0x50 (by unfold validatorMemBytes; omega))
    have hs3_x8 : s3.readReg64 (.gpr 8#5) = BitVec.ofNat 64 (currentEpoch m a) :=
      (hs3_st.2.2.2.2.2.2 8#5 (by decide)).trans ((hs2_st.2.2.2.2.2.2 8#5 (by decide)).trans ((hs1_st.2.2.2.2.2.2 8#5 (by decide)).trans hx8))
    have hs3_x9 : s3.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (validatorActivationEpoch m a idx) :=
      (hs3_st.2.2.2.2.2.2 9#5 (by decide)).trans ((hs2_st.2.2.2.2.2.2 9#5 (by decide)).trans hs1_x9)
    have hs3_x10 : s3.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (validatorExitEpoch m a idx) :=
      (hs3_st.2.2.2.2.2.2 10#5 (by decide)).trans hs2_x10
    have hf11 : e.prog.fetchMem s3.mem s3.pc = some sCmpAct := by
      rw [hs3_mem, hs3_pc, fetch_at e a.preset c1Base fc1_mem himg hlod _ (hk_lt 11 (by omega) (by omega)),
        linkedArr_get_ne5 a.preset e.base c1Base _ (hk_lt 11 (by omega) (by omega)) (hne_5 11 (by omega) (by omega))]
      exact dec_chk a.preset 11 (by omega)
    let s4 := e.prog.evalInst sCmpAct s3
    have hs4_st := step_subs_xzr e.prog s3 9#5 8#5
    have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (4 * (chkBase a.preset + 12)) := by rw [hs4_st.1, hs3_pc]; exact pc_step e.base (chkBase a.preset + 11)
    have hs4_mem : s4.mem = fc1_mem := hs4_st.2.1.trans hs3_mem
    have hs4_run : s4.status = .Running := hs4_st.2.2.1.trans hs3_run
    have hs4_sp : s4.sp = e.state.sp - 48#64 := hs4_st.2.2.2.1.trans hs3_sp
    have hf12 : e.prog.fetchMem s4.mem s4.pc = some sCcmpExit := by
      rw [hs4_mem, hs4_pc, fetch_at e a.preset c1Base fc1_mem himg hlod _ (hk_lt 12 (by omega) (by omega)),
        linkedArr_get_ne5 a.preset e.base c1Base _ (hk_lt 12 (by omega) (by omega)) (hne_5 12 (by omega) (by omega))]
      exact dec_chk a.preset 12 (by omega)
    let s5 := e.prog.evalInst sCcmpExit s4
    have hs5_st := step_ccmp_ls_reg e.prog s4 8#5 10#5
    have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 (4 * (chkBase a.preset + 13)) := by rw [hs5_st.1, hs4_pc]; exact pc_step e.base (chkBase a.preset + 12)
    have hs5_mem : s5.mem = fc1_mem := hs5_st.2.1.trans hs4_mem
    have hs5_run : s5.status = .Running := hs5_st.2.2.1.trans hs4_run
    have hs5_sp : s5.sp = e.state.sp - 48#64 := hs5_st.2.2.2.1.trans hs4_sp
    have hs5_cond : ConditionHolds .CC s5.pstate = isActiveAt m a idx := by
      rw [hs5_st.2.2.2.2.1, hs4_st.2.2.2.2.1, hs4_st.2.2.2.2.2 8#5, hs4_st.2.2.2.2.2 10#5,
        hs3_x9, hs3_x8, hs3_x10, active_csel_cc_cond]
      have hact_lt : validatorActivationEpoch m a idx < 2 ^ 64 := GetTotalActiveBalance.u64At_lt m _
      have hex_lt : validatorExitEpoch m a idx < 2 ^ 64 := GetTotalActiveBalance.u64At_lt m _
      have hce_lt : currentEpoch m a < 2 ^ 64 := currentEpoch_lt m a
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hact_lt,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt hce_lt,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt hex_lt]; rfl
    have hf13 : e.prog.fetchMem s5.mem s5.pc = some sCselEff := by
      rw [hs5_mem, hs5_pc, fetch_at e a.preset c1Base fc1_mem himg hlod _ (hk_lt 13 (by omega) (by omega)),
        linkedArr_get_ne5 a.preset e.base c1Base _ (hk_lt 13 (by omega) (by omega)) (hne_5 13 (by omega) (by omega))]
      exact dec_chk a.preset 13 (by omega)
    let s6 := e.prog.evalInst sCselEff s5
    have hs6_st := step_csel_cc e.prog s5 11#5 (.gpr 11#5) .xzr (by decide)
    have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 (4 * (chkBase a.preset + 14)) := by rw [hs6_st.1, hs5_pc]; exact pc_step e.base (chkBase a.preset + 13)
    have hs6_mem : s6.mem = fc1_mem := hs6_st.2.1.trans hs5_mem
    have hs6_run : s6.status = .Running := hs6_st.2.2.1.trans hs5_run
    have hs6_sp : s6.sp = e.state.sp - 48#64 := hs6_st.2.2.2.1.trans hs5_sp
    have hs6_x11 : s6.readReg64 (.gpr 11#5) =
        BitVec.ofNat 64 (if isActiveAt m a idx then validatorEffectiveBalance m a idx else 0) := by
      rw [hs6_st.2.2.2.2.2.1, hs5_cond, hs5_st.2.2.2.2.2 11#5, hs4_st.2.2.2.2.2 11#5, hs3_x11]
      change (if isActiveAt m a idx then BitVec.ofNat 64 (validatorEffectiveBalance m a idx) else 0#64) = _
      by_cases ha : isActiveAt m a idx <;> simp [ha]
    have hf14 : e.prog.fetchMem s6.mem s6.pc = some sAddAcc := by
      rw [hs6_mem, hs6_pc, fetch_at e a.preset c1Base fc1_mem himg hlod _ (hk_lt 14 (by omega) (by omega)),
        linkedArr_get_ne5 a.preset e.base c1Base _ (hk_lt 14 (by omega) (by omega)) (hne_5 14 (by omega) (by omega))]
      exact dec_chk a.preset 14 (by omega)
    let sa := e.prog.evalInst sAddAcc s6
    have ha_st := step_adds_shift e.prog s6 7#5 7#5 11#5 (by decide)
    have ha_pc : sa.pc = e.base + BitVec.ofNat 64 (4 * (chkBase a.preset + 15)) := by
      rw [ha_st.1, hs6_pc]; exact pc_step e.base (chkBase a.preset + 14)
    have ha_mem : sa.mem = fc1_mem := ha_st.2.1.trans hs6_mem
    have ha_run : sa.status = .Running := ha_st.2.2.1.trans hs6_run
    have ha_sp : sa.sp = e.state.sp - 48#64 := ha_st.2.2.2.1.trans hs6_sp
    have h6_7 : s6.readReg64 (.gpr 7#5) = BitVec.ofNat 64 acc :=
      (hs6_st.2.2.2.2.2.2 7#5 (by decide)).trans
        ((hs5_st.2.2.2.2.2 7#5).trans ((hs4_st.2.2.2.2.2 7#5).trans
        ((hs3_st.2.2.2.2.2.2 7#5 (by decide)).trans ((hs2_st.2.2.2.2.2.2 7#5 (by decide)).trans
        ((hs1_st.2.2.2.2.2.2 7#5 (by decide)).trans hx7)))))
    have hcontrib : (if isActiveAt m a idx then validatorEffectiveBalance m a idx else 0) < 2 ^ 64 := by
      split
      · exact GetTotalActiveBalance.u64At_lt m _
      · decide
    let acc' := acc + (if isActiveAt m a idx then validatorEffectiveBalance m a idx else 0)
    have hcarry : ConditionHolds .CS sa.pstate = decide (2 ^ 64 ≤ acc') := by
      change sa.pstate.c = _
      rw [ha_st.2.2.2.2.1, h6_7, hs6_x11, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt haccLt, Nat.mod_eq_of_lt hcontrib]
    have hfCarry : e.prog.fetchMem sa.mem sa.pc = some sBCarry := by
      rw [ha_mem, ha_pc, fetch_at e a.preset c1Base fc1_mem himg hlod _ (hk_lt 15 (by omega) (by omega)),
        linkedArr_get_ne5 a.preset e.base c1Base _ (hk_lt 15 (by omega) (by omega)) (hne_5 15 (by omega) (by omega))]
      exact dec_chk a.preset 15 (by omega)
    let s7 := e.prog.evalInst sBCarry sa
    have hb_st := step_bcond e.prog sa .CS 52#64
    have hs7_mem : s7.mem = fc1_mem := hb_st.2.1.trans ha_mem
    have hs7_run : s7.status = .Running := hb_st.2.2.1.trans ha_run
    have hs7_sp : s7.sp = e.state.sp - 48#64 := hb_st.2.2.2.1.trans ha_sp
    have hev0 : e.mkEvent sLdrAct s = ⟨s.pc, e.state.sp - 48#64,
        [⟨false, addr (validatorAddr m a idx + 0x68), 8⟩], none⟩ := by
      rw [hmk]; dsimp only [mkEvent, sLdrAct, dataAccesses, evalAddrMode, MemWidth.bytes]
      rw [hs_sp, hx3, hva_fit 0x68 (by unfold validatorMemBytes; omega)]
    have hev1 : e.mkEvent sLdrExit s1 = ⟨s1.pc, e.state.sp - 48#64,
        [⟨false, addr (validatorAddr m a idx + 0x70), 8⟩], none⟩ := by
      rw [hmk]; dsimp only [mkEvent, sLdrExit, dataAccesses, evalAddrMode, MemWidth.bytes]
      rw [hs1_sp, hs1_st.2.2.2.2.2.2 3#5 (by decide), hx3, hva_fit 0x70 (by unfold validatorMemBytes; omega)]
    have hev2 : e.mkEvent sLdrEff s2 = ⟨s2.pc, e.state.sp - 48#64,
        [⟨false, addr (validatorAddr m a idx + 0x50), 8⟩], none⟩ := by
      rw [hmk]; dsimp only [mkEvent, sLdrEff, dataAccesses, evalAddrMode, MemWidth.bytes]
      rw [hs2_sp, hs2_st.2.2.2.2.2.2 3#5 (by decide), hs1_st.2.2.2.2.2.2 3#5 (by decide), hx3,
        hva_fit 0x50 (by unfold validatorMemBytes; omega)]
    have hev3 : e.mkEvent sCmpAct s3 = ⟨s3.pc, e.state.sp - 48#64, [], none⟩ := by rw [hmk]; dsimp only [mkEvent, sCmpAct, dataAccesses]; rw [hs3_sp]
    have hev4 : e.mkEvent sCcmpExit s4 = ⟨s4.pc, e.state.sp - 48#64, [], none⟩ := by rw [hmk]; dsimp only [mkEvent, sCcmpExit, dataAccesses]; rw [hs4_sp]
    have hev5 : e.mkEvent sCselEff s5 = ⟨s5.pc, e.state.sp - 48#64, [], none⟩ := by rw [hmk]; dsimp only [mkEvent, sCselEff, dataAccesses]; rw [hs5_sp]
    have hev6 : e.mkEvent sAddAcc s6 = ⟨s6.pc, e.state.sp - 48#64, [], none⟩ := by rw [hmk]; dsimp only [mkEvent, sAddAcc, dataAccesses]; rw [hs6_sp]
    have hevCarry : e.mkEvent sBCarry sa = ⟨sa.pc, e.state.sp - 48#64, [], none⟩ := by
      rw [hmk]; dsimp only [mkEvent, sBCarry, dataAccesses]; rw [ha_sp]
    by_cases hOvNext : 2 ^ 64 ≤ acc'
    · have hOv : overflows m a := by
        unfold overflows
        rw [sumActiveBalancesRem] at hsum
        dsimp only [acc'] at hOvNext
        omega
      have hv : checkedVisits m a idx acc (rem' + 1 + 1) = 1 := by
        rw [checkedVisits, ite_eq_left hOvNext]
      have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 (4 * (chkBase a.preset + 28)) := by
        rw [hb_st.1, hcarry, decide_eq_true hOvNext, ite_eq_left rfl, ha_pc]
        rw [show (52#64 : BitVec 64) = BitVec.ofNat 64 (4 * 13) from rfl]
        exact pc_jump e.base (chkBase a.preset + 15) 13
      have hs7_keep : ∀ k : BitVec 5, k ≠ 7#5 → k ≠ 9#5 → k ≠ 10#5 → k ≠ 11#5 →
          s7.readReg64 (.gpr k) = s.readReg64 (.gpr k) := by
        intro k hk7 hk9 hk10 hk11
        exact (hb_st.2.2.2.2.2 k).trans ((ha_st.2.2.2.2.2.2 k hk7).trans
          ((hs6_st.2.2.2.2.2.2 k hk11).trans ((hs5_st.2.2.2.2.2 k).trans ((hs4_st.2.2.2.2.2 k).trans
          ((hs3_st.2.2.2.2.2.2 k hk11).trans ((hs2_st.2.2.2.2.2.2 k hk10).trans
          (hs1_st.2.2.2.2.2.2 k hk9)))))))
      have hs7_cs : ∀ k, 19 ≤ k → k ≤ 28 → s7.readReg64 (argReg k) = e.state.readReg64 (argReg k) := by
        intro k hk1 hk2
        have hne : ∀ n, n < 19 → BitVec.ofNat 5 k ≠ BitVec.ofNat 5 n := fun n hn heq => by
          have := congrArg BitVec.toNat heq; simp [BitVec.toNat_ofNat] at this; omega
        exact (hs7_keep _ (hne 7 (by omega)) (hne 9 (by omega)) (hne 10 (by omega))
          (hne 11 (by omega))).trans (hcs k hk1 hk2)
      have hs7_x18 : s7.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) :=
        (hs7_keep 18#5 (by decide) (by decide) (by decide) (by decide)).trans hx18
      obtain ⟨fFinal, evsTail, hwalk_tl, hlen_tl, hpc_tl, hw_tl, hr_tl, hcalls_tl, hstk_tl,
          hf_mem, hf_run, hf_pc, hf_sp, hf_cs, hf_x18, hf_x0⟩ :=
        hoverflowTail s7 hs7_run hs7_pc hs7_mem hs7_sp hs7_cs hs7_x18
      have hwalk : DWalk e.prog e.mkEvent 0 s fFinal
          (e.mkEvent sLdrAct s :: e.mkEvent sLdrExit s1 :: e.mkEvent sLdrEff s2 ::
            e.mkEvent sCmpAct s3 :: e.mkEvent sCcmpExit s4 :: e.mkEvent sCselEff s5 ::
            e.mkEvent sAddAcc s6 :: e.mkEvent sBCarry sa :: evsTail) :=
        dwalk_dual_step hrun hf8 rfl rfl rfl
        (dwalk_dual_step hs1_run hf9 rfl rfl rfl
        (dwalk_dual_step hs2_run hf10 rfl rfl rfl
        (dwalk_dual_step hs3_run hf11 rfl rfl rfl
        (dwalk_dual_step hs4_run hf12 rfl rfl rfl
        (dwalk_dual_step hs5_run hf13 rfl rfl rfl
        (dwalk_dual_step hs6_run hf14 rfl rfl rfl
        (dwalk_dual_step ha_run hfCarry rfl rfl rfl hwalk_tl)))))))
      simp only [hv, hOv, ↓reduceIte, Nat.add_zero]
      refine ⟨fFinal, _, hwalk, ?_, ?_, ?_, ?_, ?_, ?_, hf_mem, hf_run, hf_pc, hf_sp, hf_cs, hf_x18, hf_x0⟩
      · simp only [List.length_cons, hlen_tl]
      · simp only [List.map_cons, hmk, mkEvent, hpc, hs1_pc, hs2_pc, hs3_pc, hs4_pc, hs5_pc,
          hs6_pc, ha_pc, hpc_tl, bodyPCs, List.cons_append, List.nil_append, iterationPCs, decide_true]
        rfl
      · simp only [List.flatMap_cons, hev0, hev1, hev2, hev3, hev4, hev5, hev6, hevCarry,
          List.filter_append, List.filter_cons, List.filter_nil, show (false == true) = false from rfl,
          Bool.false_eq_true, ite_false, List.nil_append, hw_tl]
      · simp only [List.flatMap_cons, hev0, hev1, hev2, hev3, hev4, hev5, hev6, hevCarry,
          List.filter_append, List.filter_cons, List.filter_nil, beq_self_eq_true, ite_true,
          List.nil_append, hr_tl, loopReads, iterReads]
        rfl
      · simp only [calls, hev0, hev1, hev2, hev3, hev4, hev5, hev6, hevCarry] at hcalls_tl ⊢
        exact hcalls_tl
      · apply stackUse_le_of_all; intro ev hev
        simp only [List.mem_cons] at hev
        rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hev_tl
        · rw [hev0]; simp only [bv_sub_sub48_toNat]; omega
        · rw [hev1]; simp only [bv_sub_sub48_toNat]; omega
        · rw [hev2]; simp only [bv_sub_sub48_toNat]; omega
        · rw [hev3]; simp only [bv_sub_sub48_toNat]; omega
        · rw [hev4]; simp only [bv_sub_sub48_toNat]; omega
        · rw [hev5]; simp only [bv_sub_sub48_toNat]; omega
        · rw [hev6]; simp only [bv_sub_sub48_toNat]; omega
        · rw [hevCarry]; simp only [bv_sub_sub48_toNat]; omega
        · exact mem_stackUse_le_of_foldl hstk_tl ev hev_tl
    · have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 (4 * (chkBase a.preset + 16)) := by
        rw [hb_st.1, hcarry, decide_eq_false hOvNext, ite_eq_right (by decide : ¬false = true), ha_pc]
        exact pc_step e.base (chkBase a.preset + 15)
      have hs7_res : s7.readReg64 (.gpr 7#5) =
          s6.readReg64 (.gpr 7#5) + s6.readReg64 (.gpr 11#5) :=
        (hb_st.2.2.2.2.2 _).trans ha_st.2.2.2.2.2.1
      have hs7_keep : ∀ k : BitVec 5, k ≠ 7#5 → s7.readReg64 (.gpr k) = s6.readReg64 (.gpr k) :=
        fun k hk => (hb_st.2.2.2.2.2 k).trans (ha_st.2.2.2.2.2.2 k hk)
      have hs7_x7 : s7.readReg64 (.gpr 7#5) = BitVec.ofNat 64 acc' := by
        rw [hs7_res, h6_7, hs6_x11, ← BitVec.ofNat_add]
      have hf15 : e.prog.fetchMem s7.mem s7.pc = some sAddCur := by
        rw [hs7_mem, hs7_pc, fetch_at e a.preset c1Base fc1_mem himg hlod _ (hk_lt 16 (by omega) (by omega)),
          linkedArr_get_ne5 a.preset e.base c1Base _ (hk_lt 16 (by omega) (by omega)) (hne_5 16 (by omega) (by omega))]
        exact dec_chk a.preset 16 (by omega)
      let s8 := e.prog.evalInst sAddCur s7
      have hs8_st := step_add_imm e.prog s7 3#5 3#5 (by decide) 0x80#12
      have hs8_pc : s8.pc = e.base + BitVec.ofNat 64 (4 * (chkBase a.preset + 17)) := by rw [hs8_st.1, hs7_pc]; exact pc_step e.base (chkBase a.preset + 16)
      have hs8_mem : s8.mem = fc1_mem := hs8_st.2.1.trans hs7_mem
      have hs8_run : s8.status = .Running := hs8_st.2.2.1.trans hs7_run
      have hs8_sp : s8.sp = e.state.sp - 48#64 := hs8_st.2.2.2.1.trans hs7_sp
      have hs8_x3 : s8.readReg64 (.gpr 3#5) = addr (validatorAddr m a (idx + 1)) := by
        have h7_3 : s7.readReg64 (.gpr 3#5) = addr (validatorAddr m a idx) :=
          (hs7_keep 3#5 (by decide)).trans ((hs6_st.2.2.2.2.2.2 3#5 (by intro h; cases h)).trans
            ((hs5_st.2.2.2.2.2 3#5).trans ((hs4_st.2.2.2.2.2 3#5).trans
            ((hs3_st.2.2.2.2.2.2 3#5 (by decide)).trans ((hs2_st.2.2.2.2.2.2 3#5 (by decide)).trans
            ((hs1_st.2.2.2.2.2.2 3#5 (by decide)).trans hx3))))))
        rw [hs8_st.2.2.2.2.2.1, h7_3]
        change addr (validatorAddr m a idx) + 128#64 = addr (validatorAddr m a (idx + 1))
        rw [bv64_add_128_eq]
        have hva_next : validatorAddr m a (idx + 1) = validatorAddr m a idx + 128 := by
          unfold validatorAddr validatorAddrAt validatorMemBytes; omega
        rw [hva_next]
      have hf16 : e.prog.fetchMem s8.mem s8.pc = some sSubsRem := by
        rw [hs8_mem, hs8_pc, fetch_at e a.preset c1Base fc1_mem himg hlod _ (hk_lt 17 (by omega) (by omega)),
          linkedArr_get_ne5 a.preset e.base c1Base _ (hk_lt 17 (by omega) (by omega)) (hne_5 17 (by omega) (by omega))]
        exact dec_chk a.preset 17 (by omega)
      let s9 := e.prog.evalInst sSubsRem s8
      have hs9_st := step_subs_imm e.prog s8 4#5 4#5 (by decide) 1#12
      have hs9_pc : s9.pc = e.base + BitVec.ofNat 64 (4 * (chkBase a.preset + 18)) := by rw [hs9_st.1, hs8_pc]; exact pc_step e.base (chkBase a.preset + 17)
      have hs9_mem : s9.mem = fc1_mem := hs9_st.2.1.trans hs8_mem
      have hs9_run : s9.status = .Running := hs9_st.2.2.1.trans hs8_run
      have hs9_sp : s9.sp = e.state.sp - 48#64 := hs9_st.2.2.2.1.trans hs8_sp
      have hrem_lt64 : rem' + 1 + 1 < 2 ^ 64 := by
        have := hfit_part; unfold Fits validatorMemBytes at *; omega
      have hs8_x4 : s8.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (rem' + 1 + 1) :=
        (hs8_st.2.2.2.2.2.2 4#5 (by decide)).trans ((hs7_keep 4#5 (by decide)).trans
          ((hs6_st.2.2.2.2.2.2 4#5 (by intro h; cases h)).trans ((hs5_st.2.2.2.2.2 4#5).trans
          ((hs4_st.2.2.2.2.2 4#5).trans ((hs3_st.2.2.2.2.2.2 4#5 (by decide)).trans
          ((hs2_st.2.2.2.2.2.2 4#5 (by decide)).trans ((hs1_st.2.2.2.2.2.2 4#5 (by decide)).trans hx4)))))))
      have hs9_x4 : s9.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (rem' + 1) := by
        rw [hs9_st.2.2.2.2.1, hs8_x4]; exact bv64_succ_sub_one (rem' + 1) hrem_lt64
      have hs9_z : s9.pstate.z = false := by
        rw [hs9_st.2.2.2.2.2.1, hs8_x4]
        apply Bool.eq_false_iff.mpr; intro heq
        have h1 := congrArg BitVec.toNat (beq_iff_eq.mp heq)
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrem_lt64] at h1
        change rem' + 2 = 1 at h1; omega
      have hf17 : e.prog.fetchMem s9.mem s9.pc = some sBneLoop := by
        rw [hs9_mem, hs9_pc, fetch_at e a.preset c1Base fc1_mem himg hlod _ (hk_lt 18 (by omega) (by omega)),
          linkedArr_get_ne5 a.preset e.base c1Base _ (hk_lt 18 (by omega) (by omega)) (hne_5 18 (by omega) (by omega))]
        exact dec_chk a.preset 18 (by omega)
      let s10 := e.prog.evalInst sBneLoop s9
      have hs10_st := step_bcond e.prog s9 .NE 0xffffffffffffffd8#64
      have hcond17 : ConditionHolds .NE s9.pstate = true := by simp [ConditionHolds, hs9_z]
      have hs10_pc : s10.pc = e.base + BitVec.ofNat 64 (4 * (chkBase a.preset + 8)) := by
        rw [hs10_st.1]; simp only [hcond17, ite_true]; rw [hs9_pc]; exact pc_loop_back e.base (chkBase a.preset)
      have hs10_mem : s10.mem = fc1_mem := hs10_st.2.1.trans hs9_mem
      have hs10_run : s10.status = .Running := hs10_st.2.2.1.trans hs9_run
      have hs10_sp : s10.sp = e.state.sp - 48#64 := hs10_st.2.2.2.1.trans hs9_sp
      have hreg_pre9 : ∀ k : BitVec 5, k ≠ 3#5 → k ≠ 4#5 → k ≠ 7#5 → k ≠ 9#5 → k ≠ 10#5 → k ≠ 11#5 →
          s10.readReg64 (.gpr k) = s.readReg64 (.gpr k) := by
        intro k hk3 hk4 hk7 hk9 hk10 hk11
        exact (hs10_st.2.2.2.2.2 k).trans ((hs9_st.2.2.2.2.2.2 k hk4).trans ((hs8_st.2.2.2.2.2.2 k hk3).trans
          ((hs7_keep k hk7).trans ((hs6_st.2.2.2.2.2.2 k hk11).trans
          ((hs5_st.2.2.2.2.2 k).trans ((hs4_st.2.2.2.2.2 k).trans ((hs3_st.2.2.2.2.2.2 k hk11).trans
          ((hs2_st.2.2.2.2.2.2 k hk10).trans (hs1_st.2.2.2.2.2.2 k hk9)))))))))
      have hs10_x3 : s10.readReg64 (.gpr 3#5) = addr (validatorAddr m a (idx + 1)) :=
        (hs10_st.2.2.2.2.2 3#5).trans ((hs9_st.2.2.2.2.2.2 3#5 (by decide)).trans hs8_x3)
      have hs10_x4 : s10.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (rem' + 1) :=
        (hs10_st.2.2.2.2.2 4#5).trans hs9_x4
      have hs10_x7 : s10.readReg64 (.gpr 7#5) = BitVec.ofNat 64 acc' :=
        (hs10_st.2.2.2.2.2 7#5).trans ((hs9_st.2.2.2.2.2.2 7#5 (by decide)).trans ((hs8_st.2.2.2.2.2.2 7#5 (by decide)).trans hs7_x7))
      have hs10_x8 : s10.readReg64 (.gpr 8#5) = BitVec.ofNat 64 (currentEpoch m a) :=
        (hreg_pre9 8#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx8
      have hs10_cs : ∀ k, 19 ≤ k → k ≤ 28 → s10.readReg64 (argReg k) = e.state.readReg64 (argReg k) := by
        intro k hk1 hk2
        have hne : ∀ n, n < 19 → BitVec.ofNat 5 k ≠ BitVec.ofNat 5 n := fun n hn heq => by
          have := congrArg BitVec.toNat heq; simp [BitVec.toNat_ofNat] at this; omega
        exact (hreg_pre9 _ (hne 3 (by omega)) (hne 4 (by omega)) (hne 7 (by omega)) (hne 9 (by omega))
          (hne 10 (by omega)) (hne 11 (by omega))).trans (hcs k hk1 hk2)
      have hs10_x18 : s10.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) :=
        (hreg_pre9 18#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx18
      have hsum' : acc' + sumActiveBalancesRem m a (rem' + 1) (idx + 1) = sumActiveBalances m a := by
        dsimp only [acc']; rw [sumActiveBalancesRem] at hsum; omega
      obtain ⟨fFinal, evs_tl, hwalk_tl, hlen_tl, hpc_tl, hw_tl, hr_tl, hcalls_tl, hstk_tl,
          hf_mem, hf_run, hf_pc, hf_sp, hf_cs, hf_x18, hf_x0⟩ :=
        ih (idx + 1) acc' s10 (by omega) hsum' (Nat.lt_of_not_ge hOvNext) hs10_run hs10_pc hs10_mem hs10_sp
          hs10_x3 hs10_x4 hs10_x7 hs10_x8 hs10_cs hs10_x18
      have hwalk : DWalk e.prog e.mkEvent 0 s fFinal
          (e.mkEvent sLdrAct s :: e.mkEvent sLdrExit s1 :: e.mkEvent sLdrEff s2 ::
            e.mkEvent sCmpAct s3 :: e.mkEvent sCcmpExit s4 :: e.mkEvent sCselEff s5 ::
            e.mkEvent sAddAcc s6 :: e.mkEvent sBCarry sa :: e.mkEvent sAddCur s7 :: e.mkEvent sSubsRem s8 ::
            e.mkEvent sBneLoop s9 :: _) :=
        dwalk_dual_step hrun hf8 rfl rfl rfl
        (dwalk_dual_step hs1_run hf9 rfl rfl rfl
        (dwalk_dual_step hs2_run hf10 rfl rfl rfl
        (dwalk_dual_step hs3_run hf11 rfl rfl rfl
        (dwalk_dual_step hs4_run hf12 rfl rfl rfl
        (dwalk_dual_step hs5_run hf13 rfl rfl rfl
        (dwalk_dual_step hs6_run hf14 rfl rfl rfl
        (dwalk_dual_step ha_run hfCarry rfl rfl rfl
        (dwalk_dual_step hs7_run hf15 rfl rfl rfl
        (dwalk_dual_step hs8_run hf16 rfl rfl rfl
        (dwalk_dual_step hs9_run hf17 rfl rfl rfl hwalk_tl))))))))))
      have hev7 : e.mkEvent sAddCur s7 = ⟨s7.pc, e.state.sp - 48#64, [], none⟩ := by rw [hmk]; dsimp only [mkEvent, sAddCur, dataAccesses]; rw [hs7_sp]
      have hev8 : e.mkEvent sSubsRem s8 = ⟨s8.pc, e.state.sp - 48#64, [], none⟩ := by rw [hmk]; dsimp only [mkEvent, sSubsRem, dataAccesses]; rw [hs8_sp]
      have hev9 : e.mkEvent sBneLoop s9 = ⟨s9.pc, e.state.sp - 48#64, [], none⟩ := by rw [hmk]; dsimp only [mkEvent, sBneLoop, dataAccesses]; rw [hs9_sp]
      have hv : checkedVisits m a idx acc (rem' + 1 + 1) =
          1 + checkedVisits m a (idx + 1) acc' (rem' + 1) := by
        rw [checkedVisits, ite_eq_right hOvNext]
      rw [hv]
      refine ⟨fFinal, _, hwalk, ?_, ?_, ?_, ?_, ?_, ?_, hf_mem, hf_run, hf_pc, hf_sp, hf_cs, hf_x18, hf_x0⟩
      · simp only [List.length_cons, hlen_tl]; omega
      · have hvpos : 0 < checkedVisits m a (idx + 1) acc' (rem' + 1) := by
          exact visit_pos _ _ _ _ _
        rw [iterationPCs_more _ _ _ hvpos]
        simp only [List.map_cons, hmk, mkEvent, hpc, hs1_pc, hs2_pc, hs3_pc, hs4_pc, hs5_pc,
          hs6_pc, ha_pc, hpc_tl, bodyPCs, List.cons_append, List.nil_append,
          hs7_pc, hs8_pc, hs9_pc, backPCs]
      · simp only [List.flatMap_cons, hev0, hev1, hev2, hev3, hev4, hev5, hev6, hevCarry, hev7, hev8, hev9,
          List.filter_append, List.filter_cons, List.filter_nil, show (false == true) = false from rfl,
          Bool.false_eq_true, ite_false, List.nil_append, hw_tl]
      · simp only [List.flatMap_cons, hev0, hev1, hev2, hev3, hev4, hev5, hev6, hevCarry, hev7, hev8, hev9,
          List.filter_append, List.filter_cons, List.filter_nil, beq_self_eq_true, ite_true,
          List.nil_append, hr_tl, Nat.one_add, loopReads, iterReads, List.append_assoc]
        rfl
      · simp only [calls, hev0, hev1, hev2, hev3, hev4, hev5, hev6, hevCarry, hev7, hev8, hev9] at hcalls_tl ⊢
        exact hcalls_tl
      · apply stackUse_le_of_all; intro ev hev
        simp only [List.mem_cons] at hev
        rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hev_tl
        · rw [hev0]; simp only [bv_sub_sub48_toNat]; omega
        · rw [hev1]; simp only [bv_sub_sub48_toNat]; omega
        · rw [hev2]; simp only [bv_sub_sub48_toNat]; omega
        · rw [hev3]; simp only [bv_sub_sub48_toNat]; omega
        · rw [hev4]; simp only [bv_sub_sub48_toNat]; omega
        · rw [hev5]; simp only [bv_sub_sub48_toNat]; omega
        · rw [hev6]; simp only [bv_sub_sub48_toNat]; omega
        · rw [hevCarry]; simp only [bv_sub_sub48_toNat]; omega
        · rw [hev7]; simp only [bv_sub_sub48_toNat]; omega
        · rw [hev8]; simp only [bv_sub_sub48_toNat]; omega
        · rw [hev9]; simp only [bv_sub_sub48_toNat]; omega
        · exact mem_stackUse_le_of_foldl hstk_tl ev hev_tl

private theorem addr_add_uncond (x y : Nat) : addr (x + y) = addr x + BitVec.ofNat 64 y :=
  BitVec.ofNat_add x y

private theorem state_min_ge_vo_vc (p : Preset) :
    48 + 8 ≤ beaconStateMinBytes p ∧
    validatorsOffset p + 8 ≤ beaconStateMinBytes p ∧
    validatorsCountOffset p + 8 ≤ beaconStateMinBytes p := by
  cases p <;> decide

private theorem bv_sub_sub48_le16 (sp low : BitVec 64) (h : (sp - 48#64 - low).toNat ≤ 16) :
    (sp - low).toNat ≤ 64 := by bv_omega
private theorem bv_sub_sub48_48 (sp : BitVec 64) : (sp - (sp - 48#64)).toNat ≤ 64 := by bv_omega
private theorem bv_sub_sub48_le48 (sp : BitVec 64) : (sp - (sp - 48#64)).toNat ≤ 48 := by bv_omega
private theorem bv_sub_self_le64 (sp : BitVec 64) : (sp - sp).toNat ≤ 64 := by bv_omega
private theorem bv_sub48_sub8  (sp : BitVec 64) : sp - 48#64 - 8#64  = sp - 56#64 := by bv_omega
private theorem bv_sub48_sub16 (sp : BitVec 64) : sp - 48#64 - 16#64 = sp - 64#64 := by bv_omega



private theorem bv64_lsl3_eq (n : Nat) :
    (BitVec.ofNat 64 n) <<< 3 = BitVec.ofNat 64 (8 * n) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mul_comm, Nat.mul_mod]

private theorem read64_write64_self (m : Arm64.Memory) (p : BitVec 64) (hfit : Fits p.toNat 8) (v : BitVec 64) :
    (m.write64 p v).read64 p = v := by
  have hp : addr p.toNat = p := by unfold addr; simp [BitVec.ofNat_toNat]
  apply BitVec.eq_of_toNat_eq
  have h1 : ((m.write64 (addr p.toNat) v).read64 (addr p.toNat)).toNat =
      u64At (fun q => (m.write64 (addr p.toNat) v).read8 q) p.toNat :=
    read64_toNat_eq_u64At (m.write64 (addr p.toNat) v) _ (fun _ => rfl) p.toNat
  rw [← hp, h1, readLE_write64 m p.toNat v hfit]

private theorem dataBytes_eq_of_eq (e₁ e₂ : Contract.Env) (hpub : SamePublic e₁ e₂)
    (write : Bool) (evs₁ evs₂ : List Event)
    (hacc : evs₁.flatMap Event.accesses = evs₂.flatMap Event.accesses) :
    dataBytes e₁ write evs₁ = dataBytes e₂ write evs₂ := by
  obtain ⟨hb, ht, _, hsb, _, hsp, _⟩ := hpub
  have hpred : (fun p => !decide (Contract.stack e₁ p) && !decide (image e₁ p)) =
      (fun p => !decide (Contract.stack e₂ p) && !decide (image e₂ p)) := by
    funext p
    simp only [Contract.stack, image, hb, ht, hsp, hsb]
  simp only [dataBytes, hacc, hpred]

def fullReads (m : Lantern.Reference.Memory) (a : Args) : List DataAccess :=
  [⟨false, addr (a.state + 48), 8⟩,
   ⟨false, addr a.scratch, 8⟩,
   ⟨false, addr (a.state + validatorsOffset a.preset), 8⟩,
   ⟨false, addr (a.state + validatorsCountOffset a.preset), 8⟩] ++
  (if scratchSize m a < requiredScratchSize m a then [] else loopReads m a 0 (checkedVisits m a 0 0 (validatorsCount m a)))

private theorem bv_sub_24_8 (sp : BitVec 64) : sp - 24#64 + 8#64 = sp - 16#64 := by bv_omega


theorem observedReads (m : Lantern.Reference.Memory) (a : Args) (e : Contract.Env)
    (hent : spec.entry m a) :
    ∀ p ∈ ((fullReads m a).flatMap DataAccess.addresses).filter
      (fun p => !decide (Contract.stack e p) && !decide (image e p)), spec.readable m a p := by
  have hstate_fit : Fits a.state (beaconStateMinBytes a.preset) := hent.2.1
  have hfit_part : Fits (a.state + validatorsPartOffset m a) (validatorMemBytes * validatorsCount m a) := hent.2.2.2.2.1
  have hscr_buf : ScratchBuffer m a.scratch := hent.2.2.2.2.2.1
  have hfit_scr8 : Fits a.scratch 8 := by
    have := hscr_buf.2.1; have := hscr_buf.2.2; unfold Fits at *; omega
  have hprefix_reads_subset : ∀ p ∈
      (([⟨false, addr (a.state + 48), 8⟩, ⟨false, addr a.scratch, 8⟩,
         ⟨false, addr (a.state + validatorsOffset a.preset), 8⟩,
         ⟨false, addr (a.state + validatorsCountOffset a.preset), 8⟩].flatMap DataAccess.addresses).filter
        (fun p => !decide (Contract.stack e p) && !decide (image e p))),
      spec.readable m a p := by
    intro p hp
    simp only [List.mem_filter, List.mem_flatMap] at hp
    rcases hp with ⟨⟨da, hda, hp⟩, _⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hda
    rcases hda with rfl | rfl | rfl | rfl
    · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
      rcases hp with ⟨j, hj, rfl⟩
      rw [addr_add_uncond a.state 48]
      exact Or.inl (within_state_field a hstate_fit (state_min_ge_vo_vc a.preset).1 j hj)
    · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
      rcases hp with ⟨j, hj, rfl⟩
      refine Or.inr (Or.inr ?_)
      unfold Within addr; rw [← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit_scr8; omega)]; omega
    · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
      rcases hp with ⟨j, hj, rfl⟩
      rw [addr_add_uncond a.state (validatorsOffset a.preset)]
      exact Or.inl (within_state_field a hstate_fit (state_min_ge_vo_vc a.preset).2.1 j hj)
    · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
      rcases hp with ⟨j, hj, rfl⟩
      rw [addr_add_uncond a.state (validatorsCountOffset a.preset)]
      exact Or.inl (within_state_field a hstate_fit (state_min_ge_vo_vc a.preset).2.2 j hj)

  intro p hp
  by_cases hsmall : scratchSize m a < requiredScratchSize m a
  · simp only [fullReads, hsmall, ite_true, List.append_nil] at hp
    exact hprefix_reads_subset p hp
  simp only [fullReads,hsmall,ite_false,List.flatMap_append,List.filter_append,List.mem_append] at hp
  rcases hp with hp|hp
  · exact hprefix_reads_subset p hp
  · simp only [List.mem_filter,List.mem_flatMap] at hp
    rcases hp with ⟨⟨da,hda,hp⟩,_⟩
    exact loopReads_reads_subset m a (checkedVisits m a 0 0 (validatorsCount m a)) 0 da
      (by simp; exact checkedVisits_le m a 0 0 _) hfit_part hda p hp

/- The same execution observed from an enclosing caller's frame. -/
set_option maxHeartbeats 4200000 in
theorem evalIn (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hadm : machine.admissible e m a)
    (c1Base c3Base : BitVec 64) (link : LinkedAt e a.preset c1Base c3Base)
    (viewer : Contract.Env) (incl : ∀ p, Contract.stack e p → Contract.stack viewer p) :
    ∃ f evs,
      DWalk e.prog e.mkEvent 0 e.state f evs ∧
      evs.map Event.pc = controlPCs e.base c1Base c3Base a.preset
        (decide (scratchSize m a < requiredScratchSize m a)) (decide (overflows m a))
        (checkedVisits m a 0 0 (validatorsCount m a)) ∧
      dataBytes viewer false evs =
        ((fullReads m a).flatMap DataAccess.addresses).filter
          (fun p => !decide (Contract.stack viewer p) && !decide (image viewer p)) ∧
      dataBytes viewer true evs =
        (if scratchSize m a < requiredScratchSize m a ∨ overflows m a then []
         else ((DataAccess.addresses ⟨true, addr a.out, 8⟩).filter
           fun p => !decide (Contract.stack viewer p) && !decide (image viewer p))) ∧
      calls e evs = ["lantern_get_current_epoch", "lantern_compute_epoch_at_slot"] ∧
      evs.length =
        (if scratchSize m a < requiredScratchSize m a then
          (match a.preset with | .mainnet => 34 | .minimal => 30)
         else
          (match a.preset with | .mainnet => 34 | .minimal => 30) +
            11 * checkedVisits m a 0 0 (validatorsCount m a) + (if overflows m a then 0 else 9)) ∧
      spec.Guarantees .arm64 stepBound (Contract.stack e) m a (project e f evs) ∧
      Returned e f ∧
      (∀ p, f.mem.perm p = e.state.mem.perm p) ∧
      (∀ p, e.state.mem.isLazyFree p = false → f.mem.isLazyFree p = false) := by
  rcases hadm with ⟨⟨_, hadm⟩, hPreset, _⟩
  rcases hPreset with ⟨hText, hEo, hMkEv, _⟩
  rcases link with ⟨hProg,
    hReach1, hReach3, hName1, hName3, hc1Load, hc3Load, hc1NotStk, hc3NotStk, _⟩
  let s0 := e.state
  have hrun0 : s0.status = .Running := hadm.running
  have hpc0 : s0.pc = e.base := by rw [hadm.pc, hEo]; simp
  have hsp16 : s0.sp.toNat % 16 = 0 := hadm.spAligned
  have hsb : e.stackBytes = 64 := hadm.stackBytes
  have hsp64 : 64 ≤ s0.sp.toNat := hadm.stackRoom
  have hx0_0 : s0.readReg64 (argReg 0) = addr a.state := by simpa [argsList, GetTotalActiveBalance.argsList, addr] using hadm.argRegs 0 (by dsimp only [argsList, GetTotalActiveBalance.argsList, List.length_cons, List.length_nil]; omega)
  have hx1_0 : s0.readReg64 (argReg 1) = addr a.scratch := by simpa [argsList, GetTotalActiveBalance.argsList, addr] using hadm.argRegs 1 (by dsimp only [argsList, GetTotalActiveBalance.argsList, List.length_cons, List.length_nil]; omega)
  have hx2_0 : s0.readReg64 (argReg 2) = addr a.out := by simpa [argsList, GetTotalActiveBalance.argsList, addr] using hadm.argRegs 2 (by dsimp only [argsList, GetTotalActiveBalance.argsList, List.length_cons, List.length_nil]; omega)
  have hstate_al : a.state % 8 = 0 := hent.1
  have hstate_fit : Fits a.state (beaconStateMinBytes a.preset) := hent.2.1
  have hpart_min : beaconStateMinBytes a.preset ≤ validatorsPartOffset m a := hent.2.2.1
  have hpart_al : validatorsPartOffset m a % 8 = 0 := hent.2.2.2.1
  have hfit_part : Fits (a.state + validatorsPartOffset m a) (validatorMemBytes * validatorsCount m a) := hent.2.2.2.2.1
  have hscr_buf : ScratchBuffer m a.scratch := hent.2.2.2.2.2.1
  have hfit_scr8 : Fits a.scratch 8 := by
    have := hscr_buf.2.1; have := hscr_buf.2.2; unfold Fits at *; omega
  have hscr_ge8 : 8 ≤ scratchSize m a := hscr_buf.2.1
  have hout_al : a.out % 8 = 0 := hent.2.2.2.2.2.2.1
  have hfit_out : Fits a.out 8 := hent.2.2.2.2.2.2.2.1
  have hvc_lt : validatorsCount m a < 2 ^ 64 := by
    have := hfit_part; unfold Fits validatorMemBytes at *; omega
  have hs0_sp : s0.sp = e.state.sp := rfl
  have hstackIn8 : ∀ k : Nat, 8 ≤ k → k ≤ 64 → ∀ j < 8,
      Contract.stack e (s0.sp - BitVec.ofNat 64 k + BitVec.ofNat 64 j) := by
    intro k hk1 hk2 j hj; unfold Contract.stack; rw [hsb, ← hs0_sp]
    have h := bv_sub_off_add_lt s0.sp k j ⟨hk1, hk2⟩ (by omega) hsp64
    exact ⟨h.1, by omega⟩
  have hload0 : e.prog.CodeLoaded s0.mem := hadm.loaded
  have hfetchAt : ∀ (k : Nat) (hk : k < (presetWords a.preset).size) (mem : Arm64.Memory),
      e.prog.CodeLoaded mem →
      e.prog.fetchMem mem (e.base + BitVec.ofNat 64 (4 * k)) =
        Arm64.decode ((linkedArr a.preset e.base c1Base)[k]'(by rw [linkedArr_size]; exact hk)) :=
    fun k hk mem hlod => fetch_at e a.preset c1Base mem hProg hlod k hk
  -- 0: stp x29, x30, [sp, #-48]!
  have hf0 : e.prog.fetchMem s0.mem s0.pc = some i0 := by
    rw [hpc0, ← BitVec.add_zero e.base,
      show (0#64 : BitVec 64) = BitVec.ofNat 64 (4 * 0) from rfl,
      hfetchAt 0 (by cases a.preset <;> decide) s0.mem hload0,
      linkedArr_get_ne5 a.preset e.base c1Base 0 (by cases a.preset <;> decide) (by decide)]
    exact dec_p0 a.preset
  have hspAl0 : checkAddrSPAligned s0 (.PreIndex .sp (-48#64)) = true := by
    unfold checkAddrSPAligned AddrMode.baseReg checkRegSPAligned
    apply beq_iff_eq.mpr; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (15#64 : BitVec 64).toNat = 2 ^ 4 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]; exact hsp16
  have hcw48 : s0.mem.canWrite (s0.sp - 48#64) 8 = true :=
    canWrite8_of_canWrite1 s0.mem (s0.sp - 48#64) fun j hj =>
      (hadm.stackPerm _ (hstackIn8 48 (by omega) (by omega) j hj)).2
  have hcw40 : s0.mem.canWrite (s0.sp - 40#64) 8 = true :=
    canWrite8_of_canWrite1 s0.mem (s0.sp - 40#64) fun j hj =>
      (hadm.stackPerm _ (hstackIn8 40 (by omega) (by omega) j hj)).2
  let s1 := e.prog.evalInst i0 s0
  have hs1_eq : s1 = (((s0.setMem ((s0.mem.write64 (s0.sp - 48#64) (s0.readReg64 (argReg 29))).write64
      (s0.sp - 40#64) (s0.readReg64 (argReg 30)))).writeReg64 .sp (s0.sp - 48#64)).advancePC) := by
    dsimp only [s1, Arm64.Program.evalInst, execInstWithSvc, i0, execStp, MemWidth.bytes]
    have hea : evalAddrMode s0 (.PreIndex .sp (-48#64)) = (s0.sp - 48#64, some (.sp, s0.sp - 48#64)) := by
      simp only [evalAddrMode, State.readReg64]
      rw [bv_add_neg48_eq]
    rw [hea]
    rw [bv_sub48_add_8]
    simp only [hspAl0, hcw48, hcw40, Bool.and_self, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, Arm64.Memory.writeSized]; rfl
  have hs1_run : s1.status = .Running := by rw [hs1_eq]; exact hrun0
  have hs1_pc : s1.pc = e.base + 4#64 := by rw [hs1_eq]; simp [State.advancePC, State.writeReg64, State.setMem]; rw [hpc0]
  have hs1_sp : s1.sp = s0.sp - 48#64 := by rw [hs1_eq]; rfl
  have hs1_mem_eq : s1.mem = (s0.mem.write64 (s0.sp - 48#64) (s0.readReg64 (argReg 29))).write64
      (s0.sp - 40#64) (s0.readReg64 (argReg 30)) := by rw [hs1_eq]; rfl
  have hload1 : e.prog.CodeLoaded s1.mem := by
    rw [hs1_mem_eq]
    have hcw40' : (s0.mem.write64 (s0.sp - 48#64) (s0.readReg64 (argReg 29))).canWrite (s0.sp - 40#64) 8 = true := by
      rw [canWrite_of_perm_eq (fun q => perm_write64 _ _ q _)]; exact hcw40
    exact codeLoaded_write64_of_canWrite _ _ _ _ (codeLoaded_write64_of_canWrite _ _ _ _ hload0 hcw48) hcw40'
  -- 1: add x29, sp, #0
  have hf1 : e.prog.fetchMem s1.mem s1.pc = some i1 := by
    rw [hs1_pc, hfetchAt 1 (by cases a.preset <;> decide) s1.mem hload1,
      linkedArr_get_ne5 a.preset e.base c1Base 1 (by cases a.preset <;> decide) (by decide)]
    exact dec_p1 a.preset
  let s2 := e.prog.evalInst i1 s1
  have hs2_st : s2.pc = s1.pc + 4#64 ∧ s2.mem = s1.mem ∧ s2.status = s1.status ∧ s2.sp = s1.sp ∧
      s2.pstate = s1.pstate ∧ s2.readReg64 (.gpr 29#5) = s1.sp + BitVec.zeroExtend 64 0#12 ∧
      (∀ k : BitVec 5, k ≠ 29#5 → s2.readReg64 (.gpr k) = s1.readReg64 (.gpr k)) :=
    step_add_sp_imm e.prog s1 29#5 (by decide) 0#12
  have hs2_run : s2.status = .Running := hs2_st.2.2.1.trans hs1_run
  have hs2_pc : s2.pc = e.base + 8#64 := by rw [hs2_st.1, hs1_pc, BitVec.add_assoc]; rfl
  have hs2_sp : s2.sp = s0.sp - 48#64 := hs2_st.2.2.2.1.trans hs1_sp
  have hs2_mem : s2.mem = s1.mem := hs2_st.2.1
  -- 2: str x2, [sp, #16]
  have hf2 : e.prog.fetchMem s2.mem s2.pc = some i2 := by
    rw [hs2_mem, hs2_pc, hfetchAt 2 (by cases a.preset <;> decide) s1.mem hload1,
      linkedArr_get_ne5 a.preset e.base c1Base 2 (by cases a.preset <;> decide) (by decide)]
    exact dec_p2 a.preset
  have hcw32 : s2.mem.canWrite (s0.sp - 32#64) 8 = true := by
    rw [hs2_mem, hs1_mem_eq, canWrite_of_perm_eq (fun q => perm_write64 _ _ q _),
      canWrite_of_perm_eq (fun q => perm_write64 _ _ q _)]
    exact canWrite8_of_canWrite1 s0.mem (s0.sp - 32#64) fun j hj =>
      (hadm.stackPerm _ (hstackIn8 32 (by omega) (by omega) j hj)).2
  have hspAl2 : checkAddrSPAligned s2 (.Offset .sp 16#64) = true := by
    unfold checkAddrSPAligned AddrMode.baseReg checkRegSPAligned
    apply beq_iff_eq.mpr; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (15#64 : BitVec 64).toNat = 2 ^ 4 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, hs2_sp]; exact sp_sub48_aligned16 s0.sp hsp16 hsp64
  let s3 := e.prog.evalInst i2 s2
  have hs3_eq : s3 = (s2.setMem (s2.mem.write64 (s0.sp - 32#64) (addr a.out))).advancePC := by
    dsimp only [s3, Arm64.Program.evalInst, execInstWithSvc, i2, execStr, MemWidth.bytes]
    have hea : evalAddrMode s2 (.Offset .sp 16#64) = (s0.sp - 32#64, none) := by
      simp [evalAddrMode, State.readReg64, hs2_sp, bv_sub48_add_16]
    rw [hea, hspAl2, hcw32]
    have hx2_2 : s2.readReg64 (.gpr 2#5) = addr a.out := by
      rw [hs2_st.2.2.2.2.2.2 2#5 (by decide)]; rw [hs1_eq]; exact hx2_0
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Arm64.Memory.writeSized, hx2_2]
  have hs3_run : s3.status = .Running := by rw [hs3_eq]; exact hs2_run
  have hs3_pc : s3.pc = e.base + 12#64 := by rw [hs3_eq]; simp [State.advancePC, State.setMem, hs2_pc]; bv_omega
  have hs3_sp : s3.sp = s0.sp - 48#64 := by rw [hs3_eq]; exact hs2_sp
  have hs3_mem_eq : s3.mem = s1.mem.write64 (s0.sp - 32#64) (addr a.out) := by rw [hs3_eq, hs2_mem]; rfl
  have hload3 : e.prog.CodeLoaded s3.mem := by
    rw [hs3_mem_eq]; exact codeLoaded_write64_of_canWrite _ _ _ _ hload1 (hs2_mem ▸ hcw32)
  -- 3: stp x0, x1, [sp, #24]
  have hf3 : e.prog.fetchMem s3.mem s3.pc = some i3 := by
    rw [hs3_pc, hfetchAt 3 (by cases a.preset <;> decide) s3.mem hload3,
      linkedArr_get_ne5 a.preset e.base c1Base 3 (by cases a.preset <;> decide) (by decide)]
    exact dec_p3 a.preset
  have hspAl3 : checkAddrSPAligned s3 (.Offset .sp 24#64) = true := by
    unfold checkAddrSPAligned AddrMode.baseReg checkRegSPAligned
    apply beq_iff_eq.mpr; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (15#64 : BitVec 64).toNat = 2 ^ 4 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, hs3_sp]; exact sp_sub48_aligned16 s0.sp hsp16 hsp64
  have hcw24 : s3.mem.canWrite (s0.sp - 24#64) 8 = true := by
    rw [hs3_mem_eq, hs1_mem_eq, canWrite_of_perm_eq (fun q => perm_write64 _ _ q _),
      canWrite_of_perm_eq (fun q => perm_write64 _ _ q _),
      canWrite_of_perm_eq (fun q => perm_write64 _ _ q _)]
    exact canWrite8_of_canWrite1 s0.mem (s0.sp - 24#64) fun j hj =>
      (hadm.stackPerm _ (hstackIn8 24 (by omega) (by omega) j hj)).2
  have hcw16 : s3.mem.canWrite (s0.sp - 16#64) 8 = true := by
    rw [hs3_mem_eq, hs1_mem_eq, canWrite_of_perm_eq (fun q => perm_write64 _ _ q _),
      canWrite_of_perm_eq (fun q => perm_write64 _ _ q _),
      canWrite_of_perm_eq (fun q => perm_write64 _ _ q _)]
    exact canWrite8_of_canWrite1 s0.mem (s0.sp - 16#64) fun j hj =>
      (hadm.stackPerm _ (hstackIn8 16 (by omega) (by omega) j hj)).2
  let s4 := e.prog.evalInst i3 s3
  have hs4_eq : s4 = (s3.setMem ((s3.mem.write64 (s0.sp - 24#64) (addr a.state)).write64
      (s0.sp - 16#64) (addr a.scratch))).advancePC := by
    dsimp only [s4, Arm64.Program.evalInst, execInstWithSvc, i3, execStp, MemWidth.bytes]
    have hea : evalAddrMode s3 (.Offset .sp 24#64) = (s0.sp - 24#64, none) := by
      simp [evalAddrMode, State.readReg64, hs3_sp, bv_sub48_add_24]
    have hx0_3 : s3.readReg64 (.gpr 0#5) = addr a.state := by
      rw [hs3_eq]; change s2.readReg64 (.gpr 0#5) = addr a.state
      rw [hs2_st.2.2.2.2.2.2 0#5 (by decide)]; rw [hs1_eq]; exact hx0_0
    have hx1_3 : s3.readReg64 (.gpr 1#5) = addr a.scratch := by
      rw [hs3_eq]; change s2.readReg64 (.gpr 1#5) = addr a.scratch
      rw [hs2_st.2.2.2.2.2.2 1#5 (by decide)]; rw [hs1_eq]; exact hx1_0
    rw [hea]
    have h24_8 : s0.sp - 24#64 + 8#64 = s0.sp - 16#64 := by bv_omega
    rw [h24_8, hspAl3, hcw24, hcw16]
    simp only [Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Arm64.Memory.writeSized,
      hx0_3, hx1_3]
  have hs4_run : s4.status = .Running := by rw [hs4_eq]; exact hs3_run
  have hs4_pc : s4.pc = e.base + 16#64 := by rw [hs4_eq]; simp [State.advancePC, State.setMem, hs3_pc]; bv_omega
  have hs4_sp : s4.sp = s0.sp - 48#64 := by rw [hs4_eq]; exact hs3_sp
  have hs4_mem_eq : s4.mem = (s3.mem.write64 (s0.sp - 24#64) (addr a.state)).write64
      (s0.sp - 16#64) (addr a.scratch) := by rw [hs4_eq]; rfl
  have hload4 : e.prog.CodeLoaded s4.mem := by
    rw [hs4_mem_eq]
    have hcw16' : (s3.mem.write64 (s0.sp - 24#64) (addr a.state)).canWrite (s0.sp - 16#64) 8 = true := by
      rw [canWrite_of_perm_eq (fun q => perm_write64 _ _ q _)]; exact hcw16
    exact codeLoaded_write64_of_canWrite _ _ _ _ (codeLoaded_write64_of_canWrite _ _ _ _ hload3 hcw24) hcw16'
  -- 4: add x1, sp, #40
  have hf4 : e.prog.fetchMem s4.mem s4.pc = some i4 := by
    rw [hs4_pc, hfetchAt 4 (by cases a.preset <;> decide) s4.mem hload4,
      linkedArr_get_ne5 a.preset e.base c1Base 4 (by cases a.preset <;> decide) (by decide)]
    exact dec_p4 a.preset
  let s5 := e.prog.evalInst i4 s4
  have hs5_st : s5.pc = s4.pc + 4#64 ∧ s5.mem = s4.mem ∧ s5.status = s4.status ∧ s5.sp = s4.sp ∧
      s5.pstate = s4.pstate ∧ s5.readReg64 (.gpr 1#5) = s4.sp + BitVec.zeroExtend 64 40#12 ∧
      (∀ k : BitVec 5, k ≠ 1#5 → s5.readReg64 (.gpr k) = s4.readReg64 (.gpr k)) :=
    step_add_sp_imm e.prog s4 1#5 (by decide) 40#12
  have hs5_run : s5.status = .Running := hs5_st.2.2.1.trans hs4_run
  have hs5_pc : s5.pc = e.base + 20#64 := by rw [hs5_st.1, hs4_pc, BitVec.add_assoc]; rfl
  have hs5_sp : s5.sp = s0.sp - 48#64 := hs5_st.2.2.2.1.trans hs4_sp
  have hs5_mem : s5.mem = s4.mem := hs5_st.2.1
  have hs5_x0 : s5.readReg64 (argReg 0) = addr a.state := by
    dsimp only [argReg]
    rw [hs5_st.2.2.2.2.2.2 0#5 (by decide), hs4_eq, readReg64_advancePC]
    change s3.readReg64 (.gpr 0#5) = addr a.state
    rw [hs3_eq, readReg64_advancePC]
    change s2.readReg64 (.gpr 0#5) = addr a.state
    rw [hs2_st.2.2.2.2.2.2 0#5 (by decide), hs1_eq]; exact hx0_0
  have hs5_x1 : s5.readReg64 (argReg 1) = s0.sp - 8#64 := by
    dsimp only [argReg]
    rw [hs5_st.2.2.2.2.2.1]
    change s4.sp + (40#12 : BitVec 12).zeroExtend 64 = s0.sp - 8#64
    rw [hs4_sp]; exact bv_sub48_add_40 s0.sp
  -- 5: bl c1Base
  let i5 := Arm64.Instr.bl (((callImm (e.base + 20#64) c1Base).signExtend 64) <<< 2)
  have hf5 : e.prog.fetchMem s5.mem s5.pc = some i5 := by
    rw [hs5_mem, hs5_pc, hfetchAt 5 (by cases a.preset <;> decide) s4.mem hload4]
    have hword : (linkedArr a.preset e.base c1Base)[5]'(by rw [linkedArr_size]; cases a.preset <;> decide) =
        blWord (callImm (e.base + 20#64) c1Base) := by
      simp only [linkedArr, Array.set!]
      rw [Array.getElem_setIfInBounds_self]
    rw [hword, decode_blWord]
  let s6 := e.prog.evalInst i5 s5
  have hs6_eq : s6 = (s5.writeReg64 (.gpr 30#5) (s5.pc + 4#64)).setPC
      (s5.pc + (((callImm (e.base + 20#64) c1Base).signExtend 64) <<< 2)) := rfl
  have hs6_run : s6.status = .Running := by rw [hs6_eq]; exact hs5_run
  have hs6_pc : s6.pc = c1Base := by rw [hs6_eq]; simp only [State.setPC, hs5_pc]; exact callReach_add hReach1
  have hs6_sp : s6.sp = s0.sp - 48#64 := by rw [hs6_eq]; exact hs5_sp
  have hs6_mem : s6.mem = s4.mem := by rw [hs6_eq]; exact hs5_mem
  have hs6_x0 : s6.readReg64 (argReg 0) = addr a.state := by
    dsimp only [argReg]
    rw [hs6_eq, readReg64_setPC, writeReg64_readReg64_diff _ 30#5 0#5 _ (by decide)]; exact hs5_x0
  have hs6_x1 : s6.readReg64 (argReg 1) = s0.sp - 8#64 := by
    dsimp only [argReg]
    rw [hs6_eq, readReg64_setPC, writeReg64_readReg64_diff _ 30#5 1#5 _ (by decide)]; exact hs5_x1
  have hs6_lr : s6.readReg64 (argReg 30) = e.base + 24#64 := by
    dsimp only [argReg]
    rw [hs6_eq, readReg64_setPC, writeReg64_readReg64_same _ 30#5 (by decide), hs5_pc, BitVec.add_assoc]; rfl
  have hs6_cs : ∀ k, (19 ≤ k ∧ k ≤ 28) ∨ k = 18 → s6.readReg64 (argReg k) = s0.readReg64 (argReg k) := by
    intro k hk
    have h30 : BitVec.ofNat 5 k ≠ 30#5 := fun heq => by
      have := congrArg BitVec.toNat heq; simp [BitVec.toNat_ofNat] at this; omega
    have h29 : BitVec.ofNat 5 k ≠ 29#5 := fun heq => by
      have := congrArg BitVec.toNat heq; simp [BitVec.toNat_ofNat] at this; omega
    have hk_ne1 : BitVec.ofNat 5 k ≠ 1#5 := fun heq => by
      have := congrArg BitVec.toNat heq; simp [BitVec.toNat_ofNat] at this; omega
    dsimp only [argReg]
    rw [hs6_eq, readReg64_setPC, writeReg64_readReg64_diff _ 30#5 _ _ h30,
      hs5_st.2.2.2.2.2.2 _ hk_ne1, hs4_eq, readReg64_advancePC]
    change s3.readReg64 (.gpr (BitVec.ofNat 5 k)) = _
    rw [hs3_eq, readReg64_advancePC]
    change s2.readReg64 (.gpr (BitVec.ofNat 5 k)) = _
    rw [hs2_st.2.2.2.2.2.2 _ h29, hs1_eq, readReg64_advancePC]; rfl
  have hs6_perm : ∀ q, s6.mem.perm q = s0.mem.perm q := fun q => by
    rw [hs6_mem, hs4_mem_eq, hs3_mem_eq, hs1_mem_eq,
      perm_write64, perm_write64, perm_write64, perm_write64, perm_write64]
  have hs6_lazy : ∀ q, s0.mem.isLazyFree q = false → s6.mem.isLazyFree q = false := fun q hq => by
    rw [hs6_mem, hs4_mem_eq, hs3_mem_eq, hs1_mem_eq]
    exact isLazyFree_write64_false _ _ _ _ (isLazyFree_write64_false _ _ _ _ (isLazyFree_write64_false _ _ _ _
      (isLazyFree_write64_false _ _ _ _ (isLazyFree_write64_false _ _ _ _ hq))))
  have hs6_mem_outside : ∀ q, ¬Contract.stack e q → s6.mem.read8 q = m q := by
    intro q hq; rw [hs6_mem, hs4_mem_eq, hs3_mem_eq, hs1_mem_eq]
    have hne : ∀ k, 8 ≤ k → k ≤ 64 → ∀ j < 8, q ≠ s0.sp - BitVec.ofNat 64 k + BitVec.ofNat 64 j :=
      fun k hk1 hk2 j hj heq => hq (heq ▸ hstackIn8 k hk1 hk2 j hj)
    rw [read8_write64_ne_of_forall _ _ _ _ (hne 16 (by omega) (by omega)),
      read8_write64_ne_of_forall _ _ _ _ (hne 24 (by omega) (by omega)),
      read8_write64_ne_of_forall _ _ _ _ (hne 32 (by omega) (by omega)),
      read8_write64_ne_of_forall _ _ _ _ (hne 40 (by omega) (by omega)),
      read8_write64_ne_of_forall _ _ _ _ (hne 48 (by omega) (by omega))]
    exact hadm.memory q
  have hcode_len_main : e.prog.code.length = 4 * (presetWords a.preset).size := by
    rw [hProg, ofWords_code_length]; simp [linkedWords, linkedArr_size]
  have he_fit : e.base.toNat + 4 * (presetWords a.preset).size ≤ 2 ^ 64 := by
    have hpl := hload0; rw [Arm64.Program.CodeLoaded] at hpl
    have h21 := hpl.2.1
    have hbase : e.prog.base = e.base := by rw [hProg]; rfl
    rw [hbase, hcode_len_main] at h21; exact h21
  have hload6 : e.prog.CodeLoaded s6.mem := hs6_mem ▸ hload4
  have hc1Load_s6 : (Arm64.Program.ofWords c1Base (c1LinkedArr c1Base c3Base).toList).CodeLoaded s6.mem := by
    refine codeLoaded_of_mem_eq hc1Load ?_ hs6_perm hs6_lazy
    intro idx hidx
    rw [hs6_mem_outside _ fun hst => by
      apply hc1NotStk _ _ hst
      unfold Within
      have hlen : (Arm64.Program.ofWords c1Base (c1LinkedArr c1Base c3Base).toList).code.length = 24 := by
        rw [ofWords_code_length]; rfl
      rw [hlen] at hidx
      have hpl := hc1Load; rw [Arm64.Program.CodeLoaded] at hpl
      have h21 := hpl.2.1; rw [hlen] at h21
      have htoNat : (c1Base + BitVec.ofNat 64 idx).toNat = c1Base.toNat + idx := bv_add_idx_toNat c1Base idx 24 h21 hidx
      change c1Base.toNat ≤ (c1Base + BitVec.ofNat 64 idx).toNat ∧
        (c1Base + BitVec.ofNat 64 idx).toNat < c1Base.toNat + 24
      rw [htoNat]; omega]
    exact (hadm.memory _).symm
  have hc3Load_s6 : (Arm64.Program.ofWords c3Base (c3Words a.preset).toList).CodeLoaded s6.mem := by
    refine codeLoaded_of_mem_eq hc3Load ?_ hs6_perm hs6_lazy
    intro idx hidx
    rw [hs6_mem_outside _ fun hst => by
      apply hc3NotStk _ _ hst
      unfold Within
      have hlen : (Arm64.Program.ofWords c3Base (c3Words a.preset).toList).code.length = 20 := by
        rw [ofWords_code_length]; cases a.preset <;> rfl
      rw [hlen] at hidx
      have hpl := hc3Load; rw [Arm64.Program.CodeLoaded] at hpl
      have h21 := hpl.2.1; rw [hlen] at h21
      have htoNat : (c3Base + BitVec.ofNat 64 idx).toNat = c3Base.toNat + idx := bv_add_idx_toNat c3Base idx 20 h21 hidx
      change c3Base.toNat ≤ (c3Base + BitVec.ofNat 64 idx).toNat ∧
        (c3Base + BitVec.ofNat 64 idx).toNat < c3Base.toNat + 20
      rw [htoNat]; omega]
    exact (hadm.memory _).symm
  -- Compose callee `lantern_get_current_epoch` (`s6 -> fc1`)
  let tmpAddr : BitVec 64 := s0.sp - 8#64
  let c1Args : GetCurrentEpoch.Args := { preset := a.preset, state := a.state, out := tmpAddr.toNat }
  let eC1 : Contract.Env :=
    { state := s6
      prog := Arm64.Program.ofWords c1Base (c1LinkedArr c1Base c3Base).toList
      base := c1Base
      textBytes := 24
      calleeName := e.calleeName
      mkEvent := Lantern.Proofs.ARM64.lantern_get_current_epoch.mkEvent
      stackBytes := 16
      entryOffset := 0 }
  have hc1_stateMin_lt : GetCurrentEpoch.beaconStateMinBytes a.preset ≤ beaconStateMinBytes a.preset := by
    cases a.preset <;> decide
  have hc1_fitSt : Fits a.state (GetCurrentEpoch.beaconStateMinBytes a.preset) := by
    have := hstate_fit; unfold Fits at *; omega
  have hmin_pos : 0 < GetCurrentEpoch.beaconStateMinBytes a.preset := by cases a.preset <;> decide
  have hsp64_e : 64 ≤ e.state.sp.toNat := hsp64
  have hc1_apart : Apart tmpAddr.toNat 8 a.state (GetCurrentEpoch.beaconStateMinBytes a.preset) := by
    refine apart_of_stack_disj (by omega) hmin_pos
      (fun q hqt hqs => (hadm.stackApart q (by
        unfold Within at hqt; unfold Contract.stack; rw [hsb]
        have htmp : tmpAddr.toNat = e.state.sp.toNat - 8 := by rw [← hs0_sp]; exact sp_sub8_toNat s0.sp hsp64
        omega)).2.1 (Or.inl (by
          change Within a.state (GetCurrentEpoch.beaconStateMinBytes a.preset) q at hqs
          unfold Within at hqs ⊢; unfold Fits at hstate_fit; omega)))
      (sp_sub_fits8 s0.sp 8 hsp64 (by omega)) hc1_fitSt
  have hc1Ent : GetCurrentEpoch.spec.entry s6.mem.read8 c1Args :=
    ⟨hstate_al, hc1_fitSt, sp_sub_aligned8 s0.sp 8 hsp16 (by omega) (by omega),
     sp_sub_fits8 s0.sp 8 hsp64 (by omega), hc1_apart⟩
  have hc1Preset : Lantern.Proofs.ARM64.lantern_get_current_epoch.HasCalleePreset eC1 a.preset :=
    ⟨rfl, rfl, rfl, c3Base, rfl, hReach3, hName3, hc3Load_s6, fun a' ha' => by
      unfold Contract.stack; dsimp only [eC1]; rw [hs6_sp]
      intro hst; apply hc3NotStk a' ha'
      unfold Contract.stack; rw [hsb]; have h48 : (s0.sp - 48#64).toNat = e.state.sp.toNat - 48 := by
        rw [← hs0_sp]; exact sp_sub48_toNat s0.sp hsp64
      omega⟩
  have hc1Adm : Lantern.ARM64.lantern_get_current_epoch.machine.admissible eC1 s6.mem.read8 c1Args := by
    refine ⟨⟨⟨a.preset, hc1Preset⟩, ?_⟩, hc1Preset⟩
    refine {
      loaded := hc1Load_s6
      placed := by
        have hcl := hc1Load_s6; rw [Arm64.Program.CodeLoaded] at hcl
        have h21 := hcl.2.1
        have hsz : (Arm64.Program.ofWords c1Base (c1LinkedArr c1Base c3Base).toList).code.length = 24 := by
          rw [ofWords_code_length]; rfl
        rw [hsz] at h21; exact h21
      running := hs6_run
      pc := by simpa [eC1] using hs6_pc
      memory := fun _ => rfl
      argCount := by simp [GetCurrentEpoch.argsList]
      argRegs := fun i hi => by
        simp only [GetCurrentEpoch.argsList, List.length_cons, List.length_nil] at hi
        rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
        · exact hs6_x0
        · dsimp only [GetCurrentEpoch.argsList, List.getElem_cons_succ, List.getElem_cons_zero, c1Args, tmpAddr]
          rw [hs6_x1]; bv_omega
      argFit := fun x hx => by
        simp only [GetCurrentEpoch.argsList, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · dsimp only [c1Args]; unfold Fits at hc1_fitSt; omega
        · have hf8 := sp_sub_fits8 s0.sp 8 hsp64 (by omega); dsimp only [c1Args, tmpAddr]; unfold Fits at hf8; omega
      spAligned := by rw [show eC1.state.sp = s0.sp - 48#64 from hs6_sp]; exact sp_sub48_aligned16 s0.sp hsp16 hsp64
      stackBytes := rfl
      stackRoom := by
        rw [show eC1.state.sp = s0.sp - 48#64 from hs6_sp, sp_sub48_toNat s0.sp hsp64, hs0_sp]
        exact Nat.le_sub_of_add_le hsp64_e
      stackApart := fun q hst => by
        unfold Contract.stack at hst; dsimp only [eC1] at hst
        rw [hs6_sp, sp_sub48_toNat s0.sp hsp64, hs0_sp] at hst
        have hst_e : Contract.stack e q := by unfold Contract.stack; rw [hsb]; omega
        refine ⟨?_, ?_, ?_⟩
        · intro him; apply hc1NotStk q _ hst_e; exact him
        · intro hr; apply (hadm.stackApart q hst_e).2.1
          change Within a.state (GetCurrentEpoch.beaconStateMinBytes a.preset) q at hr
          exact Or.inl (by unfold Within at hr ⊢; omega)
        · intro hw
          change Within tmpAddr.toNat 8 q at hw; unfold Within at hw
          have htmp : tmpAddr.toNat = e.state.sp.toNat - 8 := by rw [← hs0_sp]; exact sp_sub8_toNat s0.sp hsp64
          omega
      dataApart := fun q hw him => by
        change Within tmpAddr.toNat 8 q at hw; unfold Within at hw
        have htmp : tmpAddr.toNat = e.state.sp.toNat - 8 := by rw [← hs0_sp]; exact sp_sub8_toNat s0.sp hsp64
        have hst : Contract.stack e q := by unfold Contract.stack; rw [hsb]; omega
        exact hc1NotStk q him hst
      stackPerm := fun q hst => by
        unfold Contract.stack at hst; dsimp only [eC1] at hst
        rw [hs6_sp, sp_sub48_toNat s0.sp hsp64, hs0_sp] at hst
        have hst_e : Contract.stack e q := by unfold Contract.stack; rw [hsb]; omega
        have h1 := hadm.stackPerm q hst_e
        exact ⟨canRead_of_perm_mono hs6_perm hs6_lazy q 1 h1.1,
          (canWrite_of_perm_eq hs6_perm q 1).trans h1.2⟩
      readPerm := fun q hr => by
        change Within a.state (GetCurrentEpoch.beaconStateMinBytes a.preset) q at hr
        have hr' : spec.readable m a q := Or.inl (by unfold Within at hr ⊢; omega)
        exact canRead_of_perm_mono hs6_perm hs6_lazy q 1 (hadm.readPerm q hr')
      writePerm := fun q hw => by
        change Within tmpAddr.toNat 8 q at hw; unfold Within at hw
        have htmp : tmpAddr.toNat = e.state.sp.toNat - 8 := by rw [← hs0_sp]; exact sp_sub8_toNat s0.sp hsp64
        have hst : Contract.stack e q := by unfold Contract.stack; rw [hsb]; omega
        have h1 := hadm.stackPerm q hst
        exact ⟨canRead_of_perm_mono hs6_perm hs6_lazy q 1 h1.1,
          (canWrite_of_perm_eq hs6_perm q 1).trans h1.2⟩ }
  obtain ⟨⟨fc1, rC1, evsC1, hwalkC1, hprojC1⟩, hForallC1⟩ :=
    Lantern.ARM64.lantern_get_current_epoch.equal eC1 s6.mem.read8 c1Args hc1Ent hc1Adm
  obtain ⟨hGC1, hRetC1⟩ := hForallC1 fc1 rC1 ⟨evsC1, hwalkC1, hprojC1⟩
  have hC1_epoch : GetCurrentEpoch.ref a.preset s6.mem.read8 a.state = currentEpoch m a := by
    unfold currentEpoch GetCurrentEpoch.ref
    exact getCurrentEpoch_ref_eq_of_within a.preset s6.mem.read8 m a.state hc1_fitSt fun q hq => by
      apply hs6_mem_outside
      intro hst; apply (hadm.stackApart q hst).2.1
      exact Or.inl (by unfold Within at hq ⊢; omega)
  have hC1_out : fc1.mem.read64 tmpAddr = BitVec.ofNat 64 (currentEpoch m a) := by
    have hhold : HoldsU64 fc1.mem.read8 tmpAddr.toNat (GetCurrentEpoch.ref a.preset s6.mem.read8 a.state) := by
      have hG := hGC1; rw [hprojC1] at hG; exact hG.result.2
    rw [hC1_epoch] at hhold
    unfold HoldsU64 at hhold
    apply BitVec.eq_of_toNat_eq
    have htmp_eq : addr tmpAddr.toNat = tmpAddr := by unfold addr; simp [BitVec.ofNat_toNat]
    rw [← htmp_eq, read64_toNat_eq_u64At fc1.mem fc1.mem.read8 (fun _ => rfl) tmpAddr.toNat,
      hhold.2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hhold.1]
  obtain ⟨hc1_perm, hc1_lazy, hc1_len, hc1_pcs, hc1_tgts, hc1_reads, hc1_writes⟩ :=
    callee1_trace_info a.preset hc1Load_s6 hc3Load_s6 hReach3 hs6_pc hwalkC1
  change Arm64.State at fc1
  have hfc1_run : fc1.status = .Running := hwalkC1.alive
  have hfc1_pc : fc1.pc = e.base + 24#64 := by
    have hr := hRetC1.1; change fc1.pc = s6.readReg64 (argReg 30) at hr; exact hr.trans hs6_lr
  have hfc1_sp : fc1.sp = s0.sp - 48#64 := by
    have hb := hRetC1.2.1; change fc1.sp = s6.sp at hb; exact hb.trans hs6_sp
  have hfc1_perm : ∀ q, fc1.mem.perm q = s0.mem.perm q := fun q => (hc1_perm q).trans (hs6_perm q)
  have hfc1_lazy : ∀ q, s0.mem.isLazyFree q = false → fc1.mem.isLazyFree q = false := fun q hq =>
    hc1_lazy q (hs6_lazy q hq)
  have hfc1_unch_slot : ∀ k : Nat, 16 ≤ k → k ≤ 48 →
      ∀ j < 8, fc1.mem.read8 (s0.sp - BitVec.ofNat 64 k + BitVec.ofNat 64 j) =
        s6.mem.read8 (s0.sp - BitVec.ofNat 64 k + BitVec.ofNat 64 j) := by
    intro k hk1 hk2 j hj
    have hG := hGC1; rw [hprojC1] at hG
    apply hG.unchanged
    · intro hw; change Within tmpAddr.toNat 8 _ at hw; unfold Within at hw
      have := bv_sub_off_add_eq s0.sp k j (by omega) (by omega) (by omega) hsp64
      have htmp : tmpAddr.toNat = s0.sp.toNat - 8 := sp_sub8_toNat s0.sp hsp64; omega
    · exact id
    · intro hst; change Contract.stack eC1 _ at hst; unfold Contract.stack at hst; dsimp only [eC1] at hst
      rw [hs6_sp, sp_sub48_toNat s0.sp hsp64] at hst
      have := bv_sub_off_add_eq s0.sp k j (by omega) (by omega) (by omega) hsp64; omega
  have hfc1_nonstk : ∀ q, ¬Contract.stack e q → fc1.mem.read8 q = m q := by
    intro q hnq
    have hnw : ¬GetCurrentEpoch.spec.writable s6.mem.read8 c1Args q := by
      intro hw; change Within tmpAddr.toNat 8 q at hw; unfold Within at hw
      apply hnq; unfold Contract.stack; rw [hsb]
      have htmp : tmpAddr.toNat = e.state.sp.toNat - 8 := by rw [← hs0_sp]; exact sp_sub8_toNat s0.sp hsp64
      omega
    have hnst : ¬Contract.stack eC1 q := by
      intro hst; apply hnq; unfold Contract.stack at hst ⊢; dsimp only [eC1] at hst
      rw [hs6_sp, sp_sub48_toNat s0.sp hsp64, hs0_sp] at hst; rw [hsb]; omega
    have hG := hGC1; rw [hprojC1] at hG
    exact (hG.unchanged q hnw id hnst).trans (hs6_mem_outside q hnq)
  have hload_fc1 : e.prog.CodeLoaded fc1.mem := by
    refine codeLoaded_of_mem_eq hload0 ?_ hfc1_perm hfc1_lazy
    intro idx hidx
    rw [hfc1_nonstk _ fun hst => by
      apply (hadm.stackApart _ hst).1
      have hbi : (e.prog.base + BitVec.ofNat 64 idx).toNat = e.base.toNat + idx := by
        rw [hProg]; exact bv_add_idx_toNat e.base idx _ he_fit (hcode_len_main ▸ hidx)
      unfold image Within; rw [hText, hbi]; omega]
    exact (hadm.memory _).symm
  have hslot_ne : ∀ k1 k2 j1 j2 : Nat, 8 ≤ k1 → k1 ≤ 48 → 8 ≤ k2 → k2 ≤ 48 → (k1 + 8 ≤ k2 ∨ k2 + 8 ≤ k1) → j1 < 8 → j2 < 8 →
      s0.sp - BitVec.ofNat 64 k1 + BitVec.ofNat 64 j1 ≠ s0.sp - BitVec.ofNat 64 k2 + BitVec.ofNat 64 j2 := by
    intro k1 k2 j1 j2 hk1a hk1b hk2a hk2b hne hj1 hj2 heq
    have h1 := congrArg BitVec.toNat heq
    rw [bv_sub_off_add_eq s0.sp k1 j1 hk1a (by omega) (by omega) hsp64,
      bv_sub_off_add_eq s0.sp k2 j2 hk2a (by omega) (by omega) hsp64] at h1
    omega
  have hslot_fit : ∀ k : Nat, 8 ≤ k → k ≤ 48 → Fits (s0.sp - BitVec.ofNat 64 k).toNat 8 := fun k hk1 hk2 => by
    unfold Fits; have := s0.sp.isLt; bv_omega
  have hfc1_saved29 : fc1.mem.read64 (s0.sp - 48#64) = s0.readReg64 (argReg 29) := by
    rw [read64_eq_of_read8_agree fc1.mem s6.mem _ (fun j hj => hfc1_unch_slot 48 (by omega) (by omega) j hj)]
    rw [hs6_mem, hs4_mem_eq, hs3_mem_eq, hs1_mem_eq]
    rw [read64_eq_of_read8_agree _ (s0.mem.write64 (s0.sp - 48#64) (s0.readReg64 (argReg 29))) _ (fun j hj => by
      rw [read8_write64_ne_of_forall _ _ _ _ (fun j2 hj2 => hslot_ne 48 16 j j2 (by omega) (by omega) (by omega) (by omega) (by omega) hj hj2),
        read8_write64_ne_of_forall _ _ _ _ (fun j2 hj2 => hslot_ne 48 24 j j2 (by omega) (by omega) (by omega) (by omega) (by omega) hj hj2),
        read8_write64_ne_of_forall _ _ _ _ (fun j2 hj2 => hslot_ne 48 32 j j2 (by omega) (by omega) (by omega) (by omega) (by omega) hj hj2),
        read8_write64_ne_of_forall _ _ _ _ (fun j2 hj2 => hslot_ne 48 40 j j2 (by omega) (by omega) (by omega) (by omega) (by omega) hj hj2)])]
    exact read64_write64_self _ _ (hslot_fit 48 (by omega) (by omega)) _
  have hfc1_saved30 : fc1.mem.read64 (s0.sp - 40#64) = s0.readReg64 (argReg 30) := by
    rw [read64_eq_of_read8_agree fc1.mem s6.mem _ (fun j hj => hfc1_unch_slot 40 (by omega) (by omega) j hj)]
    rw [hs6_mem, hs4_mem_eq, hs3_mem_eq, hs1_mem_eq]
    rw [read64_eq_of_read8_agree _ ((s0.mem.write64 (s0.sp - 48#64) (s0.readReg64 (argReg 29))).write64 (s0.sp - 40#64) (s0.readReg64 (argReg 30))) _ (fun j hj => by
      rw [read8_write64_ne_of_forall _ _ _ _ (fun j2 hj2 => hslot_ne 40 16 j j2 (by omega) (by omega) (by omega) (by omega) (by omega) hj hj2),
        read8_write64_ne_of_forall _ _ _ _ (fun j2 hj2 => hslot_ne 40 24 j j2 (by omega) (by omega) (by omega) (by omega) (by omega) hj hj2),
        read8_write64_ne_of_forall _ _ _ _ (fun j2 hj2 => hslot_ne 40 32 j j2 (by omega) (by omega) (by omega) (by omega) (by omega) hj hj2)])]
    exact read64_write64_self _ _ (hslot_fit 40 (by omega) (by omega)) _
  have hfc1_saved_out : fc1.mem.read64 (s0.sp - 32#64) = addr a.out := by
    rw [read64_eq_of_read8_agree fc1.mem s6.mem _ (fun j hj => hfc1_unch_slot 32 (by omega) (by omega) j hj)]
    rw [hs6_mem, hs4_mem_eq, hs3_mem_eq]
    rw [read64_eq_of_read8_agree _ (s1.mem.write64 (s0.sp - 32#64) (addr a.out)) _ (fun j hj => by
      rw [read8_write64_ne_of_forall _ _ _ _ (fun j2 hj2 => hslot_ne 32 16 j j2 (by omega) (by omega) (by omega) (by omega) (by omega) hj hj2),
        read8_write64_ne_of_forall _ _ _ _ (fun j2 hj2 => hslot_ne 32 24 j j2 (by omega) (by omega) (by omega) (by omega) (by omega) hj hj2)])]
    exact read64_write64_self _ _ (hslot_fit 32 (by omega) (by omega)) _
  have hfc1_saved_state : fc1.mem.read64 (s0.sp - 24#64) = addr a.state := by
    rw [read64_eq_of_read8_agree fc1.mem s6.mem _ (fun j hj => hfc1_unch_slot 24 (by omega) (by omega) j hj)]
    rw [hs6_mem, hs4_mem_eq]
    rw [read64_eq_of_read8_agree _ (s3.mem.write64 (s0.sp - 24#64) (addr a.state)) _ (fun j hj => by
      rw [read8_write64_ne_of_forall _ _ _ _ (fun j2 hj2 => hslot_ne 24 16 j j2 (by omega) (by omega) (by omega) (by omega) (by omega) hj hj2)])]
    exact read64_write64_self _ _ (hslot_fit 24 (by omega) (by omega)) _
  have hfc1_saved_scratch : fc1.mem.read64 (s0.sp - 16#64) = addr a.scratch := by
    rw [read64_eq_of_read8_agree fc1.mem s6.mem _ (fun j hj => hfc1_unch_slot 16 (by omega) (by omega) j hj)]
    rw [hs6_mem, hs4_mem_eq]
    exact read64_write64_self _ _ (hslot_fit 16 (by omega) (by omega)) _
  have hfc1_canR : ∀ k : Nat, 8 ≤ k → k ≤ 48 → fc1.mem.canRead (s0.sp - BitVec.ofNat 64 k) 8 = true := fun k hk1 hk2 =>
    canRead_of_perm_mono hfc1_perm hfc1_lazy _ _ (canRead8_of_canRead1 s0.mem _ fun j hj => (hadm.stackPerm _ (hstackIn8 k hk1 (by omega) j hj)).1)
  have hfc1_cs : ∀ k : Nat, 19 ≤ k → k ≤ 28 → fc1.readReg64 (argReg k) = s0.readReg64 (argReg k) := fun k hk1 hk2 =>
    (hRetC1.2.2.1 k hk1 (by omega)).trans (hs6_cs k (Or.inl ⟨hk1, hk2⟩))
  have hfc1_x18 : fc1.readReg64 (argReg 18) = s0.readReg64 (argReg 18) :=
    hRetC1.2.2.2.trans (hs6_cs 18 (Or.inr rfl))
  -- 6: ldp x0, x1, [sp, #24]
  have hf6 : e.prog.fetchMem fc1.mem fc1.pc = some i6 := by
    rw [hfc1_pc, show (24#64 : BitVec 64) = BitVec.ofNat 64 (4 * 6) from rfl,
      hfetchAt 6 (by cases a.preset <;> decide) fc1.mem hload_fc1,
      linkedArr_get_ne5 a.preset e.base c1Base 6 (by cases a.preset <;> decide) (by decide)]
    exact dec_p6 a.preset
  have hspAl6 : checkAddrSPAligned fc1 (.Offset .sp 24#64) = true := by
    unfold checkAddrSPAligned AddrMode.baseReg checkRegSPAligned
    apply beq_iff_eq.mpr; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (15#64 : BitVec 64).toNat = 2 ^ 4 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, hfc1_sp]; exact sp_sub48_aligned16 s0.sp hsp16 hsp64
  have hfc1_cr24 := hfc1_canR 24 (by omega) (by omega)
  have hfc1_cr16 := hfc1_canR 16 (by omega) (by omega)
  let s7 := e.prog.evalInst i6 fc1
  have hs7_eq : s7 = (((fc1.writeReg64 (.gpr 0#5) (addr a.state)).writeReg64 (.gpr 1#5) (addr a.scratch))).advancePC := by
    have hea : evalAddrMode fc1 (.Offset .sp 24#64) = (s0.sp - 24#64, none) := by
      simp [evalAddrMode, State.readReg64, hfc1_sp, bv_sub48_add_24]
    have h24_8 : s0.sp - 24#64 + 8#64 = s0.sp - 16#64 := by bv_omega
    simp only [s7, Arm64.Program.evalInst, execInstWithSvc, execLdp, MemWidth.bytes,
      hea, hspAl6, hfc1_cr24, h24_8, hfc1_cr16, Bool.and_self, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte, Arm64.Memory.readSized, hfc1_saved_state, hfc1_saved_scratch]; rfl
  have hs7_run : s7.status = .Running := by rw [hs7_eq]; exact hfc1_run
  have hs7_pc : s7.pc = e.base + 28#64 := by rw [hs7_eq]; simp [State.advancePC, State.writeReg64]; rw [hfc1_pc]; bv_omega
  have hs7_sp : s7.sp = s0.sp - 48#64 := by rw [hs7_eq]; exact hfc1_sp
  have hs7_mem : s7.mem = fc1.mem := by rw [hs7_eq]; rfl
  have hs7_x0 : s7.readReg64 (.gpr 0#5) = addr a.state := by
    rw [hs7_eq, readReg64_advancePC, writeReg64_readReg64_diff _ 1#5 0#5 _ (by decide)]
    exact writeReg64_readReg64_same _ 0#5 (by decide) _
  have hs7_x1 : s7.readReg64 (.gpr 1#5) = addr a.scratch := by
    rw [hs7_eq, readReg64_advancePC]; exact writeReg64_readReg64_same _ 1#5 (by decide) _
  have hs7_cs : ∀ k : Nat, 19 ≤ k → k ≤ 28 → s7.readReg64 (argReg k) = s0.readReg64 (argReg k) := fun k hk1 hk2 => by
    dsimp only [argReg]
    have hne1 : BitVec.ofNat 5 k ≠ 1#5 := by intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this; omega
    have hne0 : BitVec.ofNat 5 k ≠ 0#5 := by intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this; omega
    rw [hs7_eq, readReg64_advancePC,
      writeReg64_readReg64_diff _ 1#5 (BitVec.ofNat 5 k) (addr a.scratch) hne1,
      writeReg64_readReg64_diff fc1 0#5 (BitVec.ofNat 5 k) (addr a.state) hne0]
    exact hfc1_cs k hk1 hk2
  have hs7_x18 : s7.readReg64 (argReg 18) = s0.readReg64 (argReg 18) := by
    dsimp only [argReg]
    rw [hs7_eq, readReg64_advancePC,
      writeReg64_readReg64_diff _ 1#5 18#5 (addr a.scratch) (by decide),
      writeReg64_readReg64_diff fc1 0#5 18#5 (addr a.state) (by decide)]
    exact hfc1_x18
  -- 7: ldr x9, [x1]
  have hf7 : e.prog.fetchMem s7.mem s7.pc = some i7 := by
    rw [hs7_mem, hs7_pc, show (28#64 : BitVec 64) = BitVec.ofNat 64 (4 * 7) from rfl,
      hfetchAt 7 (by cases a.preset <;> decide) fc1.mem hload_fc1,
      linkedArr_get_ne5 a.preset e.base c1Base 7 (by cases a.preset <;> decide) (by decide)]
    exact dec_p7 a.preset
  have hcanR_scr : fc1.mem.canRead (addr a.scratch) 8 = true :=
    canRead_of_perm_mono hfc1_perm hfc1_lazy _ _ (canRead8_of_canRead1 s0.mem _ fun j hj => by
      apply hadm.readPerm _ (Or.inr (Or.inr ?_))
      unfold Within; rw [addr_add_nat a.scratch j (by unfold Fits at hfit_scr8; omega)]; simp only [addr, BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (by unfold Fits at hfit_scr8; omega)]; omega)
  have hfc1_scr_eq : ∀ p, Within a.scratch 8 p → fc1.mem.read8 p = m p := fun p hp =>
    hfc1_nonstk p fun hst => (hadm.stackApart p hst).2.1 (Or.inr (Or.inr hp))
  have hread_scr : fc1.mem.read64 (addr a.scratch) = BitVec.ofNat 64 (scratchSize m a) :=
    read64_eq_of_agree fc1.mem m a.scratch hfit_scr8 (fun p hp => hfc1_scr_eq p hp)
  let s8 := e.prog.evalInst i7 s7
  have hs8_st := step_ldr_off e.prog s7 9#5 1#5 (by decide) 0#64 (addr a.scratch) (by rw [hs7_x1, BitVec.add_zero]) (hs7_mem ▸ hcanR_scr)
  have hs8_run : s8.status = .Running := hs8_st.2.2.1.trans hs7_run
  have hs8_pc : s8.pc = e.base + 32#64 := by rw [hs8_st.1, hs7_pc]; bv_omega
  have hs8_mem : s8.mem = fc1.mem := hs8_st.2.1.trans hs7_mem
  have hs8_sp : s8.sp = s0.sp - 48#64 := hs8_st.2.2.2.1.trans hs7_sp
  have hs8_x0 : s8.readReg64 (.gpr 0#5) = addr a.state := (hs8_st.2.2.2.2.2.2 0#5 (by decide)).trans hs7_x0
  have hs8_x9 : s8.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (scratchSize m a) := by
    rw [hs8_st.2.2.2.2.2.1, hs7_mem, hread_scr]
  have hs8_cs : ∀ k : Nat, 19 ≤ k → k ≤ 28 → s8.readReg64 (argReg k) = s0.readReg64 (argReg k) := fun k hk1 hk2 =>
    (hs8_st.2.2.2.2.2.2 (BitVec.ofNat 5 k) (by intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this; omega)).trans (hs7_cs k hk1 hk2)
  have hs8_x18 : s8.readReg64 (argReg 18) = s0.readReg64 (argReg 18) :=
    (hs8_st.2.2.2.2.2.2 18#5 (by decide)).trans hs7_x18
  -- 8: sub x9, x9, #8
  have hf8 : e.prog.fetchMem s8.mem s8.pc = some i8 := by
    rw [hs8_mem, hs8_pc, show (32#64 : BitVec 64) = BitVec.ofNat 64 (4 * 8) from rfl,
      hfetchAt 8 (by cases a.preset <;> decide) fc1.mem hload_fc1,
      linkedArr_get_ne5 a.preset e.base c1Base 8 (by cases a.preset <;> decide) (by decide)]
    exact dec_p8 a.preset
  let s9 := e.prog.evalInst i8 s8
  have hs9_st := step_sub_imm e.prog s8 9#5 9#5 (by decide) 8#12
  have hs9_run : s9.status = .Running := hs9_st.2.2.1.trans hs8_run
  have hs9_pc : s9.pc = e.base + 36#64 := by rw [hs9_st.1, hs8_pc]; bv_omega
  have hs9_mem : s9.mem = fc1.mem := hs9_st.2.1.trans hs8_mem
  have hs9_sp : s9.sp = s0.sp - 48#64 := hs9_st.2.2.2.1.trans hs8_sp
  have hs9_x0 : s9.readReg64 (.gpr 0#5) = addr a.state := (hs9_st.2.2.2.2.2.2 0#5 (by decide)).trans hs8_x0
  have hscr_lt64 : scratchSize m a < 2 ^ 64 := by unfold scratchSize; exact u64At_lt m a.scratch
  have hs9_x9 : s9.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (scratchSize m a - 8) := by
    rw [hs9_st.2.2.2.2.2.1, hs8_x9]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : scratchSize m a < 2 ^ 64),
      show ((8#12 : BitVec 12).zeroExtend 64).toNat = 8 from rfl]
    rw [Nat.mod_eq_of_lt (by omega : scratchSize m a - 8 < 2 ^ 64)]
    have : 2 ^ 64 - 8 + scratchSize m a = 2 ^ 64 + (scratchSize m a - 8) := by omega
    rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  have hs9_cs : ∀ k : Nat, 19 ≤ k → k ≤ 28 → s9.readReg64 (argReg k) = s0.readReg64 (argReg k) := fun k hk1 hk2 =>
    (hs9_st.2.2.2.2.2.2 (BitVec.ofNat 5 k) (by intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this; omega)).trans (hs8_cs k hk1 hk2)
  have hs9_x18 : s9.readReg64 (argReg 18) = s0.readReg64 (argReg 18) :=
    (hs9_st.2.2.2.2.2.2 18#5 (by decide)).trans hs8_x18
  -- Preset-specific reads of `validatorsPartOffset` and `validatorsCount` (`s9 -> sPre`)
  have hfc1_st_eq : ∀ p, Within a.state (beaconStateMinBytes a.preset) p → fc1.mem.read8 p = m p := fun p hp =>
    hfc1_nonstk p fun hst => (hadm.stackApart p hst).2.1 (Or.inl hp)
  have hfit_vo : Fits (a.state + validatorsOffset a.preset) 8 := by
    have := hstate_fit; unfold Fits at *; cases hpre_p : a.preset <;> simp [hpre_p, validatorsOffset, beaconStateMinBytes] at * <;> omega
  have hfit_vc : Fits (a.state + validatorsCountOffset a.preset) 8 := by
    have := hstate_fit; unfold Fits at *; cases hpre_p : a.preset <;> simp [hpre_p, validatorsCountOffset, validatorsOffset, beaconStateMinBytes] at * <;> omega
  have hcanR_vo : fc1.mem.canRead (addr (a.state + validatorsOffset a.preset)) 8 = true :=
    canRead_of_perm_mono hfc1_perm hfc1_lazy _ _ (canRead8_of_canRead1 s0.mem _ fun j hj => by
      apply hadm.readPerm _ (Or.inl ?_)
      unfold Within; rw [addr_add_nat _ j (by unfold Fits at hfit_vo; omega)]
      unfold addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit_vo; omega)]
      cases hpre_p : a.preset <;> simp [validatorsOffset, beaconStateMinBytes] <;> omega)
  have hcanR_vc : fc1.mem.canRead (addr (a.state + validatorsCountOffset a.preset)) 8 = true :=
    canRead_of_perm_mono hfc1_perm hfc1_lazy _ _ (canRead8_of_canRead1 s0.mem _ fun j hj => by
      apply hadm.readPerm _ (Or.inl ?_)
      unfold Within; rw [addr_add_nat _ j (by unfold Fits at hfit_vc; omega)]
      unfold addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit_vc; omega)]
      cases hpre_p : a.preset <;> simp [validatorsCountOffset, validatorsOffset, beaconStateMinBytes] <;> omega)
  have hread_vo : fc1.mem.read64 (addr (a.state + validatorsOffset a.preset)) = BitVec.ofNat 64 (validatorsPartOffset m a) := by
    unfold validatorsPartOffset; exact read64_eq_of_agree fc1.mem m _ hfit_vo fun p hp =>
      hfc1_st_eq p (by unfold Within at hp ⊢; cases hpre_p : a.preset <;> simp [hpre_p, validatorsOffset, beaconStateMinBytes] at * <;> omega)
  have hread_vc : fc1.mem.read64 (addr (a.state + validatorsCountOffset a.preset)) = BitVec.ofNat 64 (validatorsCount m a) := by
    unfold validatorsCount; exact read64_eq_of_agree fc1.mem m _ hfit_vc fun p hp =>
      hfc1_st_eq p (by unfold Within at hp ⊢; cases hpre_p : a.preset <;> simp [hpre_p, validatorsCountOffset, validatorsOffset, beaconStateMinBytes] at * <;> omega)
  have hpre : ∃ (sPre : Arm64.State) (evsPre : List Event),
      (∀ fFinal evsRest, DWalk e.prog e.mkEvent 0 sPre fFinal evsRest →
        DWalk e.prog e.mkEvent 0 s9 fFinal (evsPre ++ evsRest)) ∧
      evsPre.length = (match a.preset with | .mainnet => 6 | .minimal => 2) ∧
      evsPre.map Event.pc = fieldsPCs e.base a.preset ∧
      (evsPre.flatMap Event.accesses).filter (fun da => da.write == true) = [] ∧
      (evsPre.flatMap Event.accesses).filter (fun da => da.write == false) =
        [⟨false, addr (a.state + validatorsOffset a.preset), 8⟩,
         ⟨false, addr (a.state + validatorsCountOffset a.preset), 8⟩] ∧
      calls e evsPre = [] ∧
      stackUse e evsPre ≤ 48 ∧
      sPre.status = .Running ∧
      sPre.pc = e.base + BitVec.ofNat 64 (4 * chkBase a.preset) ∧
      sPre.mem = fc1.mem ∧ sPre.sp = s0.sp - 48#64 ∧
      sPre.readReg64 (.gpr 0#5) = addr a.state ∧
      sPre.readReg64 (.gpr 3#5) = BitVec.ofNat 64 (validatorsPartOffset m a) ∧
      sPre.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (validatorsCount m a) ∧
      sPre.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (scratchSize m a - 8) ∧
      (∀ k : Nat, 19 ≤ k → k ≤ 28 → sPre.readReg64 (argReg k) = s0.readReg64 (argReg k)) ∧
      sPre.readReg64 (argReg 18) = s0.readReg64 (argReg 18) := by
    cases hpre_eq : a.preset
    · -- `.mainnet`: 9..14 (`im9..im14`)
      have hfit_st_m : Fits a.state (beaconStateMinBytes .mainnet) := by rw [← hpre_eq]; exact hstate_fit
      have hf9 : e.prog.fetchMem s9.mem s9.pc = some im9 := by
        rw [hs9_mem, hs9_pc, show (36#64 : BitVec 64) = BitVec.ofNat 64 (4 * 9) from rfl,
          hfetchAt 9 (by rw [hpre_eq]; decide) fc1.mem hload_fc1,
          linkedArr_get_ne5 a.preset e.base c1Base 9 (by rw [hpre_eq]; decide) (by decide)]
        rw [← getElem!_pos (c := presetWords a.preset) 9 (by rw [hpre_eq]; decide)]; exact dec_m9 a.preset hpre_eq
      let sm1 := e.prog.evalInst im9 s9
      have hsm1 : sm1.pc = s9.pc + 4#64 ∧ sm1.mem = s9.mem ∧ sm1.status = s9.status ∧ sm1.sp = s9.sp ∧
          sm1.pstate = s9.pstate ∧ sm1.readReg64 (.gpr 16#5) = (0x128#16 : BitVec 16).setWidth 64 ∧
          (∀ k : BitVec 5, k ≠ 16#5 → sm1.readReg64 (.gpr k) = s9.readReg64 (.gpr k)) :=
        step_movz e.prog s9 16#5 (by decide) 0x128#16
      have hsm1_pc : sm1.pc = e.base + 40#64 := by rw [hsm1.1, hs9_pc, BitVec.add_assoc]; rfl
      have hf10 : e.prog.fetchMem sm1.mem sm1.pc = some im10 := by
        rw [hsm1.2.1, hs9_mem, hsm1_pc, show (40#64 : BitVec 64) = BitVec.ofNat 64 (4 * 10) from rfl,
          hfetchAt 10 (by rw [hpre_eq]; decide) fc1.mem hload_fc1,
          linkedArr_get_ne5 a.preset e.base c1Base 10 (by rw [hpre_eq]; decide) (by decide)]
        rw [← getElem!_pos (c := presetWords a.preset) 10 (by rw [hpre_eq]; decide)]; exact dec_m10 a.preset hpre_eq
      let sm2 := e.prog.evalInst im10 sm1
      have hsm2 : sm2.pc = sm1.pc + 4#64 ∧ sm2.mem = sm1.mem ∧ sm2.status = sm1.status ∧ sm2.sp = sm1.sp ∧
          sm2.pstate = sm1.pstate ∧
          sm2.readReg64 (.gpr 16#5) = ((sm1.readReg64 (.gpr 16#5) &&& ~~~(0xffff#64 <<< 16)) ||| (((0x8#16 : BitVec 16).setWidth 64) <<< 16)) ∧
          (∀ k : BitVec 5, k ≠ 16#5 → sm2.readReg64 (.gpr k) = sm1.readReg64 (.gpr k)) :=
        step_movk16 e.prog sm1 16#5 (by decide) 0x8#16
      have hsm2_pc : sm2.pc = e.base + 44#64 := by rw [hsm2.1, hsm1_pc, BitVec.add_assoc]; rfl
      have hsm2_x16 : sm2.readReg64 (.gpr 16#5) = 0x80128#64 := by
        rw [hsm2.2.2.2.2.2.1, hsm1.2.2.2.2.2.1]; decide
      have hsm2_x0 : sm2.readReg64 (.gpr 0#5) = addr a.state := by
        rw [hsm2.2.2.2.2.2.2 0#5 (by decide), hsm1.2.2.2.2.2.2 0#5 (by decide)]; exact hs9_x0
      have hea_m11 : sm2.readReg64 (.gpr 0#5) + sm2.readReg64 (.gpr 16#5) = addr (a.state + 0x80128) := by
        rw [hsm2_x0, hsm2_x16]; exact addr_add_nat a.state 0x80128 (by unfold Fits at hfit_st_m; simp [beaconStateMinBytes] at *; omega)
      have hcanR_m11 : sm2.mem.canRead (addr (a.state + 0x80128)) 8 = true := by
        rw [hsm2.2.1, hsm1.2.1, hs9_mem]; simpa [hpre_eq, validatorsOffset] using hcanR_vo
      have hf11 : e.prog.fetchMem sm2.mem sm2.pc = some im11 := by
        rw [hsm2.2.1, hsm1.2.1, hs9_mem, hsm2_pc, show (44#64 : BitVec 64) = BitVec.ofNat 64 (4 * 11) from rfl,
          hfetchAt 11 (by rw [hpre_eq]; decide) fc1.mem hload_fc1,
          linkedArr_get_ne5 a.preset e.base c1Base 11 (by rw [hpre_eq]; decide) (by decide)]
        rw [← getElem!_pos (c := presetWords a.preset) 11 (by rw [hpre_eq]; decide)]; exact dec_m11 a.preset hpre_eq
      let sm3 := e.prog.evalInst im11 sm2
      have hsm3 : sm3.pc = sm2.pc + 4#64 ∧ sm3.mem = sm2.mem ∧ sm3.status = sm2.status ∧ sm3.sp = sm2.sp ∧
          sm3.pstate = sm2.pstate ∧ sm3.readReg64 (.gpr 3#5) = sm2.mem.read64 (addr (a.state + 0x80128)) ∧
          (∀ k : BitVec 5, k ≠ 3#5 → sm3.readReg64 (.gpr k) = sm2.readReg64 (.gpr k)) :=
        step_ldr_reg e.prog sm2 3#5 0#5 16#5 (by decide) (addr (a.state + 0x80128)) hea_m11 hcanR_m11
      have hsm3_pc : sm3.pc = e.base + 48#64 := by rw [hsm3.1, hsm2_pc, BitVec.add_assoc]; rfl
      have hsm3_x3 : sm3.readReg64 (.gpr 3#5) = BitVec.ofNat 64 (validatorsPartOffset m a) := by
        rw [hsm3.2.2.2.2.2.1, hsm2.2.1, hsm1.2.1, hs9_mem]
        simpa [hpre_eq, validatorsOffset] using hread_vo
      have hf12 : e.prog.fetchMem sm3.mem sm3.pc = some im12 := by
        rw [hsm3.2.1, hsm2.2.1, hsm1.2.1, hs9_mem, hsm3_pc, show (48#64 : BitVec 64) = BitVec.ofNat 64 (4 * 12) from rfl,
          hfetchAt 12 (by rw [hpre_eq]; decide) fc1.mem hload_fc1,
          linkedArr_get_ne5 a.preset e.base c1Base 12 (by rw [hpre_eq]; decide) (by decide)]
        rw [← getElem!_pos (c := presetWords a.preset) 12 (by rw [hpre_eq]; decide)]; exact dec_m12 a.preset hpre_eq
      let sm4 := e.prog.evalInst im12 sm3
      have hsm4 : sm4.pc = sm3.pc + 4#64 ∧ sm4.mem = sm3.mem ∧ sm4.status = sm3.status ∧ sm4.sp = sm3.sp ∧
          sm4.pstate = sm3.pstate ∧ sm4.readReg64 (.gpr 16#5) = (0x130#16 : BitVec 16).setWidth 64 ∧
          (∀ k : BitVec 5, k ≠ 16#5 → sm4.readReg64 (.gpr k) = sm3.readReg64 (.gpr k)) :=
        step_movz e.prog sm3 16#5 (by decide) 0x130#16
      have hsm4_pc : sm4.pc = e.base + 52#64 := by rw [hsm4.1, hsm3_pc, BitVec.add_assoc]; rfl
      have hf13 : e.prog.fetchMem sm4.mem sm4.pc = some im13 := by
        rw [hsm4.2.1, hsm3.2.1, hsm2.2.1, hsm1.2.1, hs9_mem, hsm4_pc, show (52#64 : BitVec 64) = BitVec.ofNat 64 (4 * 13) from rfl,
          hfetchAt 13 (by rw [hpre_eq]; decide) fc1.mem hload_fc1,
          linkedArr_get_ne5 a.preset e.base c1Base 13 (by rw [hpre_eq]; decide) (by decide)]
        rw [← getElem!_pos (c := presetWords a.preset) 13 (by rw [hpre_eq]; decide)]; exact dec_m13 a.preset hpre_eq
      let sm5 := e.prog.evalInst im13 sm4
      have hsm5 : sm5.pc = sm4.pc + 4#64 ∧ sm5.mem = sm4.mem ∧ sm5.status = sm4.status ∧ sm5.sp = sm4.sp ∧
          sm5.pstate = sm4.pstate ∧
          sm5.readReg64 (.gpr 16#5) = ((sm4.readReg64 (.gpr 16#5) &&& ~~~(0xffff#64 <<< 16)) ||| (((0x8#16 : BitVec 16).setWidth 64) <<< 16)) ∧
          (∀ k : BitVec 5, k ≠ 16#5 → sm5.readReg64 (.gpr k) = sm4.readReg64 (.gpr k)) :=
        step_movk16 e.prog sm4 16#5 (by decide) 0x8#16
      have hsm5_pc : sm5.pc = e.base + 56#64 := by rw [hsm5.1, hsm4_pc, BitVec.add_assoc]; rfl
      have hsm5_x16 : sm5.readReg64 (.gpr 16#5) = 0x80130#64 := by
        rw [hsm5.2.2.2.2.2.1, hsm4.2.2.2.2.2.1]; decide
      have hsm5_x0 : sm5.readReg64 (.gpr 0#5) = addr a.state := by
        rw [hsm5.2.2.2.2.2.2 0#5 (by decide), hsm4.2.2.2.2.2.2 0#5 (by decide), hsm3.2.2.2.2.2.2 0#5 (by decide)]
        exact hsm2_x0
      have hea_m14 : sm5.readReg64 (.gpr 0#5) + sm5.readReg64 (.gpr 16#5) = addr (a.state + 0x80130) := by
        rw [hsm5_x0, hsm5_x16]; exact addr_add_nat a.state 0x80130 (by unfold Fits at hfit_st_m; simp [beaconStateMinBytes] at *; omega)
      have hcanR_m14 : sm5.mem.canRead (addr (a.state + 0x80130)) 8 = true := by
        rw [hsm5.2.1, hsm4.2.1, hsm3.2.1, hsm2.2.1, hsm1.2.1, hs9_mem]
        simpa [hpre_eq, validatorsCountOffset, validatorsOffset] using hcanR_vc
      have hf14 : e.prog.fetchMem sm5.mem sm5.pc = some im14 := by
        rw [hsm5.2.1, hsm4.2.1, hsm3.2.1, hsm2.2.1, hsm1.2.1, hs9_mem, hsm5_pc, show (56#64 : BitVec 64) = BitVec.ofNat 64 (4 * 14) from rfl,
          hfetchAt 14 (by rw [hpre_eq]; decide) fc1.mem hload_fc1,
          linkedArr_get_ne5 a.preset e.base c1Base 14 (by rw [hpre_eq]; decide) (by decide)]
        rw [← getElem!_pos (c := presetWords a.preset) 14 (by rw [hpre_eq]; decide)]; exact dec_m14 a.preset hpre_eq
      let sm6 := e.prog.evalInst im14 sm5
      have hsm6 : sm6.pc = sm5.pc + 4#64 ∧ sm6.mem = sm5.mem ∧ sm6.status = sm5.status ∧ sm6.sp = sm5.sp ∧
          sm6.pstate = sm5.pstate ∧ sm6.readReg64 (.gpr 4#5) = sm5.mem.read64 (addr (a.state + 0x80130)) ∧
          (∀ k : BitVec 5, k ≠ 4#5 → sm6.readReg64 (.gpr k) = sm5.readReg64 (.gpr k)) :=
        step_ldr_reg e.prog sm5 4#5 0#5 16#5 (by decide) (addr (a.state + 0x80130)) hea_m14 hcanR_m14
      have hwalk : ∀ fFinal evsRest, DWalk e.prog e.mkEvent 0 sm6 fFinal evsRest →
          DWalk e.prog e.mkEvent 0 s9 fFinal
            ([e.mkEvent im9 s9, e.mkEvent im10 sm1, e.mkEvent im11 sm2,
              e.mkEvent im12 sm3, e.mkEvent im13 sm4, e.mkEvent im14 sm5] ++ evsRest) := by
        intro fFinal evsRest hrest
        simp only [List.cons_append, List.nil_append]
        exact dwalk_dual_step hs9_run hf9 rfl rfl rfl
          (dwalk_dual_step (hsm1.2.2.1.trans hs9_run) hf10 rfl rfl rfl
          (dwalk_dual_step (hsm2.2.2.1.trans (hsm1.2.2.1.trans hs9_run)) hf11 rfl rfl rfl
          (dwalk_dual_step (hsm3.2.2.1.trans (hsm2.2.2.1.trans (hsm1.2.2.1.trans hs9_run))) hf12 rfl rfl rfl
          (dwalk_dual_step (hsm4.2.2.1.trans (hsm3.2.2.1.trans (hsm2.2.2.1.trans (hsm1.2.2.1.trans hs9_run)))) hf13 rfl rfl rfl
          (dwalk_dual_step (hsm5.2.2.1.trans (hsm4.2.2.1.trans (hsm3.2.2.1.trans (hsm2.2.2.1.trans (hsm1.2.2.1.trans hs9_run)))))
            hf14 rfl rfl rfl hrest)))))
      have hsp_all : sm1.sp = s0.sp - 48#64 ∧ sm2.sp = s0.sp - 48#64 ∧ sm3.sp = s0.sp - 48#64 ∧
          sm4.sp = s0.sp - 48#64 ∧ sm5.sp = s0.sp - 48#64 ∧ sm6.sp = s0.sp - 48#64 :=
        ⟨hsm1.2.2.2.1.trans hs9_sp, hsm2.2.2.2.1.trans (hsm1.2.2.2.1.trans hs9_sp),
         hsm3.2.2.2.1.trans (hsm2.2.2.2.1.trans (hsm1.2.2.2.1.trans hs9_sp)),
         hsm4.2.2.2.1.trans (hsm3.2.2.2.1.trans (hsm2.2.2.2.1.trans (hsm1.2.2.2.1.trans hs9_sp))),
         hsm5.2.2.2.1.trans (hsm4.2.2.2.1.trans (hsm3.2.2.2.1.trans (hsm2.2.2.2.1.trans (hsm1.2.2.2.1.trans hs9_sp)))),
         hsm6.2.2.2.1.trans (hsm5.2.2.2.1.trans (hsm4.2.2.2.1.trans (hsm3.2.2.2.1.trans (hsm2.2.2.2.1.trans (hsm1.2.2.2.1.trans hs9_sp)))))⟩
      have hev9  : e.mkEvent im9  s9  = ⟨s9.pc,  s0.sp - 48#64, [], none⟩ := by rw [hMkEv]; dsimp only [hMkEv, mkEvent, im9, dataAccesses]; rw [hs9_sp]
      have hev10 : e.mkEvent im10 sm1 = ⟨sm1.pc, s0.sp - 48#64, [], none⟩ := by rw [hMkEv]; dsimp only [hMkEv, mkEvent, im10, dataAccesses]; rw [hsp_all.1]
      have hev11 : e.mkEvent im11 sm2 = ⟨sm2.pc, s0.sp - 48#64, [⟨false, addr (a.state + 0x80128), 8⟩], none⟩ := by
        rw [hMkEv]; dsimp only [hMkEv, mkEvent, im11, dataAccesses, evalAddrMode, extendVal, MemWidth.bytes]
        rw [hsp_all.2.1, BitVec.shiftLeft_zero, hea_m11]
      have hev12 : e.mkEvent im12 sm3 = ⟨sm3.pc, s0.sp - 48#64, [], none⟩ := by rw [hMkEv]; dsimp only [hMkEv, mkEvent, im12, dataAccesses]; rw [hsp_all.2.2.1]
      have hev13 : e.mkEvent im13 sm4 = ⟨sm4.pc, s0.sp - 48#64, [], none⟩ := by rw [hMkEv]; dsimp only [hMkEv, mkEvent, im13, dataAccesses]; rw [hsp_all.2.2.2.1]
      have hev14 : e.mkEvent im14 sm5 = ⟨sm5.pc, s0.sp - 48#64, [⟨false, addr (a.state + 0x80130), 8⟩], none⟩ := by
        rw [hMkEv]; dsimp only [hMkEv, mkEvent, im14, dataAccesses, evalAddrMode, extendVal, MemWidth.bytes]
        rw [hsp_all.2.2.2.2.1, BitVec.shiftLeft_zero, hea_m14]
      refine ⟨sm6, _, hwalk, by simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hsp_all.2.2.2.2.2, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [List.map_cons, List.map_nil, hMkEv, mkEvent, fieldsPCs, hs9_pc, hsm1_pc, hsm2_pc, hsm3_pc, hsm4_pc, hsm5_pc]
      · simp [hev9, hev10, hev11, hev12, hev13, hev14]
      · simp [hev9, hev10, hev11, hev12, hev13, hev14, validatorsOffset, validatorsCountOffset]
      · simp [calls, hev9, hev10, hev11, hev12, hev13, hev14]
      · refine stackUse_le_of_all _ _ 48 (fun ev hev => by
          rcases List.mem_cons.mp hev with rfl | hev
          · rw [hev9]; dsimp only; rw [hs0_sp]; exact bv_sub_sub48_le48 _
          rcases List.mem_cons.mp hev with rfl | hev
          · rw [hev10]; dsimp only; rw [hs0_sp]; exact bv_sub_sub48_le48 _
          rcases List.mem_cons.mp hev with rfl | hev
          · rw [hev11]; dsimp only; rw [hs0_sp]; exact bv_sub_sub48_le48 _
          rcases List.mem_cons.mp hev with rfl | hev
          · rw [hev12]; dsimp only; rw [hs0_sp]; exact bv_sub_sub48_le48 _
          rcases List.mem_cons.mp hev with rfl | hev
          · rw [hev13]; dsimp only; rw [hs0_sp]; exact bv_sub_sub48_le48 _
          rcases List.mem_cons.mp hev with rfl | hev
          · rw [hev14]; dsimp only; rw [hs0_sp]; exact bv_sub_sub48_le48 _
          · cases hev)
      · exact hsm6.2.2.1.trans (hsm5.2.2.1.trans (hsm4.2.2.1.trans (hsm3.2.2.1.trans (hsm2.2.2.1.trans (hsm1.2.2.1.trans hs9_run)))))
      · rw [hsm6.1, hsm5_pc, chkBase, BitVec.add_assoc]; rfl
      · exact hsm6.2.1.trans (hsm5.2.1.trans (hsm4.2.1.trans (hsm3.2.1.trans (hsm2.2.1.trans (hsm1.2.1.trans hs9_mem)))))
      · rw [hsm6.2.2.2.2.2.2 0#5 (by decide)]; exact hsm5_x0
      · rw [hsm6.2.2.2.2.2.2 3#5 (by decide), hsm5.2.2.2.2.2.2 3#5 (by decide), hsm4.2.2.2.2.2.2 3#5 (by decide)]; exact hsm3_x3
      · rw [hsm6.2.2.2.2.2.1, hsm5.2.1, hsm4.2.1, hsm3.2.1, hsm2.2.1, hsm1.2.1, hs9_mem]
        simpa [hpre_eq, validatorsCountOffset, validatorsOffset] using hread_vc
      · rw [hsm6.2.2.2.2.2.2 9#5 (by decide), hsm5.2.2.2.2.2.2 9#5 (by decide), hsm4.2.2.2.2.2.2 9#5 (by decide),
          hsm3.2.2.2.2.2.2 9#5 (by decide), hsm2.2.2.2.2.2.2 9#5 (by decide), hsm1.2.2.2.2.2.2 9#5 (by decide)]; exact hs9_x9
      · intro k hk1 hk2
        have hne : ∀ n, n < 19 → BitVec.ofNat 5 k ≠ BitVec.ofNat 5 n := fun n hn heq => by
          have := congrArg BitVec.toNat heq; simp [BitVec.toNat_ofNat] at this; omega
        dsimp only [argReg]
        rw [hsm6.2.2.2.2.2.2 _ (hne 4 (by omega)), hsm5.2.2.2.2.2.2 _ (hne 16 (by omega)),
          hsm4.2.2.2.2.2.2 _ (hne 16 (by omega)), hsm3.2.2.2.2.2.2 _ (hne 3 (by omega)),
          hsm2.2.2.2.2.2.2 _ (hne 16 (by omega)), hsm1.2.2.2.2.2.2 _ (hne 16 (by omega))]
        exact hs9_cs k hk1 hk2
      · dsimp only [argReg]
        rw [hsm6.2.2.2.2.2.2 18#5 (by decide), hsm5.2.2.2.2.2.2 18#5 (by decide),
          hsm4.2.2.2.2.2.2 18#5 (by decide), hsm3.2.2.2.2.2.2 18#5 (by decide),
          hsm2.2.2.2.2.2.2 18#5 (by decide), hsm1.2.2.2.2.2.2 18#5 (by decide)]
        exact hs9_x18
    · -- `.minimal`: 9..10 (`in9..in10`)
      have hfit_st_n : Fits a.state (beaconStateMinBytes .minimal) := by rw [← hpre_eq]; exact hstate_fit
      have hf9 : e.prog.fetchMem s9.mem s9.pc = some in9 := by
        rw [hs9_mem, hs9_pc, show (36#64 : BitVec 64) = BitVec.ofNat 64 (4 * 9) from rfl,
          hfetchAt 9 (by rw [hpre_eq]; decide) fc1.mem hload_fc1,
          linkedArr_get_ne5 a.preset e.base c1Base 9 (by rw [hpre_eq]; decide) (by decide)]
        rw [← getElem!_pos (c := presetWords a.preset) 9 (by rw [hpre_eq]; decide)]; exact dec_n9 a.preset hpre_eq
      have hea_n9 : s9.readReg64 (.gpr 0#5) + 0x1128#64 = addr (a.state + 0x1128) := by
        rw [hs9_x0]; exact addr_add_nat a.state 0x1128 (by unfold Fits at hfit_st_n; simp [beaconStateMinBytes] at *; omega)
      have hcanR_n9 : s9.mem.canRead (addr (a.state + 0x1128)) 8 = true := by
        rw [hs9_mem]; simpa [hpre_eq, validatorsOffset] using hcanR_vo
      let sn1 := e.prog.evalInst in9 s9
      have hsn1 : sn1.pc = s9.pc + 4#64 ∧ sn1.mem = s9.mem ∧ sn1.status = s9.status ∧ sn1.sp = s9.sp ∧
          sn1.pstate = s9.pstate ∧ sn1.readReg64 (.gpr 3#5) = s9.mem.read64 (addr (a.state + 0x1128)) ∧
          (∀ k : BitVec 5, k ≠ 3#5 → sn1.readReg64 (.gpr k) = s9.readReg64 (.gpr k)) :=
        step_ldr_off e.prog s9 3#5 0#5 (by decide) 0x1128#64 (addr (a.state + 0x1128)) hea_n9 hcanR_n9
      have hsn1_pc : sn1.pc = e.base + 40#64 := by rw [hsn1.1, hs9_pc, BitVec.add_assoc]; rfl
      have hea_n10 : sn1.readReg64 (.gpr 0#5) + 0x1130#64 = addr (a.state + 0x1130) := by
        rw [hsn1.2.2.2.2.2.2 0#5 (by decide), hs9_x0]
        exact addr_add_nat a.state 0x1130 (by unfold Fits at hfit_st_n; simp [beaconStateMinBytes] at *; omega)
      have hcanR_n10 : sn1.mem.canRead (addr (a.state + 0x1130)) 8 = true := by
        rw [hsn1.2.1, hs9_mem]; simpa [hpre_eq, validatorsCountOffset, validatorsOffset] using hcanR_vc
      have hf10 : e.prog.fetchMem sn1.mem sn1.pc = some in10 := by
        rw [hsn1.2.1, hs9_mem, hsn1_pc, show (40#64 : BitVec 64) = BitVec.ofNat 64 (4 * 10) from rfl,
          hfetchAt 10 (by rw [hpre_eq]; decide) fc1.mem hload_fc1,
          linkedArr_get_ne5 a.preset e.base c1Base 10 (by rw [hpre_eq]; decide) (by decide)]
        rw [← getElem!_pos (c := presetWords a.preset) 10 (by rw [hpre_eq]; decide)]; exact dec_n10 a.preset hpre_eq
      let sn2 := e.prog.evalInst in10 sn1
      have hsn2 : sn2.pc = sn1.pc + 4#64 ∧ sn2.mem = sn1.mem ∧ sn2.status = sn1.status ∧ sn2.sp = sn1.sp ∧
          sn2.pstate = sn1.pstate ∧ sn2.readReg64 (.gpr 4#5) = sn1.mem.read64 (addr (a.state + 0x1130)) ∧
          (∀ k : BitVec 5, k ≠ 4#5 → sn2.readReg64 (.gpr k) = sn1.readReg64 (.gpr k)) :=
        step_ldr_off e.prog sn1 4#5 0#5 (by decide) 0x1130#64 (addr (a.state + 0x1130)) hea_n10 hcanR_n10
      have hwalk : ∀ fFinal evsRest, DWalk e.prog e.mkEvent 0 sn2 fFinal evsRest →
          DWalk e.prog e.mkEvent 0 s9 fFinal ([e.mkEvent in9 s9, e.mkEvent in10 sn1] ++ evsRest) := by
        intro fFinal evsRest hrest
        simp only [List.cons_append, List.nil_append]
        exact dwalk_dual_step hs9_run hf9 rfl rfl rfl
          (dwalk_dual_step (hsn1.2.2.1.trans hs9_run) hf10 rfl rfl rfl hrest)
      have hsp1 : sn1.sp = s0.sp - 48#64 := hsn1.2.2.2.1.trans hs9_sp
      have hsp2 : sn2.sp = s0.sp - 48#64 := hsn2.2.2.2.1.trans hsp1
      have hev9 : e.mkEvent in9 s9 = ⟨s9.pc, s0.sp - 48#64, [⟨false, addr (a.state + 0x1128), 8⟩], none⟩ := by
        rw [hMkEv]; dsimp only [mkEvent, in9, dataAccesses, evalAddrMode, MemWidth.bytes]; rw [hs9_sp, hea_n9]
      have hev10 : e.mkEvent in10 sn1 = ⟨sn1.pc, s0.sp - 48#64, [⟨false, addr (a.state + 0x1130), 8⟩], none⟩ := by
        rw [hMkEv]; dsimp only [mkEvent, in10, dataAccesses, evalAddrMode, MemWidth.bytes]; rw [hsp1, hea_n10]
      refine ⟨sn2, _, hwalk, by simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hsp2, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [List.map_cons, List.map_nil, hMkEv, mkEvent, fieldsPCs, hs9_pc, hsn1_pc]
      · simp [hev9, hev10]
      · simp [hev9, hev10, validatorsOffset, validatorsCountOffset]
      · simp [calls, hev9, hev10]
      · refine stackUse_le_of_all _ _ 48 (fun ev hev => by
          rcases List.mem_cons.mp hev with rfl | hev
          · rw [hev9]; dsimp only; rw [hs0_sp]; exact bv_sub_sub48_le48 _
          rcases List.mem_cons.mp hev with rfl | hev
          · rw [hev10]; dsimp only; rw [hs0_sp]; exact bv_sub_sub48_le48 _
          · cases hev)
      · exact hsn2.2.2.1.trans (hsn1.2.2.1.trans hs9_run)
      · rw [hsn2.1, hsn1_pc, chkBase, BitVec.add_assoc]; rfl
      · exact hsn2.2.1.trans (hsn1.2.1.trans hs9_mem)
      · rw [hsn2.2.2.2.2.2.2 0#5 (by decide), hsn1.2.2.2.2.2.2 0#5 (by decide)]; exact hs9_x0
      · rw [hsn2.2.2.2.2.2.2 3#5 (by decide), hsn1.2.2.2.2.2.1, hs9_mem]
        simpa [hpre_eq, validatorsOffset] using hread_vo
      · rw [hsn2.2.2.2.2.2.1, hsn1.2.1, hs9_mem]
        simpa [hpre_eq, validatorsCountOffset, validatorsOffset] using hread_vc
      · rw [hsn2.2.2.2.2.2.2 9#5 (by decide), hsn1.2.2.2.2.2.2 9#5 (by decide)]; exact hs9_x9
      · intro k hk1 hk2
        have hne : ∀ n, n < 19 → BitVec.ofNat 5 k ≠ BitVec.ofNat 5 n := fun n hn heq => by
          have := congrArg BitVec.toNat heq; simp [BitVec.toNat_ofNat] at this; omega
        dsimp only [argReg]
        rw [hsn2.2.2.2.2.2.2 _ (hne 4 (by omega)), hsn1.2.2.2.2.2.2 _ (hne 3 (by omega))]
        exact hs9_cs k hk1 hk2
      · dsimp only [argReg]
        rw [hsn2.2.2.2.2.2.2 18#5 (by decide), hsn1.2.2.2.2.2.2 18#5 (by decide)]; exact hs9_x18
  rcases hpre with ⟨sPre, evsPre, hwalkPre, hlenPre, hpcPre, hwPre, hrPre, hcallsPre, hstkPre,
    hpre_run, hpre_pc, hpre_mem, hpre_sp, hpre_x0, hpre_x3, hpre_x4, hpre_x9, hpre_cs, hpre_x18⟩
  -- Shared check block: `chkBase a.preset + 0 .. +4`
  have hk_lt : ∀ j, j ≤ 7 → chkBase a.preset + j < (presetWords a.preset).size := fun j hj => by
    cases a.preset <;> simp [chkBase, presetWords_size] <;> omega
  have hne_5 : ∀ j, j ≤ 7 → chkBase a.preset + j ≠ 5 := fun j hj => by
    cases a.preset <;> simp [chkBase] <;> omega
  -- +0: add x3, x0, x3
  have hf_c0 : e.prog.fetchMem sPre.mem sPre.pc = some sAddBase := by
    rw [hpre_mem, hpre_pc, show chkBase a.preset = chkBase a.preset + 0 from rfl,
      fetch_at e a.preset c1Base fc1.mem hProg hload_fc1 _ (hk_lt 0 (by omega)),
      linkedArr_get_ne5 a.preset e.base c1Base _ (hk_lt 0 (by omega)) (hne_5 0 (by omega))]
    exact dec_chk a.preset 0 (by omega)
  let sc1 := e.prog.evalInst sAddBase sPre
  have hsc1 := step_add_shift e.prog sPre 3#5 0#5 3#5 (by decide)
  have hsc1_pc : sc1.pc = e.base + BitVec.ofNat 64 (4 * (chkBase a.preset + 1)) := by
    rw [hsc1.1, hpre_pc]; exact pc_step e.base (chkBase a.preset)
  have hsc1_x3 : sc1.readReg64 (.gpr 3#5) = addr (validatorAddr m a 0) := by
    rw [hsc1.2.2.2.2.2.1, hpre_x0, hpre_x3]; unfold validatorAddr validatorAddrAt validatorsPartOffset; rw [Nat.mul_zero, Nat.add_zero]
    exact (addr_add_uncond a.state (validatorsPartOffset m a)).symm
  -- +1: ubfm x10, x4, #61, #60
  have hf_c1 : e.prog.fetchMem sc1.mem sc1.pc = some sUbfmReq := by
    rw [hsc1.2.1, hpre_mem, hsc1_pc, fetch_at e a.preset c1Base fc1.mem hProg hload_fc1 _ (hk_lt 1 (by omega)),
      linkedArr_get_ne5 a.preset e.base c1Base _ (hk_lt 1 (by omega)) (hne_5 1 (by omega))]
    exact dec_chk a.preset 1 (by omega)
  let sc2 := e.prog.evalInst sUbfmReq sc1
  have hsc2 := step_ubfm_lsl3 e.prog sc1 10#5 4#5 (by decide)
  have hsc2_pc : sc2.pc = e.base + BitVec.ofNat 64 (4 * (chkBase a.preset + 2)) := by
    rw [hsc2.1, hsc1_pc]; exact pc_step e.base (chkBase a.preset + 1)
  have hsc2_x10 : sc2.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (8 * validatorsCount m a) := by
    rw [hsc2.2.2.2.2.2.1, hsc1.2.2.2.2.2.2 4#5 (by decide), hpre_x4, bv64_lsl3_eq]
  -- +2: add x10, x10, #24
  have hf_c2 : e.prog.fetchMem sc2.mem sc2.pc = some sAddReq := by
    rw [hsc2.2.1, hsc1.2.1, hpre_mem, hsc2_pc, fetch_at e a.preset c1Base fc1.mem hProg hload_fc1 _ (hk_lt 2 (by omega)),
      linkedArr_get_ne5 a.preset e.base c1Base _ (hk_lt 2 (by omega)) (hne_5 2 (by omega))]
    exact dec_chk a.preset 2 (by omega)
  let sc3 := e.prog.evalInst sAddReq sc2
  have hsc3 := step_add_imm e.prog sc2 10#5 10#5 (by decide) 24#12
  have hsc3_pc : sc3.pc = e.base + BitVec.ofNat 64 (4 * (chkBase a.preset + 3)) := by
    rw [hsc3.1, hsc2_pc]; exact pc_step e.base (chkBase a.preset + 2)
  have hsc3_x10 : sc3.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (8 * validatorsCount m a + 24) := by
    rw [hsc3.2.2.2.2.2.1, hsc2_x10]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, show ((24#12 : BitVec 12).zeroExtend 64).toNat = 24 from rfl]
    have h8vc_lt : 8 * validatorsCount m a + 24 < 2 ^ 64 := by
      have := hfit_part; unfold Fits validatorMemBytes at *
      cases hvc0 : validatorsCount m a <;> omega
    rw [Nat.mod_eq_of_lt (by omega : 8 * validatorsCount m a < 2 ^ 64),
      Nat.mod_eq_of_lt h8vc_lt]
  -- +3: subs xzr, x9, x10
  have hf_c3 : e.prog.fetchMem sc3.mem sc3.pc = some sCmpScr := by
    rw [hsc3.2.1, hsc2.2.1, hsc1.2.1, hpre_mem, hsc3_pc, fetch_at e a.preset c1Base fc1.mem hProg hload_fc1 _ (hk_lt 3 (by omega)),
      linkedArr_get_ne5 a.preset e.base c1Base _ (hk_lt 3 (by omega)) (hne_5 3 (by omega))]
    exact dec_chk a.preset 3 (by omega)
  let sc4 := e.prog.evalInst sCmpScr sc3
  have hsc4 := step_subs_xzr e.prog sc3 9#5 10#5
  have hsc4_pc : sc4.pc = e.base + BitVec.ofNat 64 (4 * (chkBase a.preset + 4)) := by
    rw [hsc4.1, hsc3_pc]; exact pc_step e.base (chkBase a.preset + 3)
  have hsc4_x9 : sc4.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (scratchSize m a - 8) := by
    rw [hsc4.2.2.2.2.2 9#5, hsc3.2.2.2.2.2.2 9#5 (by decide), hsc2.2.2.2.2.2.2 9#5 (by decide),
      hsc1.2.2.2.2.2.2 9#5 (by decide)]; exact hpre_x9
  have hsc4_x10 : sc4.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (8 * validatorsCount m a + 24) := by
    rw [hsc4.2.2.2.2.2 10#5]; exact hsc3_x10
  have hsc4_cc : ConditionHolds .CC sc4.pstate = decide (scratchSize m a < requiredScratchSize m a) := by
    rw [hsc4.2.2.2.2.1, ← hsc4.2.2.2.2.2 9#5, ← hsc4.2.2.2.2.2 10#5, hsc4_x9, hsc4_x10, cmp_cc_flag]
    have h8vc_lt : 8 * validatorsCount m a + 24 < 2 ^ 64 := by
      have := hfit_part; unfold Fits validatorMemBytes at *
      cases hvc0 : validatorsCount m a <;> omega
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : scratchSize m a - 8 < 2 ^ 64),
      Nat.mod_eq_of_lt h8vc_lt]
    have hiff : (scratchSize m a - 8 < 8 * validatorsCount m a + 24) ↔
        (scratchSize m a < requiredScratchSize m a) := by
      have h8 := hscr_ge8; unfold requiredScratchSize; omega
    exact Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using hiff)
  -- +4: b.cc +0x6c
  have hf_c4 : e.prog.fetchMem sc4.mem sc4.pc = some sBccSmall := by
    rw [hsc4.2.1, hsc3.2.1, hsc2.2.1, hsc1.2.1, hpre_mem, hsc4_pc, fetch_at e a.preset c1Base fc1.mem hProg hload_fc1 _ (hk_lt 4 (by omega)),
      linkedArr_get_ne5 a.preset e.base c1Base _ (hk_lt 4 (by omega)) (hne_5 4 (by omega))]
    exact dec_chk a.preset 4 (by omega)
  let sc5 := e.prog.evalInst sBccSmall sc4
  have hsc5 := step_bcond e.prog sc4 .CC 0x6c#64
  have hsc5_run : sc5.status = .Running :=
    hsc5.2.2.1.trans (hsc4.2.2.1.trans (hsc3.2.2.1.trans (hsc2.2.2.1.trans (hsc1.2.2.1.trans hpre_run))))
  have hsc5_mem : sc5.mem = fc1.mem :=
    hsc5.2.1.trans (hsc4.2.1.trans (hsc3.2.1.trans (hsc2.2.1.trans (hsc1.2.1.trans hpre_mem))))
  have hsc5_sp : sc5.sp = s0.sp - 48#64 :=
    hsc5.2.2.2.1.trans (hsc4.2.2.2.1.trans (hsc3.2.2.2.1.trans (hsc2.2.2.2.1.trans (hsc1.2.2.2.1.trans hpre_sp))))
  have hsc5_x3 : sc5.readReg64 (.gpr 3#5) = addr (validatorAddr m a 0) := by
    rw [hsc5.2.2.2.2.2 3#5, hsc4.2.2.2.2.2 3#5, hsc3.2.2.2.2.2.2 3#5 (by decide),
      hsc2.2.2.2.2.2.2 3#5 (by decide)]; exact hsc1_x3
  have hsc5_x4 : sc5.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (validatorsCount m a) := by
    rw [hsc5.2.2.2.2.2 4#5, hsc4.2.2.2.2.2 4#5, hsc3.2.2.2.2.2.2 4#5 (by decide),
      hsc2.2.2.2.2.2.2 4#5 (by decide), hsc1.2.2.2.2.2.2 4#5 (by decide)]; exact hpre_x4
  have hsc5_cs : ∀ k : Nat, 19 ≤ k → k ≤ 28 → sc5.readReg64 (argReg k) = s0.readReg64 (argReg k) := fun k hk1 hk2 => by
    have hne : ∀ n, n < 19 → BitVec.ofNat 5 k ≠ BitVec.ofNat 5 n := fun n hn heq => by
      have := congrArg BitVec.toNat heq; simp [BitVec.toNat_ofNat] at this; omega
    dsimp only [argReg]
    rw [hsc5.2.2.2.2.2 _, hsc4.2.2.2.2.2 _, hsc3.2.2.2.2.2.2 _ (hne 10 (by omega)),
      hsc2.2.2.2.2.2.2 _ (hne 10 (by omega)), hsc1.2.2.2.2.2.2 _ (hne 3 (by omega))]
    exact hpre_cs k hk1 hk2
  have hsc5_x18 : sc5.readReg64 (argReg 18) = s0.readReg64 (argReg 18) := by
    dsimp only [argReg]
    rw [hsc5.2.2.2.2.2 18#5, hsc4.2.2.2.2.2 18#5, hsc3.2.2.2.2.2.2 18#5 (by decide),
      hsc2.2.2.2.2.2.2 18#5 (by decide), hsc1.2.2.2.2.2.2 18#5 (by decide)]; exact hpre_x18
  -- Common event helpers (`s0..s5`, `fc1..s9`, `sc1..sc5`)
  have hsp_mid : sc1.sp = s0.sp - 48#64 ∧ sc2.sp = s0.sp - 48#64 ∧ sc3.sp = s0.sp - 48#64 ∧ sc4.sp = s0.sp - 48#64 :=
    ⟨hsc1.2.2.2.1.trans hpre_sp, hsc2.2.2.2.1.trans (hsc1.2.2.2.1.trans hpre_sp),
     hsc3.2.2.2.1.trans (hsc2.2.2.2.1.trans (hsc1.2.2.2.1.trans hpre_sp)),
     hsc4.2.2.2.1.trans (hsc3.2.2.2.1.trans (hsc2.2.2.2.1.trans (hsc1.2.2.2.1.trans hpre_sp)))⟩
  have hevs0_4_acc :
      (e.mkEvent i0 s0).accesses = [{ write := true, address := s0.sp - 48#64, bytes := 8 },
                                    { write := true, address := s0.sp - 40#64, bytes := 8 }] ∧
      (e.mkEvent i1 s1).accesses = [] ∧
      (e.mkEvent i2 s2).accesses = [{ write := true, address := s0.sp - 32#64, bytes := 8 }] ∧
      (e.mkEvent i3 s3).accesses = [{ write := true, address := s0.sp - 24#64, bytes := 8 },
                                    { write := true, address := s0.sp - 16#64, bytes := 8 }] ∧
      (e.mkEvent i4 s4).accesses = [] := by
    rw [hMkEv]
    have hs0_sp' : s0.readReg64 .sp = s0.sp := rfl
    have hs2_sp' : s2.readReg64 .sp = s0.sp - 48#64 := hs2_sp
    have hs3_sp' : s3.readReg64 .sp = s0.sp - 48#64 := hs3_sp
    dsimp only [mkEvent, dataAccesses, i0, i1, i2, i3, i4, evalAddrMode, Arm64.MemWidth.bytes]
    rw [hs0_sp', hs2_sp', hs3_sp', bv_add_neg48_eq, bv_sub48_add_8, bv_sub48_add_16, bv_sub48_add_24, bv_sub_24_8]
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hev6_acc : (e.mkEvent i6 fc1).accesses =
      [{ write := false, address := s0.sp - 24#64, bytes := 8 },
       { write := false, address := s0.sp - 16#64, bytes := 8 }] := by
    rw [hMkEv]; have hsp' : fc1.readReg64 .sp = s0.sp - 48#64 := hfc1_sp
    simp only [mkEvent, dataAccesses, evalAddrMode, Arm64.MemWidth.bytes, Bool.false_eq_true, ↓reduceIte]
    rw [hsp', bv_sub48_add_24, bv_sub_24_8 s0.sp]
  have hev7_acc : (e.mkEvent i7 s7).accesses = [{ write := false, address := addr a.scratch, bytes := 8 }] := by
    rw [hMkEv]; dsimp only [mkEvent, i7, dataAccesses, evalAddrMode, Arm64.MemWidth.bytes]
    rw [hs7_x1, BitVec.add_zero]
  have hev8_acc  : (e.mkEvent i8 s8).accesses = [] := by rw [hMkEv]; rfl
  have hevc0_acc : (e.mkEvent sAddBase sPre).accesses = [] := by rw [hMkEv]; rfl
  have hevc1_acc : (e.mkEvent sUbfmReq sc1).accesses = [] := by rw [hMkEv]; rfl
  have hevc2_acc : (e.mkEvent sAddReq sc2).accesses = [] := by rw [hMkEv]; rfl
  have hevc3_acc : (e.mkEvent sCmpScr sc3).accesses = [] := by rw [hMkEv]; rfl
  have hevc4_acc : (e.mkEvent sBccSmall sc4).accesses = [] := by rw [hMkEv]; rfl
  have hin_stk (obs : Contract.Env) (cover : ∀ p, Contract.stack e p → Contract.stack obs p) : ∀ (addr : BitVec 64), (∀ j < 8, Contract.stack e (addr + BitVec.ofNat 64 j)) →
      (DataAccess.addresses ⟨true, addr, 8⟩).filter (fun p => !decide (Contract.stack obs p) && !decide (image obs p)) = [] ∧
      (DataAccess.addresses ⟨false, addr, 8⟩).filter (fun p => !decide (Contract.stack obs p) && !decide (image obs p)) = [] := by
    intro addr haddr
    have hempty : ∀ w : Bool,
        (DataAccess.addresses ⟨w, addr, 8⟩).filter (fun p => !decide (Contract.stack obs p) && !decide (image obs p)) = [] := by
      intro w; rw [List.filter_eq_nil_iff]; intro p hp
      simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
      rcases hp with ⟨j, hj, rfl⟩; simp [cover _ (haddr j hj)]
    exact ⟨hempty true, hempty false⟩
  have hstk_drop_c1_r (obs : Contract.Env) (cover : ∀ p, Contract.stack e p → Contract.stack obs p) :
      ((DataAccess.addresses ⟨false, s6.sp - 16#64, 8⟩).filter (fun p => !decide (Contract.stack obs p) && !decide (image obs p))) = [] ∧
      ((DataAccess.addresses ⟨false, s6.sp - 8#64, 8⟩).filter (fun p => !decide (Contract.stack obs p) && !decide (image obs p))) = [] := by
    refine ⟨?_, ?_⟩
    · rw [hs6_sp, bv_sub48_sub16]; exact (hin_stk obs cover _ (hstackIn8 64 (by omega) (by omega))).2
    · rw [hs6_sp, bv_sub48_sub8]; exact (hin_stk obs cover _ (hstackIn8 56 (by omega) (by omega))).2
  have hstk_drop_c1_w (obs : Contract.Env) (cover : ∀ p, Contract.stack e p → Contract.stack obs p) :
      ((DataAccess.addresses ⟨true, s6.sp - 16#64, 8⟩).filter (fun p => !decide (Contract.stack obs p) && !decide (image obs p))) = [] ∧
      ((DataAccess.addresses ⟨true, s6.sp - 8#64, 8⟩).filter (fun p => !decide (Contract.stack obs p) && !decide (image obs p))) = [] ∧
      ((DataAccess.addresses ⟨true, s6.readReg64 (argReg 1), 8⟩).filter (fun p => !decide (Contract.stack obs p) && !decide (image obs p))) = [] := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hs6_sp, bv_sub48_sub16]; exact (hin_stk obs cover _ (hstackIn8 64 (by omega) (by omega))).1
    · rw [hs6_sp, bv_sub48_sub8]; exact (hin_stk obs cover _ (hstackIn8 56 (by omega) (by omega))).1
    · rw [hs6_x1]; exact (hin_stk obs cover _ (hstackIn8 8 (by omega) (by omega))).1
  have hc1_stk : ∀ ev' ∈ evsC1, (e.state.sp - ev'.low).toNat ≤ 64 := by
    intro ev' hev'
    have hsu16 : Contract.stackUse eC1 evsC1 ≤ 16 := by
      have hs := hGC1.stack
      rw [hprojC1] at hs
      simpa [project, GetCurrentEpoch.spec, GetCurrentEpoch.stackBytes] using hs
    have hle16 := mem_stackUse_le_of_foldl hsu16 ev' hev'
    change (eC1.state.sp - ev'.low).toNat ≤ 16 at hle16
    dsimp only [eC1] at hle16; rw [hs6_sp] at hle16; exact bv_sub_sub48_le16 e.state.sp ev'.low hle16
  have hcalls_c1 : evsC1.filterMap (fun ev => ev.target.map e.calleeName) = ["lantern_compute_epoch_at_slot"] := by
    have hmap : evsC1.map (fun ev => ev.target.map e.calleeName) =
        [none, none, none, some "lantern_compute_epoch_at_slot", none, none, none, none, none, none, none] := by
      have hcm : evsC1.map (fun ev => ev.target.map e.calleeName) =
          (evsC1.map Event.target).map (Option.map e.calleeName) := by
        induction evsC1 with | nil => rfl | cons x xs _ => simp
      rw [hcm, hc1_tgts]; simp [Option.map, hName3]
    have hfm : evsC1.filterMap (fun ev => ev.target.map e.calleeName) =
        (evsC1.map (fun ev => ev.target.map e.calleeName)).filterMap id := by
      induction evsC1 with
      | nil => rfl
      | cons x xs ih => simp [List.filterMap_cons]
    rw [hfm, hmap]; rfl
  have hcalls_pre5 : ([e.mkEvent i0 s0, e.mkEvent i1 s1, e.mkEvent i2 s2, e.mkEvent i3 s3, e.mkEvent i4 s4, e.mkEvent i5 s5]).filterMap
      (fun ev => ev.target.map e.calleeName) = ["lantern_get_current_epoch"] := by
    have ht0 : (e.mkEvent i0 s0).target = none := by rw [hMkEv]; rfl
    have ht1 : (e.mkEvent i1 s1).target = none := by rw [hMkEv]; rfl
    have ht2 : (e.mkEvent i2 s2).target = none := by rw [hMkEv]; rfl
    have ht3 : (e.mkEvent i3 s3).target = none := by rw [hMkEv]; rfl
    have ht4 : (e.mkEvent i4 s4).target = none := by rw [hMkEv]; rfl
    have ht5 : (e.mkEvent i5 s5).target = some c1Base := by
      rw [hMkEv]; dsimp only [mkEvent, i5]; rw [hs5_pc]; exact congrArg some (callReach_add hReach1)
    simp [ht0, ht1, ht2, ht3, ht4, ht5, hName1]
  have hcalls_68 : ([e.mkEvent i6 fc1, e.mkEvent i7 s7, e.mkEvent i8 s8]).filterMap
      (fun ev => ev.target.map e.calleeName) = [] := by rw [hMkEv]; rfl
  have hcalls_c04 : ([e.mkEvent sAddBase sPre, e.mkEvent sUbfmReq sc1, e.mkEvent sAddReq sc2,
      e.mkEvent sCmpScr sc3, e.mkEvent sBccSmall sc4]).filterMap
      (fun ev => ev.target.map e.calleeName) = [] := by rw [hMkEv]; rfl
  have hcallsPre' : evsPre.filterMap (fun ev => ev.target.map e.calleeName) = [] := hcallsPre
  have hstk_pre5 : ∀ ev ∈ [e.mkEvent i0 s0, e.mkEvent i1 s1, e.mkEvent i2 s2, e.mkEvent i3 s3, e.mkEvent i4 s4, e.mkEvent i5 s5],
      (e.state.sp - ev.low).toNat ≤ 64 := by
    intro ev hev; rw [hMkEv] at hev
    rcases List.mem_cons.mp hev with rfl | hev; · exact bv_sub_self_le64 _
    rcases List.mem_cons.mp hev with rfl | hev; · dsimp only [mkEvent]; rw [hs1_sp]; exact bv_sub_sub48_48 _
    rcases List.mem_cons.mp hev with rfl | hev; · dsimp only [mkEvent]; rw [hs2_sp]; exact bv_sub_sub48_48 _
    rcases List.mem_cons.mp hev with rfl | hev; · dsimp only [mkEvent]; rw [hs3_sp]; exact bv_sub_sub48_48 _
    rcases List.mem_cons.mp hev with rfl | hev; · dsimp only [mkEvent]; rw [hs4_sp]; exact bv_sub_sub48_48 _
    rcases List.mem_cons.mp hev with rfl | hev; · dsimp only [mkEvent]; rw [hs5_sp]; exact bv_sub_sub48_48 _
    · cases hev
  have hstk_mid : ∀ ev ∈ ([e.mkEvent i6 fc1, e.mkEvent i7 s7, e.mkEvent i8 s8] ++ evsPre ++
      [e.mkEvent sAddBase sPre, e.mkEvent sUbfmReq sc1, e.mkEvent sAddReq sc2,
       e.mkEvent sCmpScr sc3, e.mkEvent sBccSmall sc4]),
      (e.state.sp - ev.low).toNat ≤ 64 := by
    intro ev hev
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with ((rfl | rfl | rfl) | hevp) | (rfl | rfl | rfl | rfl | rfl)
    · rw [hMkEv]; dsimp only [mkEvent]; rw [hfc1_sp]; exact bv_sub_sub48_48 _
    · rw [hMkEv]; dsimp only [mkEvent]; rw [hs7_sp]; exact bv_sub_sub48_48 _
    · rw [hMkEv]; dsimp only [mkEvent]; rw [hs8_sp]; exact bv_sub_sub48_48 _
    · exact Nat.le_trans (mem_stackUse_le_of_foldl hstkPre ev hevp) (by omega)
    · rw [hMkEv]; dsimp only [mkEvent]; rw [hpre_sp]; exact bv_sub_sub48_48 _
    · rw [hMkEv]; dsimp only [mkEvent]; rw [hsp_mid.1]; exact bv_sub_sub48_48 _
    · rw [hMkEv]; dsimp only [mkEvent]; rw [hsp_mid.2.1]; exact bv_sub_sub48_48 _
    · rw [hMkEv]; dsimp only [mkEvent]; rw [hsp_mid.2.2.1]; exact bv_sub_sub48_48 _
    · rw [hMkEv]; dsimp only [mkEvent]; rw [hsp_mid.2.2.2]; exact bv_sub_sub48_48 _
  have hreads_c1 : (evsC1.flatMap Event.accesses).filter (fun da => da.write == false) =
      [{ write := false, address := addr (a.state + 48), bytes := 8 },
       { write := false, address := s6.sp - 16#64, bytes := 8 },
       { write := false, address := s6.sp - 8#64, bytes := 8 }] := by
    rw [hc1_reads, hs6_x0, ← addr_add_uncond a.state 48]
  have hbuild_full_walk : ∀ (fFinal : Arm64.State) (evsTail : List Event),
      DWalk e.prog e.mkEvent 0 sc5 fFinal evsTail →
      DWalk e.prog e.mkEvent 0 e.state fFinal
        ([e.mkEvent i0 s0, e.mkEvent i1 s1, e.mkEvent i2 s2, e.mkEvent i3 s3, e.mkEvent i4 s4, e.mkEvent i5 s5] ++
         (evsC1 ++ ([e.mkEvent i6 fc1, e.mkEvent i7 s7, e.mkEvent i8 s8] ++ evsPre ++
           [e.mkEvent sAddBase sPre, e.mkEvent sUbfmReq sc1, e.mkEvent sAddReq sc2,
            e.mkEvent sCmpScr sc3, e.mkEvent sBccSmall sc4] ++ evsTail))) := by
    intro fFinal evsTail hwTail
    have hwMid : DWalk e.prog e.mkEvent 0 fc1 fFinal
        ([e.mkEvent i6 fc1, e.mkEvent i7 s7, e.mkEvent i8 s8] ++ evsPre ++
         [e.mkEvent sAddBase sPre, e.mkEvent sUbfmReq sc1, e.mkEvent sAddReq sc2,
          e.mkEvent sCmpScr sc3, e.mkEvent sBccSmall sc4] ++ evsTail) := by
      simp only [List.cons_append, List.nil_append, List.append_assoc]
      refine dwalk_dual_step hfc1_run hf6 (by decide) (by decide) rfl ?_
      refine dwalk_dual_step hs7_run hf7 (by decide) (by decide) rfl ?_
      refine dwalk_dual_step hs8_run hf8 (by decide) (by decide) rfl ?_
      refine hwalkPre fFinal _ ?_
      refine dwalk_dual_step hpre_run hf_c0 (by decide) (by decide) rfl ?_
      refine dwalk_dual_step (hsc1.2.2.1.trans hpre_run) hf_c1 (by decide) (by decide) rfl ?_
      refine dwalk_dual_step (hsc2.2.2.1.trans (hsc1.2.2.1.trans hpre_run)) hf_c2 (by decide) (by decide) rfl ?_
      refine dwalk_dual_step (hsc3.2.2.1.trans (hsc2.2.2.1.trans (hsc1.2.2.1.trans hpre_run))) hf_c3 (by decide) (by decide) rfl ?_
      exact dwalk_dual_step (hsc4.2.2.1.trans (hsc3.2.2.1.trans (hsc2.2.2.1.trans (hsc1.2.2.1.trans hpre_run)))) hf_c4 (by decide) (by decide) rfl hwTail
    have hcomp : DWalk e.prog e.mkEvent 1 s6 fFinal
        (evsC1 ++ ([e.mkEvent i6 fc1, e.mkEvent i7 s7, e.mkEvent i8 s8] ++ evsPre ++
          [e.mkEvent sAddBase sPre, e.mkEvent sUbfmReq sc1, e.mkEvent sAddReq sc2,
           e.mkEvent sCmpScr sc3, e.mkEvent sBccSmall sc4] ++ evsTail)) := by
      have hhwC1 : DWalk (Arm64.Program.ofWords c1Base (c1LinkedArr c1Base c3Base).toList) e.mkEvent 0 s6 fc1 evsC1 := by
        rw [hMkEv]; exact hwalkC1
      have hwMid' : DWalk (Arm64.Program.ofWords e.base (linkedWords a.preset e.base c1Base)) e.mkEvent 0 fc1 fFinal _ :=
        hProg ▸ hwMid
      have hc := dwalk_compose_call (k := 1) (by omega) hhwC1 hwMid'
      rw [Nat.zero_add] at hc
      exact hProg ▸ hc
    simp only [List.cons_append, List.nil_append, List.append_assoc]
    refine dwalk_dual_step hrun0 hf0 (by decide) (by decide) rfl ?_
    refine dwalk_dual_step hs1_run hf1 (by decide) (by decide) rfl ?_
    refine dwalk_dual_step hs2_run hf2 (by decide) (by decide) rfl ?_
    refine dwalk_dual_step hs3_run hf3 (by decide) (by decide) rfl ?_
    refine dwalk_dual_step hs4_run hf4 (by decide) (by decide) rfl ?_
    refine .step hs5_run hf5 (fun h => by simp [isReturn, i5] at h) ?_
    have hi5_da : depthAfter i5 0 = 1 := rfl
    rw [hi5_da]
    simp only [List.cons_append, List.nil_append, List.append_assoc] at hcomp ⊢
    exact hcomp
  have hprefix_reads_subset : ∀ p ∈
      (([⟨false, addr (a.state + 48), 8⟩, ⟨false, addr a.scratch, 8⟩,
         ⟨false, addr (a.state + validatorsOffset a.preset), 8⟩,
         ⟨false, addr (a.state + validatorsCountOffset a.preset), 8⟩].flatMap DataAccess.addresses).filter
        (fun p => !decide (Contract.stack e p) && !decide (image e p))),
      spec.readable m a p := by
    intro p hp
    simp only [List.mem_filter, List.mem_flatMap] at hp
    rcases hp with ⟨⟨da, hda, hp⟩, _⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hda
    rcases hda with rfl | rfl | rfl | rfl
    · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
      rcases hp with ⟨j, hj, rfl⟩
      rw [addr_add_uncond a.state 48]
      exact Or.inl (within_state_field a hstate_fit (state_min_ge_vo_vc a.preset).1 j hj)
    · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
      rcases hp with ⟨j, hj, rfl⟩
      refine Or.inr (Or.inr ?_)
      unfold Within addr; rw [← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit_scr8; omega)]; omega
    · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
      rcases hp with ⟨j, hj, rfl⟩
      rw [addr_add_uncond a.state (validatorsOffset a.preset)]
      exact Or.inl (within_state_field a hstate_fit (state_min_ge_vo_vc a.preset).2.1 j hj)
    · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
      rcases hp with ⟨j, hj, rfl⟩
      rw [addr_add_uncond a.state (validatorsCountOffset a.preset)]
      exact Or.inl (within_state_field a hstate_fit (state_min_ge_vo_vc a.preset).2.2 j hj)
  -- Branch on `scratchSize m a < requiredScratchSize m a`
  by_cases hsmall : scratchSize m a < requiredScratchSize m a
  · -- Error branch: `b.cc +0x6c` taken -> `chkBase a.preset + 31` -> `tail_err_eval`
    have hsc5_pc : sc5.pc = e.base + BitVec.ofNat 64 (4 * (chkBase a.preset + 31)) := by
      rw [hsc5.1, hsc4_cc, decide_eq_true hsmall]; simp only [↓reduceIte]
      rw [hsc4_pc, show (108#64 : BitVec 64) = BitVec.ofNat 64 (4 * 27) from rfl]
      exact pc_jump e.base (chkBase a.preset + 4) 27
    obtain ⟨f, evsTail, hwTail, hlenTail, hpcTail, hwTail_acc, hrTail_acc, hcallsTail, hstkTail,
        hf_mem, hf_run, hf_pc, hf_sp, hf_cs, hf_x18, hf_x0⟩ :=
      tail_err_eval e m a c1Base hProg hMkEv sc5 (hsc5_mem ▸ hload_fc1) hsc5_run hsc5_pc hsc5_sp
        hsp16 hsp64 (hsc5_mem ▸ hfc1_canR 48 (by omega) (by omega)) (hsc5_mem ▸ hfc1_canR 40 (by omega) (by omega))
        (hsc5_mem ▸ hfc1_saved29) (hsc5_mem ▸ hfc1_saved30) hsc5_cs hsc5_x18
    let evs := [e.mkEvent i0 s0, e.mkEvent i1 s1, e.mkEvent i2 s2, e.mkEvent i3 s3, e.mkEvent i4 s4, e.mkEvent i5 s5] ++
      (evsC1 ++ ([e.mkEvent i6 fc1, e.mkEvent i7 s7, e.mkEvent i8 s8] ++ evsPre ++
        [e.mkEvent sAddBase sPre, e.mkEvent sUbfmReq sc1, e.mkEvent sAddReq sc2,
         e.mkEvent sCmpScr sc3, e.mkEvent sBccSmall sc4] ++ evsTail))
    have hwalk := hbuild_full_walk f evsTail hwTail
    have hpcs : evs.map Event.pc = controlPCs e.base c1Base c3Base a.preset
          (decide (scratchSize m a < requiredScratchSize m a)) (decide (overflows m a))
          (checkedVisits m a 0 0 (validatorsCount m a)) := by
        simp only [evs, controlPCs, hsmall, decide_true, ↓reduceIte,
          List.map_append, List.map_cons, List.map_nil, hMkEv, mkEvent, hpc0,
          hs1_pc, hs2_pc, hs3_pc, hs4_pc, hs5_pc, hc1_pcs, hfc1_pc, hs7_pc, hs8_pc, hpcPre,
          Nat.add_zero, hpre_pc, hsc1_pc, hsc2_pc, hsc3_pc, hsc4_pc, testPCs, hpcTail]
    have hlen : evs.length = (match a.preset with | .mainnet => 34 | .minimal => 30) := by
      dsimp only [evs]
      simp only [List.length_append, List.length_cons, List.length_nil, hc1_len, hlenPre, hlenTail]
      cases a.preset <;> simp <;> omega
    have hreadsFor (obs : Contract.Env) (cover : ∀ p, Contract.stack e p → Contract.stack obs p) : dataBytes obs false evs =
        ((fullReads m a).flatMap DataAccess.addresses).filter
          (fun p => !decide (Contract.stack obs p) && !decide (image obs p)) := by
      unfold dataBytes; dsimp only [evs]
      simp only [List.flatMap_append, List.filter_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      have hf5_acc : (e.mkEvent i5 s5).accesses = [] := by rw [hMkEv]; rfl
      rw [hevs0_4_acc.1, hevs0_4_acc.2.1, hevs0_4_acc.2.2.1, hevs0_4_acc.2.2.2.1, hevs0_4_acc.2.2.2.2, hf5_acc,
        hreads_c1, hev6_acc, hev7_acc, hev8_acc, hrPre, hevc0_acc, hevc1_acc, hevc2_acc, hevc3_acc, hevc4_acc, hrTail_acc]
      simp only [List.filter_cons, List.filter_nil, show (true == false) = false from rfl,
        Bool.false_eq_true, beq_self_eq_true, ite_true, ite_false, List.nil_append, List.append_nil,
        List.flatMap_cons, List.flatMap_nil, List.filter_append]
      rw [(hstk_drop_c1_r obs cover).1, (hstk_drop_c1_r obs cover).2,
        (hin_stk obs cover _ (hstackIn8 24 (by omega) (by omega))).2, (hin_stk obs cover _ (hstackIn8 16 (by omega) (by omega))).2,
        (hin_stk obs cover _ (hstackIn8 48 (by omega) (by omega))).2, (hin_stk obs cover _ (hstackIn8 40 (by omega) (by omega))).2]
      simp [fullReads, hsmall, List.flatMap_cons]
    have hwritesFor (obs : Contract.Env) (cover : ∀ p, Contract.stack e p → Contract.stack obs p) : dataBytes obs true evs = [] := by
      unfold dataBytes; dsimp only [evs]
      simp only [List.flatMap_append, List.filter_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      have hf5_acc : (e.mkEvent i5 s5).accesses = [] := by rw [hMkEv]; rfl
      rw [hevs0_4_acc.1, hevs0_4_acc.2.1, hevs0_4_acc.2.2.1, hevs0_4_acc.2.2.2.1, hevs0_4_acc.2.2.2.2, hf5_acc,
        hc1_writes, hev6_acc, hev7_acc, hev8_acc, hwPre, hevc0_acc, hevc1_acc, hevc2_acc, hevc3_acc, hevc4_acc, hwTail_acc]
      simp only [List.filter_cons, List.filter_nil, show (false == true) = false from rfl,
        Bool.false_eq_true, beq_self_eq_true, ite_true, ite_false, List.nil_append, List.append_nil,
        List.flatMap_cons, List.flatMap_nil, List.filter_append]
      rw [(hin_stk obs cover _ (hstackIn8 48 (by omega) (by omega))).1, (hin_stk obs cover _ (hstackIn8 40 (by omega) (by omega))).1,
        (hin_stk obs cover _ (hstackIn8 32 (by omega) (by omega))).1, (hin_stk obs cover _ (hstackIn8 24 (by omega) (by omega))).1,
        (hin_stk obs cover _ (hstackIn8 16 (by omega) (by omega))).1, (hstk_drop_c1_w obs cover).1, (hstk_drop_c1_w obs cover).2.1, (hstk_drop_c1_w obs cover).2.2]
      simp
    have hreads := hreadsFor e (fun _ hp => hp)
    have hwrites := hwritesFor e (fun _ hp => hp)
    have hcalls : calls e evs = ["lantern_get_current_epoch", "lantern_compute_epoch_at_slot"] := by
      have hcallsTail' : evsTail.filterMap (fun ev => ev.target.map e.calleeName) = [] := hcallsTail
      unfold calls; dsimp only [evs]
      simp only [List.filterMap_append]
      rw [hcalls_pre5, hcalls_c1, hcalls_68, hcallsPre', hcalls_c04, hcallsTail']
      rfl
    have hstk : stackUse e evs ≤ 64 := by
      refine stackUse_le_of_all e evs 64 fun ev hev => ?_
      dsimp only [evs] at hev
      simp only [List.mem_append] at hev
      rcases hev with h1 | (h2 | (h3 | h4))
      · exact hstk_pre5 ev h1
      · exact hc1_stk ev h2
      · exact hstk_mid ev (by simp only [List.mem_append]; exact h3)
      · exact Nat.le_trans (mem_stackUse_le_of_foldl hstkTail ev h4) (by omega)
    have hmem_nonstk : ∀ q, ¬Contract.stack e q → f.mem.read8 q = m q := fun q hnq => by
      rw [hf_mem, hsc5_mem]; exact hfc1_nonstk q hnq
    have hG : spec.Guarantees .arm64 stepBound (Contract.stack e) m a (project e f evs) :=
      { result := by
          dsimp only [spec, GetTotalActiveBalance.spec, project]; rw [result_tooSmall hsmall]
          refine ⟨?_, fun p hp => hmem_nonstk p (fun hst => (hadm.stackApart p hst).2.2 hp)⟩
          change (f.readReg64 (argReg 0)).toNat = Status.BUFFER_TOO_SMALL
          rw [hf_x0]; rfl
        writes := fun p hp => by
          change p ∈ dataBytes e true evs at hp; rw [hwrites] at hp; cases hp
        reads := fun p hp => by
          change p ∈ dataBytes e false evs at hp; rw [hreads] at hp
          simp only [fullReads, hsmall, ite_true, List.append_nil] at hp
          exact Or.inl (hprefix_reads_subset p hp)
        unchanged := fun q _ _ hns => hmem_nonstk q hns
        rollback := fun _ _ hst => False.elim hst
        noFailedEffects := fun _ => by simp [project, hwrites]
        calls := by simp [project, hcalls, spec, GetTotalActiveBalance.spec]
        effects := by simp [project, spec, GetTotalActiveBalance.spec]
        stack := by simpa [project, spec, GetTotalActiveBalance.spec, stackBytes] using hstk
        steps := by
          simp only [project, hlen, stepBound]
          cases a.preset <;> simp <;> omega }
    exact ⟨f, evs, hwalk, hpcs, hreadsFor viewer incl, by simp [hwritesFor viewer incl, hsmall], hcalls, by simp [hlen, hsmall], hG,
      ⟨hf_pc, hf_sp, hf_cs, hf_x18⟩,
      by rw [hf_mem,hsc5_mem]; exact hfc1_perm,
      by rw [hf_mem,hsc5_mem]; exact hfc1_lazy⟩
  · -- Non-error branch: `b.cc +0x6c` NOT taken -> `chkBase a.preset + 5`
    have hlarge : requiredScratchSize m a ≤ scratchSize m a := Nat.le_of_not_lt hsmall
    have hsc5_pc : sc5.pc = e.base + BitVec.ofNat 64 (4 * (chkBase a.preset + 5)) := by
      rw [hsc5.1, hsc4_cc, decide_eq_false hsmall]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [hsc4_pc]
      exact pc_step e.base (chkBase a.preset + 4)
    -- +5: ldr x8, [sp, #40]
    have hf_c5 : e.prog.fetchMem sc5.mem sc5.pc = some sLdrEpoch := by
      rw [hsc5_mem, hsc5_pc, fetch_at e a.preset c1Base fc1.mem hProg hload_fc1 _ (hk_lt 5 (by omega)),
        linkedArr_get_ne5 a.preset e.base c1Base _ (hk_lt 5 (by omega)) (hne_5 5 (by omega))]
      exact dec_chk a.preset 5 (by omega)
    have hea_c5 : sc5.sp + 40#64 = tmpAddr := by
      change sc5.sp + 40#64 = s0.sp - 8#64; rw [hsc5_sp]; exact bv_sub48_add_40 s0.sp
    have hspAl_c5 : checkAddrSPAligned sc5 (.Offset .sp 40#64) = true := by
      unfold checkAddrSPAligned AddrMode.baseReg checkRegSPAligned
      apply beq_iff_eq.mpr; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and, show (15#64 : BitVec 64).toNat = 2 ^ 4 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod, hsc5_sp]; exact sp_sub48_aligned16 s0.sp hsp16 hsp64
    let sc6 := e.prog.evalInst sLdrEpoch sc5
    have hsc6 : sc6.pc = sc5.pc + 4#64 ∧ sc6.mem = sc5.mem ∧ sc6.status = sc5.status ∧ sc6.sp = sc5.sp ∧
        sc6.pstate = sc5.pstate ∧ sc6.readReg64 (.gpr 8#5) = sc5.mem.read64 tmpAddr ∧
        (∀ k : BitVec 5, k ≠ 8#5 → sc6.readReg64 (.gpr k) = sc5.readReg64 (.gpr k)) :=
      step_ldr_sp_off e.prog sc5 8#5 (by decide) 40#64 tmpAddr hea_c5 hspAl_c5 (hsc5_mem ▸ hfc1_canR 8 (by omega) (by omega))
    have hsc6_run : sc6.status = .Running := hsc6.2.2.1.trans hsc5_run
    have hsc6_pc : sc6.pc = e.base + BitVec.ofNat 64 (4 * (chkBase a.preset + 6)) := by
      rw [hsc6.1, hsc5_pc]; exact pc_step e.base (chkBase a.preset + 5)
    have hsc6_mem : sc6.mem = fc1.mem := hsc6.2.1.trans hsc5_mem
    have hsc6_sp : sc6.sp = s0.sp - 48#64 := hsc6.2.2.2.1.trans hsc5_sp
    have hsc6_x8 : sc6.readReg64 (.gpr 8#5) = BitVec.ofNat 64 (currentEpoch m a) := by
      rw [hsc6.2.2.2.2.2.1, hsc5_mem]; exact hC1_out
    -- +6: movz x7, #0
    have hf_c6 : e.prog.fetchMem sc6.mem sc6.pc = some sMovzAcc := by
      rw [hsc6_mem, hsc6_pc, fetch_at e a.preset c1Base fc1.mem hProg hload_fc1 _ (hk_lt 6 (by omega)),
        linkedArr_get_ne5 a.preset e.base c1Base _ (hk_lt 6 (by omega)) (hne_5 6 (by omega))]
      exact dec_chk a.preset 6 (by omega)
    let sc7 := e.prog.evalInst sMovzAcc sc6
    have hsc7 := step_movz e.prog sc6 7#5 (by decide) 0#16
    have hsc7_run : sc7.status = .Running := hsc7.2.2.1.trans hsc6_run
    have hsc7_pc : sc7.pc = e.base + BitVec.ofNat 64 (4 * (chkBase a.preset + 7)) := by
      rw [hsc7.1, hsc6_pc]; exact pc_step e.base (chkBase a.preset + 6)
    have hsc7_mem : sc7.mem = fc1.mem := hsc7.2.1.trans hsc6_mem
    have hsc7_sp : sc7.sp = s0.sp - 48#64 := hsc7.2.2.2.1.trans hsc6_sp
    have hsc7_x7 : sc7.readReg64 (.gpr 7#5) = 0#64 := by rw [hsc7.2.2.2.2.2.1]; rfl
    -- +7: cbz x4, +0x30
    have hf_c7 : e.prog.fetchMem sc7.mem sc7.pc = some sCbzEmpty := by
      rw [hsc7_mem, hsc7_pc, fetch_at e a.preset c1Base fc1.mem hProg hload_fc1 _ (hk_lt 7 (by omega)),
        linkedArr_get_ne5 a.preset e.base c1Base _ (hk_lt 7 (by omega)) (hne_5 7 (by omega))]
      exact dec_chk a.preset 7 (by omega)
    let sc8 := e.prog.evalInst sCbzEmpty sc7
    have hsc8 := step_cbz e.prog sc7 4#5 0x30#64
    have hsc8_run : sc8.status = .Running := hsc8.2.2.1.trans hsc7_run
    have hsc8_mem : sc8.mem = fc1.mem := hsc8.2.1.trans hsc7_mem
    have hsc8_sp : sc8.sp = s0.sp - 48#64 := hsc8.2.2.2.1.trans hsc7_sp
    have hsc8_x3 : sc8.readReg64 (.gpr 3#5) = addr (validatorAddr m a 0) := by
      rw [hsc8.2.2.2.2.2 3#5, hsc7.2.2.2.2.2.2 3#5 (by decide), hsc6.2.2.2.2.2.2 3#5 (by decide)]; exact hsc5_x3
    have hsc8_x4 : sc8.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (validatorsCount m a) := by
      rw [hsc8.2.2.2.2.2 4#5, hsc7.2.2.2.2.2.2 4#5 (by decide), hsc6.2.2.2.2.2.2 4#5 (by decide)]; exact hsc5_x4
    have hsc8_x7 : sc8.readReg64 (.gpr 7#5) = 0#64 := by rw [hsc8.2.2.2.2.2 7#5]; exact hsc7_x7
    have hsc8_x8 : sc8.readReg64 (.gpr 8#5) = BitVec.ofNat 64 (currentEpoch m a) := by
      rw [hsc8.2.2.2.2.2 8#5, hsc7.2.2.2.2.2.2 8#5 (by decide)]; exact hsc6_x8
    have hsc8_cs : ∀ k : Nat, 19 ≤ k → k ≤ 28 → sc8.readReg64 (argReg k) = s0.readReg64 (argReg k) := fun k hk1 hk2 => by
      have hne : ∀ n, n < 19 → BitVec.ofNat 5 k ≠ BitVec.ofNat 5 n := fun n hn heq => by
        have := congrArg BitVec.toNat heq; simp [BitVec.toNat_ofNat] at this; omega
      dsimp only [argReg]
      rw [hsc8.2.2.2.2.2 _, hsc7.2.2.2.2.2.2 _ (hne 7 (by omega)), hsc6.2.2.2.2.2.2 _ (hne 8 (by omega))]
      exact hsc5_cs k hk1 hk2
    have hsc8_x18 : sc8.readReg64 (argReg 18) = s0.readReg64 (argReg 18) := by
      dsimp only [argReg]
      rw [hsc8.2.2.2.2.2 18#5, hsc7.2.2.2.2.2.2 18#5 (by decide), hsc6.2.2.2.2.2.2 18#5 (by decide)]; exact hsc5_x18
    have hsc7_x4 : sc7.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (validatorsCount m a) := by
      rw [hsc7.2.2.2.2.2.2 4#5 (by decide), hsc6.2.2.2.2.2.2 4#5 (by decide)]; exact hsc5_x4
    have hevc5_acc : (e.mkEvent sLdrEpoch sc5).accesses = [{ write := false, address := s0.sp - 8#64, bytes := 8 }] := by
      rw [hMkEv]; dsimp only [mkEvent, sLdrEpoch, dataAccesses, evalAddrMode, MemWidth.bytes]
      have : sc5.readReg64 .sp + 40#64 = s0.sp - 8#64 := by change sc5.sp + 40#64 = s0.sp - 8#64; rw [hsc5_sp]; exact bv_sub48_add_40 s0.sp
      rw [this]
    have hevc6_acc : (e.mkEvent sMovzAcc sc6).accesses = [] := by rw [hMkEv]; rfl
    have hevc7_acc : (e.mkEvent sCbzEmpty sc7).accesses = [] := by rw [hMkEv]; rfl
    have hcalls_c57 : ([e.mkEvent sLdrEpoch sc5, e.mkEvent sMovzAcc sc6, e.mkEvent sCbzEmpty sc7]).filterMap
        (fun ev => ev.target.map e.calleeName) = [] := by
      have ht5 : (e.mkEvent sLdrEpoch sc5).target = none := by rw [hMkEv]; rfl
      have ht6 : (e.mkEvent sMovzAcc sc6).target = none := by rw [hMkEv]; rfl
      have ht7 : (e.mkEvent sCbzEmpty sc7).target = none := by rw [hMkEv]; rfl
      simp [ht5, ht6, ht7]
    have hstk_c57 : ∀ ev ∈ [e.mkEvent sLdrEpoch sc5, e.mkEvent sMovzAcc sc6, e.mkEvent sCbzEmpty sc7],
        (e.state.sp - ev.low).toNat ≤ 64 := by
      intro ev hev; rw [hMkEv] at hev
      rcases List.mem_cons.mp hev with rfl | hev; · dsimp only [mkEvent]; rw [hsc5_sp]; exact bv_sub_sub48_48 _
      rcases List.mem_cons.mp hev with rfl | hev; · dsimp only [mkEvent]; rw [hsc6_sp]; exact bv_sub_sub48_48 _
      rcases List.mem_cons.mp hev with rfl | hev; · dsimp only [mkEvent]; rw [hsc7_sp]; exact bv_sub_sub48_48 _
      · cases hev
    have hsc8_walk_from_sc5 : ∀ (fFinal : Arm64.State) (evsRest : List Event),
        DWalk e.prog e.mkEvent 0 sc8 fFinal evsRest →
        DWalk e.prog e.mkEvent 0 sc5 fFinal ([e.mkEvent sLdrEpoch sc5, e.mkEvent sMovzAcc sc6, e.mkEvent sCbzEmpty sc7] ++ evsRest) := by
      intro fFinal evsRest hrest
      simp only [List.cons_append, List.nil_append]
      refine dwalk_dual_step hsc5_run hf_c5 (by decide) (by decide) rfl ?_
      refine dwalk_dual_step hsc6_run hf_c6 (by decide) (by decide) rfl ?_
      exact dwalk_dual_step hsc7_run hf_c7 (by decide) (by decide) rfl hrest
    have hcanW_out : fc1.mem.canWrite (addr a.out) 8 = true := by
      rw [← canWrite_of_perm_eq (fun q => (hfc1_perm q).symm)]
      exact canWrite8_of_canWrite1 s0.mem _ fun j hj => by
        apply (hadm.writePerm _ _).2; change Within a.out 8 _; unfold Within addr; rw [← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit_out; omega)]; omega
    have htail_from_st : ¬ overflows m a → ∀ st,
        st.status = .Running →
        st.pc = e.base + BitVec.ofNat 64 (4 * (chkBase a.preset + 19)) →
        st.mem = fc1.mem →
        st.sp = s0.sp - 48#64 →
        st.readReg64 (.gpr 7#5) = BitVec.ofNat 64 (sumActiveBalances m a) →
        (∀ k : Nat, 19 ≤ k → k ≤ 28 → st.readReg64 (argReg k) = s0.readReg64 (argReg k)) →
        st.readReg64 (argReg 18) = s0.readReg64 (argReg 18) →
        ∃ fFinal evsTail,
          DWalk e.prog e.mkEvent 0 st fFinal evsTail ∧
          evsTail.length = 9 ∧
          evsTail.map Event.pc = okPCs e.base a.preset ∧
          (evsTail.flatMap Event.accesses).filter (fun da => da.write == true) = [⟨true, addr a.out, 8⟩] ∧
          (evsTail.flatMap Event.accesses).filter (fun da => da.write == false) =
            [{ write := false, address := s0.sp - 32#64, bytes := 8 },
             { write := false, address := s0.sp - 48#64, bytes := 8 },
             { write := false, address := s0.sp - 40#64, bytes := 8 }] ∧
          calls e evsTail = [] ∧
          stackUse e evsTail ≤ 48 ∧
          fFinal.mem = fc1.mem.write64 (addr a.out) (BitVec.ofNat 64 (expectedTotalActiveBalance m a)) ∧
          fFinal.status = .Running ∧ fFinal.pc = ret e ∧ fFinal.sp = s0.sp ∧
          (∀ k : Nat, 19 ≤ k → k ≤ 29 → fFinal.readReg64 (argReg k) = s0.readReg64 (argReg k)) ∧
          fFinal.readReg64 (argReg 18) = s0.readReg64 (argReg 18) ∧
          fFinal.readReg64 (argReg 0) = 0#64 := fun hnoOv st hr hpc hmem hsp hx7 hcs hx18 => by
      obtain ⟨fFinal, evsTail, hw, hl, hpct, hwt, hrf, hc, hsu, hfmem, rest⟩ :=
        tail_ok_eval e m a c1Base hProg hMkEv (fun p hp hst => (hadm.stackApart p hst).2.2 hp)
          hfit_out hsb (Nat.lt_of_not_ge hnoOv) st (by rw [hmem]; exact hload_fc1) hr hpc (by rw [hsp, hs0_sp])
          (hs0_sp ▸ hsp16) (hs0_sp ▸ hsp64) hx7
          (by rw [hmem, ← hs0_sp]; exact hfc1_canR 32 (by omega) (by omega))
          (by rw [hmem, ← hs0_sp]; exact hfc1_saved_out)
          (by rw [hmem]; exact hcanW_out)
          (by rw [hmem, ← hs0_sp]; exact hfc1_canR 48 (by omega) (by omega))
          (by rw [hmem, ← hs0_sp]; exact hfc1_canR 40 (by omega) (by omega))
          (by rw [hmem, ← hs0_sp]; exact hfc1_saved29)
          (by rw [hmem, ← hs0_sp]; exact hfc1_saved30)
          (fun k hk1 hk2 => hcs k hk1 hk2)
          hx18
      rw [hmem] at hfmem
      rw [← hs0_sp] at hrf rest
      exact ⟨fFinal, evsTail, hw, hl, hpct, hwt, hrf, hc, hsu, hfmem, rest⟩
    have hoverflowTail : ∀ st,
      st.status = .Running →
      st.pc = e.base + BitVec.ofNat 64 (4 * (chkBase a.preset + 28)) →
      st.mem = fc1.mem →
      st.sp = e.state.sp - 48#64 →
      (∀ k : Nat, 19 ≤ k → k ≤ 28 → st.readReg64 (argReg k) = e.state.readReg64 (argReg k)) →
      st.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) →
      ∃ fFinal evsTail,
        DWalk e.prog e.mkEvent 0 st fFinal evsTail ∧
        evsTail.length = 3 ∧
        evsTail.map Event.pc = overflowPCs e.base a.preset ∧
        (evsTail.flatMap Event.accesses).filter (fun da => da.write == true) = [] ∧
        (evsTail.flatMap Event.accesses).filter (fun da => da.write == false) =
          [{ write := false, address := e.state.sp - 48#64, bytes := 8 },
           { write := false, address := e.state.sp - 40#64, bytes := 8 }] ∧
        calls e evsTail = [] ∧
        stackUse e evsTail ≤ 48 ∧
        fFinal.mem = fc1.mem ∧
        fFinal.status = .Running ∧ fFinal.pc = ret e ∧ fFinal.sp = e.state.sp ∧
        (∀ k : Nat, 19 ≤ k → k ≤ 29 → fFinal.readReg64 (argReg k) = e.state.readReg64 (argReg k)) ∧
        fFinal.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) ∧
        fFinal.readReg64 (argReg 0) = BitVec.ofNat 64 Status.INVALID_OVERFLOW := by
      intro st hr hpc hmem hsp hcs hx18
      obtain ⟨f, evs, hwalk, hlen, hpct, hw, hreads, hc, hstk, hm, rest⟩ :=
        tail_ov_eval e m a c1Base hProg hMkEv st (hmem ▸ hload_fc1) hr hpc hsp
          hsp16 hsp64
          (by rw [hmem, ← hs0_sp]; exact hfc1_canR 48 (by omega) (by omega))
          (by rw [hmem, ← hs0_sp]; exact hfc1_canR 40 (by omega) (by omega))
          (by rw [hmem, ← hs0_sp]; exact hfc1_saved29)
          (by rw [hmem, ← hs0_sp]; exact hfc1_saved30)
          hcs hx18
      exact ⟨f, evs, hwalk, hlen, hpct, hw, hreads, hc, hstk, hm.trans hmem, rest⟩
    have hfinish : ∀ (fFinal : Arm64.State) (evsLoopTail : List Event)
        (hwLT : DWalk e.prog e.mkEvent 0 sc8 fFinal evsLoopTail)
        (hlenLT : evsLoopTail.length = 11 * checkedVisits m a 0 0 (validatorsCount m a) + (if overflows m a then 0 else 9))
        (hpcLT : evsLoopTail.map Event.pc = iterationPCs e.base a.preset (decide (overflows m a))
          (checkedVisits m a 0 0 (validatorsCount m a)))
        (hwLT_acc : (evsLoopTail.flatMap Event.accesses).filter (fun da => da.write == true) =
          (if overflows m a then [] else [⟨true, addr a.out, 8⟩]))
        (hrLT_acc : (evsLoopTail.flatMap Event.accesses).filter (fun da => da.write == false) =
          loopReads m a 0 (checkedVisits m a 0 0 (validatorsCount m a)) ++
          (if overflows m a then [] else [⟨false, s0.sp - 32#64, 8⟩]) ++
          [{ write := false, address := s0.sp - 48#64, bytes := 8 },
           { write := false, address := s0.sp - 40#64, bytes := 8 }])
        (hcallsLT : calls e evsLoopTail = [])
        (hstkLT : stackUse e evsLoopTail ≤ 48)
        (hf_mem : fFinal.mem = (if overflows m a then fc1.mem
          else fc1.mem.write64 (addr a.out) (BitVec.ofNat 64 (expectedTotalActiveBalance m a))))
        (hf_run : fFinal.status = .Running) (hf_pc : fFinal.pc = ret e) (hf_sp : fFinal.sp = s0.sp)
        (hf_cs : ∀ k : Nat, 19 ≤ k → k ≤ 29 → fFinal.readReg64 (argReg k) = s0.readReg64 (argReg k))
        (hf_x18 : fFinal.readReg64 (argReg 18) = s0.readReg64 (argReg 18))
        (hf_x0 : fFinal.readReg64 (argReg 0) = (if overflows m a then BitVec.ofNat 64 Status.INVALID_OVERFLOW else 0#64)),
        ∃ f evs,
          DWalk e.prog e.mkEvent 0 e.state f evs ∧
          evs.map Event.pc = controlPCs e.base c1Base c3Base a.preset
            (decide (scratchSize m a < requiredScratchSize m a)) (decide (overflows m a))
            (checkedVisits m a 0 0 (validatorsCount m a)) ∧
          dataBytes viewer false evs =
            ((fullReads m a).flatMap DataAccess.addresses).filter
              (fun p => !decide (Contract.stack viewer p) && !decide (image viewer p)) ∧
          dataBytes viewer true evs =
            (if scratchSize m a < requiredScratchSize m a ∨ overflows m a then []
             else ((DataAccess.addresses ⟨true, addr a.out, 8⟩).filter
               fun p => !decide (Contract.stack viewer p) && !decide (image viewer p))) ∧
          calls e evs = ["lantern_get_current_epoch", "lantern_compute_epoch_at_slot"] ∧
          evs.length =
            (if scratchSize m a < requiredScratchSize m a then
              (match a.preset with | .mainnet => 34 | .minimal => 30)
             else
              (match a.preset with | .mainnet => 34 | .minimal => 30) +
            11 * checkedVisits m a 0 0 (validatorsCount m a) + (if overflows m a then 0 else 9)) ∧
          spec.Guarantees .arm64 stepBound (Contract.stack e) m a (project e f evs) ∧
          Returned e f ∧
      (∀ p, f.mem.perm p = e.state.mem.perm p) ∧
      (∀ p, e.state.mem.isLazyFree p = false → f.mem.isLazyFree p = false) := by
      intro fFinal evsLoopTail hwLT hlenLT hpcLT hwLT_acc hrLT_acc hcallsLT hstkLT
        hf_mem hf_run hf_pc hf_sp hf_cs hf_x18 hf_x0
      let evsTail := [e.mkEvent sLdrEpoch sc5, e.mkEvent sMovzAcc sc6, e.mkEvent sCbzEmpty sc7] ++ evsLoopTail
      let evs := [e.mkEvent i0 s0, e.mkEvent i1 s1, e.mkEvent i2 s2, e.mkEvent i3 s3, e.mkEvent i4 s4, e.mkEvent i5 s5] ++
        (evsC1 ++ ([e.mkEvent i6 fc1, e.mkEvent i7 s7, e.mkEvent i8 s8] ++ evsPre ++
          [e.mkEvent sAddBase sPre, e.mkEvent sUbfmReq sc1, e.mkEvent sAddReq sc2,
           e.mkEvent sCmpScr sc3, e.mkEvent sBccSmall sc4] ++ evsTail))
      have hwalk := hbuild_full_walk fFinal evsTail (hsc8_walk_from_sc5 fFinal evsLoopTail hwLT)
      have hpcs : evs.map Event.pc = controlPCs e.base c1Base c3Base a.preset
            (decide (scratchSize m a < requiredScratchSize m a)) (decide (overflows m a))
            (checkedVisits m a 0 0 (validatorsCount m a)) := by
          simp only [evs, controlPCs, hsmall, decide_false, Bool.false_eq_true, ↓reduceIte,
            List.map_append, List.map_cons, List.map_nil, hMkEv, mkEvent, hpc0,
            hs1_pc, hs2_pc, hs3_pc, hs4_pc, hs5_pc, hc1_pcs, hfc1_pc, hs7_pc, hs8_pc, hpcPre,
            Nat.add_zero, hpre_pc, hsc1_pc, hsc2_pc, hsc3_pc, hsc4_pc, testPCs, evsTail, hsc5_pc, hsc6_pc, hsc7_pc, hpcLT, enterPCs]
      have hlen : evs.length = (match a.preset with | .mainnet => 34 | .minimal => 30) +
            11 * checkedVisits m a 0 0 (validatorsCount m a) + (if overflows m a then 0 else 9) := by
        dsimp only [evs, evsTail]
        simp only [List.length_append, List.length_cons, List.length_nil, hc1_len, hlenPre, hlenLT]
        cases a.preset <;> simp <;> omega
      have hreadsFor (obs : Contract.Env) (cover : ∀ p, Contract.stack e p → Contract.stack obs p) : dataBytes obs false evs =
          ((fullReads m a).flatMap DataAccess.addresses).filter
            (fun p => !decide (Contract.stack obs p) && !decide (image obs p)) := by
        unfold dataBytes; dsimp only [evs, evsTail]
        simp only [List.flatMap_append, List.filter_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        have hf5_acc : (e.mkEvent i5 s5).accesses = [] := by rw [hMkEv]; rfl
        rw [hevs0_4_acc.1, hevs0_4_acc.2.1, hevs0_4_acc.2.2.1, hevs0_4_acc.2.2.2.1, hevs0_4_acc.2.2.2.2, hf5_acc,
          hreads_c1, hev6_acc, hev7_acc, hev8_acc, hrPre, hevc0_acc, hevc1_acc, hevc2_acc, hevc3_acc, hevc4_acc,
          hevc5_acc, hevc6_acc, hevc7_acc, hrLT_acc]
        by_cases hOv : overflows m a
        all_goals
          simp only [hOv, ↓reduceIte, List.filter_cons, List.filter_nil, show (true == false) = false from rfl,
            Bool.false_eq_true, beq_self_eq_true, List.nil_append, List.append_nil,
            List.flatMap_cons, List.flatMap_nil, List.flatMap_append, List.filter_append]
          rw [(hstk_drop_c1_r obs cover).1, (hstk_drop_c1_r obs cover).2,
            (hin_stk obs cover _ (hstackIn8 24 (by omega) (by omega))).2, (hin_stk obs cover _ (hstackIn8 16 (by omega) (by omega))).2,
            (hin_stk obs cover _ (hstackIn8 8 (by omega) (by omega))).2,
            (hin_stk obs cover _ (hstackIn8 48 (by omega) (by omega))).2, (hin_stk obs cover _ (hstackIn8 40 (by omega) (by omega))).2]
        · simp [fullReads, hsmall, List.flatMap_cons, List.filter_append]
        · rw [(hin_stk obs cover _ (hstackIn8 32 (by omega) (by omega))).2]
          simp [fullReads, hsmall, List.flatMap_cons, List.filter_append]
      have hwritesFor (obs : Contract.Env) (cover : ∀ p, Contract.stack e p → Contract.stack obs p) : dataBytes obs true evs =
          (if overflows m a then [] else ((DataAccess.addresses ⟨true, addr a.out, 8⟩).filter
            fun p => !decide (Contract.stack obs p) && !decide (image obs p))) := by
        unfold dataBytes; dsimp only [evs, evsTail]
        simp only [List.flatMap_append, List.filter_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        have hf5_acc : (e.mkEvent i5 s5).accesses = [] := by rw [hMkEv]; rfl
        rw [hevs0_4_acc.1, hevs0_4_acc.2.1, hevs0_4_acc.2.2.1, hevs0_4_acc.2.2.2.1, hevs0_4_acc.2.2.2.2, hf5_acc,
          hc1_writes, hev6_acc, hev7_acc, hev8_acc, hwPre, hevc0_acc, hevc1_acc, hevc2_acc, hevc3_acc, hevc4_acc,
          hevc5_acc, hevc6_acc, hevc7_acc, hwLT_acc]
        simp only [List.filter_cons, List.filter_nil, show (false == true) = false from rfl,
          Bool.false_eq_true, beq_self_eq_true, ite_true, ite_false, List.nil_append, List.append_nil,
          List.flatMap_cons, List.flatMap_nil, List.filter_append]
        rw [(hin_stk obs cover _ (hstackIn8 48 (by omega) (by omega))).1, (hin_stk obs cover _ (hstackIn8 40 (by omega) (by omega))).1,
          (hin_stk obs cover _ (hstackIn8 32 (by omega) (by omega))).1, (hin_stk obs cover _ (hstackIn8 24 (by omega) (by omega))).1,
          (hin_stk obs cover _ (hstackIn8 16 (by omega) (by omega))).1, (hstk_drop_c1_w obs cover).1, (hstk_drop_c1_w obs cover).2.1, (hstk_drop_c1_w obs cover).2.2]
        by_cases hOv : overflows m a <;> simp [hOv]
      have hreads := hreadsFor e (fun _ hp => hp)
      have hwrites := hwritesFor e (fun _ hp => hp)
      have hcalls : calls e evs = ["lantern_get_current_epoch", "lantern_compute_epoch_at_slot"] := by
        have hcallsLT' : evsLoopTail.filterMap (fun ev => ev.target.map e.calleeName) = [] := hcallsLT
        unfold calls; dsimp only [evs, evsTail]
        simp only [List.filterMap_append]
        rw [hcalls_pre5, hcalls_c1, hcalls_68, hcallsPre', hcalls_c04, hcalls_c57, hcallsLT']
        rfl
      have hstk : stackUse e evs ≤ 64 := by
        refine stackUse_le_of_all e evs 64 fun ev hev => ?_
        dsimp only [evs, evsTail] at hev
        simp only [List.mem_append] at hev
        rcases hev with h1 | (h2 | (h3 | (h4 | h5)))
        · exact hstk_pre5 ev h1
        · exact hc1_stk ev h2
        · exact hstk_mid ev (by simp only [List.mem_append]; exact h3)
        · exact hstk_c57 ev h4
        · exact Nat.le_trans (mem_stackUse_le_of_foldl hstkLT ev h5) (by omega)
      have hG : spec.Guarantees .arm64 stepBound (Contract.stack e) m a (project e fFinal evs) :=
        { result := by
            by_cases hOv : overflows m a
            · dsimp only [spec, GetTotalActiveBalance.spec, project]; rw [result_overflow hlarge hOv]
              refine ⟨?_, ?_⟩
              · change (fFinal.readReg64 (argReg 0)).toNat = Status.INVALID_OVERFLOW
                rw [hf_x0, ite_eq_left hOv]; rfl
              · intro p hp
                change fFinal.mem.read8 p = m p
                rw [hf_mem, ite_eq_left hOv]
                exact hfc1_nonstk p (fun hst => (hadm.stackApart p hst).2.2 hp)
            · dsimp only [spec, GetTotalActiveBalance.spec, project]; rw [result_ok hlarge (Nat.lt_of_not_ge hOv)]
              refine ⟨by change (fFinal.readReg64 (argReg 0)).toNat = Status.OK; rw [hf_x0, ite_eq_right hOv]; rfl,
                UInt64.ofNat (expectedTotalActiveBalance m a), ethLibTotalActiveBalance_eq_getTotalActiveBalance m a (Nat.lt_of_not_ge hOv), ?_⟩
              have hlt_exp := expectedTotalActiveBalance_lt m a (Nat.lt_of_not_ge hOv)
              unfold HoldsU64
              refine ⟨by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hlt_exp]; exact hlt_exp, ?_⟩
              change u64At fFinal.mem.read8 a.out = (UInt64.ofNat (expectedTotalActiveBalance m a)).toNat
              rw [hf_mem, ite_eq_right hOv, readLE_write64 fc1.mem a.out _ hfit_out, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt hlt_exp, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hlt_exp]
          writes := fun p hp => by
            change p ∈ dataBytes e true evs at hp; rw [hwrites] at hp
            by_cases hOv : overflows m a
            · rw [ite_eq_left hOv] at hp; cases hp
            rw [ite_eq_right hOv] at hp
            simp only [List.mem_filter, DataAccess.addresses, List.mem_map, List.mem_range] at hp
            rcases hp with ⟨⟨j, hj, rfl⟩, _⟩
            refine Or.inl ?_
            dsimp only [spec, GetTotalActiveBalance.spec, writable]; unfold Within addr
            rw [← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit_out; omega)]; omega
          reads := fun p hp => by
            change p ∈ dataBytes e false evs at hp; rw [hreads] at hp
            simp only [fullReads, hsmall, ite_false, List.flatMap_append, List.filter_append, List.mem_append] at hp
            rcases hp with hp | hp
            · exact Or.inl (hprefix_reads_subset p hp)
            · simp only [List.mem_filter, List.mem_flatMap] at hp
              rcases hp with ⟨⟨da, hda, hp⟩, _⟩
              exact Or.inl (loopReads_reads_subset m a (checkedVisits m a 0 0 (validatorsCount m a)) 0 da
                (by simp; exact checkedVisits_le m a 0 0 _) hfit_part hda p hp)
          unchanged := fun q hnw _ hns => by
            change fFinal.mem.read8 q = m q
            rw [hf_mem]
            by_cases hOv : overflows m a
            · rw [ite_eq_left hOv]
              exact hfc1_nonstk q hns
            rw [ite_eq_right hOv]
            have hne : ∀ j < 8, q ≠ addr a.out + BitVec.ofNat 64 j := fun j hj heq => by
              apply hnw; dsimp only [spec, GetTotalActiveBalance.spec, writable]; unfold Within
              rw [heq]; unfold addr; rw [← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit_out; omega)]; omega
            rw [read8_write64_ne_of_forall _ _ _ _ hne]
            exact hfc1_nonstk q hns
          rollback := fun _ _ hst => False.elim hst
          noFailedEffects := fun _ => rfl
          calls := by simp [project, hcalls, spec, GetTotalActiveBalance.spec]
          effects := by simp [project, spec, GetTotalActiveBalance.spec]
          stack := by simpa [project, spec, GetTotalActiveBalance.spec, stackBytes] using hstk
          steps := by
            simp only [project, hlen, stepBound]
            have hv := checkedVisits_le m a 0 0 (validatorsCount m a)
            by_cases hOv : overflows m a <;> cases a.preset <;> simp only [hOv, ↓reduceIte] <;> omega }
      exact ⟨fFinal, evs, hwalk, hpcs, hreadsFor viewer incl, by simp [hwritesFor viewer incl, hsmall], hcalls, by simp [hlen, hsmall], hG,
        ⟨hf_pc, hf_sp, hf_cs, hf_x18⟩,
        by
          intro p
          rw [hf_mem]
          split
          · exact hfc1_perm p
          · rw [perm_write64]; exact hfc1_perm p,
        by
          intro p hp
          rw [hf_mem]
          split
          · exact hfc1_lazy p hp
          · exact isLazyFree_write64_false _ _ _ _ (hfc1_lazy p hp)⟩
    cases hvc : validatorsCount m a
    · -- `validatorsCount m a = 0`: `cbz` taken -> `chkBase a.preset + 19` -> `tail_ok_eval`
      have hsum0 : sumActiveBalances m a = 0 := by
        unfold sumActiveBalances; rw [hvc]; rfl
      have hsc8_pc : sc8.pc = e.base + BitVec.ofNat 64 (4 * (chkBase a.preset + 19)) := by
        have hz : (sc7.readReg64 (.gpr 4#5) == 0#64) = true := by
          rw [hsc7_x4, hvc]; rfl
        rw [hsc8.1, hz]; simp only [↓reduceIte]; rw [hsc7_pc, show (48#64 : BitVec 64) = BitVec.ofNat 64 (4 * 12) from rfl]
        exact pc_jump e.base (chkBase a.preset + 7) 12
      have hx7_eq : sc8.readReg64 (.gpr 7#5) = BitVec.ofNat 64 (sumActiveBalances m a) := by
        rw [hsc8_x7, hsum0]
      have hOv : ¬ overflows m a := by unfold overflows; rw [hsum0]; decide
      obtain ⟨fFinal, evsTail, hwTail, hlenTail, hpcTail, hwTail_acc, hrTail_acc, hcallsTail, hstkTail,
          hf_mem, hf_run, hf_pc, hf_sp, hf_cs, hf_x18, hf_x0⟩ :=
        htail_from_st hOv sc8 hsc8_run hsc8_pc hsc8_mem hsc8_sp hx7_eq hsc8_cs hsc8_x18
      have hfin := hfinish fFinal evsTail hwTail (by simpa [hvc, checkedVisits, hOv] using hlenTail)
        (by simpa [hvc, checkedVisits, iterationPCs] using hpcTail)
        (by simpa [hOv] using hwTail_acc) (by simpa [hvc, checkedVisits, hOv, loopReads] using hrTail_acc)
        hcallsTail hstkTail (by simpa [hOv] using hf_mem) hf_run hf_pc hf_sp hf_cs hf_x18
        (by simpa [hOv] using hf_x0)
      rw [hvc] at hfin
      exact hfin
    · -- `validatorsCount m a = rem + 1`: `cbz` not taken -> `chkBase a.preset + 8` -> `loop_eval`
      rename_i rem
      have hnz : (sc7.readReg64 (.gpr 4#5) == 0#64) = false := by
        rw [hsc7_x4, hvc]
        apply beq_false_of_ne; intro heq
        have := congrArg BitVec.toNat heq
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : rem + 1 < 2 ^ 64)] at this
        simp at this
      have hsc8_pc : sc8.pc = e.base + BitVec.ofNat 64 (4 * (chkBase a.preset + 8)) := by
        rw [hsc8.1, hnz]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [hsc7_pc]
        exact pc_step e.base (chkBase a.preset + 7)
      have hfc1_val : ∀ p, Within (a.state + validatorsPartOffset m a) (validatorMemBytes * validatorsCount m a) p →
          fc1.mem.read8 p = m p := fun p hp =>
        hfc1_nonstk p fun hst => (hadm.stackApart p hst).2.1 (Or.inr (Or.inl hp))
      have hcanR_val : ∀ p, Within (a.state + validatorsPartOffset m a) (validatorMemBytes * validatorsCount m a) p →
          s0.mem.canRead p 1 = true := fun p hp =>
        hadm.readPerm p (Or.inr (Or.inl hp))
      have hsum_rem : 0 + sumActiveBalancesRem m a (rem + 1) 0 = sumActiveBalances m a := by
        unfold sumActiveBalances; rw [hvc, Nat.zero_add]
      obtain ⟨fFinal, evsLT, hwLT, hlenLT, hpcLT, hwLT_acc, hrLT_acc, hcallsLT, hstkLT,
          hf_mem, hf_run, hf_pc, hf_sp, hf_cs, hf_x18, hf_x0⟩ :=
        loop_eval e m a c1Base hProg hMkEv hfit_part hcanR_val fc1.mem hload_fc1 hfc1_perm hfc1_lazy hfc1_val
          htail_from_st hoverflowTail rem 0 0 sc8 (by omega) hsum_rem (by decide) hsc8_run hsc8_pc hsc8_mem hsc8_sp
          hsc8_x3 (by rw [hsc8_x4, hvc]) hsc8_x7 hsc8_x8 hsc8_cs hsc8_x18
      have hfin := hfinish fFinal evsLT hwLT (by simp [hlenLT, hvc]) (by rw [hvc]; exact hpcLT) hwLT_acc
        (by rw [hvc]; exact hrLT_acc) hcallsLT hstkLT hf_mem hf_run hf_pc hf_sp hf_cs hf_x18 hf_x0
      rw [hvc] at hfin
      exact hfin


theorem evalAt (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hadm : machine.admissible e m a)
    (c1Base c3Base : BitVec 64) (link : LinkedAt e a.preset c1Base c3Base) :
    ∃ f evs,
      DWalk e.prog e.mkEvent 0 e.state f evs ∧
      evs.map Event.pc = controlPCs e.base c1Base c3Base a.preset
        (decide (scratchSize m a < requiredScratchSize m a)) (decide (overflows m a))
        (checkedVisits m a 0 0 (validatorsCount m a)) ∧
      dataBytes e false evs =
        ((fullReads m a).flatMap DataAccess.addresses).filter
          (fun p => !decide (Contract.stack e p) && !decide (image e p)) ∧
      dataBytes e true evs =
        (if scratchSize m a < requiredScratchSize m a ∨ overflows m a then []
         else ((DataAccess.addresses ⟨true, addr a.out, 8⟩).filter
           fun p => !decide (Contract.stack e p) && !decide (image e p))) ∧
      calls e evs = ["lantern_get_current_epoch", "lantern_compute_epoch_at_slot"] ∧
      evs.length =
        (if scratchSize m a < requiredScratchSize m a then
          (match a.preset with | .mainnet => 34 | .minimal => 30)
         else
          (match a.preset with | .mainnet => 34 | .minimal => 30) +
            11 * checkedVisits m a 0 0 (validatorsCount m a) + (if overflows m a then 0 else 9)) ∧
      spec.Guarantees .arm64 stepBound (Contract.stack e) m a (project e f evs) ∧
      Returned e f := by
  obtain ⟨f,tr,w,pc,rd,wr,cs,len,g,ret,_⟩ := evalIn e m a hent hadm c1Base c3Base link e (fun _ hp => hp)
  exact ⟨f,tr,w,pc,rd,wr,cs,len,g,ret⟩

private theorem eval_fn (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hadm : machine.admissible e m a) :
    ∃ f evs,
      DWalk e.prog e.mkEvent 0 e.state f evs ∧
      dataBytes e false evs =
        ((fullReads m a).flatMap DataAccess.addresses).filter
          (fun p => !decide (Contract.stack e p) && !decide (image e p)) ∧
      dataBytes e true evs =
        (if scratchSize m a < requiredScratchSize m a ∨ overflows m a then []
         else ((DataAccess.addresses ⟨true, addr a.out, 8⟩).filter
           fun p => !decide (Contract.stack e p) && !decide (image e p))) ∧
      calls e evs = ["lantern_get_current_epoch", "lantern_compute_epoch_at_slot"] ∧
      evs.length =
        (if scratchSize m a < requiredScratchSize m a then
          (match a.preset with | .mainnet => 34 | .minimal => 30)
         else
          (match a.preset with | .mainnet => 34 | .minimal => 30) +
            11 * checkedVisits m a 0 0 (validatorsCount m a) + (if overflows m a then 0 else 9)) ∧
      spec.Guarantees .arm64 stepBound (Contract.stack e) m a (project e f evs) ∧
      Returned e f := by
  obtain ⟨_, _, _, u, v, link⟩ := hadm.2.1
  obtain ⟨f, evs, hw, _, rest⟩ := evalAt e m a hent hadm u v link
  exact ⟨f, evs, hw, rest⟩

/-! ### Contract Theorems (`equal`, `publicTrace`, `nonVacuity`) -/

/-- A caller may change private stack bytes or ordinary output data without
    changing any instruction address observed during the active balance call. -/
theorem pcs_congr {m n : Lantern.Reference.Memory} {a : Args}
    (h : BalanceCall.Inputs m n a) (b u v : BitVec 64) :

    controlPCs b u v a.preset (decide (scratchSize m a < requiredScratchSize m a))
      (decide (overflows m a)) (checkedVisits m a 0 0 (validatorsCount m a)) =
    controlPCs b u v a.preset (decide (scratchSize n a < requiredScratchSize n a))
      (decide (overflows n a)) (checkedVisits n a 0 0 (validatorsCount n a)) := by
  have ov : overflows m a ↔ overflows n a := by unfold overflows; rw [h.total]
  rw [h.scratch, h.required, h.visits, show decide (overflows m a) = decide (overflows n a) by rw [decide_eq_decide]; exact ov]

theorem equal : spec.Equal .arm64 stepBound machine := by
  intro e m a ent adm
  obtain ⟨f, evs, hw, _, _, _, _, hG, hRet⟩ := eval_fn e m a ent adm
  refine ⟨⟨f, project e f evs, evs, hw, rfl⟩, ?_⟩
  intro f' run' ⟨evs', hw', hrun'⟩
  obtain ⟨rfl, rfl⟩ := DWalk.unique hw' hw
  rw [hrun']
  exact ⟨hG, hRet⟩

set_option maxHeartbeats 800000 in
set_option maxHeartbeats 1200000 in
theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ ent₁ ent₂ adm₁ adm₂ hsp hagree hEx₁ hEx₂
  change Lantern.Proofs.ARM64.Contract.Env at e₁ e₂
  obtain ⟨f₁', evs₁, hw₁, hr₁, hw₁_bytes, hc₁, hs₁, _, _⟩ := eval_fn e₁ m₁ a ent₁ adm₁
  obtain ⟨f₂', evs₂, hw₂, hr₂, hw₂_bytes, hc₂, hs₂, _, _⟩ := eval_fn e₂ m₂ a ent₂ adm₂
  rcases hEx₁ with ⟨evs₁', hw₁', rfl⟩
  rcases hEx₂ with ⟨evs₂', hw₂', rfl⟩
  obtain ⟨rfl, rfl⟩ := DWalk.unique hw₁ hw₁'
  obtain ⟨rfl, rfl⟩ := DWalk.unique hw₂ hw₂'
  have hst_agree : ∀ p, Within a.state (beaconStateMinBytes a.preset) p → m₁ p = m₂ p := fun p hp =>
    hagree p (Or.inl hp) (fun h => h)
  have hscr_agree : ∀ p, Within a.scratch 8 p → m₁ p = m₂ p := fun p hp =>
    hagree p (Or.inr (Or.inr hp)) (fun h => h)
  have hst_fit : Fits a.state (beaconStateMinBytes a.preset) := ent₁.2.1
  have hscr_fit : Fits a.scratch 8 := by
    have := ent₁.2.2.2.2.2.1.2.1; have := ent₁.2.2.2.2.2.1.2.2; unfold Fits at *; omega
  have hscr_eq : scratchSize m₁ a = scratchSize m₂ a := by
    unfold scratchSize u64At; exact readLE_eq_of_within m₁ m₂ a.scratch 8 (fun j hj => hscr_agree _ (by
      unfold Within; unfold Fits at hscr_fit; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega))
  have hvc_eq : validatorsCount m₁ a = validatorsCount m₂ a := by
    unfold validatorsCount validatorsCountAt u64At; exact readLE_eq_of_within m₁ m₂ (a.state + validatorsCountOffset a.preset) 8 (fun j hj =>
      hst_agree _ (by
        unfold Within; unfold Fits at hst_fit
        cases hpr : a.preset <;>
          simp only [hpr, validatorsCountOffset, validatorsOffset, beaconStateMinBytes, BitVec.toNat_ofNat] at hst_fit ⊢ <;>
          rw [Nat.mod_eq_of_lt (by omega)] <;> omega))
  have hvo_eq : validatorsPartOffset m₁ a = validatorsPartOffset m₂ a := by
    unfold validatorsPartOffset validatorsPartOffsetAt u64At; exact readLE_eq_of_within m₁ m₂ (a.state + validatorsOffset a.preset) 8 (fun j hj =>
      hst_agree _ (by
        unfold Within; unfold Fits at hst_fit
        cases hpr : a.preset <;>
          simp only [hpr, validatorsOffset, beaconStateMinBytes, BitVec.toNat_ofNat] at hst_fit ⊢ <;>
          rw [Nat.mod_eq_of_lt (by omega)] <;> omega))
  have hreq_eq : requiredScratchSize m₁ a = requiredScratchSize m₂ a := by
    unfold requiredScratchSize; rw [hvc_eq]
  have hbranch_eq : decide (scratchSize m₁ a < requiredScratchSize m₁ a) =
      decide (scratchSize m₂ a < requiredScratchSize m₂ a) := by
    rw [hscr_eq, hreq_eq]
  have hfit_part : Fits (a.state + validatorsPartOffset m₁ a) (validatorMemBytes * validatorsCount m₁ a) :=
    ent₁.2.2.2.2.1
  have hce_eq : currentEpoch m₁ a = currentEpoch m₂ a := by
    rw [currentEpoch_eq_getCurrentEpoch, currentEpoch_eq_getCurrentEpoch]
    exact getCurrentEpoch_ref_eq_of_within a.preset m₁ m₂ a.state hst_fit hst_agree
  have hval_eq : ∀ i, i < validatorsCount m₁ a → ∀ off, off + 8 ≤ validatorMemBytes →
      u64At m₁ (validatorAddr m₁ a i + off) = u64At m₂ (validatorAddr m₂ a i + off) := by
    intro i hi off hoff
    have hvAddr : validatorAddr m₁ a i = validatorAddr m₂ a i := by
      unfold validatorAddr validatorAddrAt
      rw [show validatorsPartOffsetAt a.preset m₁ a.state =
        validatorsPartOffsetAt a.preset m₂ a.state from hvo_eq]
    rw [← hvAddr]
    unfold u64At
    apply readLE_eq_of_within
    intro j hj
    apply hagree _ _ (fun h => h)
    refine Or.inr (Or.inl ?_)
    rw [BitVec.ofNat_add]
    exact within_validator_field m₁ a hfit_part hi hoff j hj
  have hactive : ∀ i, i < validatorsCount m₁ a → isActiveAt m₁ a i = isActiveAt m₂ a i := by
    intro i hi
    change decide (validatorActivationEpoch m₁ a i ≤ currentEpoch m₁ a ∧
        currentEpoch m₁ a < validatorExitEpoch m₁ a i) =
      decide (validatorActivationEpoch m₂ a i ≤ currentEpoch m₂ a ∧
        currentEpoch m₂ a < validatorExitEpoch m₂ a i)
    change decide (u64At m₁ (validatorAddr m₁ a i + validatorActivationEpochOffset) ≤ currentEpoch m₁ a ∧
        currentEpoch m₁ a < u64At m₁ (validatorAddr m₁ a i + validatorExitEpochOffset)) =
      decide (u64At m₂ (validatorAddr m₂ a i + validatorActivationEpochOffset) ≤ currentEpoch m₂ a ∧
        currentEpoch m₂ a < u64At m₂ (validatorAddr m₂ a i + validatorExitEpochOffset))
    rw [hce_eq, hval_eq i hi validatorActivationEpochOffset (by decide),
      hval_eq i hi validatorExitEpochOffset (by decide)]
  have heffective : ∀ i, i < validatorsCount m₁ a →
      validatorEffectiveBalance m₁ a i = validatorEffectiveBalance m₂ a i := by
    intro i hi
    exact hval_eq i hi validatorEffectiveBalanceOffset (by decide)
  have hv_eq : checkedVisits m₁ a 0 0 (validatorsCount m₁ a) =
      checkedVisits m₂ a 0 0 (validatorsCount m₂ a) := by
    rw [← hvc_eq]
    exact checkedVisits_congr m₁ m₂ a 0 0 _ (fun i _ hi => hactive i (by omega))
      (fun i _ hi => heffective i (by omega))
  have ho_eq : overflows m₁ a ↔ overflows m₂ a := by
    unfold overflows sumActiveBalances
    rw [← hvc_eq]
    have aux : ∀ rem idx, idx + rem ≤ validatorsCount m₁ a →
        sumActiveBalancesRem m₁ a rem idx = sumActiveBalancesRem m₂ a rem idx := by
      intro rem
      induction rem with
      | zero => intro _ _; rfl
      | succ rem ih =>
        intro idx hb
        rw [sumActiveBalancesRem, sumActiveBalancesRem, hactive idx (by omega), heffective idx (by omega),
          ih (idx + 1) (by omega)]
    rw [aux _ 0 (by omega)]
  have hloop_eq : ∀ rem idx, idx + rem ≤ validatorsCount m₁ a →
      loopReads m₁ a idx rem = loopReads m₂ a idx rem := by
    intro rem; induction rem with
    | zero => intro idx _; rfl
    | succ rem ih =>
      intro idx hbound
      simp only [loopReads, iterReads, validatorAddr, validatorAddrAt]
      have hvo_at : validatorsPartOffsetAt a.preset m₁ a.state = validatorsPartOffsetAt a.preset m₂ a.state := hvo_eq
      rw [hvo_at, ih (idx + 1) (by omega)]
  have hfull_eq : fullReads m₁ a = fullReads m₂ a := by
    unfold fullReads
    rw [hscr_eq, hreq_eq]
    by_cases hlt : scratchSize m₂ a < requiredScratchSize m₂ a
    · simp only [hlt, ↓reduceIte]
    · simp only [hlt, ↓reduceIte]
      rw [← hv_eq]
      exact congrArg _ (hloop_eq _ 0 (by simpa using checkedVisits_le m₁ a 0 0 _))
  have hstk_eq : ∀ p, decide (Contract.stack e₁ p) = decide (Contract.stack e₂ p) := fun p => by
    rw [decide_eq_decide]; unfold Contract.stack; rw [hsp.2.2.2.1, hsp.2.2.2.2.2.1]
  have himg_eq : ∀ p, decide (image e₁ p) = decide (image e₂ p) := fun p => by
    rw [decide_eq_decide]; unfold image; rw [hsp.1, hsp.2.1]
  have hfilt : (fun p => !decide (Contract.stack e₁ p) && !decide (image e₁ p)) =
      (fun p => !decide (Contract.stack e₂ p) && !decide (image e₂ p)) := by
    funext p; rw [hstk_eq p, himg_eq p]
  refine ⟨?_, ?_, ?_, rfl, ?_⟩
  · change dataBytes e₁ false evs₁ = dataBytes e₂ false evs₂
    rw [hr₁, hr₂, hfull_eq, hfilt]
  · change dataBytes e₁ true evs₁ = dataBytes e₂ true evs₂
    rw [hw₁_bytes, hw₂_bytes, hscr_eq, hreq_eq, hfilt]; simp only [ho_eq]
  · change calls e₁ evs₁ = calls e₂ evs₂
    rw [hc₁, hc₂]
  · change evs₁.length = evs₂.length
    rw [hs₁, hs₂, hscr_eq, hreq_eq, hv_eq]; simp only [ho_eq]

/-! ### Non-Vacuity Witness -/

private def wBase   : BitVec 64 := 0x4739b0#64
private def wC1Base : BitVec 64 := 0x473770#64
private def wC3Base : BitVec 64 := 0x4735d0#64
private def wSp     : BitVec 64 := 0x400000#64
private def wArgs   : Args := { preset := .minimal, state := 0x100000, scratch := 0x200000, out := 0x300000, fork := .phase0, stateBytes := 0x1be8, scratchBytes := 32 }

private def wProg : Arm64.Program :=
  Arm64.Program.ofWords wBase (linkedWords .minimal wBase wC1Base)

private def wC1Prog : Arm64.Program :=
  Arm64.Program.ofWords wC1Base (c1LinkedArr wC1Base wC3Base).toList

private def wC3Prog : Arm64.Program :=
  Arm64.Program.ofWords wC3Base (c3Words .minimal).toList

private def wCalleeName (addr : BitVec 64) : String :=
  if addr == wC1Base then "lantern_get_current_epoch"
  else if addr == wC3Base then "lantern_compute_epoch_at_slot"
  else ""

private def wStateByte (p : BitVec 64) : BitVec 8 :=
  if p == addr wArgs.state || p == addr (wArgs.state + validatorsOffset .minimal + 16) then 0xe8
  else if p == addr (wArgs.state + 1) || p == addr (wArgs.state + validatorsOffset .minimal + 17) then 0x1b
  else 0

private def wMem : Arm64.Memory :=
  { cells := fun p =>
      if p == addr (wArgs.state + validatorsOffset .minimal) then some (some Perm.rw, 0xe8#8)
      else if p == addr (wArgs.state + validatorsOffset .minimal + 1) then some (some Perm.rw, 0x1b#8)
      else if p == addr wArgs.scratch then some (some Perm.rw, 32#8)
      else if Within wArgs.state (beaconStateMinBytes .minimal) p then some (some Perm.rw, wStateByte p)
      else if Within wArgs.scratch 32 p then some (some Perm.rw, 0#8)
      else if Within wArgs.out 8 p then some (some Perm.rw, 0#8)
      else if Within (wSp.toNat - 64) 64 p then some (some Perm.rw, 0#8)
      else if Within wC1Base.toNat 24 p then (mkCodeMem wC1Base wC1Prog).cells p
      else if Within wC3Base.toNat 20 p then (mkCodeMem wC3Base wC3Prog).cells p
      else if Within wBase.toNat (4 * (presetWords .minimal).size) p then (mkCodeMem wBase wProg).cells p
      else none }

private def wState : Arm64.State :=
  let s0 : Arm64.State := default
  let s1 := s0.writeReg64 (argReg 0) (addr wArgs.state)
  let s2 := s1.writeReg64 (argReg 1) (addr wArgs.scratch)
  let s3 := s2.writeReg64 (argReg 2) (addr wArgs.out)
  let s4 := s3.writeReg64 (argReg 30) 0x5000#64
  { s4 with sp := wSp, pc := wBase, mem := wMem, status := .Running }

private def wEnv : Contract.Env :=
  { state := wState
    prog := wProg
    base := wBase
    textBytes := 4 * (presetWords .minimal).size
    calleeName := wCalleeName
    mkEvent := mkEvent
    stackBytes := 64
    entryOffset := 0 }

private theorem wLoaded_helper (b : BitVec 64) (words : Array (BitVec 32)) (bytes_sz : Nat) (hlen : 4 * words.size = bytes_sz)
    (hb : b.toNat + bytes_sz ≤ 2 ^ 64) (halign : b.toNat % 4 = 0)
    (hagree : ∀ i : Nat, i < bytes_sz →
      wMem.cells (b + BitVec.ofNat 64 i) =
        (mkCodeMem b (Arm64.Program.ofWords b words.toList)).cells (b + BitVec.ofNat 64 i)) :
    (Arm64.Program.ofWords b words.toList).CodeLoaded wMem := by
  have hbaseLoad := mkCodeMem_codeLoaded b words halign (by omega)
  unfold Arm64.Program.CodeLoaded at hbaseLoad ⊢
  refine ⟨hbaseLoad.1, hbaseLoad.2.1, fun i hi => ?_⟩
  have hic : i < bytes_sz := by
    have hcl : (Arm64.Program.ofWords b words.toList).code.length = bytes_sz := by
      rw [ofWords_code_length]; simpa using hlen
    rwa [hcl] at hi
  have hpt := hbaseLoad.2.2 i hi
  have hcell := hagree i hic
  change wMem.read8 (b + BitVec.ofNat 64 i) = _ ∧
    wMem.perm (b + BitVec.ofNat 64 i) = some Perm.rx ∧
    wMem.isLazyFree (b + BitVec.ofNat 64 i) = false
  exact ⟨by rw [Arm64.Memory.read8, hcell]; exact hpt.1,
    by rw [Arm64.Memory.perm, hcell]; exact hpt.2.1,
    by rw [Arm64.Memory.isLazyFree, hcell]; exact hpt.2.2⟩

private theorem wProg_eq :
    wProg = Arm64.Program.ofWords wBase (linkedArr .minimal wBase wC1Base).toList := by
  unfold wProg linkedWords; rfl

private theorem wProg_loaded : wProg.CodeLoaded wMem := by
  rw [wProg_eq]
  refine wLoaded_helper wBase (linkedArr .minimal wBase wC1Base) 180 (by decide) (by decide) (by decide) ?_
  intro i hi
  have haddr : (wBase + BitVec.ofNat 64 i).toNat = 0x4739b0 + i := by
    change (0x4739b0#64 + BitVec.ofNat 64 i).toNat = 0x4739b0 + i; bv_omega
  have hc0a : (wBase + BitVec.ofNat 64 i == addr (wArgs.state + validatorsOffset .minimal)) = false :=
    beq_false_of_ne fun h => by
      have := congrArg BitVec.toNat h
      have h2 : (addr (wArgs.state + validatorsOffset .minimal)).toNat = 0x101128 := by decide
      rw [haddr, h2] at this; omega
  have hc0b : (wBase + BitVec.ofNat 64 i == addr (wArgs.state + validatorsOffset .minimal + 1)) = false :=
    beq_false_of_ne fun h => by
      have := congrArg BitVec.toNat h
      have h2 : (addr (wArgs.state + validatorsOffset .minimal + 1)).toNat = 0x101129 := by decide
      rw [haddr, h2] at this; omega
  have hc0c : (wBase + BitVec.ofNat 64 i == addr wArgs.scratch) = false :=
    beq_false_of_ne fun h => by
      have := congrArg BitVec.toNat h
      have h2 : (addr wArgs.scratch).toNat = 0x200000 := by decide
      rw [haddr, h2] at this; omega
  have hc1 : ¬Within wArgs.state (beaconStateMinBytes .minimal) (wBase + BitVec.ofNat 64 i) := by
    unfold Within wArgs beaconStateMinBytes; dsimp only; rw [haddr]; omega
  have hc2 : ¬Within wArgs.scratch 32 (wBase + BitVec.ofNat 64 i) := by
    unfold Within wArgs; dsimp only; rw [haddr]; omega
  have hc3 : ¬Within wArgs.out 8 (wBase + BitVec.ofNat 64 i) := by
    unfold Within wArgs; dsimp only; rw [haddr]; omega
  have hc4 : ¬Within (wSp.toNat - 64) 64 (wBase + BitVec.ofNat 64 i) := by
    unfold Within; rw [haddr, show wSp.toNat = 0x400000 from rfl]; omega
  have hc5 : ¬Within wC1Base.toNat 24 (wBase + BitVec.ofNat 64 i) := by
    unfold Within; rw [haddr, show wC1Base.toNat = 0x473770 from rfl]; omega
  have hc6 : ¬Within wC3Base.toNat 20 (wBase + BitVec.ofNat 64 i) := by
    unfold Within; rw [haddr, show wC3Base.toNat = 0x4735d0 from rfl]; omega
  have hc7 : Within wBase.toNat (4 * (presetWords .minimal).size) (wBase + BitVec.ofNat 64 i) := by
    unfold Within; rw [haddr, show wBase.toNat = 0x4739b0 from rfl, presetWords_size]; dsimp only; omega
  rw [← wProg_eq]
  dsimp only [wMem]
  simp only [hc0a, hc0b, hc0c, hc1, hc2, hc3, hc4, hc5, hc6, hc7, Bool.false_eq_true, ↓reduceIte]

private theorem wC1Prog_loaded : wC1Prog.CodeLoaded wMem := by
  change (Arm64.Program.ofWords wC1Base (c1LinkedArr wC1Base wC3Base).toList).CodeLoaded wMem
  refine wLoaded_helper wC1Base (c1LinkedArr wC1Base wC3Base) 24 (by decide) (by decide) (by decide) ?_
  intro i hi
  have haddr : (wC1Base + BitVec.ofNat 64 i).toNat = 0x473770 + i := by
    change (0x473770#64 + BitVec.ofNat 64 i).toNat = 0x473770 + i; bv_omega
  have hc0a : (wC1Base + BitVec.ofNat 64 i == addr (wArgs.state + validatorsOffset .minimal)) = false :=
    beq_false_of_ne fun h => by
      have := congrArg BitVec.toNat h
      have h2 : (addr (wArgs.state + validatorsOffset .minimal)).toNat = 0x101128 := by decide
      rw [haddr, h2] at this; omega
  have hc0b : (wC1Base + BitVec.ofNat 64 i == addr (wArgs.state + validatorsOffset .minimal + 1)) = false :=
    beq_false_of_ne fun h => by
      have := congrArg BitVec.toNat h
      have h2 : (addr (wArgs.state + validatorsOffset .minimal + 1)).toNat = 0x101129 := by decide
      rw [haddr, h2] at this; omega
  have hc0c : (wC1Base + BitVec.ofNat 64 i == addr wArgs.scratch) = false :=
    beq_false_of_ne fun h => by
      have := congrArg BitVec.toNat h
      have h2 : (addr wArgs.scratch).toNat = 0x200000 := by decide
      rw [haddr, h2] at this; omega
  have hc1 : ¬Within wArgs.state (beaconStateMinBytes .minimal) (wC1Base + BitVec.ofNat 64 i) := by
    unfold Within wArgs beaconStateMinBytes; dsimp only; rw [haddr]; omega
  have hc2 : ¬Within wArgs.scratch 32 (wC1Base + BitVec.ofNat 64 i) := by
    unfold Within wArgs; dsimp only; rw [haddr]; omega
  have hc3 : ¬Within wArgs.out 8 (wC1Base + BitVec.ofNat 64 i) := by
    unfold Within wArgs; dsimp only; rw [haddr]; omega
  have hc4 : ¬Within (wSp.toNat - 64) 64 (wC1Base + BitVec.ofNat 64 i) := by
    unfold Within; rw [haddr, show wSp.toNat = 0x400000 from rfl]; omega
  have hc5 : Within wC1Base.toNat 24 (wC1Base + BitVec.ofNat 64 i) := by
    unfold Within; rw [haddr, show wC1Base.toNat = 0x473770 from rfl]; omega
  change wMem.cells (wC1Base + BitVec.ofNat 64 i) = (mkCodeMem wC1Base wC1Prog).cells (wC1Base + BitVec.ofNat 64 i)
  dsimp only [wMem]
  simp only [hc0a, hc0b, hc0c, hc1, hc2, hc3, hc4, hc5, Bool.false_eq_true, ↓reduceIte]

private theorem wC3Prog_loaded : wC3Prog.CodeLoaded wMem := by
  change (Arm64.Program.ofWords wC3Base (c3Words .minimal).toList).CodeLoaded wMem
  refine wLoaded_helper wC3Base (c3Words .minimal) 20 (by decide) (by decide) (by decide) ?_
  intro i hi
  have haddr : (wC3Base + BitVec.ofNat 64 i).toNat = 0x4735d0 + i := by
    change (0x4735d0#64 + BitVec.ofNat 64 i).toNat = 0x4735d0 + i; bv_omega
  have hc0a : (wC3Base + BitVec.ofNat 64 i == addr (wArgs.state + validatorsOffset .minimal)) = false :=
    beq_false_of_ne fun h => by
      have := congrArg BitVec.toNat h
      have h2 : (addr (wArgs.state + validatorsOffset .minimal)).toNat = 0x101128 := by decide
      rw [haddr, h2] at this; omega
  have hc0b : (wC3Base + BitVec.ofNat 64 i == addr (wArgs.state + validatorsOffset .minimal + 1)) = false :=
    beq_false_of_ne fun h => by
      have := congrArg BitVec.toNat h
      have h2 : (addr (wArgs.state + validatorsOffset .minimal + 1)).toNat = 0x101129 := by decide
      rw [haddr, h2] at this; omega
  have hc0c : (wC3Base + BitVec.ofNat 64 i == addr wArgs.scratch) = false :=
    beq_false_of_ne fun h => by
      have := congrArg BitVec.toNat h
      have h2 : (addr wArgs.scratch).toNat = 0x200000 := by decide
      rw [haddr, h2] at this; omega
  have hc1 : ¬Within wArgs.state (beaconStateMinBytes .minimal) (wC3Base + BitVec.ofNat 64 i) := by
    unfold Within wArgs beaconStateMinBytes; dsimp only; rw [haddr]; omega
  have hc2 : ¬Within wArgs.scratch 32 (wC3Base + BitVec.ofNat 64 i) := by
    unfold Within wArgs; dsimp only; rw [haddr]; omega
  have hc3 : ¬Within wArgs.out 8 (wC3Base + BitVec.ofNat 64 i) := by
    unfold Within wArgs; dsimp only; rw [haddr]; omega
  have hc4 : ¬Within (wSp.toNat - 64) 64 (wC3Base + BitVec.ofNat 64 i) := by
    unfold Within; rw [haddr, show wSp.toNat = 0x400000 from rfl]; omega
  have hc5 : ¬Within wC1Base.toNat 24 (wC3Base + BitVec.ofNat 64 i) := by
    unfold Within; rw [haddr, show wC1Base.toNat = 0x473770 from rfl]; omega
  have hc6 : Within wC3Base.toNat 20 (wC3Base + BitVec.ofNat 64 i) := by
    unfold Within; rw [haddr, show wC3Base.toNat = 0x4735d0 from rfl]; omega
  change wMem.cells (wC3Base + BitVec.ofNat 64 i) = (mkCodeMem wC3Base wC3Prog).cells (wC3Base + BitVec.ofNat 64 i)
  dsimp only [wMem]
  simp only [hc0a, hc0b, hc0c, hc1, hc2, hc3, hc4, hc5, hc6, Bool.false_eq_true, ↓reduceIte]

private theorem wMem_vo : validatorsPartOffset wMem.read8 wArgs = 0x1be8 := by
  unfold validatorsPartOffset
  have : u64At wMem.read8 (wArgs.state + validatorsOffset .minimal) = 0x1be8 := by decide
  exact this

private theorem wMem_vc : validatorsCount wMem.read8 wArgs = 0 := by
  unfold validatorsCount
  have : u64At wMem.read8 (wArgs.state + validatorsCountOffset .minimal) = 0 := by decide
  exact this

private theorem wMem_scr : scratchSize wMem.read8 wArgs = 32 := by
  unfold scratchSize
  have : u64At wMem.read8 wArgs.scratch = 32 := by decide
  exact this

private theorem wMem_rw_of_state (p : BitVec 64) (hp : Within wArgs.state (beaconStateMinBytes .minimal) p) :
    wMem.perm p = some Perm.rw ∧ wMem.isLazyFree p = false := by
  have hcell : wMem.cells p = some (some Perm.rw,
      if (p == addr (wArgs.state + validatorsOffset .minimal)) = true then 0xe8#8
      else if (p == addr (wArgs.state + validatorsOffset .minimal + 1)) = true then 0x1b#8
      else if (p == addr wArgs.scratch) = true then 32#8
      else wStateByte p) := by
    dsimp only [wMem]
    by_cases h0a : (p == addr (wArgs.state + validatorsOffset .minimal)) = true
    · simp only [h0a, ↓reduceIte]
    · by_cases h0b : (p == addr (wArgs.state + validatorsOffset .minimal + 1)) = true
      · simp only [h0a, h0b, Bool.false_eq_true, ↓reduceIte]
      · by_cases h0c : (p == addr wArgs.scratch) = true
        · simp only [h0a, h0b, h0c, Bool.false_eq_true, ↓reduceIte]
        · simp only [h0a, h0b, h0c, hp, Bool.false_eq_true, ↓reduceIte]
  simp only [Arm64.Memory.perm, Arm64.Memory.isLazyFree, hcell]
  exact ⟨rfl, rfl⟩

private theorem wCalleePreset : HasCalleePreset wEnv .minimal := by
  refine ⟨rfl, rfl, rfl, wC1Base, wC3Base, rfl,
    by unfold CallReach callImm; decide,
    by unfold c1CallReach CallReach callImm; decide,
    by decide, by decide,
    wC1Prog_loaded, wC3Prog_loaded,
    fun p hp hst => by
      unfold Contract.stack wEnv wState at hst; unfold Within at hp; dsimp only at hst hp
      rw [show wSp.toNat = 0x400000 from rfl, show wC1Base.toNat = 0x473770 from rfl] at *; omega,
    fun p hp hst => by
      unfold Contract.stack wEnv wState at hst; unfold Within at hp; dsimp only at hst hp
      rw [show wSp.toNat = 0x400000 from rfl, show wC3Base.toNat = 0x4735d0 from rfl] at *; omega,
    by unfold Fits; decide, by unfold Fits; decide, by unfold Apart; decide,
    by unfold Apart; decide, by unfold Apart; decide⟩

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  refine ⟨wEnv, wMem.read8, wArgs, ?_, ⟨⟨⟨.minimal, wCalleePreset⟩, ?_⟩, wCalleePreset, ?_⟩⟩
  · -- `spec.entry`
    refine ⟨by decide, by unfold Fits wArgs beaconStateMinBytes; decide, ?_, ?_, ?_, ?_,
      by decide, by unfold Fits wArgs; decide, by unfold Apart wArgs beaconStateMinBytes; decide,
      ?_, ?_, ?_, ?_, ?_⟩
    · rw [wMem_vo]; unfold wArgs beaconStateMinBytes; decide
    · rw [wMem_vo]
    · rw [wMem_vo, wMem_vc]; unfold Fits wArgs validatorMemBytes; decide
    · refine ⟨by decide, ?_, ?_⟩
      · change 8 ≤ scratchSize wMem.read8 wArgs; rw [wMem_scr]; decide
      · change Fits wArgs.scratch (scratchSize wMem.read8 wArgs); rw [wMem_scr]; unfold Fits wArgs; decide
    · rw [wMem_vo, wMem_vc]; unfold Apart wArgs validatorMemBytes; decide
    · change Apart wArgs.out 8 wArgs.scratch (scratchSize wMem.read8 wArgs); rw [wMem_scr]; unfold Apart wArgs; decide
    · change Apart wArgs.scratch (scratchSize wMem.read8 wArgs) wArgs.state (beaconStateMinBytes wArgs.preset); rw [wMem_scr]; unfold Apart wArgs beaconStateMinBytes; decide
    · change Apart wArgs.scratch (scratchSize wMem.read8 wArgs) (wArgs.state + validatorsPartOffset wMem.read8 wArgs) (validatorMemBytes * validatorsCount wMem.read8 wArgs)
      rw [wMem_scr, wMem_vo, wMem_vc]; unfold Apart wArgs validatorMemBytes; decide
    · unfold layout
      rw [wMem_vo, wMem_vc, wMem_scr]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · decide
      · unfold Fits; decide
      · decide
      · exact Nat.zero_le _
      · decide
      · decide
      · decide
      · rfl
      · unfold Apart; decide
      · unfold Apart; decide
      · unfold Apart; decide
  · -- `base.admissible`
    refine {
      loaded := wProg_loaded
      placed := by simp [wEnv, wBase, presetWords_size]
      running := rfl
      pc := rfl
      memory := fun _ => rfl
      argCount := by dsimp only [argsList, GetTotalActiveBalance.argsList]; decide
      argRegs := fun i hi => by
        change i < 3 at hi
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> decide +revert
      argFit := fun x hx => by
        change x ∈ [wArgs.state, wArgs.scratch, wArgs.out] at hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> unfold wArgs <;> decide
      spAligned := by decide
      stackBytes := rfl
      stackRoom := by decide
      stackApart := fun p hst => by
        unfold Contract.stack wEnv wState at hst
        dsimp only at hst; rw [show wSp.toNat = 0x400000 from rfl] at hst
        refine ⟨?_, ?_, ?_⟩
        · unfold image Within wEnv wBase; dsimp only; rw [presetWords_size]
          rw [show (0x4739b0#64 : BitVec 64).toNat = 0x4739b0 from rfl]; dsimp only; omega
        · rintro (h1 | h2 | h3)
          · unfold Within wArgs beaconStateMinBytes at h1; dsimp only at h1; omega
          · rw [wMem_vo, wMem_vc] at h2; unfold Within wArgs validatorMemBytes at h2; dsimp only at h2; omega
          · unfold Within wArgs at h3; dsimp only at h3; omega
        · change ¬Within wArgs.out 8 p; unfold Within wArgs; dsimp only; omega
      dataApart := fun p hw him => by
        change Within wArgs.out 8 p at hw
        unfold Within wArgs at hw; dsimp only at hw
        unfold image Within wEnv wBase at him
        dsimp only at him; rw [presetWords_size] at him
        rw [show (0x4739b0#64 : BitVec 64).toNat = 0x4739b0 from rfl] at him; dsimp only at him; omega
      stackPerm := fun p hst => by
        unfold Contract.stack wEnv wState at hst
        dsimp only at hst; rw [show wSp.toNat = 0x400000 from rfl] at hst
        have hc0a : (p == addr (wArgs.state + validatorsOffset .minimal)) = false :=
          beq_false_of_ne fun h => by rw [h] at hst; exact absurd hst (by decide)
        have hc0b : (p == addr (wArgs.state + validatorsOffset .minimal + 1)) = false :=
          beq_false_of_ne fun h => by rw [h] at hst; exact absurd hst (by decide)
        have hc0c : (p == addr wArgs.scratch) = false :=
          beq_false_of_ne fun h => by rw [h] at hst; exact absurd hst (by decide)
        have hc1 : ¬Within wArgs.state (beaconStateMinBytes .minimal) p := by
          unfold Within wArgs beaconStateMinBytes; dsimp only; omega
        have hc2 : ¬Within wArgs.scratch 32 p := by
          unfold Within wArgs; dsimp only; omega
        have hc3 : ¬Within wArgs.out 8 p := by
          unfold Within wArgs; dsimp only; omega
        have hc4 : Within (wSp.toNat - 64) 64 p := by
          unfold Within; rw [show wSp.toNat = 0x400000 from rfl]; exact hst
        have hmemRw : wMem.perm p = some Perm.rw ∧ wMem.isLazyFree p = false := by
          have hcell : wMem.cells p = some (some Perm.rw, 0#8) := by
            dsimp only [wMem]
            simp only [hc0a, hc0b, hc0c, hc1, hc2, hc3, hc4, Bool.false_eq_true, ↓reduceIte]
          simp only [Arm64.Memory.perm, Arm64.Memory.isLazyFree, hcell]
          exact ⟨rfl, rfl⟩
        simp only [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm,
          Arm64.Memory.allNoLazyFree, wEnv, wState, hmemRw.1, hmemRw.2]
        exact ⟨rfl, rfl⟩
      readPerm := fun p hr => by
        rcases hr with hr | hr | hr
        · have hmemRw := wMem_rw_of_state p hr
          simp only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
            wEnv, wState, hmemRw.1, hmemRw.2]
          rfl
        · rw [wMem_vo, wMem_vc] at hr; unfold Within validatorMemBytes at hr; omega
        · have hr₈ : Within wArgs.scratch 8 p := hr
          have hr : Within wArgs.scratch 32 p := by
            unfold Within at *
            omega
          have hc0a : (p == addr (wArgs.state + validatorsOffset .minimal)) = false :=
            beq_false_of_ne fun h => by subst h; revert hr; decide
          have hc0b : (p == addr (wArgs.state + validatorsOffset .minimal + 1)) = false :=
            beq_false_of_ne fun h => by subst h; revert hr; decide
          have hc1 : ¬Within wArgs.state (beaconStateMinBytes .minimal) p := by
            unfold Within at hr ⊢; rw [show wArgs.state = 0x100000 from rfl, show wArgs.scratch = 0x200000 from rfl, show beaconStateMinBytes .minimal = 7144 from rfl] at *; omega
          have hmemRw : wMem.perm p = some Perm.rw ∧ wMem.isLazyFree p = false := by
            have hcell : wMem.cells p = some (some Perm.rw, if (p == addr wArgs.scratch) = true then 32#8 else 0#8) := by
              dsimp only [wMem]
              by_cases h0c : (p == addr wArgs.scratch) = true
              · simp only [hc0a, hc0b, h0c, Bool.false_eq_true, ↓reduceIte]
              · simp only [hc0a, hc0b, h0c, hc1, hr, Bool.false_eq_true, ↓reduceIte]
            simp only [Arm64.Memory.perm, Arm64.Memory.isLazyFree, hcell]
            exact ⟨rfl, rfl⟩
          simp only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
            wEnv, wState, hmemRw.1, hmemRw.2]
          rfl
      writePerm := fun p hw => by
        change Within wArgs.out 8 p at hw
        have hc0a : (p == addr (wArgs.state + validatorsOffset .minimal)) = false :=
          beq_false_of_ne fun h => by subst h; revert hw; decide
        have hc0b : (p == addr (wArgs.state + validatorsOffset .minimal + 1)) = false :=
          beq_false_of_ne fun h => by subst h; revert hw; decide
        have hc0c : (p == addr wArgs.scratch) = false :=
          beq_false_of_ne fun h => by subst h; revert hw; decide
        have hc1 : ¬Within wArgs.state (beaconStateMinBytes .minimal) p := by
          unfold Within wArgs at hw; unfold Within wArgs beaconStateMinBytes; dsimp only at hw ⊢; omega
        have hc2 : ¬Within wArgs.scratch 32 p := by
          unfold Within wArgs at hw ⊢; dsimp only at hw ⊢; omega
        have hmemRw : wMem.perm p = some Perm.rw ∧ wMem.isLazyFree p = false := by
          have hcell : wMem.cells p = some (some Perm.rw, 0#8) := by
            dsimp only [wMem]
            simp only [hc0a, hc0b, hc0c, hc1, hc2, hw, Bool.false_eq_true, ↓reduceIte]
          simp only [Arm64.Memory.perm, Arm64.Memory.isLazyFree, hcell]
          exact ⟨rfl, rfl⟩
        simp only [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm,
          Arm64.Memory.allNoLazyFree, wEnv, wState, hmemRw.1, hmemRw.2]
        exact ⟨rfl, rfl⟩ }
  · refine ⟨?_, ?_, ?_⟩
    · intro q hbuf hstk
      unfold argumentByte Within wArgs at hbuf
      unfold Contract.stack wEnv wState at hstk
      dsimp only at hstk hbuf
      rw [show wSp.toNat = 0x400000 from rfl] at hstk
      rcases hbuf with hs | hs | hs <;> omega
    · intro q hbuf
      have hw := wMem_rw_of_state q hbuf
      simp only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
        wEnv, wState, hw.1, hw.2]
      rfl
    · intro q hbuf
      change Within wArgs.scratch 32 q at hbuf
      have hc0a : (q == addr (wArgs.state + validatorsOffset .minimal)) = false :=
        beq_false_of_ne fun he => by subst he; revert hbuf; decide
      have hc0b : (q == addr (wArgs.state + validatorsOffset .minimal + 1)) = false :=
        beq_false_of_ne fun he => by subst he; revert hbuf; decide
      have hc1 : ¬Within wArgs.state (beaconStateMinBytes .minimal) q := by
        unfold Within wArgs at hbuf; unfold Within wArgs beaconStateMinBytes
        dsimp only at hbuf ⊢
        omega
      have hc : wMem.cells q = some (some Perm.rw, if (q == addr wArgs.scratch) = true then 32#8 else 0#8) := by
        dsimp only [wMem]
        by_cases hq : (q == addr wArgs.scratch) = true <;>
          simp only [hc0a, hc0b, hc1, hbuf, hq, Bool.false_eq_true, ↓reduceIte]
      simp only [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm,
        Arm64.Memory.allNoLazyFree, wEnv, wState, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc]
      exact ⟨rfl, rfl⟩

end Lantern.Proofs.ARM64.lantern_get_total_active_balance

namespace Lantern.ARM64.lantern_get_total_active_balance

abbrev machine : Lantern.Contract.Machine Lantern.Reference.GetTotalActiveBalance.Args :=
  Lantern.Proofs.ARM64.lantern_get_total_active_balance.machine

abbrev stepBound : Lantern.Reference.Memory → Lantern.Reference.GetTotalActiveBalance.Args → Nat :=
  Lantern.Proofs.ARM64.lantern_get_total_active_balance.stepBound

theorem equal : Lantern.Reference.GetTotalActiveBalance.spec.Equal .arm64 stepBound machine :=
  Lantern.Proofs.ARM64.lantern_get_total_active_balance.equal

theorem publicTrace : Lantern.Reference.GetTotalActiveBalance.spec.PublicTrace machine :=
  Lantern.Proofs.ARM64.lantern_get_total_active_balance.publicTrace

theorem nonVacuity :
    ∃ e m a, Lantern.Reference.GetTotalActiveBalance.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.ARM64.lantern_get_total_active_balance.nonVacuity

end Lantern.ARM64.lantern_get_total_active_balance
