import LanternModels.ARM64.lantern_zero_deltasImage
import LanternProofs.ARM64.lantern_get_seed.Linked
import LanternProofs.ARM64.lantern_zero.Equal
import LanternReference.ZeroDeltas

namespace Lantern.Proofs.ARM64.lantern_zero_deltas

open Arm64 Lantern.Models.ARM64 Lantern.Models.ARM64.lantern_zero_deltas
open Lantern.Reference Lantern.Reference.ZeroDeltas
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers

set_option maxRecDepth 8192

private abbrev x (i : BitVec 5) := Reg.gpr i

def callImm (base callee : BitVec 64) : BitVec 26 :=
  (callee - (base + 64#64)).extractLsb' 2 26

def linkedWords (imm : BitVec 26) : Array (BitVec 32) :=
  words0.set 16 (0x25#6 ++ imm) (by decide)

def insts (imm : BitVec 26) : Array Instr :=
  #[.stp .W64 (x 29) (x 30) (.PreIndex .sp 0xffffffffffffffe0#64),
    .addSubImm .W64 .ADD (x 29) .sp 0 false,
    .ldr .W64 .X64 false (x 2) (.Offset (x 0) 0),
    .moveWide .W64 .MOVZ (x 3) 256 32,
    .addSubShift .W64 .SUBS .xzr (x 3) (x 2) .LSL 0,
    .bCond .CC 52,
    .bitfield .W64 .UBFM (x 3) (x 2) 61 60,
    .addSubImm .W64 .ADD (x 4) (x 3) 24 false,
    .ldr .W64 .X64 false (x 5) (.Offset (x 1) 0),
    .addSubShift .W64 .SUBS .xzr (x 5) (x 4) .LSL 0,
    .bCond .CC 40,
    .moveWide .W64 .MOVZ (x 4) 24 0,
    .stp .W64 (x 4) (x 2) (.Offset (x 1) 8),
    .str .X64 (x 3) (.Offset .sp 16),
    .addSubImm .W64 .ADD (x 0) .sp 16 false,
    .addSubImm .W64 .ADD (x 1) (x 1) 24 false,
    .bl ((imm.signExtend 64) <<< 2),
    .b 16,
    .moveWide .W64 .MOVZ (x 0) 70 0,
    .b 8,
    .moveWide .W64 .MOVZ (x 0) 1 0,
    .ldp .W64 false (x 29) (x 30) (.PostIndex .sp 32),
    .ret (x 30)]

theorem decoded (imm : BitVec 26) (i : Nat) (hi : i < 23) :
    decode (linkedWords imm)[i]! = some (insts imm)[i]! := by
  by_cases hc : i = 16
  · subst i
    change decode (0x25#6 ++ imm) = some (.bl ((imm.signExtend 64) <<< 2))
    exact Lantern.Proofs.ARM64.lantern_get_seed.decodeBl imm
  · have hraw : (linkedWords imm)[i]! = words0[i]! := by
      rw [getElem!_pos (linkedWords imm) i (show i < (linkedWords imm).size from hi),
        getElem!_pos words0 i (show i < words0.size from hi)]
      unfold linkedWords
      exact Array.getElem_set_ne (by decide) (show i < words0.size from hi) (Ne.symm hc)
    rw [hraw]
    interval_cases i
    all_goals first | contradiction | rfl

theorem linkedSize (imm : BitVec 26) : (linkedWords imm).size = 23 := rfl

theorem originalImage :
    linkedWords 0 = words0 ∧ relocations0 = [⟨64, "lantern_zero", "call"⟩] := by constructor <;> rfl

abbrev calleeWords := Lantern.Models.ARM64.lantern_zero.words0

def mkEvent (i : Instr) (s : State) : Event :=
  { pc := s.pc, low := s.sp, accesses := dataAccesses i s,
    target := match i with
      | .bl off => some (s.pc + off)
      | .blr r => some (s.readReg64 r)
      | _ => none }

structure Match (e : Env) (c : BitVec 64) : Prop where
  textSize : e.textBytes = 92
  offset : e.entryOffset = 0
  image : e.prog = Arm64.Program.ofWords e.base (linkedWords (callImm e.base c)).toList
  calleePlacement : e.base + 64#64 + ((callImm e.base c).signExtend 64 <<< 2) = c
  calleeName : e.calleeName c = "lantern_zero"
  calleeLoaded : (Arm64.Program.ofWords c calleeWords.toList).CodeLoaded e.state.mem
  calleeDisjoint : ∀ p, Within c.toNat (4 * calleeWords.size) p → ¬Contract.image e p
  calleeReadOnly : ∀ p, Within c.toNat (4 * calleeWords.size) p → e.state.mem.canWrite p 1 = false
  event : e.mkEvent = mkEvent

def stepBound (m : Lantern.Reference.Memory) (a : Args) : Nat :=
  if expectedStatus m a = Status.OK then 40 * count m a + 32 else 14

end Lantern.Proofs.ARM64.lantern_zero_deltas
