import LanternProofs.ARM64.lantern_get_seed.Linked
import LanternModels.ARM64.lantern_get_committee_count_per_slotImage
import LanternProofs.GetCommitteeCountPerSlot.Entries
import LanternProofs.ARM64.ActivationChurn.Witness
import LanternProofs.ARM64.lantern_compute_fork_data_root.Equal

namespace Lantern.Proofs.ARM64.GetCommitteeCountPerSlot

open Arm64 Lantern.Models Lantern.Models.ARM64 Lantern.Contract
open Lantern.Reference
open Lantern.Reference.GetCommitteeCountPerSlot
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot (r get put load movZ regOp retInst event immOp)
open Lantern.ARM64.ForkDataRoot (field store)
open Lantern.Models.ARM64.lantern_get_committee_count_per_slot

set_option maxRecDepth 16000
set_option maxHeartbeats 7000000


theorem reloc0 : lantern_get_committee_count_per_slot.relocations0 = [
  ⟨0x84, "lantern_get_seed", "call"⟩,
  ⟨0x98, "lantern_committee_key", "call"⟩,
  ⟨0x110, "lantern_committee_find", "call"⟩
] := by decide

theorem reloc1 : lantern_get_committee_count_per_slot.relocations1 = [
  ⟨0x7c, "lantern_get_seed", "call"⟩,
  ⟨0x90, "lantern_committee_key", "call"⟩,
  ⟨0x108, "lantern_committee_find", "call"⟩
] := by decide

structure Calls where
  seed : BitVec 64
  key : BitVec 64
  find : BitVec 64

def length (pr : Preset) : Nat := (if pr = .mainnet then 492 else 468)

def seedSite (pr : Preset) : Nat := (if pr = .mainnet then 132 else 124)
def keySite (pr : Preset) : Nat := (if pr = .mainnet then 152 else 144)
def findSite (pr : Preset) : Nat := (if pr = .mainnet then 272 else 264)


def rawWords : Preset → Array (BitVec 32)
  | .mainnet => words0
  | .minimal => words1

theorem size (pr : Preset) : (rawWords pr).size = length pr / 4 := by
  cases pr <;> decide

def imm (d : BitVec 64) := d.extractLsb' 2 26
def branch (d : BitVec 64) : BitVec 32 := 0x25#6 ++ imm d
def invoke (d : BitVec 64) : Instr := .bl ((imm d).signExtend 64 <<< 2)

def linked (pr : Preset) (c : Calls) (i : Nat) : BitVec 32 :=
  if 4*i = seedSite pr then branch c.seed
  else if 4*i = keySite pr then branch c.key
  else if 4*i = findSite pr then branch c.find
  else (rawWords pr)[i]!

def body (pr : Preset) (c : Calls) : Array (BitVec 32) :=
  Array.ofFn (n := length pr / 4) (fun i => linked pr c i.val)

def rawOps0 : Array Instr :=
  #[.stp .W64 (.gpr 29) (.gpr 30) (.PreIndex .sp (-336)),
    .addSubImm .W64 .ADD (.gpr 29) .sp 0 false,
    .stp .W64 (.gpr 19) (.gpr 20) (.Offset .sp 16),
    .stp .W64 (.gpr 21) (.gpr 22) (.Offset .sp 32),
    .stp .W64 (.gpr 23) (.gpr 24) (.Offset .sp 48),
    .stp .W64 (.gpr 25) (.gpr 26) (.Offset .sp 64),
    .stp .W64 (.gpr 27) (.gpr 28) (.Offset .sp 80),
    .logicalShift .W64 .ORR (.gpr 19) .xzr (.gpr 0) .LSL 0,
    .logicalShift .W64 .ORR (.gpr 20) .xzr (.gpr 1) .LSL 0,
    .logicalShift .W64 .ORR (.gpr 24) .xzr (.gpr 2) .LSL 0,
    .logicalShift .W64 .ORR (.gpr 21) .xzr (.gpr 3) .LSL 0,
    .logicalShift .W64 .ORR (.gpr 22) .xzr (.gpr 4) .LSL 0,
    .moveWide .W64 .MOVZ (.gpr 16) 304 0,
    .moveWide .W64 .MOVK (.gpr 16) 8 16,
    .ldr .W64 .X64 false (.gpr 9) (.RegOffset (.gpr 19) (.gpr 16) .UXTX 0),
    .bitfield .W64 .UBFM (.gpr 9) (.gpr 9) 61 60,
    .addSubImm .W64 .ADD (.gpr 9) (.gpr 9) 24 false,
    .moveWide .W64 .MOVZ (.gpr 10) 1 0,
    .dataProc3 .W64 .MADD (.gpr 9) (.gpr 9) (.gpr 10) .xzr,
    .moveWide .W64 .MOVZ (.gpr 10) 0 0,
    .moveWide .W64 .MOVK (.gpr 10) 16 16,
    .addSubShift .W64 .ADD (.gpr 9) (.gpr 9) (.gpr 10) .LSL 0,
    .ldr .W64 .X64 false (.gpr 10) (.Offset (.gpr 21) 0),
    .addSubShift .W64 .SUBS .xzr (.gpr 10) (.gpr 9) .LSL 0,
    .bCond .CC 364,
    .cbz .W64 false (.gpr 24) 212,
    .logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 19) .LSL 0,
    .logicalShift .W64 .ORR (.gpr 1) .xzr (.gpr 20) .LSL 0,
    .addSubImm .W64 .ADD (.gpr 2) .sp 96 false,
    .moveWide .W32 .MOVZ (.gpr 9) 1 0,
    .str .W32 (.gpr 9) (.Offset (.gpr 2) 32),
    .logicalShift .W64 .ORR (.gpr 3) .xzr (.gpr 2) .LSL 0,
    .addSubImm .W64 .ADD (.gpr 2) (.gpr 2) 32 false,
    .bl 0,
    .cbz .W64 true (.gpr 0) 176,
    .logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 19) .LSL 0,
    .logicalShift .W64 .ORR (.gpr 1) .xzr (.gpr 20) .LSL 0,
    .addSubImm .W64 .ADD (.gpr 2) .sp 96 false,
    .bl 0,
    .cbz .W64 true (.gpr 0) 156,
    .logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 24) .LSL 0,
    .ldr .W64 .X64 false (.gpr 1) (.Offset (.gpr 20) 0),
    .addSubImm .W64 .ADD (.gpr 2) .sp 96 false,
    .addSubImm .W64 .ADD (.gpr 9) .sp 192 false,
    .moveWide .W64 .MOVZ (.gpr 10) 1 0,
    .stp .W64 (.gpr 10) (.gpr 1) (.Offset (.gpr 9) 0),
    .moveWide .W64 .MOVZ (.gpr 10) 4 0,
    .str .X64 (.gpr 10) (.Offset (.gpr 9) 16),
    .ldp .W64 false (.gpr 10) (.gpr 11) (.Offset (.gpr 2) 0),
    .stp .W64 (.gpr 10) (.gpr 11) (.Offset (.gpr 9) 24),
    .ldp .W64 false (.gpr 10) (.gpr 11) (.Offset (.gpr 2) 16),
    .stp .W64 (.gpr 10) (.gpr 11) (.Offset (.gpr 9) 40),
    .ldp .W64 false (.gpr 10) (.gpr 11) (.Offset (.gpr 2) 32),
    .stp .W64 (.gpr 10) (.gpr 11) (.Offset (.gpr 9) 56),
    .ldp .W64 false (.gpr 10) (.gpr 11) (.Offset (.gpr 2) 48),
    .stp .W64 (.gpr 10) (.gpr 11) (.Offset (.gpr 9) 72),
    .ldp .W64 false (.gpr 10) (.gpr 11) (.Offset (.gpr 2) 64),
    .stp .W64 (.gpr 10) (.gpr 11) (.Offset (.gpr 9) 88),
    .ldp .W64 false (.gpr 10) (.gpr 11) (.Offset (.gpr 2) 80),
    .stp .W64 (.gpr 10) (.gpr 11) (.Offset (.gpr 9) 104),
    .ldr .W64 .X64 false (.gpr 10) (.Offset (.gpr 0) 8),
    .bitfield .W64 .UBFM (.gpr 10) (.gpr 10) 61 60,
    .addSubImm .W64 .ADD (.gpr 10) (.gpr 10) 152 false,
    .str .X64 (.gpr 10) (.Offset (.gpr 9) 120),
    .addSubImm .W64 .ADD (.gpr 0) (.gpr 0) 24 false,
    .str .X64 (.gpr 0) (.Offset (.gpr 9) 136),
    .logicalShift .W64 .ORR (.gpr 1) .xzr (.gpr 9) .LSL 0,
    .addSubImm .W64 .ADD (.gpr 2) (.gpr 9) 128 false,
    .bl 0,
    .addSubImm .W64 .ADD (.gpr 9) .sp 192 false,
    .ldr .W64 .X64 false (.gpr 10) (.Offset (.gpr 9) 120),
    .ldp .W64 false (.gpr 11) (.gpr 12) (.Offset (.gpr 9) 128),
    .dataProc3 .W64 .MADD (.gpr 0) (.gpr 11) (.gpr 10) (.gpr 12),
    .addSubImm .W64 .ADDS .xzr (.gpr 11) 1 false,
    .condSelect .W64 .CSEL (.gpr 0) .xzr (.gpr 0) .EQ,
    .cbz .W64 false (.gpr 0) 12,
    .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 0) 16),
    .b 92,
    .moveWide .W64 .MOVZ (.gpr 16) 304 0,
    .moveWide .W64 .MOVK (.gpr 16) 8 16,
    .ldr .W64 .X64 false (.gpr 5) (.RegOffset (.gpr 19) (.gpr 16) .UXTX 0),
    .moveWide .W64 .MOVZ (.gpr 9) 1 0,
    .addSubImm .W64 .SUBS .xzr (.gpr 5) 2 true,
    .bCond .CC 92,
    .moveWide .W64 .MOVZ (.gpr 16) 296 0,
    .moveWide .W64 .MOVK (.gpr 16) 8 16,
    .ldr .W64 .X64 false (.gpr 4) (.RegOffset (.gpr 19) (.gpr 16) .UXTX 0),
    .addSubShift .W64 .ADD (.gpr 4) (.gpr 19) (.gpr 4) .LSL 0,
    .ldr .W64 .X64 false (.gpr 3) (.Offset (.gpr 20) 0),
    .moveWide .W64 .MOVZ (.gpr 9) 0 0,
    .ldr .W64 .X64 false (.gpr 10) (.Offset (.gpr 4) 104),
    .ldr .W64 .X64 false (.gpr 11) (.Offset (.gpr 4) 112),
    .addSubShift .W64 .SUBS .xzr (.gpr 10) (.gpr 3) .LSL 0,
    .condCompareReg .W64 true (.gpr 3) (.gpr 11) 2 .LS,
    .condSelect .W64 .CSINC (.gpr 9) (.gpr 9) (.gpr 9) .CS,
    .addSubImm .W64 .SUBS .xzr (.gpr 9) 64 true,
    .bCond .CS 16,
    .addSubImm .W64 .ADD (.gpr 4) (.gpr 4) 128 false,
    .addSubImm .W64 .SUBS (.gpr 5) (.gpr 5) 1 false,
    .bCond .NE (-36),
    .bitfield .W64 .UBFM (.gpr 9) (.gpr 9) 12 63,
    .moveWide .W64 .MOVZ (.gpr 10) 64 0,
    .addSubShift .W64 .SUBS .xzr (.gpr 9) (.gpr 10) .LSL 0,
    .condSelect .W64 .CSEL (.gpr 9) (.gpr 9) (.gpr 10) .CC,
    .addSubImm .W64 .SUBS .xzr (.gpr 9) 1 false,
    .condSelect .W64 .CSINC (.gpr 9) (.gpr 9) .xzr .CS,
    .str .X64 (.gpr 9) (.Offset (.gpr 22) 0),
    .moveWide .W64 .MOVZ (.gpr 0) 0 0,
    .ldp .W64 false (.gpr 27) (.gpr 28) (.Offset .sp 80),
    .ldp .W64 false (.gpr 25) (.gpr 26) (.Offset .sp 64),
    .ldp .W64 false (.gpr 23) (.gpr 24) (.Offset .sp 48),
    .ldp .W64 false (.gpr 21) (.gpr 22) (.Offset .sp 32),
    .ldp .W64 false (.gpr 19) (.gpr 20) (.Offset .sp 16),
    .ldp .W64 false (.gpr 29) (.gpr 30) (.PostIndex .sp 336),
    .ret (.gpr 30),
    .moveWide .W64 .MOVZ (.gpr 0) 1 0,
    .ldp .W64 false (.gpr 27) (.gpr 28) (.Offset .sp 80),
    .ldp .W64 false (.gpr 25) (.gpr 26) (.Offset .sp 64),
    .ldp .W64 false (.gpr 23) (.gpr 24) (.Offset .sp 48),
    .ldp .W64 false (.gpr 21) (.gpr 22) (.Offset .sp 32),
    .ldp .W64 false (.gpr 19) (.gpr 20) (.Offset .sp 16),
    .ldp .W64 false (.gpr 29) (.gpr 30) (.PostIndex .sp 336),
    .ret (.gpr 30)]

def rawOps1 : Array Instr :=
  #[.stp .W64 (.gpr 29) (.gpr 30) (.PreIndex .sp (-336)),
    .addSubImm .W64 .ADD (.gpr 29) .sp 0 false,
    .stp .W64 (.gpr 19) (.gpr 20) (.Offset .sp 16),
    .stp .W64 (.gpr 21) (.gpr 22) (.Offset .sp 32),
    .stp .W64 (.gpr 23) (.gpr 24) (.Offset .sp 48),
    .stp .W64 (.gpr 25) (.gpr 26) (.Offset .sp 64),
    .stp .W64 (.gpr 27) (.gpr 28) (.Offset .sp 80),
    .logicalShift .W64 .ORR (.gpr 19) .xzr (.gpr 0) .LSL 0,
    .logicalShift .W64 .ORR (.gpr 20) .xzr (.gpr 1) .LSL 0,
    .logicalShift .W64 .ORR (.gpr 24) .xzr (.gpr 2) .LSL 0,
    .logicalShift .W64 .ORR (.gpr 21) .xzr (.gpr 3) .LSL 0,
    .logicalShift .W64 .ORR (.gpr 22) .xzr (.gpr 4) .LSL 0,
    .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 19) 4400),
    .bitfield .W64 .UBFM (.gpr 9) (.gpr 9) 61 60,
    .addSubImm .W64 .ADD (.gpr 9) (.gpr 9) 24 false,
    .moveWide .W64 .MOVZ (.gpr 10) 1 0,
    .dataProc3 .W64 .MADD (.gpr 9) (.gpr 9) (.gpr 10) .xzr,
    .moveWide .W64 .MOVZ (.gpr 10) 0 0,
    .moveWide .W64 .MOVK (.gpr 10) 16 16,
    .addSubShift .W64 .ADD (.gpr 9) (.gpr 9) (.gpr 10) .LSL 0,
    .ldr .W64 .X64 false (.gpr 10) (.Offset (.gpr 21) 0),
    .addSubShift .W64 .SUBS .xzr (.gpr 10) (.gpr 9) .LSL 0,
    .bCond .CC 348,
    .cbz .W64 false (.gpr 24) 212,
    .logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 19) .LSL 0,
    .logicalShift .W64 .ORR (.gpr 1) .xzr (.gpr 20) .LSL 0,
    .addSubImm .W64 .ADD (.gpr 2) .sp 96 false,
    .moveWide .W32 .MOVZ (.gpr 9) 1 0,
    .str .W32 (.gpr 9) (.Offset (.gpr 2) 32),
    .logicalShift .W64 .ORR (.gpr 3) .xzr (.gpr 2) .LSL 0,
    .addSubImm .W64 .ADD (.gpr 2) (.gpr 2) 32 false,
    .bl 0,
    .cbz .W64 true (.gpr 0) 176,
    .logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 19) .LSL 0,
    .logicalShift .W64 .ORR (.gpr 1) .xzr (.gpr 20) .LSL 0,
    .addSubImm .W64 .ADD (.gpr 2) .sp 96 false,
    .bl 0,
    .cbz .W64 true (.gpr 0) 156,
    .logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 24) .LSL 0,
    .ldr .W64 .X64 false (.gpr 1) (.Offset (.gpr 20) 0),
    .addSubImm .W64 .ADD (.gpr 2) .sp 96 false,
    .addSubImm .W64 .ADD (.gpr 9) .sp 192 false,
    .moveWide .W64 .MOVZ (.gpr 10) 1 0,
    .stp .W64 (.gpr 10) (.gpr 1) (.Offset (.gpr 9) 0),
    .moveWide .W64 .MOVZ (.gpr 10) 4 0,
    .str .X64 (.gpr 10) (.Offset (.gpr 9) 16),
    .ldp .W64 false (.gpr 10) (.gpr 11) (.Offset (.gpr 2) 0),
    .stp .W64 (.gpr 10) (.gpr 11) (.Offset (.gpr 9) 24),
    .ldp .W64 false (.gpr 10) (.gpr 11) (.Offset (.gpr 2) 16),
    .stp .W64 (.gpr 10) (.gpr 11) (.Offset (.gpr 9) 40),
    .ldp .W64 false (.gpr 10) (.gpr 11) (.Offset (.gpr 2) 32),
    .stp .W64 (.gpr 10) (.gpr 11) (.Offset (.gpr 9) 56),
    .ldp .W64 false (.gpr 10) (.gpr 11) (.Offset (.gpr 2) 48),
    .stp .W64 (.gpr 10) (.gpr 11) (.Offset (.gpr 9) 72),
    .ldp .W64 false (.gpr 10) (.gpr 11) (.Offset (.gpr 2) 64),
    .stp .W64 (.gpr 10) (.gpr 11) (.Offset (.gpr 9) 88),
    .ldp .W64 false (.gpr 10) (.gpr 11) (.Offset (.gpr 2) 80),
    .stp .W64 (.gpr 10) (.gpr 11) (.Offset (.gpr 9) 104),
    .ldr .W64 .X64 false (.gpr 10) (.Offset (.gpr 0) 8),
    .bitfield .W64 .UBFM (.gpr 10) (.gpr 10) 61 60,
    .addSubImm .W64 .ADD (.gpr 10) (.gpr 10) 152 false,
    .str .X64 (.gpr 10) (.Offset (.gpr 9) 120),
    .addSubImm .W64 .ADD (.gpr 0) (.gpr 0) 24 false,
    .str .X64 (.gpr 0) (.Offset (.gpr 9) 136),
    .logicalShift .W64 .ORR (.gpr 1) .xzr (.gpr 9) .LSL 0,
    .addSubImm .W64 .ADD (.gpr 2) (.gpr 9) 128 false,
    .bl 0,
    .addSubImm .W64 .ADD (.gpr 9) .sp 192 false,
    .ldr .W64 .X64 false (.gpr 10) (.Offset (.gpr 9) 120),
    .ldp .W64 false (.gpr 11) (.gpr 12) (.Offset (.gpr 9) 128),
    .dataProc3 .W64 .MADD (.gpr 0) (.gpr 11) (.gpr 10) (.gpr 12),
    .addSubImm .W64 .ADDS .xzr (.gpr 11) 1 false,
    .condSelect .W64 .CSEL (.gpr 0) .xzr (.gpr 0) .EQ,
    .cbz .W64 false (.gpr 0) 12,
    .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 0) 16),
    .b 76,
    .ldr .W64 .X64 false (.gpr 5) (.Offset (.gpr 19) 4400),
    .moveWide .W64 .MOVZ (.gpr 9) 1 0,
    .addSubImm .W64 .SUBS .xzr (.gpr 5) 64 false,
    .bCond .CC 84,
    .ldr .W64 .X64 false (.gpr 4) (.Offset (.gpr 19) 4392),
    .addSubShift .W64 .ADD (.gpr 4) (.gpr 19) (.gpr 4) .LSL 0,
    .ldr .W64 .X64 false (.gpr 3) (.Offset (.gpr 20) 0),
    .moveWide .W64 .MOVZ (.gpr 9) 0 0,
    .ldr .W64 .X64 false (.gpr 10) (.Offset (.gpr 4) 104),
    .ldr .W64 .X64 false (.gpr 11) (.Offset (.gpr 4) 112),
    .addSubShift .W64 .SUBS .xzr (.gpr 10) (.gpr 3) .LSL 0,
    .condCompareReg .W64 true (.gpr 3) (.gpr 11) 2 .LS,
    .condSelect .W64 .CSINC (.gpr 9) (.gpr 9) (.gpr 9) .CS,
    .addSubImm .W64 .SUBS .xzr (.gpr 9) 128 false,
    .bCond .CS 16,
    .addSubImm .W64 .ADD (.gpr 4) (.gpr 4) 128 false,
    .addSubImm .W64 .SUBS (.gpr 5) (.gpr 5) 1 false,
    .bCond .NE (-36),
    .bitfield .W64 .UBFM (.gpr 9) (.gpr 9) 5 63,
    .moveWide .W64 .MOVZ (.gpr 10) 4 0,
    .addSubShift .W64 .SUBS .xzr (.gpr 9) (.gpr 10) .LSL 0,
    .condSelect .W64 .CSEL (.gpr 9) (.gpr 9) (.gpr 10) .CC,
    .addSubImm .W64 .SUBS .xzr (.gpr 9) 1 false,
    .condSelect .W64 .CSINC (.gpr 9) (.gpr 9) .xzr .CS,
    .str .X64 (.gpr 9) (.Offset (.gpr 22) 0),
    .moveWide .W64 .MOVZ (.gpr 0) 0 0,
    .ldp .W64 false (.gpr 27) (.gpr 28) (.Offset .sp 80),
    .ldp .W64 false (.gpr 25) (.gpr 26) (.Offset .sp 64),
    .ldp .W64 false (.gpr 23) (.gpr 24) (.Offset .sp 48),
    .ldp .W64 false (.gpr 21) (.gpr 22) (.Offset .sp 32),
    .ldp .W64 false (.gpr 19) (.gpr 20) (.Offset .sp 16),
    .ldp .W64 false (.gpr 29) (.gpr 30) (.PostIndex .sp 336),
    .ret (.gpr 30),
    .moveWide .W64 .MOVZ (.gpr 0) 1 0,
    .ldp .W64 false (.gpr 27) (.gpr 28) (.Offset .sp 80),
    .ldp .W64 false (.gpr 25) (.gpr 26) (.Offset .sp 64),
    .ldp .W64 false (.gpr 23) (.gpr 24) (.Offset .sp 48),
    .ldp .W64 false (.gpr 21) (.gpr 22) (.Offset .sp 32),
    .ldp .W64 false (.gpr 19) (.gpr 20) (.Offset .sp 16),
    .ldp .W64 false (.gpr 29) (.gpr 30) (.PostIndex .sp 336),
    .ret (.gpr 30)]


def rawOps : Preset → Array Instr
  | .mainnet => rawOps0
  | .minimal => rawOps1

theorem decoded (pr : Preset) (i : Fin (length pr / 4)) :
    decode (rawWords pr)[i.val]! = some (rawOps pr)[i.val]! := by
  cases pr <;> decide +revert

def opAt (pr : Preset) (c : Calls) (i : Nat) : Instr :=
  if 4*i = seedSite pr then invoke c.seed
  else if 4*i = keySite pr then invoke c.key
  else if 4*i = findSite pr then invoke c.find
  else (rawOps pr)[i]!

theorem linkedDecode (pr : Preset) (c : Calls) (i : Fin (length pr / 4)) :
    decode (linked pr c i.val) = some (opAt pr c i.val) := by
  unfold linked opAt
  split
  · exact lantern_get_seed.decodeBl _
  split
  · exact lantern_get_seed.decodeBl _
  split
  · exact lantern_get_seed.decodeBl _
  exact decoded pr i

end Lantern.Proofs.ARM64.GetCommitteeCountPerSlot
