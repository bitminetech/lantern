import LanternReference.GetIndexForNewBuilder
import LanternModels.ARM64.lantern_store_pruneImage
import LanternReference.StorePrune
import LanternProofs.ARM64.ActivationChurn.Witness
import LanternProofs.ARM64.lantern_compute_fork_data_root.Equal

namespace Lantern.Proofs.ARM64.StorePrune

open Arm64 Lantern.Models Lantern.Models.ARM64 Lantern.Contract
open Lantern.Reference
open Lantern.Reference.StorePrune
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot (r get put load movZ regOp retInst event immOp)
open Lantern.ARM64.ForkDataRoot (field store)
open Lantern.Models.ARM64.lantern_store_prune

set_option maxRecDepth 16000
set_option maxHeartbeats 2100000


def words : Preset → Array (BitVec 32)
  | .mainnet => words0
  | .minimal => words1

theorem relocations : relocations0 = [] ∧
    relocations1 = relocations0 := by decide

theorem size (pr : Preset) : (words pr).size = 127 := by cases pr <;> rfl

def ops (pr : Preset) : Array Instr :=
  #[.stp .W64 (r 29) (r 30) (.PreIndex .sp (-96)),
    .addSubImm .W64 .ADD (r 29) .sp 0 false,
    .stp .W64 (r 19) (r 20) (.Offset .sp (16)),
    .stp .W64 (r 21) (r 22) (.Offset .sp (32)),
    .stp .W64 (r 23) (r 24) (.Offset .sp (48)),
    .stp .W64 (r 25) (r 26) (.Offset .sp (64)),
    .stp .W64 (r 27) (r 28) (.Offset .sp (80)),
    .logicalShift .W64 .ORR (r 19) .xzr (r 0) .LSL 0,
    .ldr .W64 .X64 false (r 21) (.Offset (r 19) (272)),
    .ldr .W64 .X64 false (r 9) (.Offset (r 1) 0),
    .bitfield .W64 .UBFM (r 10) (r 21) 61 60,
    immOp .ADD 11 10 0x18,
    movZ 12 0x0,
    .moveWide .W64 .MOVK (r 12) 16 16,
    .addSubShift .W64 .ADD (r 11) (r 11) (r 12) .LSL 0,
    .addSubShift .W64 .SUBS .xzr (r 9) (r 11) .LSL 0,
    .bCond .CC (412),
    .logicalImm .W64 .AND (r 9) (r 9) 0xfffffffffffffff8,
    .addSubShift .W64 .SUB (r 9) (r 9) (r 10) .LSL 0,
    .addSubShift .W64 .ADD (r 20) (r 1) (r 9) .LSL 0,
    .ldr .W64 .X64 false (r 23) (.Offset (r 19) (264)),
    .addSubShift .W64 .ADD (r 23) (r 19) (r 23) .LSL 0,
    movZ 26 (if pr = .mainnet then 576 else 328),
    immOp .ADD 9 19 0x48,
    .ldp .W64 false (r 10) (r 11) (.Offset (r 9) 0),
    .ldp .W64 false (r 12) (r 13) (.Offset (r 9) (16)),
    .logicalShift .W64 .ORR (r 22) .xzr (r 21) .LSL 0,
    .cbz .W64 false (r 22) (336),
    immOp .SUB 22 22 0x1,
    .dataProc3 .W64 .MADD (r 9) (r 22) (r 26) (r 23),
    .ldp .W64 false (r 14) (r 15) (.Offset (r 9) 0),
    .addSubShift .W64 .SUBS .xzr (r 14) (r 10) .LSL 0,
    .condCompareReg .W64 true (r 15) (r 11) 0 .EQ,
    .bCond .NE (-24),
    .ldp .W64 false (r 14) (r 15) (.Offset (r 9) (16)),
    .addSubShift .W64 .SUBS .xzr (r 14) (r 12) .LSL 0,
    .condCompareReg .W64 true (r 15) (r 13) 0 .EQ,
    .bCond .NE (-40),
    movZ 24 0x0,
    movZ 25 0x0,
    .addSubShift .W64 .SUBS .xzr (r 24) (r 21) .LSL 0,
    .bCond .CS (76),
    .moveWide .W64 .MOVN (r 9) 0 0,
    .addSubShift .W64 .SUBS .xzr (r 24) (r 22) .LSL 0,
    .bCond .CC (52),
    .bCond .EQ (40),
    .dataProc3 .W64 .MADD (r 10) (r 24) (r 26) (r 23),
    .ldr .W64 .X64 false (r 11) (.Offset (r 10) (80)),
    .addSubImm .W64 .ADDS .xzr (r 11) 1 false,
    .bCond .EQ (32),
    .addSubShift .W64 .SUBS .xzr (r 11) (r 22) .LSL 0,
    .bCond .CC (24),
    .ldr .W64 .X64 false (r 12) (.RegOffset (r 20) (r 11) .UXTX 3),
    .addSubImm .W64 .ADDS .xzr (r 12) 1 false,
    .bCond .EQ (12),
    .logicalShift .W64 .ORR (r 9) .xzr (r 25) .LSL 0,
    immOp .ADD 25 25 0x1,
    .str .X64 (r 9) (.RegOffset (r 20) (r 24) .UXTX 3),
    immOp .ADD 24 24 0x1,
    .b (-76),
    .logicalShift .W64 .ORR (r 24) .xzr (r 22) .LSL 0,
    .addSubShift .W64 .SUBS .xzr (r 24) (r 21) .LSL 0,
    .bCond .CS (112),
    .ldr .W64 .X64 false (r 9) (.RegOffset (r 20) (r 24) .UXTX 3),
    .addSubImm .W64 .ADDS .xzr (r 9) 1 false,
    .bCond .EQ (92),
    .dataProc3 .W64 .MADD (r 10) (r 24) (r 26) (r 23),
    .dataProc3 .W64 .MADD (r 11) (r 9) (r 26) (r 23),
    .moveWide .W64 .MOVN (r 13) 0 0,
    .addSubShift .W64 .SUBS .xzr (r 24) (r 22) .LSL 0,
    .bCond .EQ (12),
    .ldr .W64 .X64 false (r 12) (.Offset (r 10) (80)),
    .ldr .W64 .X64 false (r 13) (.RegOffset (r 20) (r 12) .UXTX 3),
    .ldr .W64 .X64 false (r 12) (.Offset (r 10) (264)),
    .addSubImm .W64 .ADDS .xzr (r 12) 1 false,
    .bCond .EQ (8),
    .ldr .W64 .X64 false (r 12) (.RegOffset (r 20) (r 12) .UXTX 3),
    .addSubShift .W64 .SUBS .xzr (r 10) (r 11) .LSL 0,
    .bCond .EQ (32),
    movZ 14 (if pr = .mainnet then 72 else 41),
    .logicalShift .W64 .ORR (r 15) .xzr (r 10) .LSL 0,
    .logicalShift .W64 .ORR (r 16) .xzr (r 11) .LSL 0,
    .ldr .W64 .X64 false (r 17) (.PostIndex (r 15) (8)),
    .str .X64 (r 17) (.PostIndex (r 16) (8)),
    .addSubImm .W64 .SUBS (r 14) (r 14) 1 false,
    .bCond .NE (-12),
    .str .X64 (r 13) (.Offset (r 11) (80)),
    .str .X64 (r 12) (.Offset (r 11) (264)),
    immOp .ADD 24 24 0x1,
    .b (-112),
    .ldr .W64 .X64 false (r 9) (.Offset (r 19) (280)),
    .ldr .W64 .X64 false (r 10) (.Offset (r 19) (288)),
    .addSubShift .W64 .ADD (r 9) (r 19) (r 9) .LSL 0,
    .cbz .W64 false (r 10) (36),
    .ldr .W64 .X64 false (r 11) (.Offset (r 9) (8)),
    .addSubShift .W64 .SUBS .xzr (r 11) (r 21) .LSL 0,
    .bCond .CS (12),
    .ldr .W64 .X64 false (r 11) (.RegOffset (r 20) (r 11) .UXTX 3),
    .str .X64 (r 11) (.Offset (r 9) (8)),
    immOp .ADD 9 9 0x20,
    immOp .SUB 10 10 0x1,
    .b (-32),
    .str .X64 (r 25) (.Offset (r 19) (272)),
    movZ 0 0x0,
    .ldp .W64 false (r 27) (r 28) (.Offset .sp (80)),
    .ldp .W64 false (r 25) (r 26) (.Offset .sp (64)),
    .ldp .W64 false (r 23) (r 24) (.Offset .sp (48)),
    .ldp .W64 false (r 21) (r 22) (.Offset .sp (32)),
    .ldp .W64 false (r 19) (r 20) (.Offset .sp (16)),
    .ldp .W64 false (r 29) (r 30) (.PostIndex .sp (96)),
    retInst,
    movZ 0 0x21,
    .ldp .W64 false (r 27) (r 28) (.Offset .sp (80)),
    .ldp .W64 false (r 25) (r 26) (.Offset .sp (64)),
    .ldp .W64 false (r 23) (r 24) (.Offset .sp (48)),
    .ldp .W64 false (r 21) (r 22) (.Offset .sp (32)),
    .ldp .W64 false (r 19) (r 20) (.Offset .sp (16)),
    .ldp .W64 false (r 29) (r 30) (.PostIndex .sp (96)),
    retInst,
    movZ 0 0x1,
    .ldp .W64 false (r 27) (r 28) (.Offset .sp (80)),
    .ldp .W64 false (r 25) (r 26) (.Offset .sp (64)),
    .ldp .W64 false (r 23) (r 24) (.Offset .sp (48)),
    .ldp .W64 false (r 21) (r 22) (.Offset .sp (32)),
    .ldp .W64 false (r 19) (r 20) (.Offset .sp (16)),
    .ldp .W64 false (r 29) (r 30) (.PostIndex .sp (96)),
    retInst]

theorem decoded (pr : Preset) (i : Fin 127) :
    decode ((words pr)[i.val]'(by rw [size]; exact i.isLt)) =
      some (ops pr)[i.val]! := by
  cases pr <;> decide +revert

end Lantern.Proofs.ARM64.StorePrune
