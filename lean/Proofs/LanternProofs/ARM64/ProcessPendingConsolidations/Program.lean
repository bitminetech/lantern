import LanternReference.GetIndexForNewBuilder
import LanternModels.ARM64.lantern_process_pending_consolidationsImage
import LanternReference.ProcessPendingConsolidations
import LanternProofs.ARM64.ActivationChurn.Witness
import LanternProofs.ARM64.lantern_compute_fork_data_root.Equal

namespace Lantern.Proofs.ARM64.ProcessPendingConsolidations

open Arm64 Lantern.Models Lantern.Models.ARM64 Lantern.Contract
open Lantern.Reference
open Lantern.Reference.ProcessPendingConsolidations hiding field
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot (r get put load movZ regOp retInst event immOp)
open Lantern.ARM64.ForkDataRoot (field store)
open Lantern.Models.ARM64.lantern_process_pending_consolidations

set_option maxRecDepth 16000
set_option maxHeartbeats 2100000


def words : Mode → Array (BitVec 32)
  | .mainnet => words0
  | .mainnetG => words1
  | .minimal => words2
  | .minimalG => words3

theorem size (pr : Mode) : (words pr).size = 70 := by cases pr <;> rfl

def ops (pr : Mode) : Array Instr :=
  #[field 4 0 48,
    .bitfield .W64 .UBFM (r 4) (r 4) (GetIndexForNewBuilder.log2SlotsPerEpoch pr.preset) 63,
    immOp .ADD 4 4 0x1,
    movZ 11 (match pr with | .mainnet => 49880 | .mainnetG => 49896 | .minimal => 10456 | .minimalG => 10472),
    .moveWide .W64 .MOVK (r 11) (if pr.preset = .mainnet then 41 else 0) 16,
    .addSubShift .W64 .ADD (r 11) (r 0) (r 11) .LSL 0,
    field 1 11 0,
    .addSubShift .W64 .ADD (r 1) (r 0) (r 1) .LSL 0,
    field 2 11 8,
    movZ 10 (if pr.preset = .mainnet then 296 else 4392),
    .moveWide .W64 .MOVK (r 10) (if pr.preset = .mainnet then 8 else 0) 16,
    .addSubShift .W64 .ADD (r 10) (r 0) (r 10) .LSL 0,
    .cbz .W64 false (r 2) 144,
    field 7 1 0,
    .bitfield .W64 .UBFM (r 8) (r 7) 57 56,
    field 6 10 0,
    .addSubShift .W64 .ADD (r 6) (r 0) (r 6) .LSL 0,
    .addSubShift .W64 .ADD (r 8) (r 6) (r 8) .LSL 0,
    .ldr .W32 .B8 false (r 6) (.Offset (r 8) 88),
    .cbz .W64 true (r 6) 104,
    field 6 8 120,
    .addSubShift .W64 .SUBS .xzr (r 4) (r 6) .LSL 0,
    .bCond .CC 104,
    field 5 1 8,
    .addSubShift .W64 .SUBS .xzr (r 7) (r 5) .LSL 0,
    .bCond .EQ 80,
    field 8 8 80,
    field 6 10 16,
    .addSubShift .W64 .ADD (r 6) (r 0) (r 6) .LSL 0,
    .bitfield .W64 .UBFM (r 7) (r 7) 61 60,
    .addSubShift .W64 .ADD (r 7) (r 6) (r 7) .LSL 0,
    .bitfield .W64 .UBFM (r 5) (r 5) 61 60,
    .addSubShift .W64 .ADD (r 5) (r 6) (r 5) .LSL 0,
    field 6 7 0,
    .addSubShift .W64 .SUBS .xzr (r 6) (r 8) .LSL 0,
    .bCond .CS 8,
    immOp .ADD 8 6 0x0,
    field 6 5 0,
    .addSubShift .W64 .ADD (r 6) (r 6) (r 8) .LSL 0,
    .addSubShift .W64 .SUBS .xzr (r 6) (r 8) .LSL 0,
    .bCond .CC 104,
    store 6 5 0,
    field 6 7 0,
    .addSubShift .W64 .SUB (r 6) (r 6) (r 8) .LSL 0,
    store 6 7 0,
    immOp .ADD 1 1 0x10,
    immOp .SUB 2 2 0x1,
    .b (-140),
    field 8 11 8,
    .addSubShift .W64 .SUBS .xzr (r 2) (r 8) .LSL 0,
    .bCond .EQ 52,
    store 2 11 8,
    field 8 11 0,
    .addSubShift .W64 .ADD (r 0) (r 0) (r 8) .LSL 0,
    .cbz .W64 false (r 2) 36,
    field 8 1 0,
    store 8 0 0,
    field 8 1 8,
    store 8 0 8,
    immOp .ADD 1 1 0x10,
    immOp .ADD 0 0 0x10,
    immOp .SUB 2 2 0x1,
    .b (-32),
    .str .X64 .xzr (.Offset (r 3) 0),
    movZ 0 0x0,
    retInst,
    movZ 8 0x4,
    store 8 3 0,
    movZ 0 0x0,
    retInst]

theorem decoded (pr : Mode) (i : Fin 70) :
    decode ((words pr)[i.val]'(by rw [size]; exact i.isLt)) =
      some (ops pr)[i.val]! := by
  cases pr <;> decide +revert

end Lantern.Proofs.ARM64.ProcessPendingConsolidations
