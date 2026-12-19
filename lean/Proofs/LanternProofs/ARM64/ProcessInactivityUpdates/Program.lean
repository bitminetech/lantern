import LanternReference.GetIndexForNewBuilder
import LanternModels.ARM64.lantern_process_inactivity_updatesImage
import LanternReference.ProcessInactivityUpdates
import LanternProofs.ARM64.ActivationChurn.Witness
import LanternProofs.ARM64.lantern_compute_fork_data_root.Equal

namespace Lantern.Proofs.ARM64.ProcessInactivityUpdates

open Arm64 Lantern.Models Lantern.Models.ARM64 Lantern.Contract
open Lantern.Reference
open Lantern.Reference.ProcessInactivityUpdates hiding field
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot (r get put load movZ regOp retInst event immOp)
open Lantern.ARM64.ForkDataRoot (field store)
open Lantern.Models.ARM64.lantern_process_inactivity_updates

set_option maxRecDepth 16000
set_option maxHeartbeats 2100000


def words : Preset → Array (BitVec 32)
  | .mainnet => words0
  | .minimal => words1

theorem size (pr : Preset) : (words pr).size = 84 := by cases pr <;> rfl

def ops (pr : Preset) : Array Instr :=
  #[movZ 10 (if pr = .mainnet then 296 else 4392),
    .moveWide .W64 .MOVK (r 10) (if pr = .mainnet then 8 else 0) 16,
    .addSubShift .W64 .ADD (r 10) (r 0) (r 10) .LSL 0,
    field 7 10 8,
    .addSubShift .W64 .ADD (r 8) (r 7) (r 7) .LSL 0,
    .addSubShift .W64 .ADD (r 8) (r 8) (r 7) .LSL 0,
    .bitfield .W64 .UBFM (r 8) (r 8) 61 60,
    immOp .ADD 8 8 0x48,
    .addSubImm .W64 .ADD (r 8) (r 8) 256 true,
    field 9 2 0,
    .addSubShift .W64 .SUBS .xzr (r 9) (r 8) .LSL 0,
    .bCond .CC 268,
    field 4 0 48,
    .bitfield .W64 .UBFM (r 4) (r 4) (GetIndexForNewBuilder.log2SlotsPerEpoch pr) 63,
    .cbz .W64 false (r 4) 244,
    movZ 11 (if pr = .mainnet then 328 else 6984),
    .moveWide .W64 .MOVK (r 11) (if pr = .mainnet then 41 else 0) 16,
    .addSubShift .W64 .ADD (r 11) (r 0) (r 11) .LSL 0,
    field 8 11 120,
    movZ 2 0x0,
    .addSubShift .W64 .SUBS .xzr (r 8) (r 4) .LSL 0,
    .bCond .CC 12,
    movZ 1 0x0,
    .b (24),
    immOp .ADD 1 1 0xc0,
    immOp .ADD 8 8 0x5,
    .addSubShift .W64 .SUBS .xzr (r 8) (r 4) .LSL 0,
    .bCond .CC 8,
    field 2 1 8,
    field 5 11 0,
    .addSubShift .W64 .ADD (r 5) (r 0) (r 5) .LSL 0,
    field 6 11 160,
    .addSubShift .W64 .ADD (r 6) (r 0) (r 6) .LSL 0,
    field 8 10 0,
    .addSubShift .W64 .ADD (r 0) (r 0) (r 8) .LSL 0,
    .cbz .W64 false (r 7) 160,
    field 8 0 104,
    .addSubShift .W64 .SUBS .xzr (r 8) (r 4) .LSL 0,
    .bCond .CS 52,
    field 8 0 112,
    .addSubShift .W64 .SUBS .xzr (r 8) (r 4) .LSL 0,
    .bCond .CC 40,
    .ldr .W32 .B8 false (r 8) (.Offset (r 0) 88),
    .cbz .W64 true (r 8) 52,
    .ldr .W32 .B8 false (r 8) (.Offset (r 5) 0),
    .logicalImm .W64 .AND (r 8) (r 8) 2,
    .cbz .W64 false (r 8) 40,
    field 8 6 0,
    .cbz .W64 false (r 8) 60,
    immOp .SUB 8 8 0x1,
    .b (52),
    .ldr .W32 .B8 false (r 8) (.Offset (r 0) 88),
    .cbz .W64 false (r 8) 72,
    field 8 0 120,
    .addSubShift .W64 .SUBS .xzr (r 4) (r 8) .LSL 0,
    .bCond .CS 60,
    .cbz .W64 false (r 1) 96,
    field 8 6 0,
    field 9 1 0,
    .addSubShift .W64 .ADD (r 8) (r 8) (r 9) .LSL 0,
    .addSubShift .W64 .SUBS .xzr (r 8) (r 9) .LSL 0,
    .bCond .CC 76,
    .b (8),
    .cbz .W64 false (r 1) 68,
    .addSubShift .W64 .SUBS .xzr (r 8) (r 2) .LSL 0,
    .bCond .CS 12,
    movZ 8 0x0,
    .b (8),
    .addSubShift .W64 .SUB (r 8) (r 8) (r 2) .LSL 0,
    store 8 6 0,
    immOp .ADD 0 0 0x80,
    immOp .ADD 5 5 0x1,
    immOp .ADD 6 6 0x8,
    immOp .SUB 7 7 0x1,
    .b (-156),
    .str .X64 .xzr (.Offset (r 3) 0),
    movZ 0 0x0,
    retInst,
    movZ 0 0x1,
    retInst,
    movZ 8 0x4,
    store 8 3 0,
    movZ 0 0x0,
    retInst]

theorem decoded (pr : Preset) (i : Fin 84) :
    decode ((words pr)[i.val]'(by rw [size]; exact i.isLt)) =
      some (ops pr)[i.val]! := by
  cases pr <;> decide +revert

end Lantern.Proofs.ARM64.ProcessInactivityUpdates
