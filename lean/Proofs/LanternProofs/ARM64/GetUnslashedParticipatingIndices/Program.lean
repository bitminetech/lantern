import LanternModels.ARM64.lantern_get_unslashed_participating_indicesImage
import LanternReference.GetUnslashedParticipatingIndices
import LanternProofs.ARM64.ActivationChurn.Witness
import LanternProofs.ARM64.lantern_compute_fork_data_root.Equal

namespace Lantern.Proofs.ARM64.GetUnslashedParticipatingIndices

open Arm64 Lantern.Models Lantern.Models.ARM64 Lantern.Contract
open Lantern.Reference
open Lantern.Reference.GetUnslashedParticipatingIndices hiding field
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot (r get put load movZ regOp retInst event immOp)
open Lantern.ARM64.ForkDataRoot (field store)
open Lantern.Models.ARM64.lantern_get_unslashed_participating_indices

set_option maxRecDepth 16000
set_option maxHeartbeats 2100000


def words : Preset → Array (BitVec 32)
  | .mainnet => words0
  | .minimal => words1

theorem size (pr : Preset) : (words pr).size = 65 := by cases pr <;> rfl

def ops (pr : Preset) : Array Instr :=
  #[movZ 9 (if pr = .mainnet then 296 else 4392),
    .moveWide .W64 .MOVK (r 9) (if pr = .mainnet then 8 else 0) 16,
    .addSubShift .W64 .ADD (r 9) (r 0) (r 9) .LSL 0,
    field 5 9 8,
    .bitfield .W64 .UBFM (r 8) (r 5) 61 60,
    immOp .ADD 8 8 0x18,
    field 10 4 0,
    .addSubShift .W64 .SUBS .xzr (r 10) (r 8) .LSL 0,
    .bCond .CC 212,
    .addSubImm .W64 .ADD (r 8) (r 8) 256 true,
    field 10 3 0,
    .addSubShift .W64 .SUBS .xzr (r 10) (r 8) .LSL 0,
    .bCond .CC 196,
    field 3 1 0,
    field 2 2 0,
    movZ 10 (if pr = .mainnet then 328 else 6984),
    .moveWide .W64 .MOVK (r 10) (if pr = .mainnet then 41 else 0) 16,
    .addSubShift .W64 .ADD (r 10) (r 0) (r 10) .LSL 0,
    field 8 0 48,
    .bitfield .W64 .UBFM (r 8) (r 8) (GetIndexForNewBuilder.log2SlotsPerEpoch pr) 63,
    .addSubShift .W64 .SUBS .xzr (r 2) (r 8) .LSL 0,
    .bCond .EQ 28,
    .cbz .W64 false (r 8) 164,
    immOp .SUB 8 8 0x1,
    .addSubShift .W64 .SUBS .xzr (r 2) (r 8) .LSL 0,
    .bCond .NE 152,
    field 1 10 0,
    .b (8),
    field 1 10 16,
    .addSubShift .W64 .ADD (r 1) (r 0) (r 1) .LSL 0,
    field 8 9 0,
    .addSubShift .W64 .ADD (r 0) (r 0) (r 8) .LSL 0,
    movZ 8 0x18,
    store 8 4 8,
    movZ 6 0x0,
    movZ 7 0x0,
    .addSubShift .W64 .SUBS .xzr (r 6) (r 5) .LSL 0,
    .bCond .CS 84,
    field 8 0 104,
    .addSubShift .W64 .SUBS .xzr (r 2) (r 8) .LSL 0,
    .bCond .CC 56,
    field 8 0 112,
    .addSubShift .W64 .SUBS .xzr (r 2) (r 8) .LSL 0,
    .bCond .CS 44,
    .ldr .W32 .B8 false (r 8) (.Offset (r 0) 88),
    .cbz .W64 true (r 8) 36,
    .ldr .W32 .B8 false (r 8) (.Offset (r 1) 0),
    .dataProc2 .W32 .LSRV (r 8) (r 8) (r 3),
    .logicalImm .W64 .AND (r 8) (r 8) 1,
    .cbz .W64 false (r 8) 20,
    .bitfield .W64 .UBFM (r 8) (r 7) 61 60,
    .addSubShift .W64 .ADD (r 8) (r 4) (r 8) .LSL 0,
    store 6 8 24,
    immOp .ADD 7 7 0x1,
    immOp .ADD 0 0 0x80,
    immOp .ADD 1 1 0x1,
    immOp .ADD 6 6 0x1,
    .b (-84),
    store 7 4 16,
    movZ 0 0x0,
    retInst,
    movZ 0 0x1,
    retInst,
    movZ 0 0x3,
    retInst]

theorem decoded (pr : Preset) (i : Fin 65) :
    decode ((words pr)[i.val]'(by rw [size]; exact i.isLt)) =
      some (ops pr)[i.val]! := by
  cases pr <;> decide +revert

end Lantern.Proofs.ARM64.GetUnslashedParticipatingIndices
