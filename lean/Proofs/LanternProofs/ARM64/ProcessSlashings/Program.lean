import LanternReference.GetIndexForNewBuilder
import LanternModels.ARM64.lantern_process_slashingsImage
import LanternReference.ProcessSlashings
import LanternProofs.ARM64.ActivationChurn.Witness
import LanternProofs.ARM64.lantern_compute_fork_data_root.Equal

namespace Lantern.Proofs.ARM64.ProcessSlashings

open Arm64 Lantern.Models Lantern.Models.ARM64 Lantern.Contract
open Lantern.Reference
open Lantern.Reference.ProcessSlashings
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot (r get put load movZ regOp retInst event immOp)
open Lantern.ARM64.ForkDataRoot (field store)
open Lantern.Models.ARM64.lantern_process_slashings

set_option maxRecDepth 16000
set_option maxHeartbeats 2100000


def words : Mode → Array (BitVec 32)
  | .phase0 => words0
  | .altair => words1
  | .bellatrix => words2
  | .electra => words3
  | .smallAltair => words4
  | .smallBellatrix => words5
  | .smallElectra => words6

theorem size (pr : Mode) : (words pr).size = 103 := by cases pr <;> rfl

def ops (pr : Mode) : Array Instr :=
  #[movZ 10 (match pr with | .phase0 => 296 | .altair => 296 | .bellatrix => 296 | .electra => 296 | .smallAltair => 4392 | .smallBellatrix => 4392 | .smallElectra => 4392),
    .moveWide .W64 .MOVK (r 10) (match pr with | .phase0 => 8 | .altair => 8 | .bellatrix => 8 | .electra => 8 | .smallAltair => 0 | .smallBellatrix => 0 | .smallElectra => 0) 16,
    .addSubShift .W64 .ADD (r 10) (r 0) (r 10) .LSL 0,
    field 4 10 8,
    .bitfield .W64 .UBFM (r 8) (r 4) 61 60,
    immOp .ADD 8 8 0x20,
    field 7 2 0,
    .addSubShift .W64 .SUBS .xzr (r 7) (r 8) .LSL 0,
    .bCond .CC 372,
    field 1 10 0,
    .addSubShift .W64 .ADD (r 1) (r 0) (r 1) .LSL 0,
    field 2 0 48,
    .bitfield .W64 .UBFM (r 2) (r 2) (GetIndexForNewBuilder.log2SlotsPerEpoch pr.preset) 63,
    movZ 7 0x0,
    .cbz .W64 false (r 4) 52,
    field 8 1 104,
    .addSubShift .W64 .SUBS .xzr (r 2) (r 8) .LSL 0,
    .bCond .CC 28,
    field 8 1 112,
    .addSubShift .W64 .SUBS .xzr (r 2) (r 8) .LSL 0,
    .bCond .CS 16,
    field 8 1 80,
    .addSubShift .W64 .ADDS (r 7) (r 7) (r 8) .LSL 0,
    .bCond .CS 296,
    immOp .ADD 1 1 0x80,
    immOp .SUB 4 4 0x1,
    .b (-48),
    movZ 8 0xca00,
    .moveWide .W64 .MOVK (r 8) 15258 16,
    .addSubShift .W64 .SUBS .xzr (r 7) (r 8) .LSL 0,
    .bCond .CS 8,
    .logicalShift .W64 .ORR (r 7) .xzr (r 8) .LSL 0,
    movZ 1 (match pr with | .phase0 => 328 | .altair => 328 | .bellatrix => 328 | .electra => 328 | .smallAltair => 6472 | .smallBellatrix => 6472 | .smallElectra => 6472),
    .moveWide .W64 .MOVK (r 1) (match pr with | .phase0 => 40 | .altair => 40 | .bellatrix => 40 | .electra => 40 | .smallAltair => 0 | .smallBellatrix => 0 | .smallElectra => 0) 16,
    .addSubShift .W64 .ADD (r 1) (r 0) (r 1) .LSL 0,
    movZ 4 (match pr with | .phase0 => 8192 | .altair => 8192 | .bellatrix => 8192 | .electra => 8192 | .smallAltair => 64 | .smallBellatrix => 64 | .smallElectra => 64),
    movZ 8 0x0,
    field 5 1 0,
    .addSubShift .W64 .ADDS (r 8) (r 8) (r 5) .LSL 0,
    .bCond .CS 232,
    immOp .ADD 1 1 0x8,
    immOp .SUB 4 4 0x1,
    .cbz .W64 true (r 4) (-20),
    movZ 6 (match pr with | .phase0 => 1 | .altair => 2 | .bellatrix => 3 | .electra => 3 | .smallAltair => 2 | .smallBellatrix => 3 | .smallElectra => 3),
    .dataProc3 .W64 .UMULH (r 2) (r 8) (r 6) .xzr,
    .cbz .W64 true (r 2) (208),
    .dataProc3 .W64 .MADD (r 8) (r 8) (r 6) .xzr,
    .addSubShift .W64 .SUBS .xzr (r 8) (r 7) .LSL 0,
    .bCond .CC 8,
    .logicalShift .W64 .ORR (r 8) .xzr (r 7) .LSL 0,
    .logicalShift .W64 .ORR (r 6) .xzr (r 8) .LSL 0,
    movZ 11 0xca00,
    .moveWide .W64 .MOVK (r 11) 15258 16,
    movZ 2 (match pr with | .phase0 => 0 | .altair => 0 | .bellatrix => 0 | .electra => 1 | .smallAltair => 0 | .smallBellatrix => 0 | .smallElectra => 1),
    .cbz .W64 false (r 2) 16,
    .dataProc2 .W64 .UDIV (r 4) (r 7) (r 11),
    .dataProc2 .W64 .UDIV (r 6) (r 6) (r 4),
    movZ 7 0x0,
    field 1 10 0,
    .addSubShift .W64 .ADD (r 1) (r 0) (r 1) .LSL 0,
    field 4 10 8,
    field 5 10 16,
    .addSubShift .W64 .ADD (r 5) (r 0) (r 5) .LSL 0,
    field 0 0 48,
    .bitfield .W64 .UBFM (r 0) (r 0) (GetIndexForNewBuilder.log2SlotsPerEpoch pr.preset) 63,
    movZ 8 (match pr with | .phase0 => 4096 | .altair => 4096 | .bellatrix => 4096 | .electra => 4096 | .smallAltair => 32 | .smallBellatrix => 32 | .smallElectra => 32),
    .addSubShift .W64 .ADD (r 0) (r 0) (r 8) .LSL 0,
    .cbz .W64 false (r 4) 108,
    field 8 1 88,
    .bitfield .W64 .UBFM (r 8) (r 8) 8 7,
    .cbz .W64 false (r 8) 80,
    field 8 1 120,
    .addSubShift .W64 .SUBS .xzr (r 8) (r 0) .LSL 0,
    .bCond .NE 68,
    field 8 1 80,
    .dataProc2 .W64 .UDIV (r 8) (r 8) (r 11),
    .dataProc3 .W64 .UMULH (r 2) (r 8) (r 6) .xzr,
    .cbz .W64 true (r 2) (80),
    .dataProc3 .W64 .MADD (r 8) (r 8) (r 6) .xzr,
    .cbz .W64 false (r 7) 20,
    .dataProc2 .W64 .UDIV (r 8) (r 8) (r 7),
    .dataProc3 .W64 .UMULH (r 2) (r 8) (r 11) .xzr,
    .cbz .W64 true (r 2) (60),
    .dataProc3 .W64 .MADD (r 8) (r 8) (r 11) .xzr,
    field 2 5 0,
    .addSubShift .W64 .SUBS .xzr (r 2) (r 8) .LSL 0,
    .bCond .CS 8,
    .logicalShift .W64 .ORR (r 8) .xzr (r 2) .LSL 0,
    .addSubShift .W64 .SUB (r 2) (r 2) (r 8) .LSL 0,
    store 2 5 0,
    immOp .ADD 1 1 0x80,
    immOp .ADD 5 5 0x8,
    immOp .SUB 4 4 0x1,
    .b (-104),
    .str .X64 .xzr (.Offset (r 3) 0),
    movZ 0 0x0,
    retInst,
    movZ 8 0x4,
    store 8 3 0,
    movZ 0 0x0,
    retInst,
    movZ 0 0x1,
    retInst]

theorem decoded (pr : Mode) (i : Fin 103) :
    decode ((words pr)[i.val]'(by rw [size]; exact i.isLt)) =
      some (ops pr)[i.val]! := by
  cases pr <;> decide +revert

end Lantern.Proofs.ARM64.ProcessSlashings
