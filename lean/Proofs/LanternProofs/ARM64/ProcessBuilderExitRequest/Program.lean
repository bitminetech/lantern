import LanternReference.GetIndexForNewBuilder
import LanternModels.ARM64.lantern_process_builder_exit_requestImage
import LanternReference.ProcessBuilderExitRequest
import LanternProofs.ARM64.ActivationChurn.Witness
import LanternProofs.ARM64.lantern_compute_fork_data_root.Equal

namespace Lantern.Proofs.ARM64.ProcessBuilderExitRequest

open Arm64 Lantern.Models Lantern.Models.ARM64 Lantern.Contract
open Lantern.Reference
open Lantern.Reference.ProcessBuilderExitRequest hiding field
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot (r get put load movZ regOp retInst event immOp)
open Lantern.ARM64.ForkDataRoot (field store)
open Lantern.Models.ARM64.lantern_process_builder_exit_request

set_option maxRecDepth 16000
set_option maxHeartbeats 2100000


def words : Preset → Array (BitVec 32)
  | .mainnet => words0
  | .minimal => words1

theorem size (pr : Preset) : (words pr).size = 87 := by cases pr <;> rfl

def ops (pr : Preset) : Array Instr :=
  #[movZ 11 (if pr = .mainnet then 50424 else 10616),
    .moveWide .W64 .MOVK (r 11) (if pr = .mainnet then 41 else 0) 16,
    .addSubShift .W64 .ADD (r 11) (r 0) (r 11) .LSL 0,
    field 5 11 0,
    .addSubShift .W64 .ADD (r 5) (r 0) (r 5) .LSL 0,
    field 3 11 8,
    movZ 6 0x0,
    .cbz .W64 false (r 3) 292,
    movZ 7 0x0,
    .addSubShift .W64 .ADD (r 8) (r 5) (r 7) .LSL 0,
    .ldr .W32 .W32 false (r 8) (.Offset (r 8) 0),
    .addSubShift .W64 .ADD (r 9) (r 1) (r 7) .LSL 0,
    .ldr .W32 .W32 false (r 9) (.Offset (r 9) 20),
    .addSubShift .W64 .SUBS .xzr (r 8) (r 9) .LSL 0,
    .bCond .NE (20),
    immOp .ADD 7 7 0x4,
    .addSubImm .W64 .SUBS .xzr (r 7) 0x30 false,
    .bCond .NE (-32),
    .b (20),
    immOp .ADD 5 5 0x60,
    immOp .ADD 6 6 0x1,
    immOp .SUB 3 3 0x1,
    .b (-60),
    movZ 11 (if pr = .mainnet then 448 else 7104),
    .moveWide .W64 .MOVK (r 11) (if pr = .mainnet then 41 else 0) 16,
    .addSubShift .W64 .ADD (r 11) (r 0) (r 11) .LSL 0,
    field 9 11 0,
    field 8 5 80,
    .addSubShift .W64 .SUBS .xzr (r 8) (r 9) .LSL 0,
    .bCond .CS (204),
    field 8 5 88,
    immOp .ADD 8 8 0x1,
    .cbz .W64 true (r 8) (192),
    movZ 7 0x0,
    .addSubShift .W64 .ADD (r 8) (r 5) (r 7) .LSL 0,
    .ldr .W32 .B8 false (r 8) (.Offset (r 8) 49),
    .addSubShift .W64 .ADD (r 9) (r 1) (r 7) .LSL 0,
    .ldr .W32 .B8 false (r 9) (.Offset (r 9) 0),
    .addSubShift .W64 .SUBS .xzr (r 8) (r 9) .LSL 0,
    .bCond .NE (164),
    immOp .ADD 7 7 0x1,
    .addSubImm .W64 .SUBS .xzr (r 7) 0x14 false,
    .bCond .NE (-32),
    movZ 7 0x0,
    movZ 11 (if pr = .mainnet then 55056 else 11544),
    .moveWide .W64 .MOVK (r 11) (if pr = .mainnet then 41 else 0) 16,
    .addSubShift .W64 .ADD (r 11) (r 0) (r 11) .LSL 0,
    field 1 11 0,
    .addSubShift .W64 .ADD (r 1) (r 0) (r 1) .LSL 0,
    field 3 11 8,
    .cbz .W64 false (r 3) 40,
    field 8 1 32,
    .addSubShift .W64 .SUBS .xzr (r 6) (r 8) .LSL 0,
    .bCond .NE (16),
    field 8 1 24,
    .addSubShift .W64 .ADDS (r 7) (r 7) (r 8) .LSL 0,
    .bCond .CS (108),
    immOp .ADD 1 1 0x28,
    immOp .SUB 3 3 0x1,
    .b (-36),
    movZ 1 (if pr = .mainnet then 51472 else 10648),
    .moveWide .W64 .MOVK (r 1) (if pr = .mainnet then 41 else 0) 16,
    .addSubShift .W64 .ADD (r 1) (r 0) (r 1) .LSL 0,
    movZ 3 (if pr = .mainnet then 64 else 16),
    field 8 1 40,
    .addSubShift .W64 .SUBS .xzr (r 6) (r 8) .LSL 0,
    .bCond .NE (16),
    field 8 1 32,
    .addSubShift .W64 .ADDS (r 7) (r 7) (r 8) .LSL 0,
    .bCond .CS (56),
    immOp .ADD 1 1 0x38,
    immOp .SUB 3 3 0x1,
    .cbz .W64 true (r 3) (-32),
    .cbz .W64 true (r 7) (28),
    field 8 0 48,
    .bitfield .W64 .UBFM (r 8) (r 8) (GetIndexForNewBuilder.log2SlotsPerEpoch pr) 63,
    field 9 2 1312,
    .addSubShift .W64 .ADDS (r 8) (r 8) (r 9) .LSL 0,
    .bCond .CS (20),
    store 8 5 88,
    movZ 0 0x0,
    store 0 4 0,
    retInst,
    movZ 0 0x4,
    store 0 4 0,
    movZ 0 0x0,
    retInst]

theorem decoded (pr : Preset) (i : Fin 87) :
    decode ((words pr)[i.val]'(by rw [size]; exact i.isLt)) =
      some (ops pr)[i.val]! := by
  cases pr <;> decide +revert

end Lantern.Proofs.ARM64.ProcessBuilderExitRequest
