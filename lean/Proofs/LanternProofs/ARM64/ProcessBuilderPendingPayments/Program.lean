import LanternReference.GetIndexForNewBuilder
import LanternModels.ARM64.lantern_process_builder_pending_paymentsImage
import LanternReference.ProcessBuilderPendingPayments
import LanternProofs.ARM64.ActivationChurn.Witness
import LanternProofs.ARM64.lantern_compute_fork_data_root.Equal

namespace Lantern.Proofs.ARM64.ProcessBuilderPendingPayments

open Arm64 Lantern.Models Lantern.Models.ARM64 Lantern.Contract
open Lantern.Reference
open Lantern.Reference.ProcessBuilderPendingPayments hiding field
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot (r get put load movZ regOp retInst event immOp)
open Lantern.ARM64.ForkDataRoot (field store)
open Lantern.Models.ARM64.lantern_process_builder_pending_payments

set_option maxRecDepth 16000
set_option maxHeartbeats 2100000


def words : Preset → Array (BitVec 32)
  | .mainnet => words0
  | .minimal => words1

theorem size (pr : Preset) : (words pr).size = 96 := by cases pr <;> rfl

def ops (pr : Preset) : Array Instr :=
  #[movZ 11 (if pr = .mainnet then 55056 else 11544),
    .moveWide .W64 .MOVK (r 11) (if pr = .mainnet then 41 else 0) 16,
    .addSubShift .W64 .ADD (r 11) (r 0) (r 11) .LSL 0,
    field 5 11 0,
    field 6 11 8,
    field 4 11 16,
    .bitfield .W64 .UBFM (r 8) (r 6) 59 58,
    .addSubShift .W64 .ADD (r 5) (r 5) (r 8) .LSL 0,
    .bitfield .W64 .UBFM (r 8) (r 6) 61 60,
    .addSubShift .W64 .ADD (r 5) (r 5) (r 8) .LSL 0,
    .addSubShift .W64 .SUB (r 4) (r 4) (r 5) .LSL 0,
    movZ 8 (if pr = .mainnet then 1280 else 320),
    .addSubShift .W64 .SUBS .xzr (r 4) (r 8) .LSL 0,
    .bCond .CC 324,
    .addSubShift .W64 .ADD (r 5) (r 0) (r 5) .LSL 0,
    movZ 10 (if pr = .mainnet then 296 else 4392),
    .moveWide .W64 .MOVK (r 10) (if pr = .mainnet then 8 else 0) 16,
    .addSubShift .W64 .ADD (r 10) (r 0) (r 10) .LSL 0,
    field 4 10 8,
    .bitfield .W64 .UBFM (r 8) (r 4) 61 60,
    immOp .ADD 8 8 0x20,
    field 7 2 0,
    .addSubShift .W64 .SUBS .xzr (r 7) (r 8) .LSL 0,
    .bCond .CC 284,
    field 1 10 0,
    .addSubShift .W64 .ADD (r 1) (r 0) (r 1) .LSL 0,
    field 2 0 48,
    .bitfield .W64 .UBFM (r 2) (r 2) (GetIndexForNewBuilder.log2SlotsPerEpoch pr) 63,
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
    .bCond .CS 208,
    immOp .ADD 1 1 0x80,
    immOp .SUB 4 4 0x1,
    .b (-48),
    movZ 8 0xca00,
    .moveWide .W64 .MOVK (r 8) 15258 16,
    .addSubShift .W64 .SUBS .xzr (r 7) (r 8) .LSL 0,
    .bCond .CS 8,
    .logicalShift .W64 .ORR (r 7) .xzr (r 8) .LSL 0,
    .bitfield .W64 .UBFM (r 7) (r 7) (GetIndexForNewBuilder.log2SlotsPerEpoch pr) 63,
    .bitfield .W64 .UBFM (r 8) (r 7) 63 62,
    .bitfield .W64 .UBFM (r 7) (r 7) 62 61,
    .addSubShift .W64 .ADD (r 8) (r 8) (r 7) .LSL 0,
    movZ 4 0xa,
    .dataProc2 .W64 .UDIV (r 4) (r 8) (r 4),
    movZ 1 (if pr = .mainnet then 51472 else 10648),
    .moveWide .W64 .MOVK (r 1) (if pr = .mainnet then 41 else 0) 16,
    .addSubShift .W64 .ADD (r 1) (r 0) (r 1) .LSL 0,
    movZ 2 (if pr = .mainnet then 32 else 8),
    field 8 1 0,
    .addSubShift .W64 .SUBS .xzr (r 8) (r 4) .LSL 0,
    .bCond .CC 52,
    field 8 1 8,
    store 8 5 0,
    field 8 1 16,
    store 8 5 8,
    field 8 1 24,
    store 8 5 16,
    field 8 1 32,
    store 8 5 24,
    field 8 1 40,
    store 8 5 32,
    immOp .ADD 5 5 0x28,
    immOp .ADD 6 6 0x1,
    immOp .ADD 1 1 0x38,
    immOp .SUB 2 2 0x1,
    .cbz .W64 true (r 2) (-68),
    store 6 11 8,
    movZ 8 (if pr = .mainnet then 51472 else 10648),
    .moveWide .W64 .MOVK (r 8) (if pr = .mainnet then 41 else 0) 16,
    .addSubShift .W64 .ADD (r 0) (r 0) (r 8) .LSL 0,
    movZ 2 (if pr = .mainnet then 224 else 56),
    field 8 1 0,
    store 8 0 0,
    .str .X64 .xzr (.Offset (r 1) 0),
    immOp .ADD 1 1 0x8,
    immOp .ADD 0 0 0x8,
    immOp .SUB 2 2 0x1,
    .cbz .W64 true (r 2) (-24),
    .str .X64 .xzr (.Offset (r 3) 0),
    movZ 0 0x0,
    retInst,
    movZ 8 0x4,
    store 8 3 0,
    movZ 0 0x0,
    retInst,
    movZ 0 0x1,
    retInst]

theorem decoded (pr : Preset) (i : Fin 96) :
    decode ((words pr)[i.val]'(by rw [size]; exact i.isLt)) =
      some (ops pr)[i.val]! := by
  cases pr <;> decide +revert

end Lantern.Proofs.ARM64.ProcessBuilderPendingPayments
