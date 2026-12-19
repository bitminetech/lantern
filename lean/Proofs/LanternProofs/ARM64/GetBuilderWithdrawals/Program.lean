import LanternModels.ARM64.lantern_get_builder_withdrawalsImage
import LanternReference.GetBuilderWithdrawals
import LanternProofs.ARM64.ActivationChurn.Witness
import LanternProofs.ARM64.lantern_compute_fork_data_root.Equal

namespace Lantern.Proofs.ARM64.GetBuilderWithdrawals

open Arm64 Lantern.Models Lantern.Models.ARM64 Lantern.Contract
open Lantern.Reference
open Lantern.Reference.GetBuilderWithdrawals hiding field
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot (r get put load movZ regOp retInst event immOp)
open Lantern.ARM64.ForkDataRoot (field store)
open Lantern.Models.ARM64.lantern_get_builder_withdrawals

set_option maxRecDepth 16000
set_option maxHeartbeats 2100000


def words : Preset → Array (BitVec 32)
  | .mainnet => words0
  | .minimal => words1

theorem size (pr : Preset) : (words pr).size = 51 := by cases pr <;> rfl

def ops (pr : Preset) : Array Instr :=
  #[field 4 2 16,
    movZ 2 (if pr = .mainnet then 0xf else 3),
    .addSubShift .W64 .SUBS .xzr (r 2) (r 4) .LSL 0,
    .bCond .CC 176,
    .addSubShift .W64 .SUB (r 2) (r 2) (r 4) .LSL 0,
    movZ 5 (if pr = .mainnet then 0xd710 else 11544),
    .moveWide .W64 .MOVK (r 5) (if pr = .mainnet then 41 else 0) 16,
    .addSubShift .W64 .ADD (r 5) (r 0) (r 5) .LSL 0,
    field 4 5 8,
    .addSubShift .W64 .SUBS .xzr (r 2) (r 4) .LSL 0,
    .bCond .CC 8,
    .logicalShift .W64 .ORR (r 2) .xzr (r 4) .LSL 0,
    field 1 1 0,
    .moveWide .W64 .MOVN (r 4) 0 0,
    .addSubShift .W64 .SUB (r 4) (r 4) (r 1) .LSL 0,
    .addSubShift .W64 .SUBS .xzr (r 4) (r 2) .LSL 0,
    .bCond .CC 132,
    field 4 5 0,
    .addSubShift .W64 .ADD (r 0) (r 0) (r 4) .LSL 0,
    .addSubShift .W64 .ADD (r 4) (r 1) (r 2) .LSL 0,
    store 4 3 0,
    store 2 3 8,
    movZ 4 (if pr = .mainnet then 0x318 else 216),
    store 4 3 16,
    movZ 4 0x18,
    store 4 3 24,
    store 2 3 32,
    .cbz .W64 false (r 2) 72,
    store 1 3 40,
    field 4 0 32,
    .logicalImm .W64 .ORR (r 4) (r 4) 0x10000000000,
    store 4 3 48,
    field 4 0 0,
    store 4 3 56,
    field 4 0 8,
    store 4 3 64,
    .ldr .W32 .W32 false (r 4) (.Offset (r 0) 16),
    store 4 3 72,
    field 4 0 24,
    store 4 3 80,
    immOp .ADD 0 0 0x28,
    immOp .ADD 3 3 0x30,
    immOp .ADD 1 1 0x1,
    immOp .SUB 2 2 0x1,
    .b (-68),
    movZ 0 0x0,
    retInst,
    movZ 0 0xd,
    retInst,
    movZ 0 0x4,
    retInst]

theorem decoded (pr : Preset) (i : Fin 51) :
    decode ((words pr)[i.val]'(by rw [size]; exact i.isLt)) =
      some (ops pr)[i.val]! := by
  cases pr <;> decide +revert

end Lantern.Proofs.ARM64.GetBuilderWithdrawals
