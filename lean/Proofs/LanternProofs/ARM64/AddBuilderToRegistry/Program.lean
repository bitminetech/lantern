import LanternModels.ARM64.lantern_add_builder_to_registryImage
import LanternReference.AddBuilderToRegistry
import LanternProofs.ARM64.ActivationChurn.Witness
import LanternProofs.ARM64.lantern_compute_fork_data_root.Equal

namespace Lantern.Proofs.ARM64.AddBuilderToRegistry

open Arm64 Lantern.Models Lantern.Models.ARM64 Lantern.Contract
open Lantern.Reference
open Lantern.Reference.AddBuilderToRegistry hiding field
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot (r get put load movZ regOp retInst event immOp)
open Lantern.ARM64.ForkDataRoot (field store)
open Lantern.Models.ARM64.lantern_add_builder_to_registry

set_option maxRecDepth 16000
set_option maxHeartbeats 2100000


def words : Preset → Array (BitVec 32)
  | .mainnet => words0
  | .minimal => words1

theorem size (pr : Preset) : (words pr).size = 94 := by cases pr <;> rfl

def ops (pr : Preset) : Array Instr :=
  #[field 6 0 48,
    .bitfield .W64 .UBFM (r 6) (r 6) (GetIndexForNewBuilder.log2SlotsPerEpoch pr) 63,
    movZ 7 (if pr = .mainnet then 0xc4f8 else 10616),
    .moveWide .W64 .MOVK (r 7) (if pr = .mainnet then 41 else 0) 16,
    .addSubShift .W64 .ADD (r 7) (r 0) (r 7) .LSL 0,
    field 8 7 0,
    .addSubShift .W64 .ADD (r 8) (r 0) (r 8) .LSL 0,
    field 9 7 8,
    .cbz .W64 false (r 9) 36,
    field 10 8 88,
    .addSubShift .W64 .SUBS .xzr (r 10) (r 6) .LSL 0,
    .bCond .HI 12,
    field 10 8 72,
    .cbz .W64 false (r 10) 60,
    immOp .ADD 8 8 0x60,
    immOp .SUB 9 9 0x1,
    .b (-32),
    movZ 10 (if pr = .mainnet then 0xd710 else 11544),
    .moveWide .W64 .MOVK (r 10) (if pr = .mainnet then 41 else 0) 16,
    .addSubShift .W64 .ADD (r 10) (r 0) (r 10) .LSL 0,
    field 10 10 0,
    .addSubShift .W64 .ADD (r 10) (r 0) (r 10) .LSL 0,
    .addSubShift .W64 .SUB (r 10) (r 10) (r 8) .LSL 0,
    .addSubImm .W64 .SUBS .xzr (r 10) 0x60 false,
    .bCond .CC 272,
    field 9 7 8,
    immOp .ADD 9 9 0x1,
    store 9 7 8,
    field 9 1 0,
    store 9 8 0,
    field 9 1 8,
    store 9 8 8,
    field 9 1 16,
    store 9 8 16,
    field 9 1 24,
    store 9 8 24,
    field 9 1 32,
    store 9 8 32,
    field 9 1 40,
    store 9 8 40,
    .ldr .W32 .B8 false (r 9) (.Offset (r 2) 0),
    store 9 8 48,
    .str .X64 .xzr (.Offset (r 8) 64),
    .ldr .W32 .B8 false (r 9) (.Offset (r 3) 0),
    .str .B8 (r 9) (.Offset (r 8) 49),
    .ldr .W32 .B8 false (r 9) (.Offset (r 3) 1),
    .str .B8 (r 9) (.Offset (r 8) 50),
    .ldr .W32 .B8 false (r 9) (.Offset (r 3) 2),
    .str .B8 (r 9) (.Offset (r 8) 51),
    .ldr .W32 .B8 false (r 9) (.Offset (r 3) 3),
    .str .B8 (r 9) (.Offset (r 8) 52),
    .ldr .W32 .B8 false (r 9) (.Offset (r 3) 4),
    .str .B8 (r 9) (.Offset (r 8) 53),
    .ldr .W32 .B8 false (r 9) (.Offset (r 3) 5),
    .str .B8 (r 9) (.Offset (r 8) 54),
    .ldr .W32 .B8 false (r 9) (.Offset (r 3) 6),
    .str .B8 (r 9) (.Offset (r 8) 55),
    .ldr .W32 .B8 false (r 9) (.Offset (r 3) 7),
    .str .B8 (r 9) (.Offset (r 8) 56),
    .ldr .W32 .B8 false (r 9) (.Offset (r 3) 8),
    .str .B8 (r 9) (.Offset (r 8) 57),
    .ldr .W32 .B8 false (r 9) (.Offset (r 3) 9),
    .str .B8 (r 9) (.Offset (r 8) 58),
    .ldr .W32 .B8 false (r 9) (.Offset (r 3) 10),
    .str .B8 (r 9) (.Offset (r 8) 59),
    .ldr .W32 .B8 false (r 9) (.Offset (r 3) 11),
    .str .B8 (r 9) (.Offset (r 8) 60),
    .ldr .W32 .B8 false (r 9) (.Offset (r 3) 12),
    .str .B8 (r 9) (.Offset (r 8) 61),
    .ldr .W32 .B8 false (r 9) (.Offset (r 3) 13),
    .str .B8 (r 9) (.Offset (r 8) 62),
    .ldr .W32 .B8 false (r 9) (.Offset (r 3) 14),
    .str .B8 (r 9) (.Offset (r 8) 63),
    .ldr .W32 .B8 false (r 9) (.Offset (r 3) 15),
    .str .B8 (r 9) (.Offset (r 8) 64),
    .ldr .W32 .B8 false (r 9) (.Offset (r 3) 16),
    .str .B8 (r 9) (.Offset (r 8) 65),
    .ldr .W32 .B8 false (r 9) (.Offset (r 3) 17),
    .str .B8 (r 9) (.Offset (r 8) 66),
    .ldr .W32 .B8 false (r 9) (.Offset (r 3) 18),
    .str .B8 (r 9) (.Offset (r 8) 67),
    .ldr .W32 .B8 false (r 9) (.Offset (r 3) 19),
    .str .B8 (r 9) (.Offset (r 8) 68),
    field 9 4 0,
    store 9 8 72,
    field 9 5 0,
    .bitfield .W64 .UBFM (r 9) (r 9) (GetIndexForNewBuilder.log2SlotsPerEpoch pr) 63,
    store 9 8 80,
    .moveWide .W64 .MOVN (r 9) 0 0,
    store 9 8 88,
    movZ 0 0x0,
    retInst,
    movZ 0 0x1,
    retInst]

theorem decoded (pr : Preset) (i : Fin 94) :
    decode ((words pr)[i.val]'(by rw [size]; exact i.isLt)) =
      some (ops pr)[i.val]! := by
  cases pr <;> decide +revert

end Lantern.Proofs.ARM64.AddBuilderToRegistry
