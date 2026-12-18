import LanternModels.ARM64.lantern_upgrade_bidImage
import LanternReference.UpgradeBid
import LanternProofs.ARM64.ActivationChurn.Witness
import LanternProofs.ARM64.lantern_compute_fork_data_root.Equal

namespace Lantern.Proofs.ARM64.UpgradeBid

open Arm64 Lantern.Models Lantern.Models.ARM64 Lantern.Contract
open Lantern.Reference Lantern.Reference.UpgradeBid
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot (r get put load movZ regOp retInst event immOp)
open Lantern.ARM64.ForkDataRoot (field store)
open Lantern.Models.ARM64.lantern_upgrade_bid

set_option maxRecDepth 16000
set_option maxHeartbeats 2100000


def words : Preset → Array (BitVec 32)
  | .mainnet => words0
  | .minimal => words1

theorem size (pr : Preset) : (words pr).size = 76 := by cases pr <;> rfl

def ops (pr : Preset) : Array Instr :=
  #[movZ 3 (if pr = .mainnet then 0xc258 else 0x2858),
    .moveWide .W64 .MOVK (r 3) (if pr = .mainnet then 41 else 0) 16,
    .addSubShift .W64 .ADD (r 3) (r 0) (r 3) .LSL 0,
    field 1 3 0,
    .addSubShift .W64 .ADD (r 1) (r 0) (r 1) .LSL 0,
    movZ 3 248,
    store 3 2 0,
    field 3 1 8,
    store 3 2 8,
    field 3 1 16,
    store 3 2 16,
    field 3 1 24,
    store 3 2 24,
    field 3 1 32,
    store 3 2 32,
    field 3 0 88,
    store 3 2 40,
    field 3 0 96,
    store 3 2 48,
    field 3 0 104,
    store 3 2 56,
    field 3 0 112,
    store 3 2 64,
    field 3 1 496,
    store 3 2 72,
    field 3 1 504,
    store 3 2 80,
    field 3 1 512,
    store 3 2 88,
    field 3 1 520,
    store 3 2 96,
    .addSubImm .W64 .ADD (r 4) (r 1) 380 false,
    field 3 4 0,
    store 3 2 104,
    field 3 4 8,
    store 3 2 112,
    field 3 4 16,
    store 3 2 120,
    field 3 4 24,
    store 3 2 128,
    .str .X64 .xzr (.Offset (r 2) 136),
    .str .X64 .xzr (.Offset (r 2) 144),
    .str .X64 .xzr (.Offset (r 2) 152),
    field 3 1 424,
    store 3 2 160,
    .moveWide .W64 .MOVN (r 3) 0 0,
    store 3 2 168,
    field 3 0 72,
    store 3 2 176,
    .str .X64 .xzr (.Offset (r 2) 184),
    .str .X64 .xzr (.Offset (r 2) 192),
    movZ 3 248,
    store 3 2 200,
    .str .X64 .xzr (.Offset (r 2) 208),
    movZ 3 46727,
    .moveWide .W64 .MOVK (r 3) 0x309a 16,
    .moveWide .W64 .MOVK (r 3) 0x8e6c 32,
    .moveWide .W64 .MOVK (r 3) 0xd43 48,
    store 3 2 216,
    movZ 3 22280,
    .moveWide .W64 .MOVK (r 3) 0xc4f7 16,
    .moveWide .W64 .MOVK (r 3) 0x5eac 32,
    .moveWide .W64 .MOVK (r 3) 0xce27 48,
    store 3 2 224,
    movZ 3 64207,
    .moveWide .W64 .MOVK (r 3) 0x811 16,
    .moveWide .W64 .MOVK (r 3) 0x3cd4 32,
    .moveWide .W64 .MOVK (r 3) 0x5d2e 48,
    store 3 2 232,
    movZ 3 14583,
    .moveWide .W64 .MOVK (r 3) 0x5680 16,
    .moveWide .W64 .MOVK (r 3) 0xa7fe 32,
    .moveWide .W64 .MOVK (r 3) 0x23a4 48,
    store 3 2 240,
    movZ 0 0,
    retInst]

theorem decoded (pr : Preset) (i : Fin 76) :
    decode ((words pr)[i.val]'(by rw [size]; exact i.isLt)) =
      some (ops pr)[i.val]! := by
  cases pr <;> decide +revert

end Lantern.Proofs.ARM64.UpgradeBid
