import LanternModels.ARM64.lantern_on_tickImage
import LanternReference.OnTick
import LanternProofs.ARM64.ActivationChurn.Witness
import LanternProofs.ARM64.lantern_compute_fork_data_root.Equal

namespace Lantern.Proofs.ARM64.OnTick

open Arm64 Lantern.Models Lantern.Models.ARM64 Lantern.Contract
open Lantern.Reference Lantern.Reference.OnTick
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot (r get put load movZ regOp retInst event immOp)
open Lantern.ARM64.ForkDataRoot (field store)
open Lantern.Models.ARM64.lantern_on_tick

set_option maxRecDepth 16000
set_option maxHeartbeats 2100000


def words : Preset → Array (BitVec 32)
  | .mainnet => words0
  | .minimal => words1

theorem size (pr : Preset) : (words pr).size = 56 := by cases pr <;> rfl

abbrev cmp (j k : Nat) : Instr := .addSubShift .W64 .SUBS .xzr (r j) (r k) .LSL 0
def ops (pr : Preset) : Array Instr :=
  #[field 3 1 0,
    field 4 0 16,
    field 5 0 8,
    field 6 0 416,
    cmp 3 4,
    .bCond .CC 188,
    cmp 5 4,
    .bCond .CC 180,
    .addSubShift .W64 .SUB (r 7) (r 3) (r 4) .LSL 0,
    .addSubShift .W64 .SUB (r 5) (r 5) (r 4) .LSL 0,
    .dataProc2 .W64 .UDIV (r 7) (r 7) (r 6),
    .dataProc2 .W64 .UDIV (r 5) (r 5) (r 6),
    .str .X64 .xzr (.Offset (r 2) 0),
    store 3 0 8,
    cmp 5 7,
    .bCond .CS 140,
    .str .X64 .xzr (.Offset (r 0) 184),
    .str .X64 .xzr (.Offset (r 0) 192),
    .str .X64 .xzr (.Offset (r 0) 200),
    .str .X64 .xzr (.Offset (r 0) 208),
    .bitfield .W64 .UBFM (r 5) (r 5) (ComputeEpochAtSlot.log2SlotsPerEpoch pr) 63,
    .bitfield .W64 .UBFM (r 7) (r 7) (ComputeEpochAtSlot.log2SlotsPerEpoch pr) 63,
    cmp 5 7,
    .bCond .CS 108,
    field 3 0 24,
    field 4 0 104,
    cmp 3 4,
    .bCond .CS 40,
    store 4 0 24,
    field 4 0 112,
    store 4 0 32,
    field 4 0 120,
    store 4 0 40,
    field 4 0 128,
    store 4 0 48,
    field 4 0 136,
    store 4 0 56,
    field 3 0 64,
    field 4 0 144,
    cmp 3 4,
    .bCond .CS 40,
    store 4 0 64,
    field 4 0 152,
    store 4 0 72,
    field 4 0 160,
    store 4 0 80,
    field 4 0 168,
    store 4 0 88,
    field 4 0 176,
    store 4 0 96,
    movZ 0 0,
    retInst,
    movZ 3 4,
    store 3 2 0,
    movZ 0 0,
    retInst]

theorem decoded (pr : Preset) (i : Fin 56) :
    decode ((words pr)[i.val]'(by rw [size]; exact i.isLt)) =
      some (ops pr)[i.val]! := by
  cases pr <;> decide +revert

end Lantern.Proofs.ARM64.OnTick
