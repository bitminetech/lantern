import LanternReference.GetIndexForNewBuilder
import LanternModels.ARM64.lantern_store_copyImage
import LanternReference.StoreCopy
import LanternProofs.ARM64.ActivationChurn.Witness
import LanternProofs.ARM64.lantern_compute_fork_data_root.Equal

namespace Lantern.Proofs.ARM64.StoreCopy

open Arm64 Lantern.Models Lantern.Models.ARM64 Lantern.Contract
open Lantern.Reference
open Lantern.Reference.StoreCopy
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot (r get put load movZ regOp retInst event immOp)
open Lantern.ARM64.ForkDataRoot (field store)
open Lantern.Models.ARM64.lantern_store_copy

set_option maxRecDepth 16000
set_option maxHeartbeats 2100000


def words : Preset → Array (BitVec 32)
  | .mainnet => words0
  | .minimal => words1

theorem relocations : relocations0 = [] ∧
    relocations1 = relocations0 := by decide

theorem size (pr : Preset) : (words pr).size = 105 := by cases pr <;> rfl

def ops (pr : Preset) : Array Instr :=
  #[field 4 1 0,
    field 5 1 8,
    field 7 0 272,
    .addSubShift .W64 .SUBS .xzr (r 4) (r 7) .LSL 0,
    .bCond .CC (396),
    field 7 0 288,
    .addSubShift .W64 .SUBS .xzr (r 5) (r 7) .LSL 0,
    .bCond .CC (384),
    movZ 8 (if pr = .mainnet then 576 else 328),
    .dataProc3 .W64 .UMULH (r 7) (r 4) (r 8) .xzr,
    .cbz .W64 true (r 7) (372),
    .dataProc3 .W64 .MADD (r 6) (r 4) (r 8) .xzr,
    .addSubImm .W64 .ADDS (r 6) (r 6) 0x8b0 false,
    .bCond .CS (360),
    field 3 2 0,
    .addSubShift .W64 .SUBS .xzr (r 3) (r 6) .LSL 0,
    .bCond .CC (348),
    .addSubShift .W64 .SUB (r 3) (r 3) (r 6) .LSL 0,
    .bitfield .W64 .UBFM (r 3) (r 3) 5 63,
    .addSubShift .W64 .SUBS .xzr (r 3) (r 5) .LSL 0,
    .bCond .CC (332),
    immOp .ADD 1 0 0x8,
    immOp .ADD 7 2 0x8,
    movZ 3 0x8a8,
    .addSubImm .W64 .SUBS .xzr (r 3) 0x40 false,
    .bCond .CC (40),
    .ldpSimd .Q128 0 1 (.Offset (r 1) 0),
    .ldpSimd .Q128 2 3 (.Offset (r 1) 32),
    .stpSimd .Q128 0 1 (.Offset (r 7) 0),
    .stpSimd .Q128 2 3 (.Offset (r 7) 32),
    immOp .ADD 1 1 0x40,
    immOp .ADD 7 7 0x40,
    immOp .SUB 3 3 0x40,
    .addSubImm .W64 .SUBS .xzr (r 3) 0x40 false,
    .bCond .CS (-32),
    .cbz .W64 false (r 3) 28,
    field 9 1 0,
    store 9 7 0,
    immOp .ADD 1 1 0x8,
    immOp .ADD 7 7 0x8,
    immOp .SUB 3 3 0x8,
    .cbz .W64 true (r 3) (-20),
    movZ 4 0x8b0,
    store 4 2 264,
    store 6 2 280,
    store 5 2 288,
    field 1 0 264,
    .addSubShift .W64 .ADD (r 1) (r 0) (r 1) .LSL 0,
    field 4 0 272,
    .dataProc3 .W64 .MADD (r 3) (r 4) (r 8) .xzr,
    .addSubImm .W64 .SUBS .xzr (r 3) 0x40 false,
    .bCond .CC (40),
    .ldpSimd .Q128 0 1 (.Offset (r 1) 0),
    .ldpSimd .Q128 2 3 (.Offset (r 1) 32),
    .stpSimd .Q128 0 1 (.Offset (r 7) 0),
    .stpSimd .Q128 2 3 (.Offset (r 7) 32),
    immOp .ADD 1 1 0x40,
    immOp .ADD 7 7 0x40,
    immOp .SUB 3 3 0x40,
    .addSubImm .W64 .SUBS .xzr (r 3) 0x40 false,
    .bCond .CS (-32),
    .cbz .W64 false (r 3) 28,
    field 9 1 0,
    store 9 7 0,
    immOp .ADD 1 1 0x8,
    immOp .ADD 7 7 0x8,
    immOp .SUB 3 3 0x8,
    .cbz .W64 true (r 3) (-20),
    field 1 0 280,
    .addSubShift .W64 .ADD (r 1) (r 0) (r 1) .LSL 0,
    .addSubShift .W64 .ADD (r 7) (r 2) (r 6) .LSL 0,
    field 4 0 288,
    .addSubShift .W64 .SUB (r 5) (r 5) (r 4) .LSL 0,
    .bitfield .W64 .UBFM (r 3) (r 4) 59 58,
    .addSubImm .W64 .SUBS .xzr (r 3) 0x40 false,
    .bCond .CC (40),
    .ldpSimd .Q128 0 1 (.Offset (r 1) 0),
    .ldpSimd .Q128 2 3 (.Offset (r 1) 32),
    .stpSimd .Q128 0 1 (.Offset (r 7) 0),
    .stpSimd .Q128 2 3 (.Offset (r 7) 32),
    immOp .ADD 1 1 0x40,
    immOp .ADD 7 7 0x40,
    immOp .SUB 3 3 0x40,
    .addSubImm .W64 .SUBS .xzr (r 3) 0x40 false,
    .bCond .CS (-32),
    .cbz .W64 false (r 3) 28,
    field 9 1 0,
    store 9 7 0,
    immOp .ADD 1 1 0x8,
    immOp .ADD 7 7 0x8,
    immOp .SUB 3 3 0x8,
    .cbz .W64 true (r 3) (-20),
    .cbz .W64 false (r 5) 36,
    .moveWide .W64 .MOVN (r 4) 0 0,
    .str .X64 .xzr (.Offset (r 7) 0),
    store 4 7 8,
    .str .X64 .xzr (.Offset (r 7) 16),
    .str .X64 .xzr (.Offset (r 7) 24),
    immOp .ADD 7 7 0x20,
    immOp .SUB 5 5 0x1,
    .cbz .W64 true (r 5) (-24),
    movZ 0 0x0,
    retInst,
    movZ 0 0x1,
    retInst]

theorem decoded (pr : Preset) (i : Fin 105) :
    decode ((words pr)[i.val]'(by rw [size]; exact i.isLt)) =
      some (ops pr)[i.val]! := by
  cases pr <;> decide +revert

end Lantern.Proofs.ARM64.StoreCopy
