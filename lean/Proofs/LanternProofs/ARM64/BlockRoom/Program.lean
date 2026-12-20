import LanternProofs.ARM64.lantern_seen_size.TailOps
import LanternReference.BlockRoom
import LanternModels.ARM64.lantern_block_roomImage
import LanternProofs.ARM64.lantern_app_store_slot.Loop

namespace Lantern.ARM64.BlockRoom

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.BlockRoom
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 16000000
set_option maxRecDepth 16000

abbrev contract := spec
abbrev stepBound (_ : Lantern.Reference.Memory) (a : Args) := budget a
abbrev field (dst base : Nat) (off : BitVec 64) : Instr :=
  .ldr .W64 .X64 false (r dst) (.Offset (r base) off)
abbrev store (src base : Nat) (off : BitVec 64) : Instr :=
  .str .X64 (if src = 31 then .xzr else r src) (.Offset (r base) off)
abbrev copyReg (dst src : Nat) : Instr := .logicalShift .W64 .ORR (r dst) .xzr (r src) .LSL 0
abbrev sumReg (dst x y : Nat) : Instr := regOp .ADD (r dst) (r x) (r y)
abbrev shr (d x : Nat) (k : Nat) : Instr := .bitfield .W64 .UBFM (r d) (r x) k 63
abbrev shl (d x : Nat) (k : Nat) : Instr := .bitfield .W64 .UBFM (r d) (r x) (64-k) (63-k)
def page (x : BitVec 64) := x &&& 0xfffffffffffff000#64
def distance (base table : BitVec 64) : BitVec 21 :=
  ((page table - page base) >>> 12).truncate 21
def highWord (d : BitVec 21) : BitVec 32 :=
  1#1 ++ d.extractLsb' 0 2 ++ 16#5 ++ d.extractLsb' 2 19 ++ 5#5
def lowWord (k : BitVec 12) : BitVec 32 := 0x244#10 ++ k ++ 0xa5#10

def words (d : BitVec 21) (k : BitVec 12) : Array (BitVec 32) :=
  #[highWord d,
    lowWord k,
    0xd2800023,
    0xf94000a4,
    0x8b000084,
    0xf94004a6,
    0x8b0000c6,
    0xf94000c6,
    0xf9400087,
    0xcb0700c6,
    0xf9400487,
    0x8b0300e7,
    0xd343fcc6,
    0xd2800124,
    0x9b047ce7,
    0xeb0700df,
    0x54001ae3,
    0xd2800003,
    0xf94008a4,
    0xb4000824,
    0xf9408423,
    0xf94004a4,
    0x8b000084,
    0xf94008a6,
    0x8b0000c6,
    0xf94000c6,
    0xf9400087,
    0xcb0700c6,
    0xf9400487,
    0x8b0300e7,
    0xd2801004,
    0x9b047ce7,
    0xeb0700df,
    0x540018c3,
    0xf94008a4,
    0x8b000084,
    0xf9400ca6,
    0x8b0000c6,
    0xf94000c6,
    0xf9400087,
    0xcb0700c6,
    0xf9400487,
    0x8b0300e7,
    0xd2800104,
    0x9b047ce7,
    0xeb0700df,
    0x54001723,
    0xf94014a4,
    0xb4001244,
    0xf9400ca4,
    0x8b000084,
    0xf94010a6,
    0x8b0000c6,
    0xf94000c6,
    0xf9400087,
    0xcb0700c6,
    0xf9400487,
    0x8b0300e7,
    0xeb0700df,
    0x54001583,
    0xf94010a4,
    0x8b000084,
    0xf94014a6,
    0x8b0000c6,
    0xf94000c6,
    0xf9400087,
    0xcb0700c6,
    0xf9400487,
    0x8b0300e7,
    0xeb0700df,
    0x54001423,
    0xf94014a4,
    0x8b000084,
    0xf94018a6,
    0x8b0000c6,
    0xf94000c6,
    0xf9400087,
    0xcb0700c6,
    0xf9400487,
    0x8b0300e7,
    0xd2800104,
    0x9b047ce7,
    0xeb0700df,
    0x54001283,
    0xf9401ca2,
    0xb4001202,
    0x8b010042,
    0xf9400042,
    0x8b010042,
    0xf9400844,
    0x8b040063,
    0xf9401844,
    0x8b040063,
    0xf94020a4,
    0x8b000084,
    0xf94024a6,
    0x8b0000c6,
    0xf94000c6,
    0xf9400087,
    0xcb0700c6,
    0xf9400487,
    0x8b0300e7,
    0xd343fcc6,
    0xd2800304,
    0x9b047ce7,
    0xeb0700df,
    0x54000fa3,
    0xf9401043,
    0xf94024a4,
    0x8b000084,
    0xf94028a6,
    0x8b0000c6,
    0xf94000c6,
    0xf9400087,
    0xcb0700c6,
    0xf9400487,
    0x8b0300e7,
    0xd343fcc6,
    0xd2800064,
    0x9b047ce7,
    0xeb0700df,
    0x54000dc3,
    0xf9401843,
    0xf94028a4,
    0x8b000084,
    0xf9402ca6,
    0x8b0000c6,
    0xf94000c6,
    0xf9400087,
    0xcb0700c6,
    0xf9400487,
    0x8b0300e7,
    0xd343fcc6,
    0xd2800044,
    0x9b047ce7,
    0xeb0700df,
    0x54000be3,
    0xf9402ca4,
    0xb4000b64,
    0xf9402043,
    0xf9402ca4,
    0x8b000084,
    0xf94030a6,
    0x8b0000c6,
    0xf94000c6,
    0xf9400087,
    0xcb0700c6,
    0xf9400487,
    0x8b0300e7,
    0xd343fcc6,
    0xd2800184,
    0x9b047ce7,
    0xeb0700df,
    0x540009c3,
    0xd2800023,
    0xf94030a4,
    0x8b000084,
    0xf94034a6,
    0x8b0000c6,
    0xf94000c6,
    0xf9400087,
    0xcb0700c6,
    0xf9400487,
    0x8b0300e7,
    0xd343fcc6,
    0xd28000a4,
    0x9b047ce7,
    0xeb0700df,
    0x540007e3,
    0xf9403ca3,
    0x8b010063,
    0xf9400063,
    0x8b010063,
    0xf9400464,
    0x8b040063,
    0xf9400063,
    0xf94034a4,
    0x8b000084,
    0xf94038a6,
    0x8b0000c6,
    0xf94000c6,
    0xf9400087,
    0xcb0700c6,
    0xeb0300df,
    0x540005e3,
    0xf94040a3,
    0xf94038a4,
    0x8b000084,
    0xf9400006,
    0xf9400087,
    0xcb0700c6,
    0xeb0300df,
    0x540004e3,
    0x14000024,
    0xf9407c23,
    0xd2803504,
    0x9b047c63,
    0xf9400ca4,
    0x8b000084,
    0xf94010a6,
    0x8b0000c6,
    0xf94000c6,
    0xf9400087,
    0xcb0700c6,
    0xf9400488,
    0x8b0000e7,
    0xb40000c8,
    0xf94000e4,
    0xcb0400c6,
    0x8b0400e7,
    0xd1000508,
    0x17fffffb,
    0xeb0300df,
    0x54000243,
    0xf94010a4,
    0x8b000084,
    0xf9400006,
    0xf9400087,
    0xcb0700c6,
    0xf9400488,
    0x8b0000e7,
    0xb40000c8,
    0xf94000e4,
    0xcb0400c6,
    0x8b0400e7,
    0xd1000508,
    0x17fffffb,
    0xeb0300df,
    0x54000063,
    0xd2800000,
    0xd65f03c0,
    0xd2800020,
    0xd65f03c0]

theorem template (d : BitVec 21) (k : BitVec 12) : words d k =
  (lantern_block_room.words0.set! 0 (highWord d)).set! 1 (lowWord k) := by rfl

def instructions (d : BitVec 21) (k : BitVec 12) : Array Instr :=
  #[.adr true (r 5) ((d.signExtend 64) <<< 12),
    .addSubImm .W64 .ADD (r 5) (r 5) k false,
    movZ 3 0x1,
    field 4 5 0,
    .addSubShift .W64 .ADD (r 4) (r 4) (r 0) .LSL 0,
    field 6 5 8,
    .addSubShift .W64 .ADD (r 6) (r 6) (r 0) .LSL 0,
    field 6 6 0,
    field 7 4 0,
    .addSubShift .W64 .SUB (r 6) (r 6) (r 7) .LSL 0,
    field 7 4 8,
    .addSubShift .W64 .ADD (r 7) (r 7) (r 3) .LSL 0,
    .bitfield .W64 .UBFM (r 6) (r 6) 3 63,
    movZ 4 0x9,
    .dataProc3 .W64 .MADD (r 7) (r 7) (r 4) .xzr,
    .addSubShift .W64 .SUBS .xzr (r 6) (r 7) .LSL 0,
    .bCond .CC (860),
    movZ 3 0x0,
    field 4 5 16,
    .cbz .W64 false (r 4) (260),
    field 3 1 264,
    field 4 5 8,
    .addSubShift .W64 .ADD (r 4) (r 4) (r 0) .LSL 0,
    field 6 5 16,
    .addSubShift .W64 .ADD (r 6) (r 6) (r 0) .LSL 0,
    field 6 6 0,
    field 7 4 0,
    .addSubShift .W64 .SUB (r 6) (r 6) (r 7) .LSL 0,
    field 7 4 8,
    .addSubShift .W64 .ADD (r 7) (r 7) (r 3) .LSL 0,
    movZ 4 0x80,
    .dataProc3 .W64 .MADD (r 7) (r 7) (r 4) .xzr,
    .addSubShift .W64 .SUBS .xzr (r 6) (r 7) .LSL 0,
    .bCond .CC (792),
    field 4 5 16,
    .addSubShift .W64 .ADD (r 4) (r 4) (r 0) .LSL 0,
    field 6 5 24,
    .addSubShift .W64 .ADD (r 6) (r 6) (r 0) .LSL 0,
    field 6 6 0,
    field 7 4 0,
    .addSubShift .W64 .SUB (r 6) (r 6) (r 7) .LSL 0,
    field 7 4 8,
    .addSubShift .W64 .ADD (r 7) (r 7) (r 3) .LSL 0,
    movZ 4 0x8,
    .dataProc3 .W64 .MADD (r 7) (r 7) (r 4) .xzr,
    .addSubShift .W64 .SUBS .xzr (r 6) (r 7) .LSL 0,
    .bCond .CC (740),
    field 4 5 40,
    .cbz .W64 false (r 4) (584),
    field 4 5 24,
    .addSubShift .W64 .ADD (r 4) (r 4) (r 0) .LSL 0,
    field 6 5 32,
    .addSubShift .W64 .ADD (r 6) (r 6) (r 0) .LSL 0,
    field 6 6 0,
    field 7 4 0,
    .addSubShift .W64 .SUB (r 6) (r 6) (r 7) .LSL 0,
    field 7 4 8,
    .addSubShift .W64 .ADD (r 7) (r 7) (r 3) .LSL 0,
    .addSubShift .W64 .SUBS .xzr (r 6) (r 7) .LSL 0,
    .bCond .CC (688),
    field 4 5 32,
    .addSubShift .W64 .ADD (r 4) (r 4) (r 0) .LSL 0,
    field 6 5 40,
    .addSubShift .W64 .ADD (r 6) (r 6) (r 0) .LSL 0,
    field 6 6 0,
    field 7 4 0,
    .addSubShift .W64 .SUB (r 6) (r 6) (r 7) .LSL 0,
    field 7 4 8,
    .addSubShift .W64 .ADD (r 7) (r 7) (r 3) .LSL 0,
    .addSubShift .W64 .SUBS .xzr (r 6) (r 7) .LSL 0,
    .bCond .CC (644),
    field 4 5 40,
    .addSubShift .W64 .ADD (r 4) (r 4) (r 0) .LSL 0,
    field 6 5 48,
    .addSubShift .W64 .ADD (r 6) (r 6) (r 0) .LSL 0,
    field 6 6 0,
    field 7 4 0,
    .addSubShift .W64 .SUB (r 6) (r 6) (r 7) .LSL 0,
    field 7 4 8,
    .addSubShift .W64 .ADD (r 7) (r 7) (r 3) .LSL 0,
    movZ 4 0x8,
    .dataProc3 .W64 .MADD (r 7) (r 7) (r 4) .xzr,
    .addSubShift .W64 .SUBS .xzr (r 6) (r 7) .LSL 0,
    .bCond .CC (592),
    field 2 5 56,
    .cbz .W64 false (r 2) (576),
    .addSubShift .W64 .ADD (r 2) (r 2) (r 1) .LSL 0,
    field 2 2 0,
    .addSubShift .W64 .ADD (r 2) (r 2) (r 1) .LSL 0,
    field 4 2 16,
    .addSubShift .W64 .ADD (r 3) (r 3) (r 4) .LSL 0,
    field 4 2 48,
    .addSubShift .W64 .ADD (r 3) (r 3) (r 4) .LSL 0,
    field 4 5 64,
    .addSubShift .W64 .ADD (r 4) (r 4) (r 0) .LSL 0,
    field 6 5 72,
    .addSubShift .W64 .ADD (r 6) (r 6) (r 0) .LSL 0,
    field 6 6 0,
    field 7 4 0,
    .addSubShift .W64 .SUB (r 6) (r 6) (r 7) .LSL 0,
    field 7 4 8,
    .addSubShift .W64 .ADD (r 7) (r 7) (r 3) .LSL 0,
    .bitfield .W64 .UBFM (r 6) (r 6) 3 63,
    movZ 4 0x18,
    .dataProc3 .W64 .MADD (r 7) (r 7) (r 4) .xzr,
    .addSubShift .W64 .SUBS .xzr (r 6) (r 7) .LSL 0,
    .bCond .CC (500),
    field 3 2 32,
    field 4 5 72,
    .addSubShift .W64 .ADD (r 4) (r 4) (r 0) .LSL 0,
    field 6 5 80,
    .addSubShift .W64 .ADD (r 6) (r 6) (r 0) .LSL 0,
    field 6 6 0,
    field 7 4 0,
    .addSubShift .W64 .SUB (r 6) (r 6) (r 7) .LSL 0,
    field 7 4 8,
    .addSubShift .W64 .ADD (r 7) (r 7) (r 3) .LSL 0,
    .bitfield .W64 .UBFM (r 6) (r 6) 3 63,
    movZ 4 0x3,
    .dataProc3 .W64 .MADD (r 7) (r 7) (r 4) .xzr,
    .addSubShift .W64 .SUBS .xzr (r 6) (r 7) .LSL 0,
    .bCond .CC (440),
    field 3 2 48,
    field 4 5 80,
    .addSubShift .W64 .ADD (r 4) (r 4) (r 0) .LSL 0,
    field 6 5 88,
    .addSubShift .W64 .ADD (r 6) (r 6) (r 0) .LSL 0,
    field 6 6 0,
    field 7 4 0,
    .addSubShift .W64 .SUB (r 6) (r 6) (r 7) .LSL 0,
    field 7 4 8,
    .addSubShift .W64 .ADD (r 7) (r 7) (r 3) .LSL 0,
    .bitfield .W64 .UBFM (r 6) (r 6) 3 63,
    movZ 4 0x2,
    .dataProc3 .W64 .MADD (r 7) (r 7) (r 4) .xzr,
    .addSubShift .W64 .SUBS .xzr (r 6) (r 7) .LSL 0,
    .bCond .CC (380),
    field 4 5 88,
    .cbz .W64 false (r 4) (364),
    field 3 2 64,
    field 4 5 88,
    .addSubShift .W64 .ADD (r 4) (r 4) (r 0) .LSL 0,
    field 6 5 96,
    .addSubShift .W64 .ADD (r 6) (r 6) (r 0) .LSL 0,
    field 6 6 0,
    field 7 4 0,
    .addSubShift .W64 .SUB (r 6) (r 6) (r 7) .LSL 0,
    field 7 4 8,
    .addSubShift .W64 .ADD (r 7) (r 7) (r 3) .LSL 0,
    .bitfield .W64 .UBFM (r 6) (r 6) 3 63,
    movZ 4 0xc,
    .dataProc3 .W64 .MADD (r 7) (r 7) (r 4) .xzr,
    .addSubShift .W64 .SUBS .xzr (r 6) (r 7) .LSL 0,
    .bCond .CC (312),
    movZ 3 0x1,
    field 4 5 96,
    .addSubShift .W64 .ADD (r 4) (r 4) (r 0) .LSL 0,
    field 6 5 104,
    .addSubShift .W64 .ADD (r 6) (r 6) (r 0) .LSL 0,
    field 6 6 0,
    field 7 4 0,
    .addSubShift .W64 .SUB (r 6) (r 6) (r 7) .LSL 0,
    field 7 4 8,
    .addSubShift .W64 .ADD (r 7) (r 7) (r 3) .LSL 0,
    .bitfield .W64 .UBFM (r 6) (r 6) 3 63,
    movZ 4 0x5,
    .dataProc3 .W64 .MADD (r 7) (r 7) (r 4) .xzr,
    .addSubShift .W64 .SUBS .xzr (r 6) (r 7) .LSL 0,
    .bCond .CC (252),
    field 3 5 120,
    .addSubShift .W64 .ADD (r 3) (r 3) (r 1) .LSL 0,
    field 3 3 0,
    .addSubShift .W64 .ADD (r 3) (r 3) (r 1) .LSL 0,
    field 4 3 8,
    .addSubShift .W64 .ADD (r 3) (r 3) (r 4) .LSL 0,
    field 3 3 0,
    field 4 5 104,
    .addSubShift .W64 .ADD (r 4) (r 4) (r 0) .LSL 0,
    field 6 5 112,
    .addSubShift .W64 .ADD (r 6) (r 6) (r 0) .LSL 0,
    field 6 6 0,
    field 7 4 0,
    .addSubShift .W64 .SUB (r 6) (r 6) (r 7) .LSL 0,
    .addSubShift .W64 .SUBS .xzr (r 6) (r 3) .LSL 0,
    .bCond .CC (188),
    field 3 5 128,
    field 4 5 112,
    .addSubShift .W64 .ADD (r 4) (r 4) (r 0) .LSL 0,
    field 6 0 0,
    field 7 4 0,
    .addSubShift .W64 .SUB (r 6) (r 6) (r 7) .LSL 0,
    .addSubShift .W64 .SUBS .xzr (r 6) (r 3) .LSL 0,
    .bCond .CC (156),
    .b (144),
    field 3 1 248,
    movZ 4 0x1a8,
    .dataProc3 .W64 .MADD (r 3) (r 3) (r 4) .xzr,
    field 4 5 24,
    .addSubShift .W64 .ADD (r 4) (r 4) (r 0) .LSL 0,
    field 6 5 32,
    .addSubShift .W64 .ADD (r 6) (r 6) (r 0) .LSL 0,
    field 6 6 0,
    field 7 4 0,
    .addSubShift .W64 .SUB (r 6) (r 6) (r 7) .LSL 0,
    field 8 4 8,
    .addSubShift .W64 .ADD (r 7) (r 7) (r 0) .LSL 0,
    .cbz .W64 false (r 8) (24),
    field 4 7 0,
    .addSubShift .W64 .SUB (r 6) (r 6) (r 4) .LSL 0,
    .addSubShift .W64 .ADD (r 7) (r 7) (r 4) .LSL 0,
    immOp .SUB 8 8 0x1,
    .b (-20),
    .addSubShift .W64 .SUBS .xzr (r 6) (r 3) .LSL 0,
    .bCond .CC (72),
    field 4 5 32,
    .addSubShift .W64 .ADD (r 4) (r 4) (r 0) .LSL 0,
    field 6 0 0,
    field 7 4 0,
    .addSubShift .W64 .SUB (r 6) (r 6) (r 7) .LSL 0,
    field 8 4 8,
    .addSubShift .W64 .ADD (r 7) (r 7) (r 0) .LSL 0,
    .cbz .W64 false (r 8) (24),
    field 4 7 0,
    .addSubShift .W64 .SUB (r 6) (r 6) (r 4) .LSL 0,
    .addSubShift .W64 .ADD (r 7) (r 7) (r 4) .LSL 0,
    immOp .SUB 8 8 0x1,
    .b (-20),
    .addSubShift .W64 .SUBS .xzr (r 6) (r 3) .LSL 0,
    .bCond .CC (12),
    movZ 0 0x0,
    retInst,
    movZ 0 0x1,
    retInst]

theorem decodehighWord (d : BitVec 21) : decode (highWord d) = some (.adr true (r 5) ((d.signExtend 64) <<< 12)) := by
  have h0 : ((highWord d) == 0xd503201f#32) = false := by
    unfold highWord
    apply Bool.eq_false_iff.mpr
    intro h
    have bad := congrArg (fun v : BitVec 32 => v.getLsbD 1) (beq_iff_eq.mp h)
    revert bad;bv_normalize
  have h1 : (((highWord d) &&& 0xffe0001f#32) == 0xd4000001#32) = false := by
    unfold highWord
    apply Bool.eq_false_iff.mpr
    intro h
    have bad := congrArg (fun v : BitVec 32 => v.getLsbD 26) (beq_iff_eq.mp h)
    revert bad;bv_normalize
  have h2 : (((highWord d) &&& 0xffe0001f#32) == 0xd4200000#32) = false := by
    unfold highWord
    apply Bool.eq_false_iff.mpr
    intro h
    have bad := congrArg (fun v : BitVec 32 => v.getLsbD 0) (beq_iff_eq.mp h)
    revert bad;bv_normalize
  have h3 : (((highWord d) &&& 0xfffff01f#32) == 0xd503201f#32) = false := by
    unfold highWord
    apply Bool.eq_false_iff.mpr
    intro h
    have bad := congrArg (fun v : BitVec 32 => v.getLsbD 1) (beq_iff_eq.mp h)
    revert bad;bv_normalize
  have h4 : (((highWord d) &&& 0xffff0000#32) == 0#32) = false := by
    unfold highWord
    apply Bool.eq_false_iff.mpr
    intro h
    have bad := congrArg (fun v : BitVec 32 => v.getLsbD 28) (beq_iff_eq.mp h)
    revert bad;bv_normalize
  have h5 : (((highWord d) &&& 0xffffffe0#32) == 0xd50b7420#32) = false := by
    unfold highWord
    apply Bool.eq_false_iff.mpr
    intro h
    have bad := congrArg (fun v : BitVec 32 => v.getLsbD 24) (beq_iff_eq.mp h)
    revert bad;bv_normalize
  have h6 : (((highWord d) &&& 0x1f000000#32) == 0x10000000#32) = true := by
    unfold highWord
    apply beq_iff_eq.mpr
    apply BitVec.eq_of_getElem_eq
    intro i hi
    have indices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 := by omega
    rcases indices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> bv_normalize
  have sf : (highWord d).getLsbD 31 = true := by unfold highWord;bv_normalize
  rw [decode]
  simp only [h0,h1,h2,h3,h4,h5,h6,sf,Bool.false_eq_true,Bool.false_and,ite_false,ite_true]
  rw [show (highWord d).extractLsb' 5 19 ++ (highWord d).extractLsb' 29 2 = d by unfold highWord;bv_normalize,
    show (highWord d).extractLsb' 0 5 = 5#5 by unfold highWord;bv_normalize]
  rfl

theorem decodelowWord (k : BitVec 12) : decode (lowWord k) = some (.addSubImm .W64 .ADD (r 5) (r 5) k false) := by
  have h0 : ((lowWord k) == 0xd503201f#32) = false := by
    unfold lowWord
    apply Bool.eq_false_iff.mpr
    intro h
    have bad := congrArg (fun v : BitVec 32 => v.getLsbD 1) (beq_iff_eq.mp h)
    revert bad;bv_normalize
  have h1 : (((lowWord k) &&& 0xffe0001f#32) == 0xd4000001#32) = false := by
    unfold lowWord
    apply Bool.eq_false_iff.mpr
    intro h
    have bad := congrArg (fun v : BitVec 32 => v.getLsbD 24) (beq_iff_eq.mp h)
    revert bad;bv_normalize
  have h2 : (((lowWord k) &&& 0xffe0001f#32) == 0xd4200000#32) = false := by
    unfold lowWord
    apply Bool.eq_false_iff.mpr
    intro h
    have bad := congrArg (fun v : BitVec 32 => v.getLsbD 0) (beq_iff_eq.mp h)
    revert bad;bv_normalize
  have h3 : (((lowWord k) &&& 0xfffff01f#32) == 0xd503201f#32) = false := by
    unfold lowWord
    apply Bool.eq_false_iff.mpr
    intro h
    have bad := congrArg (fun v : BitVec 32 => v.getLsbD 1) (beq_iff_eq.mp h)
    revert bad;bv_normalize
  have h4 : (((lowWord k) &&& 0xffff0000#32) == 0#32) = false := by
    unfold lowWord
    apply Bool.eq_false_iff.mpr
    intro h
    have bad := congrArg (fun v : BitVec 32 => v.getLsbD 24) (beq_iff_eq.mp h)
    revert bad;bv_normalize
  have h5 : (((lowWord k) &&& 0xffffffe0#32) == 0xd50b7420#32) = false := by
    unfold lowWord
    apply Bool.eq_false_iff.mpr
    intro h
    have bad := congrArg (fun v : BitVec 32 => v.getLsbD 26) (beq_iff_eq.mp h)
    revert bad;bv_normalize
  have h6 : (((lowWord k) &&& 0x1f000000#32) == 0x10000000#32) = false := by
    unfold lowWord
    apply Bool.eq_false_iff.mpr
    intro h
    have bad := congrArg (fun v : BitVec 32 => v.getLsbD 24) (beq_iff_eq.mp h)
    revert bad;bv_normalize
  have h7 : (((lowWord k) &&& 0x1f800000#32) == 0x11000000#32) = true := by
    unfold lowWord
    apply beq_iff_eq.mpr
    apply BitVec.eq_of_getElem_eq
    intro i hi
    have indices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 := by omega
    rcases indices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> bv_normalize
  have sf : (lowWord k).getLsbD 31 = true := by unfold lowWord;bv_normalize
  rw [decode]
  simp only [h0,h1,h2,h3,h4,h5,h6,h7,sf,Bool.false_eq_true,Bool.false_and,ite_false,ite_true]
  rw [show (lowWord k).getLsbD 30 = false by unfold lowWord;bv_normalize,
    show (lowWord k).getLsbD 29 = false by unfold lowWord;bv_normalize,
    show (lowWord k).getLsbD 22 = false by unfold lowWord;bv_normalize,
    show (lowWord k).extractLsb' 10 12 = k by unfold lowWord;bv_normalize,
    show (lowWord k).extractLsb' 0 5 = 5#5 by unfold lowWord;bv_normalize,
    show (lowWord k).extractLsb' 5 5 = 5#5 by unfold lowWord;bv_normalize]
  rfl

private theorem transport {w v : BitVec 32} {x y : Instr}
    (hw : w = v) (hx : x = y) (h : decode v = some y) : decode w = some x := by
  subst v y;exact h

set_option maxHeartbeats 260000 in
theorem decodeWords (d : BitVec 21) (k : BitVec 12) (i : Fin 233) :
    decode (words d k)[i.val]! = some (instructions d k)[i.val]! := by
  obtain ⟨i,h⟩ := i
  match i with
  | 0 => exact decodehighWord d
  | 1 => exact decodelowWord k
  | 2 => exact transport (w:=(words d k)[2]!) (v:=0xd2800023#32) (x:=(instructions d k)[2]!) (y:=movZ 3 0x1) rfl rfl (by decide)
  | 3 => exact transport (w:=(words d k)[3]!) (v:=0xf94000a4#32) (x:=(instructions d k)[3]!) (y:=field 4 5 0) rfl rfl (by decide)
  | 4 => exact transport (w:=(words d k)[4]!) (v:=0x8b000084#32) (x:=(instructions d k)[4]!) (y:=.addSubShift .W64 .ADD (r 4) (r 4) (r 0) .LSL 0) rfl rfl (by decide)
  | 5 => exact transport (w:=(words d k)[5]!) (v:=0xf94004a6#32) (x:=(instructions d k)[5]!) (y:=field 6 5 8) rfl rfl (by decide)
  | 6 => exact transport (w:=(words d k)[6]!) (v:=0x8b0000c6#32) (x:=(instructions d k)[6]!) (y:=.addSubShift .W64 .ADD (r 6) (r 6) (r 0) .LSL 0) rfl rfl (by decide)
  | 7 => exact transport (w:=(words d k)[7]!) (v:=0xf94000c6#32) (x:=(instructions d k)[7]!) (y:=field 6 6 0) rfl rfl (by decide)
  | 8 => exact transport (w:=(words d k)[8]!) (v:=0xf9400087#32) (x:=(instructions d k)[8]!) (y:=field 7 4 0) rfl rfl (by decide)
  | 9 => exact transport (w:=(words d k)[9]!) (v:=0xcb0700c6#32) (x:=(instructions d k)[9]!) (y:=.addSubShift .W64 .SUB (r 6) (r 6) (r 7) .LSL 0) rfl rfl (by decide)
  | 10 => exact transport (w:=(words d k)[10]!) (v:=0xf9400487#32) (x:=(instructions d k)[10]!) (y:=field 7 4 8) rfl rfl (by decide)
  | 11 => exact transport (w:=(words d k)[11]!) (v:=0x8b0300e7#32) (x:=(instructions d k)[11]!) (y:=.addSubShift .W64 .ADD (r 7) (r 7) (r 3) .LSL 0) rfl rfl (by decide)
  | 12 => exact transport (w:=(words d k)[12]!) (v:=0xd343fcc6#32) (x:=(instructions d k)[12]!) (y:=.bitfield .W64 .UBFM (r 6) (r 6) 3 63) rfl rfl (by decide)
  | 13 => exact transport (w:=(words d k)[13]!) (v:=0xd2800124#32) (x:=(instructions d k)[13]!) (y:=movZ 4 0x9) rfl rfl (by decide)
  | 14 => exact transport (w:=(words d k)[14]!) (v:=0x9b047ce7#32) (x:=(instructions d k)[14]!) (y:=.dataProc3 .W64 .MADD (r 7) (r 7) (r 4) .xzr) rfl rfl (by decide)
  | 15 => exact transport (w:=(words d k)[15]!) (v:=0xeb0700df#32) (x:=(instructions d k)[15]!) (y:=.addSubShift .W64 .SUBS .xzr (r 6) (r 7) .LSL 0) rfl rfl (by decide)
  | 16 => exact transport (w:=(words d k)[16]!) (v:=0x54001ae3#32) (x:=(instructions d k)[16]!) (y:=.bCond .CC (860)) rfl rfl (by decide)
  | 17 => exact transport (w:=(words d k)[17]!) (v:=0xd2800003#32) (x:=(instructions d k)[17]!) (y:=movZ 3 0x0) rfl rfl (by decide)
  | 18 => exact transport (w:=(words d k)[18]!) (v:=0xf94008a4#32) (x:=(instructions d k)[18]!) (y:=field 4 5 16) rfl rfl (by decide)
  | 19 => exact transport (w:=(words d k)[19]!) (v:=0xb4000824#32) (x:=(instructions d k)[19]!) (y:=.cbz .W64 false (r 4) (260)) rfl rfl (by decide)
  | 20 => exact transport (w:=(words d k)[20]!) (v:=0xf9408423#32) (x:=(instructions d k)[20]!) (y:=field 3 1 264) rfl rfl (by decide)
  | 21 => exact transport (w:=(words d k)[21]!) (v:=0xf94004a4#32) (x:=(instructions d k)[21]!) (y:=field 4 5 8) rfl rfl (by decide)
  | 22 => exact transport (w:=(words d k)[22]!) (v:=0x8b000084#32) (x:=(instructions d k)[22]!) (y:=.addSubShift .W64 .ADD (r 4) (r 4) (r 0) .LSL 0) rfl rfl (by decide)
  | 23 => exact transport (w:=(words d k)[23]!) (v:=0xf94008a6#32) (x:=(instructions d k)[23]!) (y:=field 6 5 16) rfl rfl (by decide)
  | 24 => exact transport (w:=(words d k)[24]!) (v:=0x8b0000c6#32) (x:=(instructions d k)[24]!) (y:=.addSubShift .W64 .ADD (r 6) (r 6) (r 0) .LSL 0) rfl rfl (by decide)
  | 25 => exact transport (w:=(words d k)[25]!) (v:=0xf94000c6#32) (x:=(instructions d k)[25]!) (y:=field 6 6 0) rfl rfl (by decide)
  | 26 => exact transport (w:=(words d k)[26]!) (v:=0xf9400087#32) (x:=(instructions d k)[26]!) (y:=field 7 4 0) rfl rfl (by decide)
  | 27 => exact transport (w:=(words d k)[27]!) (v:=0xcb0700c6#32) (x:=(instructions d k)[27]!) (y:=.addSubShift .W64 .SUB (r 6) (r 6) (r 7) .LSL 0) rfl rfl (by decide)
  | 28 => exact transport (w:=(words d k)[28]!) (v:=0xf9400487#32) (x:=(instructions d k)[28]!) (y:=field 7 4 8) rfl rfl (by decide)
  | 29 => exact transport (w:=(words d k)[29]!) (v:=0x8b0300e7#32) (x:=(instructions d k)[29]!) (y:=.addSubShift .W64 .ADD (r 7) (r 7) (r 3) .LSL 0) rfl rfl (by decide)
  | 30 => exact transport (w:=(words d k)[30]!) (v:=0xd2801004#32) (x:=(instructions d k)[30]!) (y:=movZ 4 0x80) rfl rfl (by decide)
  | 31 => exact transport (w:=(words d k)[31]!) (v:=0x9b047ce7#32) (x:=(instructions d k)[31]!) (y:=.dataProc3 .W64 .MADD (r 7) (r 7) (r 4) .xzr) rfl rfl (by decide)
  | 32 => exact transport (w:=(words d k)[32]!) (v:=0xeb0700df#32) (x:=(instructions d k)[32]!) (y:=.addSubShift .W64 .SUBS .xzr (r 6) (r 7) .LSL 0) rfl rfl (by decide)
  | 33 => exact transport (w:=(words d k)[33]!) (v:=0x540018c3#32) (x:=(instructions d k)[33]!) (y:=.bCond .CC (792)) rfl rfl (by decide)
  | 34 => exact transport (w:=(words d k)[34]!) (v:=0xf94008a4#32) (x:=(instructions d k)[34]!) (y:=field 4 5 16) rfl rfl (by decide)
  | 35 => exact transport (w:=(words d k)[35]!) (v:=0x8b000084#32) (x:=(instructions d k)[35]!) (y:=.addSubShift .W64 .ADD (r 4) (r 4) (r 0) .LSL 0) rfl rfl (by decide)
  | 36 => exact transport (w:=(words d k)[36]!) (v:=0xf9400ca6#32) (x:=(instructions d k)[36]!) (y:=field 6 5 24) rfl rfl (by decide)
  | 37 => exact transport (w:=(words d k)[37]!) (v:=0x8b0000c6#32) (x:=(instructions d k)[37]!) (y:=.addSubShift .W64 .ADD (r 6) (r 6) (r 0) .LSL 0) rfl rfl (by decide)
  | 38 => exact transport (w:=(words d k)[38]!) (v:=0xf94000c6#32) (x:=(instructions d k)[38]!) (y:=field 6 6 0) rfl rfl (by decide)
  | 39 => exact transport (w:=(words d k)[39]!) (v:=0xf9400087#32) (x:=(instructions d k)[39]!) (y:=field 7 4 0) rfl rfl (by decide)
  | 40 => exact transport (w:=(words d k)[40]!) (v:=0xcb0700c6#32) (x:=(instructions d k)[40]!) (y:=.addSubShift .W64 .SUB (r 6) (r 6) (r 7) .LSL 0) rfl rfl (by decide)
  | 41 => exact transport (w:=(words d k)[41]!) (v:=0xf9400487#32) (x:=(instructions d k)[41]!) (y:=field 7 4 8) rfl rfl (by decide)
  | 42 => exact transport (w:=(words d k)[42]!) (v:=0x8b0300e7#32) (x:=(instructions d k)[42]!) (y:=.addSubShift .W64 .ADD (r 7) (r 7) (r 3) .LSL 0) rfl rfl (by decide)
  | 43 => exact transport (w:=(words d k)[43]!) (v:=0xd2800104#32) (x:=(instructions d k)[43]!) (y:=movZ 4 0x8) rfl rfl (by decide)
  | 44 => exact transport (w:=(words d k)[44]!) (v:=0x9b047ce7#32) (x:=(instructions d k)[44]!) (y:=.dataProc3 .W64 .MADD (r 7) (r 7) (r 4) .xzr) rfl rfl (by decide)
  | 45 => exact transport (w:=(words d k)[45]!) (v:=0xeb0700df#32) (x:=(instructions d k)[45]!) (y:=.addSubShift .W64 .SUBS .xzr (r 6) (r 7) .LSL 0) rfl rfl (by decide)
  | 46 => exact transport (w:=(words d k)[46]!) (v:=0x54001723#32) (x:=(instructions d k)[46]!) (y:=.bCond .CC (740)) rfl rfl (by decide)
  | 47 => exact transport (w:=(words d k)[47]!) (v:=0xf94014a4#32) (x:=(instructions d k)[47]!) (y:=field 4 5 40) rfl rfl (by decide)
  | 48 => exact transport (w:=(words d k)[48]!) (v:=0xb4001244#32) (x:=(instructions d k)[48]!) (y:=.cbz .W64 false (r 4) (584)) rfl rfl (by decide)
  | 49 => exact transport (w:=(words d k)[49]!) (v:=0xf9400ca4#32) (x:=(instructions d k)[49]!) (y:=field 4 5 24) rfl rfl (by decide)
  | 50 => exact transport (w:=(words d k)[50]!) (v:=0x8b000084#32) (x:=(instructions d k)[50]!) (y:=.addSubShift .W64 .ADD (r 4) (r 4) (r 0) .LSL 0) rfl rfl (by decide)
  | 51 => exact transport (w:=(words d k)[51]!) (v:=0xf94010a6#32) (x:=(instructions d k)[51]!) (y:=field 6 5 32) rfl rfl (by decide)
  | 52 => exact transport (w:=(words d k)[52]!) (v:=0x8b0000c6#32) (x:=(instructions d k)[52]!) (y:=.addSubShift .W64 .ADD (r 6) (r 6) (r 0) .LSL 0) rfl rfl (by decide)
  | 53 => exact transport (w:=(words d k)[53]!) (v:=0xf94000c6#32) (x:=(instructions d k)[53]!) (y:=field 6 6 0) rfl rfl (by decide)
  | 54 => exact transport (w:=(words d k)[54]!) (v:=0xf9400087#32) (x:=(instructions d k)[54]!) (y:=field 7 4 0) rfl rfl (by decide)
  | 55 => exact transport (w:=(words d k)[55]!) (v:=0xcb0700c6#32) (x:=(instructions d k)[55]!) (y:=.addSubShift .W64 .SUB (r 6) (r 6) (r 7) .LSL 0) rfl rfl (by decide)
  | 56 => exact transport (w:=(words d k)[56]!) (v:=0xf9400487#32) (x:=(instructions d k)[56]!) (y:=field 7 4 8) rfl rfl (by decide)
  | 57 => exact transport (w:=(words d k)[57]!) (v:=0x8b0300e7#32) (x:=(instructions d k)[57]!) (y:=.addSubShift .W64 .ADD (r 7) (r 7) (r 3) .LSL 0) rfl rfl (by decide)
  | 58 => exact transport (w:=(words d k)[58]!) (v:=0xeb0700df#32) (x:=(instructions d k)[58]!) (y:=.addSubShift .W64 .SUBS .xzr (r 6) (r 7) .LSL 0) rfl rfl (by decide)
  | 59 => exact transport (w:=(words d k)[59]!) (v:=0x54001583#32) (x:=(instructions d k)[59]!) (y:=.bCond .CC (688)) rfl rfl (by decide)
  | 60 => exact transport (w:=(words d k)[60]!) (v:=0xf94010a4#32) (x:=(instructions d k)[60]!) (y:=field 4 5 32) rfl rfl (by decide)
  | 61 => exact transport (w:=(words d k)[61]!) (v:=0x8b000084#32) (x:=(instructions d k)[61]!) (y:=.addSubShift .W64 .ADD (r 4) (r 4) (r 0) .LSL 0) rfl rfl (by decide)
  | 62 => exact transport (w:=(words d k)[62]!) (v:=0xf94014a6#32) (x:=(instructions d k)[62]!) (y:=field 6 5 40) rfl rfl (by decide)
  | 63 => exact transport (w:=(words d k)[63]!) (v:=0x8b0000c6#32) (x:=(instructions d k)[63]!) (y:=.addSubShift .W64 .ADD (r 6) (r 6) (r 0) .LSL 0) rfl rfl (by decide)
  | 64 => exact transport (w:=(words d k)[64]!) (v:=0xf94000c6#32) (x:=(instructions d k)[64]!) (y:=field 6 6 0) rfl rfl (by decide)
  | 65 => exact transport (w:=(words d k)[65]!) (v:=0xf9400087#32) (x:=(instructions d k)[65]!) (y:=field 7 4 0) rfl rfl (by decide)
  | 66 => exact transport (w:=(words d k)[66]!) (v:=0xcb0700c6#32) (x:=(instructions d k)[66]!) (y:=.addSubShift .W64 .SUB (r 6) (r 6) (r 7) .LSL 0) rfl rfl (by decide)
  | 67 => exact transport (w:=(words d k)[67]!) (v:=0xf9400487#32) (x:=(instructions d k)[67]!) (y:=field 7 4 8) rfl rfl (by decide)
  | 68 => exact transport (w:=(words d k)[68]!) (v:=0x8b0300e7#32) (x:=(instructions d k)[68]!) (y:=.addSubShift .W64 .ADD (r 7) (r 7) (r 3) .LSL 0) rfl rfl (by decide)
  | 69 => exact transport (w:=(words d k)[69]!) (v:=0xeb0700df#32) (x:=(instructions d k)[69]!) (y:=.addSubShift .W64 .SUBS .xzr (r 6) (r 7) .LSL 0) rfl rfl (by decide)
  | 70 => exact transport (w:=(words d k)[70]!) (v:=0x54001423#32) (x:=(instructions d k)[70]!) (y:=.bCond .CC (644)) rfl rfl (by decide)
  | 71 => exact transport (w:=(words d k)[71]!) (v:=0xf94014a4#32) (x:=(instructions d k)[71]!) (y:=field 4 5 40) rfl rfl (by decide)
  | 72 => exact transport (w:=(words d k)[72]!) (v:=0x8b000084#32) (x:=(instructions d k)[72]!) (y:=.addSubShift .W64 .ADD (r 4) (r 4) (r 0) .LSL 0) rfl rfl (by decide)
  | 73 => exact transport (w:=(words d k)[73]!) (v:=0xf94018a6#32) (x:=(instructions d k)[73]!) (y:=field 6 5 48) rfl rfl (by decide)
  | 74 => exact transport (w:=(words d k)[74]!) (v:=0x8b0000c6#32) (x:=(instructions d k)[74]!) (y:=.addSubShift .W64 .ADD (r 6) (r 6) (r 0) .LSL 0) rfl rfl (by decide)
  | 75 => exact transport (w:=(words d k)[75]!) (v:=0xf94000c6#32) (x:=(instructions d k)[75]!) (y:=field 6 6 0) rfl rfl (by decide)
  | 76 => exact transport (w:=(words d k)[76]!) (v:=0xf9400087#32) (x:=(instructions d k)[76]!) (y:=field 7 4 0) rfl rfl (by decide)
  | 77 => exact transport (w:=(words d k)[77]!) (v:=0xcb0700c6#32) (x:=(instructions d k)[77]!) (y:=.addSubShift .W64 .SUB (r 6) (r 6) (r 7) .LSL 0) rfl rfl (by decide)
  | 78 => exact transport (w:=(words d k)[78]!) (v:=0xf9400487#32) (x:=(instructions d k)[78]!) (y:=field 7 4 8) rfl rfl (by decide)
  | 79 => exact transport (w:=(words d k)[79]!) (v:=0x8b0300e7#32) (x:=(instructions d k)[79]!) (y:=.addSubShift .W64 .ADD (r 7) (r 7) (r 3) .LSL 0) rfl rfl (by decide)
  | 80 => exact transport (w:=(words d k)[80]!) (v:=0xd2800104#32) (x:=(instructions d k)[80]!) (y:=movZ 4 0x8) rfl rfl (by decide)
  | 81 => exact transport (w:=(words d k)[81]!) (v:=0x9b047ce7#32) (x:=(instructions d k)[81]!) (y:=.dataProc3 .W64 .MADD (r 7) (r 7) (r 4) .xzr) rfl rfl (by decide)
  | 82 => exact transport (w:=(words d k)[82]!) (v:=0xeb0700df#32) (x:=(instructions d k)[82]!) (y:=.addSubShift .W64 .SUBS .xzr (r 6) (r 7) .LSL 0) rfl rfl (by decide)
  | 83 => exact transport (w:=(words d k)[83]!) (v:=0x54001283#32) (x:=(instructions d k)[83]!) (y:=.bCond .CC (592)) rfl rfl (by decide)
  | 84 => exact transport (w:=(words d k)[84]!) (v:=0xf9401ca2#32) (x:=(instructions d k)[84]!) (y:=field 2 5 56) rfl rfl (by decide)
  | 85 => exact transport (w:=(words d k)[85]!) (v:=0xb4001202#32) (x:=(instructions d k)[85]!) (y:=.cbz .W64 false (r 2) (576)) rfl rfl (by decide)
  | 86 => exact transport (w:=(words d k)[86]!) (v:=0x8b010042#32) (x:=(instructions d k)[86]!) (y:=.addSubShift .W64 .ADD (r 2) (r 2) (r 1) .LSL 0) rfl rfl (by decide)
  | 87 => exact transport (w:=(words d k)[87]!) (v:=0xf9400042#32) (x:=(instructions d k)[87]!) (y:=field 2 2 0) rfl rfl (by decide)
  | 88 => exact transport (w:=(words d k)[88]!) (v:=0x8b010042#32) (x:=(instructions d k)[88]!) (y:=.addSubShift .W64 .ADD (r 2) (r 2) (r 1) .LSL 0) rfl rfl (by decide)
  | 89 => exact transport (w:=(words d k)[89]!) (v:=0xf9400844#32) (x:=(instructions d k)[89]!) (y:=field 4 2 16) rfl rfl (by decide)
  | 90 => exact transport (w:=(words d k)[90]!) (v:=0x8b040063#32) (x:=(instructions d k)[90]!) (y:=.addSubShift .W64 .ADD (r 3) (r 3) (r 4) .LSL 0) rfl rfl (by decide)
  | 91 => exact transport (w:=(words d k)[91]!) (v:=0xf9401844#32) (x:=(instructions d k)[91]!) (y:=field 4 2 48) rfl rfl (by decide)
  | 92 => exact transport (w:=(words d k)[92]!) (v:=0x8b040063#32) (x:=(instructions d k)[92]!) (y:=.addSubShift .W64 .ADD (r 3) (r 3) (r 4) .LSL 0) rfl rfl (by decide)
  | 93 => exact transport (w:=(words d k)[93]!) (v:=0xf94020a4#32) (x:=(instructions d k)[93]!) (y:=field 4 5 64) rfl rfl (by decide)
  | 94 => exact transport (w:=(words d k)[94]!) (v:=0x8b000084#32) (x:=(instructions d k)[94]!) (y:=.addSubShift .W64 .ADD (r 4) (r 4) (r 0) .LSL 0) rfl rfl (by decide)
  | 95 => exact transport (w:=(words d k)[95]!) (v:=0xf94024a6#32) (x:=(instructions d k)[95]!) (y:=field 6 5 72) rfl rfl (by decide)
  | 96 => exact transport (w:=(words d k)[96]!) (v:=0x8b0000c6#32) (x:=(instructions d k)[96]!) (y:=.addSubShift .W64 .ADD (r 6) (r 6) (r 0) .LSL 0) rfl rfl (by decide)
  | 97 => exact transport (w:=(words d k)[97]!) (v:=0xf94000c6#32) (x:=(instructions d k)[97]!) (y:=field 6 6 0) rfl rfl (by decide)
  | 98 => exact transport (w:=(words d k)[98]!) (v:=0xf9400087#32) (x:=(instructions d k)[98]!) (y:=field 7 4 0) rfl rfl (by decide)
  | 99 => exact transport (w:=(words d k)[99]!) (v:=0xcb0700c6#32) (x:=(instructions d k)[99]!) (y:=.addSubShift .W64 .SUB (r 6) (r 6) (r 7) .LSL 0) rfl rfl (by decide)
  | 100 => exact transport (w:=(words d k)[100]!) (v:=0xf9400487#32) (x:=(instructions d k)[100]!) (y:=field 7 4 8) rfl rfl (by decide)
  | 101 => exact transport (w:=(words d k)[101]!) (v:=0x8b0300e7#32) (x:=(instructions d k)[101]!) (y:=.addSubShift .W64 .ADD (r 7) (r 7) (r 3) .LSL 0) rfl rfl (by decide)
  | 102 => exact transport (w:=(words d k)[102]!) (v:=0xd343fcc6#32) (x:=(instructions d k)[102]!) (y:=.bitfield .W64 .UBFM (r 6) (r 6) 3 63) rfl rfl (by decide)
  | 103 => exact transport (w:=(words d k)[103]!) (v:=0xd2800304#32) (x:=(instructions d k)[103]!) (y:=movZ 4 0x18) rfl rfl (by decide)
  | 104 => exact transport (w:=(words d k)[104]!) (v:=0x9b047ce7#32) (x:=(instructions d k)[104]!) (y:=.dataProc3 .W64 .MADD (r 7) (r 7) (r 4) .xzr) rfl rfl (by decide)
  | 105 => exact transport (w:=(words d k)[105]!) (v:=0xeb0700df#32) (x:=(instructions d k)[105]!) (y:=.addSubShift .W64 .SUBS .xzr (r 6) (r 7) .LSL 0) rfl rfl (by decide)
  | 106 => exact transport (w:=(words d k)[106]!) (v:=0x54000fa3#32) (x:=(instructions d k)[106]!) (y:=.bCond .CC (500)) rfl rfl (by decide)
  | 107 => exact transport (w:=(words d k)[107]!) (v:=0xf9401043#32) (x:=(instructions d k)[107]!) (y:=field 3 2 32) rfl rfl (by decide)
  | 108 => exact transport (w:=(words d k)[108]!) (v:=0xf94024a4#32) (x:=(instructions d k)[108]!) (y:=field 4 5 72) rfl rfl (by decide)
  | 109 => exact transport (w:=(words d k)[109]!) (v:=0x8b000084#32) (x:=(instructions d k)[109]!) (y:=.addSubShift .W64 .ADD (r 4) (r 4) (r 0) .LSL 0) rfl rfl (by decide)
  | 110 => exact transport (w:=(words d k)[110]!) (v:=0xf94028a6#32) (x:=(instructions d k)[110]!) (y:=field 6 5 80) rfl rfl (by decide)
  | 111 => exact transport (w:=(words d k)[111]!) (v:=0x8b0000c6#32) (x:=(instructions d k)[111]!) (y:=.addSubShift .W64 .ADD (r 6) (r 6) (r 0) .LSL 0) rfl rfl (by decide)
  | 112 => exact transport (w:=(words d k)[112]!) (v:=0xf94000c6#32) (x:=(instructions d k)[112]!) (y:=field 6 6 0) rfl rfl (by decide)
  | 113 => exact transport (w:=(words d k)[113]!) (v:=0xf9400087#32) (x:=(instructions d k)[113]!) (y:=field 7 4 0) rfl rfl (by decide)
  | 114 => exact transport (w:=(words d k)[114]!) (v:=0xcb0700c6#32) (x:=(instructions d k)[114]!) (y:=.addSubShift .W64 .SUB (r 6) (r 6) (r 7) .LSL 0) rfl rfl (by decide)
  | 115 => exact transport (w:=(words d k)[115]!) (v:=0xf9400487#32) (x:=(instructions d k)[115]!) (y:=field 7 4 8) rfl rfl (by decide)
  | 116 => exact transport (w:=(words d k)[116]!) (v:=0x8b0300e7#32) (x:=(instructions d k)[116]!) (y:=.addSubShift .W64 .ADD (r 7) (r 7) (r 3) .LSL 0) rfl rfl (by decide)
  | 117 => exact transport (w:=(words d k)[117]!) (v:=0xd343fcc6#32) (x:=(instructions d k)[117]!) (y:=.bitfield .W64 .UBFM (r 6) (r 6) 3 63) rfl rfl (by decide)
  | 118 => exact transport (w:=(words d k)[118]!) (v:=0xd2800064#32) (x:=(instructions d k)[118]!) (y:=movZ 4 0x3) rfl rfl (by decide)
  | 119 => exact transport (w:=(words d k)[119]!) (v:=0x9b047ce7#32) (x:=(instructions d k)[119]!) (y:=.dataProc3 .W64 .MADD (r 7) (r 7) (r 4) .xzr) rfl rfl (by decide)
  | 120 => exact transport (w:=(words d k)[120]!) (v:=0xeb0700df#32) (x:=(instructions d k)[120]!) (y:=.addSubShift .W64 .SUBS .xzr (r 6) (r 7) .LSL 0) rfl rfl (by decide)
  | 121 => exact transport (w:=(words d k)[121]!) (v:=0x54000dc3#32) (x:=(instructions d k)[121]!) (y:=.bCond .CC (440)) rfl rfl (by decide)
  | 122 => exact transport (w:=(words d k)[122]!) (v:=0xf9401843#32) (x:=(instructions d k)[122]!) (y:=field 3 2 48) rfl rfl (by decide)
  | 123 => exact transport (w:=(words d k)[123]!) (v:=0xf94028a4#32) (x:=(instructions d k)[123]!) (y:=field 4 5 80) rfl rfl (by decide)
  | 124 => exact transport (w:=(words d k)[124]!) (v:=0x8b000084#32) (x:=(instructions d k)[124]!) (y:=.addSubShift .W64 .ADD (r 4) (r 4) (r 0) .LSL 0) rfl rfl (by decide)
  | 125 => exact transport (w:=(words d k)[125]!) (v:=0xf9402ca6#32) (x:=(instructions d k)[125]!) (y:=field 6 5 88) rfl rfl (by decide)
  | 126 => exact transport (w:=(words d k)[126]!) (v:=0x8b0000c6#32) (x:=(instructions d k)[126]!) (y:=.addSubShift .W64 .ADD (r 6) (r 6) (r 0) .LSL 0) rfl rfl (by decide)
  | 127 => exact transport (w:=(words d k)[127]!) (v:=0xf94000c6#32) (x:=(instructions d k)[127]!) (y:=field 6 6 0) rfl rfl (by decide)
  | 128 => exact transport (w:=(words d k)[128]!) (v:=0xf9400087#32) (x:=(instructions d k)[128]!) (y:=field 7 4 0) rfl rfl (by decide)
  | 129 => exact transport (w:=(words d k)[129]!) (v:=0xcb0700c6#32) (x:=(instructions d k)[129]!) (y:=.addSubShift .W64 .SUB (r 6) (r 6) (r 7) .LSL 0) rfl rfl (by decide)
  | 130 => exact transport (w:=(words d k)[130]!) (v:=0xf9400487#32) (x:=(instructions d k)[130]!) (y:=field 7 4 8) rfl rfl (by decide)
  | 131 => exact transport (w:=(words d k)[131]!) (v:=0x8b0300e7#32) (x:=(instructions d k)[131]!) (y:=.addSubShift .W64 .ADD (r 7) (r 7) (r 3) .LSL 0) rfl rfl (by decide)
  | 132 => exact transport (w:=(words d k)[132]!) (v:=0xd343fcc6#32) (x:=(instructions d k)[132]!) (y:=.bitfield .W64 .UBFM (r 6) (r 6) 3 63) rfl rfl (by decide)
  | 133 => exact transport (w:=(words d k)[133]!) (v:=0xd2800044#32) (x:=(instructions d k)[133]!) (y:=movZ 4 0x2) rfl rfl (by decide)
  | 134 => exact transport (w:=(words d k)[134]!) (v:=0x9b047ce7#32) (x:=(instructions d k)[134]!) (y:=.dataProc3 .W64 .MADD (r 7) (r 7) (r 4) .xzr) rfl rfl (by decide)
  | 135 => exact transport (w:=(words d k)[135]!) (v:=0xeb0700df#32) (x:=(instructions d k)[135]!) (y:=.addSubShift .W64 .SUBS .xzr (r 6) (r 7) .LSL 0) rfl rfl (by decide)
  | 136 => exact transport (w:=(words d k)[136]!) (v:=0x54000be3#32) (x:=(instructions d k)[136]!) (y:=.bCond .CC (380)) rfl rfl (by decide)
  | 137 => exact transport (w:=(words d k)[137]!) (v:=0xf9402ca4#32) (x:=(instructions d k)[137]!) (y:=field 4 5 88) rfl rfl (by decide)
  | 138 => exact transport (w:=(words d k)[138]!) (v:=0xb4000b64#32) (x:=(instructions d k)[138]!) (y:=.cbz .W64 false (r 4) (364)) rfl rfl (by decide)
  | 139 => exact transport (w:=(words d k)[139]!) (v:=0xf9402043#32) (x:=(instructions d k)[139]!) (y:=field 3 2 64) rfl rfl (by decide)
  | 140 => exact transport (w:=(words d k)[140]!) (v:=0xf9402ca4#32) (x:=(instructions d k)[140]!) (y:=field 4 5 88) rfl rfl (by decide)
  | 141 => exact transport (w:=(words d k)[141]!) (v:=0x8b000084#32) (x:=(instructions d k)[141]!) (y:=.addSubShift .W64 .ADD (r 4) (r 4) (r 0) .LSL 0) rfl rfl (by decide)
  | 142 => exact transport (w:=(words d k)[142]!) (v:=0xf94030a6#32) (x:=(instructions d k)[142]!) (y:=field 6 5 96) rfl rfl (by decide)
  | 143 => exact transport (w:=(words d k)[143]!) (v:=0x8b0000c6#32) (x:=(instructions d k)[143]!) (y:=.addSubShift .W64 .ADD (r 6) (r 6) (r 0) .LSL 0) rfl rfl (by decide)
  | 144 => exact transport (w:=(words d k)[144]!) (v:=0xf94000c6#32) (x:=(instructions d k)[144]!) (y:=field 6 6 0) rfl rfl (by decide)
  | 145 => exact transport (w:=(words d k)[145]!) (v:=0xf9400087#32) (x:=(instructions d k)[145]!) (y:=field 7 4 0) rfl rfl (by decide)
  | 146 => exact transport (w:=(words d k)[146]!) (v:=0xcb0700c6#32) (x:=(instructions d k)[146]!) (y:=.addSubShift .W64 .SUB (r 6) (r 6) (r 7) .LSL 0) rfl rfl (by decide)
  | 147 => exact transport (w:=(words d k)[147]!) (v:=0xf9400487#32) (x:=(instructions d k)[147]!) (y:=field 7 4 8) rfl rfl (by decide)
  | 148 => exact transport (w:=(words d k)[148]!) (v:=0x8b0300e7#32) (x:=(instructions d k)[148]!) (y:=.addSubShift .W64 .ADD (r 7) (r 7) (r 3) .LSL 0) rfl rfl (by decide)
  | 149 => exact transport (w:=(words d k)[149]!) (v:=0xd343fcc6#32) (x:=(instructions d k)[149]!) (y:=.bitfield .W64 .UBFM (r 6) (r 6) 3 63) rfl rfl (by decide)
  | 150 => exact transport (w:=(words d k)[150]!) (v:=0xd2800184#32) (x:=(instructions d k)[150]!) (y:=movZ 4 0xc) rfl rfl (by decide)
  | 151 => exact transport (w:=(words d k)[151]!) (v:=0x9b047ce7#32) (x:=(instructions d k)[151]!) (y:=.dataProc3 .W64 .MADD (r 7) (r 7) (r 4) .xzr) rfl rfl (by decide)
  | 152 => exact transport (w:=(words d k)[152]!) (v:=0xeb0700df#32) (x:=(instructions d k)[152]!) (y:=.addSubShift .W64 .SUBS .xzr (r 6) (r 7) .LSL 0) rfl rfl (by decide)
  | 153 => exact transport (w:=(words d k)[153]!) (v:=0x540009c3#32) (x:=(instructions d k)[153]!) (y:=.bCond .CC (312)) rfl rfl (by decide)
  | 154 => exact transport (w:=(words d k)[154]!) (v:=0xd2800023#32) (x:=(instructions d k)[154]!) (y:=movZ 3 0x1) rfl rfl (by decide)
  | 155 => exact transport (w:=(words d k)[155]!) (v:=0xf94030a4#32) (x:=(instructions d k)[155]!) (y:=field 4 5 96) rfl rfl (by decide)
  | 156 => exact transport (w:=(words d k)[156]!) (v:=0x8b000084#32) (x:=(instructions d k)[156]!) (y:=.addSubShift .W64 .ADD (r 4) (r 4) (r 0) .LSL 0) rfl rfl (by decide)
  | 157 => exact transport (w:=(words d k)[157]!) (v:=0xf94034a6#32) (x:=(instructions d k)[157]!) (y:=field 6 5 104) rfl rfl (by decide)
  | 158 => exact transport (w:=(words d k)[158]!) (v:=0x8b0000c6#32) (x:=(instructions d k)[158]!) (y:=.addSubShift .W64 .ADD (r 6) (r 6) (r 0) .LSL 0) rfl rfl (by decide)
  | 159 => exact transport (w:=(words d k)[159]!) (v:=0xf94000c6#32) (x:=(instructions d k)[159]!) (y:=field 6 6 0) rfl rfl (by decide)
  | 160 => exact transport (w:=(words d k)[160]!) (v:=0xf9400087#32) (x:=(instructions d k)[160]!) (y:=field 7 4 0) rfl rfl (by decide)
  | 161 => exact transport (w:=(words d k)[161]!) (v:=0xcb0700c6#32) (x:=(instructions d k)[161]!) (y:=.addSubShift .W64 .SUB (r 6) (r 6) (r 7) .LSL 0) rfl rfl (by decide)
  | 162 => exact transport (w:=(words d k)[162]!) (v:=0xf9400487#32) (x:=(instructions d k)[162]!) (y:=field 7 4 8) rfl rfl (by decide)
  | 163 => exact transport (w:=(words d k)[163]!) (v:=0x8b0300e7#32) (x:=(instructions d k)[163]!) (y:=.addSubShift .W64 .ADD (r 7) (r 7) (r 3) .LSL 0) rfl rfl (by decide)
  | 164 => exact transport (w:=(words d k)[164]!) (v:=0xd343fcc6#32) (x:=(instructions d k)[164]!) (y:=.bitfield .W64 .UBFM (r 6) (r 6) 3 63) rfl rfl (by decide)
  | 165 => exact transport (w:=(words d k)[165]!) (v:=0xd28000a4#32) (x:=(instructions d k)[165]!) (y:=movZ 4 0x5) rfl rfl (by decide)
  | 166 => exact transport (w:=(words d k)[166]!) (v:=0x9b047ce7#32) (x:=(instructions d k)[166]!) (y:=.dataProc3 .W64 .MADD (r 7) (r 7) (r 4) .xzr) rfl rfl (by decide)
  | 167 => exact transport (w:=(words d k)[167]!) (v:=0xeb0700df#32) (x:=(instructions d k)[167]!) (y:=.addSubShift .W64 .SUBS .xzr (r 6) (r 7) .LSL 0) rfl rfl (by decide)
  | 168 => exact transport (w:=(words d k)[168]!) (v:=0x540007e3#32) (x:=(instructions d k)[168]!) (y:=.bCond .CC (252)) rfl rfl (by decide)
  | 169 => exact transport (w:=(words d k)[169]!) (v:=0xf9403ca3#32) (x:=(instructions d k)[169]!) (y:=field 3 5 120) rfl rfl (by decide)
  | 170 => exact transport (w:=(words d k)[170]!) (v:=0x8b010063#32) (x:=(instructions d k)[170]!) (y:=.addSubShift .W64 .ADD (r 3) (r 3) (r 1) .LSL 0) rfl rfl (by decide)
  | 171 => exact transport (w:=(words d k)[171]!) (v:=0xf9400063#32) (x:=(instructions d k)[171]!) (y:=field 3 3 0) rfl rfl (by decide)
  | 172 => exact transport (w:=(words d k)[172]!) (v:=0x8b010063#32) (x:=(instructions d k)[172]!) (y:=.addSubShift .W64 .ADD (r 3) (r 3) (r 1) .LSL 0) rfl rfl (by decide)
  | 173 => exact transport (w:=(words d k)[173]!) (v:=0xf9400464#32) (x:=(instructions d k)[173]!) (y:=field 4 3 8) rfl rfl (by decide)
  | 174 => exact transport (w:=(words d k)[174]!) (v:=0x8b040063#32) (x:=(instructions d k)[174]!) (y:=.addSubShift .W64 .ADD (r 3) (r 3) (r 4) .LSL 0) rfl rfl (by decide)
  | 175 => exact transport (w:=(words d k)[175]!) (v:=0xf9400063#32) (x:=(instructions d k)[175]!) (y:=field 3 3 0) rfl rfl (by decide)
  | 176 => exact transport (w:=(words d k)[176]!) (v:=0xf94034a4#32) (x:=(instructions d k)[176]!) (y:=field 4 5 104) rfl rfl (by decide)
  | 177 => exact transport (w:=(words d k)[177]!) (v:=0x8b000084#32) (x:=(instructions d k)[177]!) (y:=.addSubShift .W64 .ADD (r 4) (r 4) (r 0) .LSL 0) rfl rfl (by decide)
  | 178 => exact transport (w:=(words d k)[178]!) (v:=0xf94038a6#32) (x:=(instructions d k)[178]!) (y:=field 6 5 112) rfl rfl (by decide)
  | 179 => exact transport (w:=(words d k)[179]!) (v:=0x8b0000c6#32) (x:=(instructions d k)[179]!) (y:=.addSubShift .W64 .ADD (r 6) (r 6) (r 0) .LSL 0) rfl rfl (by decide)
  | 180 => exact transport (w:=(words d k)[180]!) (v:=0xf94000c6#32) (x:=(instructions d k)[180]!) (y:=field 6 6 0) rfl rfl (by decide)
  | 181 => exact transport (w:=(words d k)[181]!) (v:=0xf9400087#32) (x:=(instructions d k)[181]!) (y:=field 7 4 0) rfl rfl (by decide)
  | 182 => exact transport (w:=(words d k)[182]!) (v:=0xcb0700c6#32) (x:=(instructions d k)[182]!) (y:=.addSubShift .W64 .SUB (r 6) (r 6) (r 7) .LSL 0) rfl rfl (by decide)
  | 183 => exact transport (w:=(words d k)[183]!) (v:=0xeb0300df#32) (x:=(instructions d k)[183]!) (y:=.addSubShift .W64 .SUBS .xzr (r 6) (r 3) .LSL 0) rfl rfl (by decide)
  | 184 => exact transport (w:=(words d k)[184]!) (v:=0x540005e3#32) (x:=(instructions d k)[184]!) (y:=.bCond .CC (188)) rfl rfl (by decide)
  | 185 => exact transport (w:=(words d k)[185]!) (v:=0xf94040a3#32) (x:=(instructions d k)[185]!) (y:=field 3 5 128) rfl rfl (by decide)
  | 186 => exact transport (w:=(words d k)[186]!) (v:=0xf94038a4#32) (x:=(instructions d k)[186]!) (y:=field 4 5 112) rfl rfl (by decide)
  | 187 => exact transport (w:=(words d k)[187]!) (v:=0x8b000084#32) (x:=(instructions d k)[187]!) (y:=.addSubShift .W64 .ADD (r 4) (r 4) (r 0) .LSL 0) rfl rfl (by decide)
  | 188 => exact transport (w:=(words d k)[188]!) (v:=0xf9400006#32) (x:=(instructions d k)[188]!) (y:=field 6 0 0) rfl rfl (by decide)
  | 189 => exact transport (w:=(words d k)[189]!) (v:=0xf9400087#32) (x:=(instructions d k)[189]!) (y:=field 7 4 0) rfl rfl (by decide)
  | 190 => exact transport (w:=(words d k)[190]!) (v:=0xcb0700c6#32) (x:=(instructions d k)[190]!) (y:=.addSubShift .W64 .SUB (r 6) (r 6) (r 7) .LSL 0) rfl rfl (by decide)
  | 191 => exact transport (w:=(words d k)[191]!) (v:=0xeb0300df#32) (x:=(instructions d k)[191]!) (y:=.addSubShift .W64 .SUBS .xzr (r 6) (r 3) .LSL 0) rfl rfl (by decide)
  | 192 => exact transport (w:=(words d k)[192]!) (v:=0x540004e3#32) (x:=(instructions d k)[192]!) (y:=.bCond .CC (156)) rfl rfl (by decide)
  | 193 => exact transport (w:=(words d k)[193]!) (v:=0x14000024#32) (x:=(instructions d k)[193]!) (y:=.b (144)) rfl rfl (by decide)
  | 194 => exact transport (w:=(words d k)[194]!) (v:=0xf9407c23#32) (x:=(instructions d k)[194]!) (y:=field 3 1 248) rfl rfl (by decide)
  | 195 => exact transport (w:=(words d k)[195]!) (v:=0xd2803504#32) (x:=(instructions d k)[195]!) (y:=movZ 4 0x1a8) rfl rfl (by decide)
  | 196 => exact transport (w:=(words d k)[196]!) (v:=0x9b047c63#32) (x:=(instructions d k)[196]!) (y:=.dataProc3 .W64 .MADD (r 3) (r 3) (r 4) .xzr) rfl rfl (by decide)
  | 197 => exact transport (w:=(words d k)[197]!) (v:=0xf9400ca4#32) (x:=(instructions d k)[197]!) (y:=field 4 5 24) rfl rfl (by decide)
  | 198 => exact transport (w:=(words d k)[198]!) (v:=0x8b000084#32) (x:=(instructions d k)[198]!) (y:=.addSubShift .W64 .ADD (r 4) (r 4) (r 0) .LSL 0) rfl rfl (by decide)
  | 199 => exact transport (w:=(words d k)[199]!) (v:=0xf94010a6#32) (x:=(instructions d k)[199]!) (y:=field 6 5 32) rfl rfl (by decide)
  | 200 => exact transport (w:=(words d k)[200]!) (v:=0x8b0000c6#32) (x:=(instructions d k)[200]!) (y:=.addSubShift .W64 .ADD (r 6) (r 6) (r 0) .LSL 0) rfl rfl (by decide)
  | 201 => exact transport (w:=(words d k)[201]!) (v:=0xf94000c6#32) (x:=(instructions d k)[201]!) (y:=field 6 6 0) rfl rfl (by decide)
  | 202 => exact transport (w:=(words d k)[202]!) (v:=0xf9400087#32) (x:=(instructions d k)[202]!) (y:=field 7 4 0) rfl rfl (by decide)
  | 203 => exact transport (w:=(words d k)[203]!) (v:=0xcb0700c6#32) (x:=(instructions d k)[203]!) (y:=.addSubShift .W64 .SUB (r 6) (r 6) (r 7) .LSL 0) rfl rfl (by decide)
  | 204 => exact transport (w:=(words d k)[204]!) (v:=0xf9400488#32) (x:=(instructions d k)[204]!) (y:=field 8 4 8) rfl rfl (by decide)
  | 205 => exact transport (w:=(words d k)[205]!) (v:=0x8b0000e7#32) (x:=(instructions d k)[205]!) (y:=.addSubShift .W64 .ADD (r 7) (r 7) (r 0) .LSL 0) rfl rfl (by decide)
  | 206 => exact transport (w:=(words d k)[206]!) (v:=0xb40000c8#32) (x:=(instructions d k)[206]!) (y:=.cbz .W64 false (r 8) (24)) rfl rfl (by decide)
  | 207 => exact transport (w:=(words d k)[207]!) (v:=0xf94000e4#32) (x:=(instructions d k)[207]!) (y:=field 4 7 0) rfl rfl (by decide)
  | 208 => exact transport (w:=(words d k)[208]!) (v:=0xcb0400c6#32) (x:=(instructions d k)[208]!) (y:=.addSubShift .W64 .SUB (r 6) (r 6) (r 4) .LSL 0) rfl rfl (by decide)
  | 209 => exact transport (w:=(words d k)[209]!) (v:=0x8b0400e7#32) (x:=(instructions d k)[209]!) (y:=.addSubShift .W64 .ADD (r 7) (r 7) (r 4) .LSL 0) rfl rfl (by decide)
  | 210 => exact transport (w:=(words d k)[210]!) (v:=0xd1000508#32) (x:=(instructions d k)[210]!) (y:=immOp .SUB 8 8 0x1) rfl rfl (by decide)
  | 211 => exact transport (w:=(words d k)[211]!) (v:=0x17fffffb#32) (x:=(instructions d k)[211]!) (y:=.b (-20)) rfl rfl (by decide)
  | 212 => exact transport (w:=(words d k)[212]!) (v:=0xeb0300df#32) (x:=(instructions d k)[212]!) (y:=.addSubShift .W64 .SUBS .xzr (r 6) (r 3) .LSL 0) rfl rfl (by decide)
  | 213 => exact transport (w:=(words d k)[213]!) (v:=0x54000243#32) (x:=(instructions d k)[213]!) (y:=.bCond .CC (72)) rfl rfl (by decide)
  | 214 => exact transport (w:=(words d k)[214]!) (v:=0xf94010a4#32) (x:=(instructions d k)[214]!) (y:=field 4 5 32) rfl rfl (by decide)
  | 215 => exact transport (w:=(words d k)[215]!) (v:=0x8b000084#32) (x:=(instructions d k)[215]!) (y:=.addSubShift .W64 .ADD (r 4) (r 4) (r 0) .LSL 0) rfl rfl (by decide)
  | 216 => exact transport (w:=(words d k)[216]!) (v:=0xf9400006#32) (x:=(instructions d k)[216]!) (y:=field 6 0 0) rfl rfl (by decide)
  | 217 => exact transport (w:=(words d k)[217]!) (v:=0xf9400087#32) (x:=(instructions d k)[217]!) (y:=field 7 4 0) rfl rfl (by decide)
  | 218 => exact transport (w:=(words d k)[218]!) (v:=0xcb0700c6#32) (x:=(instructions d k)[218]!) (y:=.addSubShift .W64 .SUB (r 6) (r 6) (r 7) .LSL 0) rfl rfl (by decide)
  | 219 => exact transport (w:=(words d k)[219]!) (v:=0xf9400488#32) (x:=(instructions d k)[219]!) (y:=field 8 4 8) rfl rfl (by decide)
  | 220 => exact transport (w:=(words d k)[220]!) (v:=0x8b0000e7#32) (x:=(instructions d k)[220]!) (y:=.addSubShift .W64 .ADD (r 7) (r 7) (r 0) .LSL 0) rfl rfl (by decide)
  | 221 => exact transport (w:=(words d k)[221]!) (v:=0xb40000c8#32) (x:=(instructions d k)[221]!) (y:=.cbz .W64 false (r 8) (24)) rfl rfl (by decide)
  | 222 => exact transport (w:=(words d k)[222]!) (v:=0xf94000e4#32) (x:=(instructions d k)[222]!) (y:=field 4 7 0) rfl rfl (by decide)
  | 223 => exact transport (w:=(words d k)[223]!) (v:=0xcb0400c6#32) (x:=(instructions d k)[223]!) (y:=.addSubShift .W64 .SUB (r 6) (r 6) (r 4) .LSL 0) rfl rfl (by decide)
  | 224 => exact transport (w:=(words d k)[224]!) (v:=0x8b0400e7#32) (x:=(instructions d k)[224]!) (y:=.addSubShift .W64 .ADD (r 7) (r 7) (r 4) .LSL 0) rfl rfl (by decide)
  | 225 => exact transport (w:=(words d k)[225]!) (v:=0xd1000508#32) (x:=(instructions d k)[225]!) (y:=immOp .SUB 8 8 0x1) rfl rfl (by decide)
  | 226 => exact transport (w:=(words d k)[226]!) (v:=0x17fffffb#32) (x:=(instructions d k)[226]!) (y:=.b (-20)) rfl rfl (by decide)
  | 227 => exact transport (w:=(words d k)[227]!) (v:=0xeb0300df#32) (x:=(instructions d k)[227]!) (y:=.addSubShift .W64 .SUBS .xzr (r 6) (r 3) .LSL 0) rfl rfl (by decide)
  | 228 => exact transport (w:=(words d k)[228]!) (v:=0x54000063#32) (x:=(instructions d k)[228]!) (y:=.bCond .CC (12)) rfl rfl (by decide)
  | 229 => exact transport (w:=(words d k)[229]!) (v:=0xd2800000#32) (x:=(instructions d k)[229]!) (y:=movZ 0 0x0) rfl rfl (by decide)
  | 230 => exact transport (w:=(words d k)[230]!) (v:=0xd65f03c0#32) (x:=(instructions d k)[230]!) (y:=retInst) rfl rfl (by decide)
  | 231 => exact transport (w:=(words d k)[231]!) (v:=0xd2800020#32) (x:=(instructions d k)[231]!) (y:=movZ 0 0x1) rfl rfl (by decide)
  | 232 => exact transport (w:=(words d k)[232]!) (v:=0xd65f03c0#32) (x:=(instructions d k)[232]!) (y:=retInst) rfl rfl (by decide)
  | _ + 233 => omega

abbrev delta (e : Env) (a : Args) := distance e.base (addr a.table)
abbrev offset (a : Args) := (addr a.table).truncate 12
abbrev ops (e : Env) (a : Args) := instructions (delta e a) (offset a)

def program (e : Env) (a : Args) : Program := .ofWords e.base (words (delta e a) (offset a)).toList

structure Image (e : Env) (a : Args) : Prop where
  offset : e.entryOffset = 0
  size : e.textBytes = 932
  prog : e.prog = program e a
  reach : ((delta e a).signExtend 64 <<< 12) = page (addr a.table) - page e.base
  mkEvent : e.mkEvent = event

def admitted (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Prop :=
  Image e a ∧ Admissible (argsList a) 0 (contract.readable m a) (contract.writable m a) e m

def floatingState (s : State) := (s.vregs, s.fpsr)

def machine : Lantern.Contract.Machine Args where
  Env := Env
  Final := State
  admissible := admitted
  stack := stack
  exec := Exec
  returned e f := Returned e f ∧ floatingState f = floatingState e.state
  samePublic := SamePublic

theorem fetch {e : Env} {a : Args} (hm : Image e a) {s : State}
    (hload : e.prog.CodeLoaded s.mem) (i : Fin 233)
    (hpc : s.pc = e.base + addr (4 * i.val)) :
    e.prog.fetchMem s.mem s.pc = some (ops e a)[i.val]! := by
  rw [hm.prog] at hload ⊢
  rw [hpc, program, fetch_word_at _ _ _ hload ⟨i.val,i.isLt⟩]
  have h := decodeWords (delta e a) (offset a) i
  rw [getElem!_pos _ i.val i.isLt] at h
  exact h

end Lantern.ARM64.BlockRoom
