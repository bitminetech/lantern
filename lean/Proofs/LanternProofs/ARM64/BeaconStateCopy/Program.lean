import LanternProofs.ARM64.lantern_seen_size.TailOps
import LanternProofs.StateRelocationAccess
import LanternModels.ARM64.lantern_beacon_state_copyImage
import LanternProofs.ARM64.lantern_app_store_slot.Loop

namespace Lantern.ARM64.BeaconStateCopy

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.BeaconStateCopy
open Lantern.Reference.StateCopySize (Cursor Scan Part tableBytes cap addrPlus addrMinus addrMul addrNat leftShift rightShift notZero)
open Lantern.Proofs.BeaconStateCopy
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 16000000
set_option maxRecDepth 16000

abbrev contract := spec
abbrev stepBound (_ : Lantern.Reference.Memory) (a : Args) := budget a .arm64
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
  1#1 ++ d.extractLsb' 0 2 ++ 16#5 ++ d.extractLsb' 2 19 ++ 3#5
def lowWord (k : BitVec 12) : BitVec 32 := 0x244#10 ++ k ++ 0x63#10

def words (d : BitVec 21) (k : BitVec 12) : Array (BitVec 32) :=
  #[highWord d,
    lowWord k,
    0xf9400064,
    0x91002063,
    0xf9400049,
    0xeb04013f,
    0x540000c3,
    0xd2800008,
    0x9100200a,
    0x9100204b,
    0xd100208c,
    0x14000020,
    0xf9400065,
    0xb40009e5,
    0x8b050005,
    0xf94004a6,
    0xf9400467,
    0xb4000067,
    0x9b077cc8,
    0x1400000a,
    0xf94000a5,
    0x8b050005,
    0xd2800008,
    0xb40000c6,
    0xf94000a7,
    0x8b070108,
    0x8b0700a5,
    0xd10004c6,
    0x17fffffb,
    0xf9400049,
    0xeb040129,
    0x54000503,
    0xeb08013f,
    0x540004c3,
    0xf9400065,
    0x8b050046,
    0xf90000c4,
    0xb4000448,
    0x8b050005,
    0xf94000aa,
    0x8b0a000a,
    0x8b04004b,
    0xaa0803ec,
    0xf101019f,
    0x54000143,
    0xad400540,
    0xad410d42,
    0x9101014a,
    0xad000560,
    0xad010d62,
    0x9101016b,
    0xd101018c,
    0xf101019f,
    0x54ffff02,
    0xf100219f,
    0x54000103,
    0xf940014d,
    0xf900016d,
    0x9100214a,
    0x9100216b,
    0xd100218c,
    0xf100219f,
    0x54ffff42,
    0xb40000ec,
    0x3940014d,
    0x3900016d,
    0x9100054a,
    0x9100056b,
    0xd100058c,
    0xb5ffff6c,
    0xb4fff8c8,
    0xf9400865,
    0x8b050025,
    0xf94000a6,
    0xf9401467,
    0xeb0600ff,
    0x540002e3,
    0xf9400c67,
    0x9b077cc6,
    0xab060108,
    0x54000262,
    0xf9401065,
    0xeb05011f,
    0x9a8830a8,
    0xb1001d08,
    0x540001c2,
    0xd343fd08,
    0xd37df108,
    0xab080084,
    0x54000142,
    0x9100c063,
    0x17ffffb1,
    0xf9400049,
    0xeb04013f,
    0x54000063,
    0xd2800000,
    0xd65f03c0,
    0xd2800020,
    0xd65f03c0,
    0xd2800080,
    0xd65f03c0]

theorem template (d : BitVec 21) (k : BitVec 12) : words d k =
  (lantern_beacon_state_copy.words0.set! 0 (highWord d)).set! 1 (lowWord k) := by rfl

def instructions (d : BitVec 21) (k : BitVec 12) : Array Instr :=
  #[.adr true (r 3) ((d.signExtend 64) <<< 12),
    .addSubImm .W64 .ADD (r 3) (r 3) k false,
    field 4 3 0,
    immOp .ADD 3 3 0x8,
    field 9 2 0,
    .addSubShift .W64 .SUBS .xzr (r 9) (r 4) .LSL 0,
    .bCond .CC (24),
    movZ 8 0x0,
    immOp .ADD 10 0 0x8,
    immOp .ADD 11 2 0x8,
    immOp .SUB 12 4 0x8,
    .b (128),
    field 5 3 0,
    .cbz .W64 false (r 5) (316),
    .addSubShift .W64 .ADD (r 5) (r 0) (r 5) .LSL 0,
    field 6 5 8,
    field 7 3 8,
    .cbz .W64 false (r 7) (12),
    .dataProc3 .W64 .MADD (r 8) (r 6) (r 7) .xzr,
    .b (40),
    field 5 5 0,
    .addSubShift .W64 .ADD (r 5) (r 0) (r 5) .LSL 0,
    movZ 8 0x0,
    .cbz .W64 false (r 6) (24),
    field 7 5 0,
    .addSubShift .W64 .ADD (r 8) (r 8) (r 7) .LSL 0,
    .addSubShift .W64 .ADD (r 5) (r 5) (r 7) .LSL 0,
    immOp .SUB 6 6 0x1,
    .b (-20),
    field 9 2 0,
    regOp .SUBS (r 9) (r 9) (r 4),
    .bCond .CC (160),
    .addSubShift .W64 .SUBS .xzr (r 9) (r 8) .LSL 0,
    .bCond .CC (152),
    field 5 3 0,
    .addSubShift .W64 .ADD (r 6) (r 2) (r 5) .LSL 0,
    store 4 6 0,
    .cbz .W64 false (r 8) (136),
    .addSubShift .W64 .ADD (r 5) (r 0) (r 5) .LSL 0,
    field 10 5 0,
    .addSubShift .W64 .ADD (r 10) (r 0) (r 10) .LSL 0,
    .addSubShift .W64 .ADD (r 11) (r 2) (r 4) .LSL 0,
    .logicalShift .W64 .ORR (r 12) .xzr (r 8) .LSL 0,
    .addSubImm .W64 .SUBS .xzr (r 12) 0x40 false,
    .bCond .CC (40),
    .ldpSimd .Q128 0 1 (.Offset (r 10) 0),
    .ldpSimd .Q128 2 3 (.Offset (r 10) 32),
    immOp .ADD 10 10 0x40,
    .stpSimd .Q128 0 1 (.Offset (r 11) 0),
    .stpSimd .Q128 2 3 (.Offset (r 11) 32),
    immOp .ADD 11 11 0x40,
    immOp .SUB 12 12 0x40,
    .addSubImm .W64 .SUBS .xzr (r 12) 0x40 false,
    .bCond .CS (-32),
    .addSubImm .W64 .SUBS .xzr (r 12) 0x8 false,
    .bCond .CC (32),
    field 13 10 0,
    store 13 11 0,
    immOp .ADD 10 10 0x8,
    immOp .ADD 11 11 0x8,
    immOp .SUB 12 12 0x8,
    .addSubImm .W64 .SUBS .xzr (r 12) 0x8 false,
    .bCond .CS (-24),
    .cbz .W64 false (r 12) (28),
    .ldr .W32 .B8 false (r 13) (.Offset (r 10) 0),
    .str .B8 (r 13) (.Offset (r 11) 0),
    immOp .ADD 10 10 0x1,
    immOp .ADD 11 11 0x1,
    immOp .SUB 12 12 0x1,
    .cbz .W64 true (r 12) (-20),
    .cbz .W64 false (r 8) (-232),
    field 5 3 16,
    .addSubShift .W64 .ADD (r 5) (r 1) (r 5) .LSL 0,
    field 6 5 0,
    field 7 3 40,
    .addSubShift .W64 .SUBS .xzr (r 7) (r 6) .LSL 0,
    .bCond .CC (92),
    field 7 3 24,
    .dataProc3 .W64 .MADD (r 6) (r 6) (r 7) .xzr,
    .addSubShift .W64 .ADDS (r 8) (r 8) (r 6) .LSL 0,
    .bCond .CS (76),
    field 5 3 32,
    .addSubShift .W64 .SUBS .xzr (r 8) (r 5) .LSL 0,
    .condSelect .W64 .CSEL (r 8) (r 5) (r 8) .CC,
    .addSubImm .W64 .ADDS (r 8) (r 8) 0x7 false,
    .bCond .CS (56),
    .bitfield .W64 .UBFM (r 8) (r 8) 3 63,
    .bitfield .W64 .UBFM (r 8) (r 8) 61 60,
    .addSubShift .W64 .ADDS (r 4) (r 4) (r 8) .LSL 0,
    .bCond .CS (40),
    immOp .ADD 3 3 0x30,
    .b (-316),
    field 9 2 0,
    .addSubShift .W64 .SUBS .xzr (r 9) (r 4) .LSL 0,
    .bCond .CC (12),
    movZ 0 0x0,
    retInst,
    movZ 0 0x1,
    retInst,
    movZ 0 0x4,
    retInst]

theorem decodehighWord (d : BitVec 21) : decode (highWord d) = some (.adr true (r 3) ((d.signExtend 64) <<< 12)) := by
  have h0 : ((highWord d) == 0xd503201f#32) = false := by
    unfold highWord
    apply Bool.eq_false_iff.mpr
    intro h
    have bad := congrArg (fun v : BitVec 32 => v.getLsbD 2) (beq_iff_eq.mp h)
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
    have bad := congrArg (fun v : BitVec 32 => v.getLsbD 2) (beq_iff_eq.mp h)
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
    show (highWord d).extractLsb' 0 5 = 3#5 by unfold highWord;bv_normalize]
  rfl

theorem decodelowWord (k : BitVec 12) : decode (lowWord k) = some (.addSubImm .W64 .ADD (r 3) (r 3) k false) := by
  have h0 : ((lowWord k) == 0xd503201f#32) = false := by
    unfold lowWord
    apply Bool.eq_false_iff.mpr
    intro h
    have bad := congrArg (fun v : BitVec 32 => v.getLsbD 2) (beq_iff_eq.mp h)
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
    have bad := congrArg (fun v : BitVec 32 => v.getLsbD 2) (beq_iff_eq.mp h)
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
    show (lowWord k).extractLsb' 0 5 = 3#5 by unfold lowWord;bv_normalize,
    show (lowWord k).extractLsb' 5 5 = 3#5 by unfold lowWord;bv_normalize]
  rfl

private theorem transport {w v : BitVec 32} {x y : Instr}
    (hw : w = v) (hx : x = y) (h : decode v = some y) : decode w = some x := by
  subst v y;exact h

set_option maxHeartbeats 260000 in
theorem decodeWords (d : BitVec 21) (k : BitVec 12) (i : Fin 101) :
    decode (words d k)[i.val]! = some (instructions d k)[i.val]! := by
  obtain ⟨i,h⟩ := i
  match i with
  | 0 => exact decodehighWord d
  | 1 => exact decodelowWord k
  | 2 => exact transport (w:=(words d k)[2]!) (v:=0xf9400064#32) (x:=(instructions d k)[2]!) (y:=field 4 3 0) rfl rfl (by decide)
  | 3 => exact transport (w:=(words d k)[3]!) (v:=0x91002063#32) (x:=(instructions d k)[3]!) (y:=immOp .ADD 3 3 0x8) rfl rfl (by decide)
  | 4 => exact transport (w:=(words d k)[4]!) (v:=0xf9400049#32) (x:=(instructions d k)[4]!) (y:=field 9 2 0) rfl rfl (by decide)
  | 5 => exact transport (w:=(words d k)[5]!) (v:=0xeb04013f#32) (x:=(instructions d k)[5]!) (y:=.addSubShift .W64 .SUBS .xzr (r 9) (r 4) .LSL 0) rfl rfl (by decide)
  | 6 => exact transport (w:=(words d k)[6]!) (v:=0x540000c3#32) (x:=(instructions d k)[6]!) (y:=.bCond .CC (24)) rfl rfl (by decide)
  | 7 => exact transport (w:=(words d k)[7]!) (v:=0xd2800008#32) (x:=(instructions d k)[7]!) (y:=movZ 8 0x0) rfl rfl (by decide)
  | 8 => exact transport (w:=(words d k)[8]!) (v:=0x9100200a#32) (x:=(instructions d k)[8]!) (y:=immOp .ADD 10 0 0x8) rfl rfl (by decide)
  | 9 => exact transport (w:=(words d k)[9]!) (v:=0x9100204b#32) (x:=(instructions d k)[9]!) (y:=immOp .ADD 11 2 0x8) rfl rfl (by decide)
  | 10 => exact transport (w:=(words d k)[10]!) (v:=0xd100208c#32) (x:=(instructions d k)[10]!) (y:=immOp .SUB 12 4 0x8) rfl rfl (by decide)
  | 11 => exact transport (w:=(words d k)[11]!) (v:=0x14000020#32) (x:=(instructions d k)[11]!) (y:=.b (128)) rfl rfl (by decide)
  | 12 => exact transport (w:=(words d k)[12]!) (v:=0xf9400065#32) (x:=(instructions d k)[12]!) (y:=field 5 3 0) rfl rfl (by decide)
  | 13 => exact transport (w:=(words d k)[13]!) (v:=0xb40009e5#32) (x:=(instructions d k)[13]!) (y:=.cbz .W64 false (r 5) (316)) rfl rfl (by decide)
  | 14 => exact transport (w:=(words d k)[14]!) (v:=0x8b050005#32) (x:=(instructions d k)[14]!) (y:=.addSubShift .W64 .ADD (r 5) (r 0) (r 5) .LSL 0) rfl rfl (by decide)
  | 15 => exact transport (w:=(words d k)[15]!) (v:=0xf94004a6#32) (x:=(instructions d k)[15]!) (y:=field 6 5 8) rfl rfl (by decide)
  | 16 => exact transport (w:=(words d k)[16]!) (v:=0xf9400467#32) (x:=(instructions d k)[16]!) (y:=field 7 3 8) rfl rfl (by decide)
  | 17 => exact transport (w:=(words d k)[17]!) (v:=0xb4000067#32) (x:=(instructions d k)[17]!) (y:=.cbz .W64 false (r 7) (12)) rfl rfl (by decide)
  | 18 => exact transport (w:=(words d k)[18]!) (v:=0x9b077cc8#32) (x:=(instructions d k)[18]!) (y:=.dataProc3 .W64 .MADD (r 8) (r 6) (r 7) .xzr) rfl rfl (by decide)
  | 19 => exact transport (w:=(words d k)[19]!) (v:=0x1400000a#32) (x:=(instructions d k)[19]!) (y:=.b (40)) rfl rfl (by decide)
  | 20 => exact transport (w:=(words d k)[20]!) (v:=0xf94000a5#32) (x:=(instructions d k)[20]!) (y:=field 5 5 0) rfl rfl (by decide)
  | 21 => exact transport (w:=(words d k)[21]!) (v:=0x8b050005#32) (x:=(instructions d k)[21]!) (y:=.addSubShift .W64 .ADD (r 5) (r 0) (r 5) .LSL 0) rfl rfl (by decide)
  | 22 => exact transport (w:=(words d k)[22]!) (v:=0xd2800008#32) (x:=(instructions d k)[22]!) (y:=movZ 8 0x0) rfl rfl (by decide)
  | 23 => exact transport (w:=(words d k)[23]!) (v:=0xb40000c6#32) (x:=(instructions d k)[23]!) (y:=.cbz .W64 false (r 6) (24)) rfl rfl (by decide)
  | 24 => exact transport (w:=(words d k)[24]!) (v:=0xf94000a7#32) (x:=(instructions d k)[24]!) (y:=field 7 5 0) rfl rfl (by decide)
  | 25 => exact transport (w:=(words d k)[25]!) (v:=0x8b070108#32) (x:=(instructions d k)[25]!) (y:=.addSubShift .W64 .ADD (r 8) (r 8) (r 7) .LSL 0) rfl rfl (by decide)
  | 26 => exact transport (w:=(words d k)[26]!) (v:=0x8b0700a5#32) (x:=(instructions d k)[26]!) (y:=.addSubShift .W64 .ADD (r 5) (r 5) (r 7) .LSL 0) rfl rfl (by decide)
  | 27 => exact transport (w:=(words d k)[27]!) (v:=0xd10004c6#32) (x:=(instructions d k)[27]!) (y:=immOp .SUB 6 6 0x1) rfl rfl (by decide)
  | 28 => exact transport (w:=(words d k)[28]!) (v:=0x17fffffb#32) (x:=(instructions d k)[28]!) (y:=.b (-20)) rfl rfl (by decide)
  | 29 => exact transport (w:=(words d k)[29]!) (v:=0xf9400049#32) (x:=(instructions d k)[29]!) (y:=field 9 2 0) rfl rfl (by decide)
  | 30 => exact transport (w:=(words d k)[30]!) (v:=0xeb040129#32) (x:=(instructions d k)[30]!) (y:=regOp .SUBS (r 9) (r 9) (r 4)) rfl rfl (by decide)
  | 31 => exact transport (w:=(words d k)[31]!) (v:=0x54000503#32) (x:=(instructions d k)[31]!) (y:=.bCond .CC (160)) rfl rfl (by decide)
  | 32 => exact transport (w:=(words d k)[32]!) (v:=0xeb08013f#32) (x:=(instructions d k)[32]!) (y:=.addSubShift .W64 .SUBS .xzr (r 9) (r 8) .LSL 0) rfl rfl (by decide)
  | 33 => exact transport (w:=(words d k)[33]!) (v:=0x540004c3#32) (x:=(instructions d k)[33]!) (y:=.bCond .CC (152)) rfl rfl (by decide)
  | 34 => exact transport (w:=(words d k)[34]!) (v:=0xf9400065#32) (x:=(instructions d k)[34]!) (y:=field 5 3 0) rfl rfl (by decide)
  | 35 => exact transport (w:=(words d k)[35]!) (v:=0x8b050046#32) (x:=(instructions d k)[35]!) (y:=.addSubShift .W64 .ADD (r 6) (r 2) (r 5) .LSL 0) rfl rfl (by decide)
  | 36 => exact transport (w:=(words d k)[36]!) (v:=0xf90000c4#32) (x:=(instructions d k)[36]!) (y:=store 4 6 0) rfl rfl (by decide)
  | 37 => exact transport (w:=(words d k)[37]!) (v:=0xb4000448#32) (x:=(instructions d k)[37]!) (y:=.cbz .W64 false (r 8) (136)) rfl rfl (by decide)
  | 38 => exact transport (w:=(words d k)[38]!) (v:=0x8b050005#32) (x:=(instructions d k)[38]!) (y:=.addSubShift .W64 .ADD (r 5) (r 0) (r 5) .LSL 0) rfl rfl (by decide)
  | 39 => exact transport (w:=(words d k)[39]!) (v:=0xf94000aa#32) (x:=(instructions d k)[39]!) (y:=field 10 5 0) rfl rfl (by decide)
  | 40 => exact transport (w:=(words d k)[40]!) (v:=0x8b0a000a#32) (x:=(instructions d k)[40]!) (y:=.addSubShift .W64 .ADD (r 10) (r 0) (r 10) .LSL 0) rfl rfl (by decide)
  | 41 => exact transport (w:=(words d k)[41]!) (v:=0x8b04004b#32) (x:=(instructions d k)[41]!) (y:=.addSubShift .W64 .ADD (r 11) (r 2) (r 4) .LSL 0) rfl rfl (by decide)
  | 42 => exact transport (w:=(words d k)[42]!) (v:=0xaa0803ec#32) (x:=(instructions d k)[42]!) (y:=.logicalShift .W64 .ORR (r 12) .xzr (r 8) .LSL 0) rfl rfl (by decide)
  | 43 => exact transport (w:=(words d k)[43]!) (v:=0xf101019f#32) (x:=(instructions d k)[43]!) (y:=.addSubImm .W64 .SUBS .xzr (r 12) 0x40 false) rfl rfl (by decide)
  | 44 => exact transport (w:=(words d k)[44]!) (v:=0x54000143#32) (x:=(instructions d k)[44]!) (y:=.bCond .CC (40)) rfl rfl (by decide)
  | 45 => exact transport (w:=(words d k)[45]!) (v:=0xad400540#32) (x:=(instructions d k)[45]!) (y:=.ldpSimd .Q128 0 1 (.Offset (r 10) 0)) rfl rfl (by decide)
  | 46 => exact transport (w:=(words d k)[46]!) (v:=0xad410d42#32) (x:=(instructions d k)[46]!) (y:=.ldpSimd .Q128 2 3 (.Offset (r 10) 32)) rfl rfl (by decide)
  | 47 => exact transport (w:=(words d k)[47]!) (v:=0x9101014a#32) (x:=(instructions d k)[47]!) (y:=immOp .ADD 10 10 0x40) rfl rfl (by decide)
  | 48 => exact transport (w:=(words d k)[48]!) (v:=0xad000560#32) (x:=(instructions d k)[48]!) (y:=.stpSimd .Q128 0 1 (.Offset (r 11) 0)) rfl rfl (by decide)
  | 49 => exact transport (w:=(words d k)[49]!) (v:=0xad010d62#32) (x:=(instructions d k)[49]!) (y:=.stpSimd .Q128 2 3 (.Offset (r 11) 32)) rfl rfl (by decide)
  | 50 => exact transport (w:=(words d k)[50]!) (v:=0x9101016b#32) (x:=(instructions d k)[50]!) (y:=immOp .ADD 11 11 0x40) rfl rfl (by decide)
  | 51 => exact transport (w:=(words d k)[51]!) (v:=0xd101018c#32) (x:=(instructions d k)[51]!) (y:=immOp .SUB 12 12 0x40) rfl rfl (by decide)
  | 52 => exact transport (w:=(words d k)[52]!) (v:=0xf101019f#32) (x:=(instructions d k)[52]!) (y:=.addSubImm .W64 .SUBS .xzr (r 12) 0x40 false) rfl rfl (by decide)
  | 53 => exact transport (w:=(words d k)[53]!) (v:=0x54ffff02#32) (x:=(instructions d k)[53]!) (y:=.bCond .CS (-32)) rfl rfl (by decide)
  | 54 => exact transport (w:=(words d k)[54]!) (v:=0xf100219f#32) (x:=(instructions d k)[54]!) (y:=.addSubImm .W64 .SUBS .xzr (r 12) 0x8 false) rfl rfl (by decide)
  | 55 => exact transport (w:=(words d k)[55]!) (v:=0x54000103#32) (x:=(instructions d k)[55]!) (y:=.bCond .CC (32)) rfl rfl (by decide)
  | 56 => exact transport (w:=(words d k)[56]!) (v:=0xf940014d#32) (x:=(instructions d k)[56]!) (y:=field 13 10 0) rfl rfl (by decide)
  | 57 => exact transport (w:=(words d k)[57]!) (v:=0xf900016d#32) (x:=(instructions d k)[57]!) (y:=store 13 11 0) rfl rfl (by decide)
  | 58 => exact transport (w:=(words d k)[58]!) (v:=0x9100214a#32) (x:=(instructions d k)[58]!) (y:=immOp .ADD 10 10 0x8) rfl rfl (by decide)
  | 59 => exact transport (w:=(words d k)[59]!) (v:=0x9100216b#32) (x:=(instructions d k)[59]!) (y:=immOp .ADD 11 11 0x8) rfl rfl (by decide)
  | 60 => exact transport (w:=(words d k)[60]!) (v:=0xd100218c#32) (x:=(instructions d k)[60]!) (y:=immOp .SUB 12 12 0x8) rfl rfl (by decide)
  | 61 => exact transport (w:=(words d k)[61]!) (v:=0xf100219f#32) (x:=(instructions d k)[61]!) (y:=.addSubImm .W64 .SUBS .xzr (r 12) 0x8 false) rfl rfl (by decide)
  | 62 => exact transport (w:=(words d k)[62]!) (v:=0x54ffff42#32) (x:=(instructions d k)[62]!) (y:=.bCond .CS (-24)) rfl rfl (by decide)
  | 63 => exact transport (w:=(words d k)[63]!) (v:=0xb40000ec#32) (x:=(instructions d k)[63]!) (y:=.cbz .W64 false (r 12) (28)) rfl rfl (by decide)
  | 64 => exact transport (w:=(words d k)[64]!) (v:=0x3940014d#32) (x:=(instructions d k)[64]!) (y:=.ldr .W32 .B8 false (r 13) (.Offset (r 10) 0)) rfl rfl (by decide)
  | 65 => exact transport (w:=(words d k)[65]!) (v:=0x3900016d#32) (x:=(instructions d k)[65]!) (y:=.str .B8 (r 13) (.Offset (r 11) 0)) rfl rfl (by decide)
  | 66 => exact transport (w:=(words d k)[66]!) (v:=0x9100054a#32) (x:=(instructions d k)[66]!) (y:=immOp .ADD 10 10 0x1) rfl rfl (by decide)
  | 67 => exact transport (w:=(words d k)[67]!) (v:=0x9100056b#32) (x:=(instructions d k)[67]!) (y:=immOp .ADD 11 11 0x1) rfl rfl (by decide)
  | 68 => exact transport (w:=(words d k)[68]!) (v:=0xd100058c#32) (x:=(instructions d k)[68]!) (y:=immOp .SUB 12 12 0x1) rfl rfl (by decide)
  | 69 => exact transport (w:=(words d k)[69]!) (v:=0xb5ffff6c#32) (x:=(instructions d k)[69]!) (y:=.cbz .W64 true (r 12) (-20)) rfl rfl (by decide)
  | 70 => exact transport (w:=(words d k)[70]!) (v:=0xb4fff8c8#32) (x:=(instructions d k)[70]!) (y:=.cbz .W64 false (r 8) (-232)) rfl rfl (by decide)
  | 71 => exact transport (w:=(words d k)[71]!) (v:=0xf9400865#32) (x:=(instructions d k)[71]!) (y:=field 5 3 16) rfl rfl (by decide)
  | 72 => exact transport (w:=(words d k)[72]!) (v:=0x8b050025#32) (x:=(instructions d k)[72]!) (y:=.addSubShift .W64 .ADD (r 5) (r 1) (r 5) .LSL 0) rfl rfl (by decide)
  | 73 => exact transport (w:=(words d k)[73]!) (v:=0xf94000a6#32) (x:=(instructions d k)[73]!) (y:=field 6 5 0) rfl rfl (by decide)
  | 74 => exact transport (w:=(words d k)[74]!) (v:=0xf9401467#32) (x:=(instructions d k)[74]!) (y:=field 7 3 40) rfl rfl (by decide)
  | 75 => exact transport (w:=(words d k)[75]!) (v:=0xeb0600ff#32) (x:=(instructions d k)[75]!) (y:=.addSubShift .W64 .SUBS .xzr (r 7) (r 6) .LSL 0) rfl rfl (by decide)
  | 76 => exact transport (w:=(words d k)[76]!) (v:=0x540002e3#32) (x:=(instructions d k)[76]!) (y:=.bCond .CC (92)) rfl rfl (by decide)
  | 77 => exact transport (w:=(words d k)[77]!) (v:=0xf9400c67#32) (x:=(instructions d k)[77]!) (y:=field 7 3 24) rfl rfl (by decide)
  | 78 => exact transport (w:=(words d k)[78]!) (v:=0x9b077cc6#32) (x:=(instructions d k)[78]!) (y:=.dataProc3 .W64 .MADD (r 6) (r 6) (r 7) .xzr) rfl rfl (by decide)
  | 79 => exact transport (w:=(words d k)[79]!) (v:=0xab060108#32) (x:=(instructions d k)[79]!) (y:=.addSubShift .W64 .ADDS (r 8) (r 8) (r 6) .LSL 0) rfl rfl (by decide)
  | 80 => exact transport (w:=(words d k)[80]!) (v:=0x54000262#32) (x:=(instructions d k)[80]!) (y:=.bCond .CS (76)) rfl rfl (by decide)
  | 81 => exact transport (w:=(words d k)[81]!) (v:=0xf9401065#32) (x:=(instructions d k)[81]!) (y:=field 5 3 32) rfl rfl (by decide)
  | 82 => exact transport (w:=(words d k)[82]!) (v:=0xeb05011f#32) (x:=(instructions d k)[82]!) (y:=.addSubShift .W64 .SUBS .xzr (r 8) (r 5) .LSL 0) rfl rfl (by decide)
  | 83 => exact transport (w:=(words d k)[83]!) (v:=0x9a8830a8#32) (x:=(instructions d k)[83]!) (y:=.condSelect .W64 .CSEL (r 8) (r 5) (r 8) .CC) rfl rfl (by decide)
  | 84 => exact transport (w:=(words d k)[84]!) (v:=0xb1001d08#32) (x:=(instructions d k)[84]!) (y:=.addSubImm .W64 .ADDS (r 8) (r 8) 0x7 false) rfl rfl (by decide)
  | 85 => exact transport (w:=(words d k)[85]!) (v:=0x540001c2#32) (x:=(instructions d k)[85]!) (y:=.bCond .CS (56)) rfl rfl (by decide)
  | 86 => exact transport (w:=(words d k)[86]!) (v:=0xd343fd08#32) (x:=(instructions d k)[86]!) (y:=.bitfield .W64 .UBFM (r 8) (r 8) 3 63) rfl rfl (by decide)
  | 87 => exact transport (w:=(words d k)[87]!) (v:=0xd37df108#32) (x:=(instructions d k)[87]!) (y:=.bitfield .W64 .UBFM (r 8) (r 8) 61 60) rfl rfl (by decide)
  | 88 => exact transport (w:=(words d k)[88]!) (v:=0xab080084#32) (x:=(instructions d k)[88]!) (y:=.addSubShift .W64 .ADDS (r 4) (r 4) (r 8) .LSL 0) rfl rfl (by decide)
  | 89 => exact transport (w:=(words d k)[89]!) (v:=0x54000142#32) (x:=(instructions d k)[89]!) (y:=.bCond .CS (40)) rfl rfl (by decide)
  | 90 => exact transport (w:=(words d k)[90]!) (v:=0x9100c063#32) (x:=(instructions d k)[90]!) (y:=immOp .ADD 3 3 0x30) rfl rfl (by decide)
  | 91 => exact transport (w:=(words d k)[91]!) (v:=0x17ffffb1#32) (x:=(instructions d k)[91]!) (y:=.b (-316)) rfl rfl (by decide)
  | 92 => exact transport (w:=(words d k)[92]!) (v:=0xf9400049#32) (x:=(instructions d k)[92]!) (y:=field 9 2 0) rfl rfl (by decide)
  | 93 => exact transport (w:=(words d k)[93]!) (v:=0xeb04013f#32) (x:=(instructions d k)[93]!) (y:=.addSubShift .W64 .SUBS .xzr (r 9) (r 4) .LSL 0) rfl rfl (by decide)
  | 94 => exact transport (w:=(words d k)[94]!) (v:=0x54000063#32) (x:=(instructions d k)[94]!) (y:=.bCond .CC (12)) rfl rfl (by decide)
  | 95 => exact transport (w:=(words d k)[95]!) (v:=0xd2800000#32) (x:=(instructions d k)[95]!) (y:=movZ 0 0x0) rfl rfl (by decide)
  | 96 => exact transport (w:=(words d k)[96]!) (v:=0xd65f03c0#32) (x:=(instructions d k)[96]!) (y:=retInst) rfl rfl (by decide)
  | 97 => exact transport (w:=(words d k)[97]!) (v:=0xd2800020#32) (x:=(instructions d k)[97]!) (y:=movZ 0 0x1) rfl rfl (by decide)
  | 98 => exact transport (w:=(words d k)[98]!) (v:=0xd65f03c0#32) (x:=(instructions d k)[98]!) (y:=retInst) rfl rfl (by decide)
  | 99 => exact transport (w:=(words d k)[99]!) (v:=0xd2800080#32) (x:=(instructions d k)[99]!) (y:=movZ 0 0x4) rfl rfl (by decide)
  | 100 => exact transport (w:=(words d k)[100]!) (v:=0xd65f03c0#32) (x:=(instructions d k)[100]!) (y:=retInst) rfl rfl (by decide)
  | _ + 101 => omega

abbrev delta (e : Env) (a : Args) := distance e.base (addr a.table)
abbrev offset (a : Args) := (addr a.table).truncate 12
abbrev ops (e : Env) (a : Args) := instructions (delta e a) (offset a)

def program (e : Env) (a : Args) : Program := .ofWords e.base (words (delta e a) (offset a)).toList

structure Image (e : Env) (a : Args) : Prop where
  offset : e.entryOffset = 0
  size : e.textBytes = 404
  prog : e.prog = program e a
  reach : ((delta e a).signExtend 64 <<< 12) = page (addr a.table) - page e.base
  mkEvent : e.mkEvent = event

def admitted (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Prop :=
  Image e a ∧ Admissible (argsList a) 0 (contract.readable m a) (contract.writable m a) e m

/-- Preserve the full 128 bits of v8 through v15 and the status register. -/
def VectorFrame (s b : State) : Prop :=
  s.fpsr = b.fpsr ∧ ∀ j : BitVec 5, 8 ≤ j.toNat → j.toNat ≤ 15 →
    s.readVReg128 j = b.readVReg128 j

theorem VectorFrame.refl (s : State) : VectorFrame s s := ⟨rfl,fun _ _ _ => rfl⟩

theorem VectorFrame.pair {s b : State} (h : VectorFrame s b)
    (i k : BitVec 5) (hi : i.toNat < 8) (hk : k.toNat < 8) (x y : BitVec 128) :
    VectorFrame (((s.writeVReg128 i x).writeVReg128 k y).advancePC) b := by
  refine ⟨h.1,fun j lo up => ?_⟩
  have ni : j ≠ i := by intro eq;subst j;omega
  have nk : j ≠ k := by intro eq;subst j;omega
  change ((s.writeVReg128 i x).writeVReg128 k y).readVReg128 j = _
  simpa only [State.readVReg128,State.writeVReg128,VRegFile.read,VRegFile.write,
    ni,nk,ite_false,Ne.symm ni,Ne.symm nk] using h.2 j lo up

def machine : Lantern.Contract.Machine Args where
  Env := Env
  Final := State
  admissible := admitted
  stack := stack
  exec := Exec
  returned e s := Returned e s ∧ VectorFrame s e.state
  samePublic := SamePublic

theorem fetch {e : Env} {a : Args} (hm : Image e a) {s : State}
    (hload : e.prog.CodeLoaded s.mem) (i : Fin 101)
    (hpc : s.pc = e.base + addr (4 * i.val)) :
    e.prog.fetchMem s.mem s.pc = some (ops e a)[i.val]! := by
  rw [hm.prog] at hload ⊢
  rw [hpc, program, fetch_word_at _ _ _ hload ⟨i.val,i.isLt⟩]
  have h := decodeWords (delta e a) (offset a) i
  rw [getElem!_pos _ i.val i.isLt] at h
  exact h

end Lantern.ARM64.BeaconStateCopy
