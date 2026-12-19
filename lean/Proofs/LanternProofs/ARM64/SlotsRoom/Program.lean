import LanternProofs.ARM64.lantern_seen_size.TailOps
import LanternProofs.SlotsRoom.Math
import LanternModels.ARM64.lantern_slots_roomImage
import LanternProofs.ARM64.lantern_app_store_slot.Loop

namespace Lantern.ARM64.SlotsRoom

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.SlotsRoom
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
    0xf9400049,
    0xf940006a,
    0xeb0a013f,
    0x54000883,
    0xf9400021,
    0xf9401802,
    0xf94000a3,
    0x9ac32426,
    0x9ac32447,
    0xeb0700c6,
    0x9a9f20c6,
    0xf94004a3,
    0x9ac32421,
    0x9ac32442,
    0xeb020021,
    0x9a9f2021,
    0x910040a5,
    0xf94000a7,
    0xb40002a7,
    0xf94010aa,
    0xeb01015f,
    0x54000643,
    0xf94004a8,
    0x8b080008,
    0xf9400108,
    0x8b070007,
    0xf94000ea,
    0xcb0a0108,
    0xf94004ea,
    0xf94008ab,
    0x9b0b7d4a,
    0xcb0a0108,
    0xf9400cab,
    0x9b017d6b,
    0xeb0b011f,
    0x54000483,
    0xaa0603e1,
    0x9100a0a5,
    0x17ffffeb,
    0xf94004a7,
    0x8b070007,
    0xf94000e7,
    0xf94008a8,
    0x9b067d08,
    0x8b070108,
    0xf9400ca7,
    0x9b077d08,
    0xf94010a7,
    0x8b070108,
    0xeb08013f,
    0x540002a3,
    0xb4000226,
    0xf94014a7,
    0xb40001e7,
    0x8b070007,
    0xf94000e8,
    0xf94008e1,
    0xf9400ce2,
    0xcb080029,
    0x8b010001,
    0xb4000102,
    0xf9400027,
    0xeb07013f,
    0x54000103,
    0xcb070129,
    0x8b070021,
    0xd1000442,
    0x17fffff9,
    0xf9000086,
    0xd2800000,
    0xd65f03c0,
    0xd2800020,
    0xd65f03c0]

theorem template (d : BitVec 21) (k : BitVec 12) : words d k =
  (lantern_slots_room.words0.set! 0 (highWord d)).set! 1 (lowWord k) := by rfl

def instructions (d : BitVec 21) (k : BitVec 12) : Array Instr :=
  #[.adr true (r 5) ((d.signExtend 64) <<< 12),
    .addSubImm .W64 .ADD (r 5) (r 5) k false,
    field 9 2 0,
    field 10 3 0,
    .addSubShift .W64 .SUBS .xzr (r 9) (r 10) .LSL 0,
    .bCond .CC (272),
    field 1 1 0,
    field 2 0 48,
    field 3 5 0,
    .dataProc2 .W64 .LSRV (r 6) (r 1) (r 3),
    .dataProc2 .W64 .LSRV (r 7) (r 2) (r 3),
    .addSubShift .W64 .SUBS (r 6) (r 6) (r 7) .LSL 0,
    .condSelect .W64 .CSEL (r 6) (r 6) .xzr .CS,
    field 3 5 8,
    .dataProc2 .W64 .LSRV (r 1) (r 1) (r 3),
    .dataProc2 .W64 .LSRV (r 2) (r 2) (r 3),
    .addSubShift .W64 .SUBS (r 1) (r 1) (r 2) .LSL 0,
    .condSelect .W64 .CSEL (r 1) (r 1) .xzr .CS,
    immOp .ADD 5 5 0x10,
    field 7 5 0,
    .cbz .W64 false (r 7) (84),
    field 10 5 32,
    .addSubShift .W64 .SUBS .xzr (r 10) (r 1) .LSL 0,
    .bCond .CC (200),
    field 8 5 8,
    .addSubShift .W64 .ADD (r 8) (r 0) (r 8) .LSL 0,
    field 8 8 0,
    .addSubShift .W64 .ADD (r 7) (r 0) (r 7) .LSL 0,
    field 10 7 0,
    .addSubShift .W64 .SUB (r 8) (r 8) (r 10) .LSL 0,
    field 10 7 8,
    field 11 5 16,
    .dataProc3 .W64 .MADD (r 10) (r 10) (r 11) .xzr,
    .addSubShift .W64 .SUB (r 8) (r 8) (r 10) .LSL 0,
    field 11 5 24,
    .dataProc3 .W64 .MADD (r 11) (r 11) (r 1) .xzr,
    .addSubShift .W64 .SUBS .xzr (r 8) (r 11) .LSL 0,
    .bCond .CC (144),
    .logicalShift .W64 .ORR (r 1) .xzr (r 6) .LSL 0,
    immOp .ADD 5 5 0x28,
    .b (-84),
    field 7 5 8,
    .addSubShift .W64 .ADD (r 7) (r 0) (r 7) .LSL 0,
    field 7 7 0,
    field 8 5 16,
    .dataProc3 .W64 .MADD (r 8) (r 8) (r 6) .xzr,
    .addSubShift .W64 .ADD (r 8) (r 8) (r 7) .LSL 0,
    field 7 5 24,
    .dataProc3 .W64 .MADD (r 8) (r 8) (r 7) .xzr,
    field 7 5 32,
    .addSubShift .W64 .ADD (r 8) (r 8) (r 7) .LSL 0,
    .addSubShift .W64 .SUBS .xzr (r 9) (r 8) .LSL 0,
    .bCond .CC (84),
    .cbz .W64 false (r 6) (68),
    field 7 5 40,
    .cbz .W64 false (r 7) (60),
    .addSubShift .W64 .ADD (r 7) (r 0) (r 7) .LSL 0,
    field 8 7 0,
    field 1 7 16,
    field 2 7 24,
    .addSubShift .W64 .SUB (r 9) (r 1) (r 8) .LSL 0,
    .addSubShift .W64 .ADD (r 1) (r 0) (r 1) .LSL 0,
    .cbz .W64 false (r 2) (32),
    field 7 1 0,
    .addSubShift .W64 .SUBS .xzr (r 9) (r 7) .LSL 0,
    .bCond .CC (32),
    .addSubShift .W64 .SUB (r 9) (r 9) (r 7) .LSL 0,
    .addSubShift .W64 .ADD (r 1) (r 1) (r 7) .LSL 0,
    immOp .SUB 2 2 0x1,
    .b (-28),
    store 6 4 0,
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
theorem decodeWords (d : BitVec 21) (k : BitVec 12) (i : Fin 75) :
    decode (words d k)[i.val]! = some (instructions d k)[i.val]! := by
  obtain ⟨i,h⟩ := i
  match i with
  | 0 => exact decodehighWord d
  | 1 => exact decodelowWord k
  | 2 => exact transport (w:=(words d k)[2]!) (v:=0xf9400049#32) (x:=(instructions d k)[2]!) (y:=field 9 2 0) rfl rfl (by decide)
  | 3 => exact transport (w:=(words d k)[3]!) (v:=0xf940006a#32) (x:=(instructions d k)[3]!) (y:=field 10 3 0) rfl rfl (by decide)
  | 4 => exact transport (w:=(words d k)[4]!) (v:=0xeb0a013f#32) (x:=(instructions d k)[4]!) (y:=.addSubShift .W64 .SUBS .xzr (r 9) (r 10) .LSL 0) rfl rfl (by decide)
  | 5 => exact transport (w:=(words d k)[5]!) (v:=0x54000883#32) (x:=(instructions d k)[5]!) (y:=.bCond .CC (272)) rfl rfl (by decide)
  | 6 => exact transport (w:=(words d k)[6]!) (v:=0xf9400021#32) (x:=(instructions d k)[6]!) (y:=field 1 1 0) rfl rfl (by decide)
  | 7 => exact transport (w:=(words d k)[7]!) (v:=0xf9401802#32) (x:=(instructions d k)[7]!) (y:=field 2 0 48) rfl rfl (by decide)
  | 8 => exact transport (w:=(words d k)[8]!) (v:=0xf94000a3#32) (x:=(instructions d k)[8]!) (y:=field 3 5 0) rfl rfl (by decide)
  | 9 => exact transport (w:=(words d k)[9]!) (v:=0x9ac32426#32) (x:=(instructions d k)[9]!) (y:=.dataProc2 .W64 .LSRV (r 6) (r 1) (r 3)) rfl rfl (by decide)
  | 10 => exact transport (w:=(words d k)[10]!) (v:=0x9ac32447#32) (x:=(instructions d k)[10]!) (y:=.dataProc2 .W64 .LSRV (r 7) (r 2) (r 3)) rfl rfl (by decide)
  | 11 => exact transport (w:=(words d k)[11]!) (v:=0xeb0700c6#32) (x:=(instructions d k)[11]!) (y:=.addSubShift .W64 .SUBS (r 6) (r 6) (r 7) .LSL 0) rfl rfl (by decide)
  | 12 => exact transport (w:=(words d k)[12]!) (v:=0x9a9f20c6#32) (x:=(instructions d k)[12]!) (y:=.condSelect .W64 .CSEL (r 6) (r 6) .xzr .CS) rfl rfl (by decide)
  | 13 => exact transport (w:=(words d k)[13]!) (v:=0xf94004a3#32) (x:=(instructions d k)[13]!) (y:=field 3 5 8) rfl rfl (by decide)
  | 14 => exact transport (w:=(words d k)[14]!) (v:=0x9ac32421#32) (x:=(instructions d k)[14]!) (y:=.dataProc2 .W64 .LSRV (r 1) (r 1) (r 3)) rfl rfl (by decide)
  | 15 => exact transport (w:=(words d k)[15]!) (v:=0x9ac32442#32) (x:=(instructions d k)[15]!) (y:=.dataProc2 .W64 .LSRV (r 2) (r 2) (r 3)) rfl rfl (by decide)
  | 16 => exact transport (w:=(words d k)[16]!) (v:=0xeb020021#32) (x:=(instructions d k)[16]!) (y:=.addSubShift .W64 .SUBS (r 1) (r 1) (r 2) .LSL 0) rfl rfl (by decide)
  | 17 => exact transport (w:=(words d k)[17]!) (v:=0x9a9f2021#32) (x:=(instructions d k)[17]!) (y:=.condSelect .W64 .CSEL (r 1) (r 1) .xzr .CS) rfl rfl (by decide)
  | 18 => exact transport (w:=(words d k)[18]!) (v:=0x910040a5#32) (x:=(instructions d k)[18]!) (y:=immOp .ADD 5 5 0x10) rfl rfl (by decide)
  | 19 => exact transport (w:=(words d k)[19]!) (v:=0xf94000a7#32) (x:=(instructions d k)[19]!) (y:=field 7 5 0) rfl rfl (by decide)
  | 20 => exact transport (w:=(words d k)[20]!) (v:=0xb40002a7#32) (x:=(instructions d k)[20]!) (y:=.cbz .W64 false (r 7) (84)) rfl rfl (by decide)
  | 21 => exact transport (w:=(words d k)[21]!) (v:=0xf94010aa#32) (x:=(instructions d k)[21]!) (y:=field 10 5 32) rfl rfl (by decide)
  | 22 => exact transport (w:=(words d k)[22]!) (v:=0xeb01015f#32) (x:=(instructions d k)[22]!) (y:=.addSubShift .W64 .SUBS .xzr (r 10) (r 1) .LSL 0) rfl rfl (by decide)
  | 23 => exact transport (w:=(words d k)[23]!) (v:=0x54000643#32) (x:=(instructions d k)[23]!) (y:=.bCond .CC (200)) rfl rfl (by decide)
  | 24 => exact transport (w:=(words d k)[24]!) (v:=0xf94004a8#32) (x:=(instructions d k)[24]!) (y:=field 8 5 8) rfl rfl (by decide)
  | 25 => exact transport (w:=(words d k)[25]!) (v:=0x8b080008#32) (x:=(instructions d k)[25]!) (y:=.addSubShift .W64 .ADD (r 8) (r 0) (r 8) .LSL 0) rfl rfl (by decide)
  | 26 => exact transport (w:=(words d k)[26]!) (v:=0xf9400108#32) (x:=(instructions d k)[26]!) (y:=field 8 8 0) rfl rfl (by decide)
  | 27 => exact transport (w:=(words d k)[27]!) (v:=0x8b070007#32) (x:=(instructions d k)[27]!) (y:=.addSubShift .W64 .ADD (r 7) (r 0) (r 7) .LSL 0) rfl rfl (by decide)
  | 28 => exact transport (w:=(words d k)[28]!) (v:=0xf94000ea#32) (x:=(instructions d k)[28]!) (y:=field 10 7 0) rfl rfl (by decide)
  | 29 => exact transport (w:=(words d k)[29]!) (v:=0xcb0a0108#32) (x:=(instructions d k)[29]!) (y:=.addSubShift .W64 .SUB (r 8) (r 8) (r 10) .LSL 0) rfl rfl (by decide)
  | 30 => exact transport (w:=(words d k)[30]!) (v:=0xf94004ea#32) (x:=(instructions d k)[30]!) (y:=field 10 7 8) rfl rfl (by decide)
  | 31 => exact transport (w:=(words d k)[31]!) (v:=0xf94008ab#32) (x:=(instructions d k)[31]!) (y:=field 11 5 16) rfl rfl (by decide)
  | 32 => exact transport (w:=(words d k)[32]!) (v:=0x9b0b7d4a#32) (x:=(instructions d k)[32]!) (y:=.dataProc3 .W64 .MADD (r 10) (r 10) (r 11) .xzr) rfl rfl (by decide)
  | 33 => exact transport (w:=(words d k)[33]!) (v:=0xcb0a0108#32) (x:=(instructions d k)[33]!) (y:=.addSubShift .W64 .SUB (r 8) (r 8) (r 10) .LSL 0) rfl rfl (by decide)
  | 34 => exact transport (w:=(words d k)[34]!) (v:=0xf9400cab#32) (x:=(instructions d k)[34]!) (y:=field 11 5 24) rfl rfl (by decide)
  | 35 => exact transport (w:=(words d k)[35]!) (v:=0x9b017d6b#32) (x:=(instructions d k)[35]!) (y:=.dataProc3 .W64 .MADD (r 11) (r 11) (r 1) .xzr) rfl rfl (by decide)
  | 36 => exact transport (w:=(words d k)[36]!) (v:=0xeb0b011f#32) (x:=(instructions d k)[36]!) (y:=.addSubShift .W64 .SUBS .xzr (r 8) (r 11) .LSL 0) rfl rfl (by decide)
  | 37 => exact transport (w:=(words d k)[37]!) (v:=0x54000483#32) (x:=(instructions d k)[37]!) (y:=.bCond .CC (144)) rfl rfl (by decide)
  | 38 => exact transport (w:=(words d k)[38]!) (v:=0xaa0603e1#32) (x:=(instructions d k)[38]!) (y:=.logicalShift .W64 .ORR (r 1) .xzr (r 6) .LSL 0) rfl rfl (by decide)
  | 39 => exact transport (w:=(words d k)[39]!) (v:=0x9100a0a5#32) (x:=(instructions d k)[39]!) (y:=immOp .ADD 5 5 0x28) rfl rfl (by decide)
  | 40 => exact transport (w:=(words d k)[40]!) (v:=0x17ffffeb#32) (x:=(instructions d k)[40]!) (y:=.b (-84)) rfl rfl (by decide)
  | 41 => exact transport (w:=(words d k)[41]!) (v:=0xf94004a7#32) (x:=(instructions d k)[41]!) (y:=field 7 5 8) rfl rfl (by decide)
  | 42 => exact transport (w:=(words d k)[42]!) (v:=0x8b070007#32) (x:=(instructions d k)[42]!) (y:=.addSubShift .W64 .ADD (r 7) (r 0) (r 7) .LSL 0) rfl rfl (by decide)
  | 43 => exact transport (w:=(words d k)[43]!) (v:=0xf94000e7#32) (x:=(instructions d k)[43]!) (y:=field 7 7 0) rfl rfl (by decide)
  | 44 => exact transport (w:=(words d k)[44]!) (v:=0xf94008a8#32) (x:=(instructions d k)[44]!) (y:=field 8 5 16) rfl rfl (by decide)
  | 45 => exact transport (w:=(words d k)[45]!) (v:=0x9b067d08#32) (x:=(instructions d k)[45]!) (y:=.dataProc3 .W64 .MADD (r 8) (r 8) (r 6) .xzr) rfl rfl (by decide)
  | 46 => exact transport (w:=(words d k)[46]!) (v:=0x8b070108#32) (x:=(instructions d k)[46]!) (y:=.addSubShift .W64 .ADD (r 8) (r 8) (r 7) .LSL 0) rfl rfl (by decide)
  | 47 => exact transport (w:=(words d k)[47]!) (v:=0xf9400ca7#32) (x:=(instructions d k)[47]!) (y:=field 7 5 24) rfl rfl (by decide)
  | 48 => exact transport (w:=(words d k)[48]!) (v:=0x9b077d08#32) (x:=(instructions d k)[48]!) (y:=.dataProc3 .W64 .MADD (r 8) (r 8) (r 7) .xzr) rfl rfl (by decide)
  | 49 => exact transport (w:=(words d k)[49]!) (v:=0xf94010a7#32) (x:=(instructions d k)[49]!) (y:=field 7 5 32) rfl rfl (by decide)
  | 50 => exact transport (w:=(words d k)[50]!) (v:=0x8b070108#32) (x:=(instructions d k)[50]!) (y:=.addSubShift .W64 .ADD (r 8) (r 8) (r 7) .LSL 0) rfl rfl (by decide)
  | 51 => exact transport (w:=(words d k)[51]!) (v:=0xeb08013f#32) (x:=(instructions d k)[51]!) (y:=.addSubShift .W64 .SUBS .xzr (r 9) (r 8) .LSL 0) rfl rfl (by decide)
  | 52 => exact transport (w:=(words d k)[52]!) (v:=0x540002a3#32) (x:=(instructions d k)[52]!) (y:=.bCond .CC (84)) rfl rfl (by decide)
  | 53 => exact transport (w:=(words d k)[53]!) (v:=0xb4000226#32) (x:=(instructions d k)[53]!) (y:=.cbz .W64 false (r 6) (68)) rfl rfl (by decide)
  | 54 => exact transport (w:=(words d k)[54]!) (v:=0xf94014a7#32) (x:=(instructions d k)[54]!) (y:=field 7 5 40) rfl rfl (by decide)
  | 55 => exact transport (w:=(words d k)[55]!) (v:=0xb40001e7#32) (x:=(instructions d k)[55]!) (y:=.cbz .W64 false (r 7) (60)) rfl rfl (by decide)
  | 56 => exact transport (w:=(words d k)[56]!) (v:=0x8b070007#32) (x:=(instructions d k)[56]!) (y:=.addSubShift .W64 .ADD (r 7) (r 0) (r 7) .LSL 0) rfl rfl (by decide)
  | 57 => exact transport (w:=(words d k)[57]!) (v:=0xf94000e8#32) (x:=(instructions d k)[57]!) (y:=field 8 7 0) rfl rfl (by decide)
  | 58 => exact transport (w:=(words d k)[58]!) (v:=0xf94008e1#32) (x:=(instructions d k)[58]!) (y:=field 1 7 16) rfl rfl (by decide)
  | 59 => exact transport (w:=(words d k)[59]!) (v:=0xf9400ce2#32) (x:=(instructions d k)[59]!) (y:=field 2 7 24) rfl rfl (by decide)
  | 60 => exact transport (w:=(words d k)[60]!) (v:=0xcb080029#32) (x:=(instructions d k)[60]!) (y:=.addSubShift .W64 .SUB (r 9) (r 1) (r 8) .LSL 0) rfl rfl (by decide)
  | 61 => exact transport (w:=(words d k)[61]!) (v:=0x8b010001#32) (x:=(instructions d k)[61]!) (y:=.addSubShift .W64 .ADD (r 1) (r 0) (r 1) .LSL 0) rfl rfl (by decide)
  | 62 => exact transport (w:=(words d k)[62]!) (v:=0xb4000102#32) (x:=(instructions d k)[62]!) (y:=.cbz .W64 false (r 2) (32)) rfl rfl (by decide)
  | 63 => exact transport (w:=(words d k)[63]!) (v:=0xf9400027#32) (x:=(instructions d k)[63]!) (y:=field 7 1 0) rfl rfl (by decide)
  | 64 => exact transport (w:=(words d k)[64]!) (v:=0xeb07013f#32) (x:=(instructions d k)[64]!) (y:=.addSubShift .W64 .SUBS .xzr (r 9) (r 7) .LSL 0) rfl rfl (by decide)
  | 65 => exact transport (w:=(words d k)[65]!) (v:=0x54000103#32) (x:=(instructions d k)[65]!) (y:=.bCond .CC (32)) rfl rfl (by decide)
  | 66 => exact transport (w:=(words d k)[66]!) (v:=0xcb070129#32) (x:=(instructions d k)[66]!) (y:=.addSubShift .W64 .SUB (r 9) (r 9) (r 7) .LSL 0) rfl rfl (by decide)
  | 67 => exact transport (w:=(words d k)[67]!) (v:=0x8b070021#32) (x:=(instructions d k)[67]!) (y:=.addSubShift .W64 .ADD (r 1) (r 1) (r 7) .LSL 0) rfl rfl (by decide)
  | 68 => exact transport (w:=(words d k)[68]!) (v:=0xd1000442#32) (x:=(instructions d k)[68]!) (y:=immOp .SUB 2 2 0x1) rfl rfl (by decide)
  | 69 => exact transport (w:=(words d k)[69]!) (v:=0x17fffff9#32) (x:=(instructions d k)[69]!) (y:=.b (-28)) rfl rfl (by decide)
  | 70 => exact transport (w:=(words d k)[70]!) (v:=0xf9000086#32) (x:=(instructions d k)[70]!) (y:=store 6 4 0) rfl rfl (by decide)
  | 71 => exact transport (w:=(words d k)[71]!) (v:=0xd2800000#32) (x:=(instructions d k)[71]!) (y:=movZ 0 0x0) rfl rfl (by decide)
  | 72 => exact transport (w:=(words d k)[72]!) (v:=0xd65f03c0#32) (x:=(instructions d k)[72]!) (y:=retInst) rfl rfl (by decide)
  | 73 => exact transport (w:=(words d k)[73]!) (v:=0xd2800020#32) (x:=(instructions d k)[73]!) (y:=movZ 0 0x1) rfl rfl (by decide)
  | 74 => exact transport (w:=(words d k)[74]!) (v:=0xd65f03c0#32) (x:=(instructions d k)[74]!) (y:=retInst) rfl rfl (by decide)
  | _ + 75 => omega

abbrev delta (e : Env) (a : Args) := distance e.base (addr a.table)
abbrev offset (a : Args) := (addr a.table).truncate 12
abbrev ops (e : Env) (a : Args) := instructions (delta e a) (offset a)

def program (e : Env) (a : Args) : Program := .ofWords e.base (words (delta e a) (offset a)).toList

structure Image (e : Env) (a : Args) : Prop where
  offset : e.entryOffset = 0
  size : e.textBytes = 300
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
    (hload : e.prog.CodeLoaded s.mem) (i : Fin 75)
    (hpc : s.pc = e.base + addr (4 * i.val)) :
    e.prog.fetchMem s.mem s.pc = some (ops e a)[i.val]! := by
  rw [hm.prog] at hload ⊢
  rw [hpc, program, fetch_word_at _ _ _ hload ⟨i.val,i.isLt⟩]
  have h := decodeWords (delta e a) (offset a) i
  rw [getElem!_pos _ i.val i.isLt] at h
  exact h

end Lantern.ARM64.SlotsRoom
