import LanternProofs.ARM64.lantern_seen_size.TailOps
import LanternProofs.UpgradeSize
import LanternModels.ARM64.lantern_upgrade_sizeImage
import LanternProofs.ARM64.lantern_app_store_slot.Loop

namespace Lantern.ARM64.UpgradeSize

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.UpgradeSize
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
  1#1 ++ d.extractLsb' 0 2 ++ 16#5 ++ d.extractLsb' 2 19 ++ 3#5
def lowWord (k : BitVec 12) : BitVec 32 := 0x244#10 ++ k ++ 0x63#10

def words (d : BitVec 21) (k : BitVec 12) : Array (BitVec 32) :=
  #[highWord d,
    lowWord k,
    0xf9400064,
    0x91002063,
    0xf9400065,
    0xb4000345,
    0x8b050005,
    0xf94004a6,
    0xf9400467,
    0x9b077cc8,
    0xf9400865,
    0x8b050025,
    0xf94000a6,
    0xf9401467,
    0xeb0600ff,
    0x54000703,
    0xf9400c67,
    0x9b077cc6,
    0xab060108,
    0x54000682,
    0xf9401065,
    0xeb05011f,
    0x9a8830a8,
    0xb1001d08,
    0x540005e2,
    0xd343fd08,
    0xd37df108,
    0xab080084,
    0x54000562,
    0x9100c063,
    0x17ffffe6,
    0xf9400465,
    0xb4000485,
    0x8b050005,
    0xf94004a6,
    0xf94000a7,
    0x8b070007,
    0xf9400865,
    0xb40002a5,
    0x8b050005,
    0xf94000a5,
    0x8b050005,
    0xf9400c68,
    0xb4000326,
    0xf94034e9,
    0xb100053f,
    0x540000e0,
    0x3940c0e9,
    0xf100093f,
    0x540000c1,
    0xf94000a9,
    0xeb08013f,
    0x54000069,
    0xb1030084,
    0x54000222,
    0x910200e7,
    0x910020a5,
    0xd10004c6,
    0x17fffff1,
    0xb4000126,
    0x3940c0e9,
    0xf102c13f,
    0x54000061,
    0xb1018084,
    0x540000e2,
    0x910300e7,
    0xd10004c6,
    0x17fffff8,
    0xf9000044,
    0xd2800000,
    0xd65f03c0,
    0xd2800080,
    0xd65f03c0]

theorem template (d : BitVec 21) (k : BitVec 12) : words d k =
  (lantern_upgrade_size.words0.set! 0 (highWord d)).set! 1 (lowWord k) := by rfl

def instructions (d : BitVec 21) (k : BitVec 12) : Array Instr :=
  #[.adr true (r 3) ((d.signExtend 64) <<< 12),
    .addSubImm .W64 .ADD (r 3) (r 3) k false,
    field 4 3 0,
    immOp .ADD 3 3 0x8,
    field 5 3 0,
    .cbz .W64 false (r 5) (104),
    .addSubShift .W64 .ADD (r 5) (r 0) (r 5) .LSL 0,
    field 6 5 8,
    field 7 3 8,
    .dataProc3 .W64 .MADD (r 8) (r 6) (r 7) .xzr,
    field 5 3 16,
    .addSubShift .W64 .ADD (r 5) (r 1) (r 5) .LSL 0,
    field 6 5 0,
    field 7 3 40,
    .addSubShift .W64 .SUBS .xzr (r 7) (r 6) .LSL 0,
    .bCond .CC (224),
    field 7 3 24,
    .dataProc3 .W64 .MADD (r 6) (r 6) (r 7) .xzr,
    .addSubShift .W64 .ADDS (r 8) (r 8) (r 6) .LSL 0,
    .bCond .CS (208),
    field 5 3 32,
    .addSubShift .W64 .SUBS .xzr (r 8) (r 5) .LSL 0,
    .condSelect .W64 .CSEL (r 8) (r 5) (r 8) .CC,
    .addSubImm .W64 .ADDS (r 8) (r 8) 0x7 false,
    .bCond .CS (188),
    .bitfield .W64 .UBFM (r 8) (r 8) 3 63,
    .bitfield .W64 .UBFM (r 8) (r 8) 61 60,
    .addSubShift .W64 .ADDS (r 4) (r 4) (r 8) .LSL 0,
    .bCond .CS (172),
    immOp .ADD 3 3 0x30,
    .b (-104),
    field 5 3 8,
    .cbz .W64 false (r 5) (144),
    .addSubShift .W64 .ADD (r 5) (r 0) (r 5) .LSL 0,
    field 6 5 8,
    field 7 5 0,
    .addSubShift .W64 .ADD (r 7) (r 0) (r 7) .LSL 0,
    field 5 3 16,
    .cbz .W64 false (r 5) (84),
    .addSubShift .W64 .ADD (r 5) (r 0) (r 5) .LSL 0,
    field 5 5 0,
    .addSubShift .W64 .ADD (r 5) (r 0) (r 5) .LSL 0,
    field 8 3 24,
    .cbz .W64 false (r 6) (100),
    field 9 7 104,
    .addSubImm .W64 .ADDS .xzr (r 9) 1 false,
    .bCond .EQ (28),
    .ldr .W32 .B8 false (r 9) (.Offset (r 7) 48),
    .addSubImm .W64 .SUBS .xzr (r 9) 0x2 false,
    .bCond .NE (24),
    field 9 5 0,
    .addSubShift .W64 .SUBS .xzr (r 9) (r 8) .LSL 0,
    .bCond .LS (12),
    .addSubImm .W64 .ADDS (r 4) (r 4) 0xc0 false,
    .bCond .CS (68),
    immOp .ADD 7 7 0x80,
    immOp .ADD 5 5 0x8,
    immOp .SUB 6 6 0x1,
    .b (-60),
    .cbz .W64 false (r 6) (36),
    .ldr .W32 .B8 false (r 9) (.Offset (r 7) 48),
    .addSubImm .W64 .SUBS .xzr (r 9) 0xb0 false,
    .bCond .NE (12),
    .addSubImm .W64 .ADDS (r 4) (r 4) 0x60 false,
    .bCond .CS (28),
    immOp .ADD 7 7 0xc0,
    immOp .SUB 6 6 0x1,
    .b (-32),
    store 4 2 0,
    movZ 0 0x0,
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
theorem decodeWords (d : BitVec 21) (k : BitVec 12) (i : Fin 73) :
    decode (words d k)[i.val]! = some (instructions d k)[i.val]! := by
  obtain ⟨i,h⟩ := i
  match i with
  | 0 => exact decodehighWord d
  | 1 => exact decodelowWord k
  | 2 => exact transport (w:=(words d k)[2]!) (v:=0xf9400064#32) (x:=(instructions d k)[2]!) (y:=field 4 3 0) rfl rfl (by decide)
  | 3 => exact transport (w:=(words d k)[3]!) (v:=0x91002063#32) (x:=(instructions d k)[3]!) (y:=immOp .ADD 3 3 0x8) rfl rfl (by decide)
  | 4 => exact transport (w:=(words d k)[4]!) (v:=0xf9400065#32) (x:=(instructions d k)[4]!) (y:=field 5 3 0) rfl rfl (by decide)
  | 5 => exact transport (w:=(words d k)[5]!) (v:=0xb4000345#32) (x:=(instructions d k)[5]!) (y:=.cbz .W64 false (r 5) (104)) rfl rfl (by decide)
  | 6 => exact transport (w:=(words d k)[6]!) (v:=0x8b050005#32) (x:=(instructions d k)[6]!) (y:=.addSubShift .W64 .ADD (r 5) (r 0) (r 5) .LSL 0) rfl rfl (by decide)
  | 7 => exact transport (w:=(words d k)[7]!) (v:=0xf94004a6#32) (x:=(instructions d k)[7]!) (y:=field 6 5 8) rfl rfl (by decide)
  | 8 => exact transport (w:=(words d k)[8]!) (v:=0xf9400467#32) (x:=(instructions d k)[8]!) (y:=field 7 3 8) rfl rfl (by decide)
  | 9 => exact transport (w:=(words d k)[9]!) (v:=0x9b077cc8#32) (x:=(instructions d k)[9]!) (y:=.dataProc3 .W64 .MADD (r 8) (r 6) (r 7) .xzr) rfl rfl (by decide)
  | 10 => exact transport (w:=(words d k)[10]!) (v:=0xf9400865#32) (x:=(instructions d k)[10]!) (y:=field 5 3 16) rfl rfl (by decide)
  | 11 => exact transport (w:=(words d k)[11]!) (v:=0x8b050025#32) (x:=(instructions d k)[11]!) (y:=.addSubShift .W64 .ADD (r 5) (r 1) (r 5) .LSL 0) rfl rfl (by decide)
  | 12 => exact transport (w:=(words d k)[12]!) (v:=0xf94000a6#32) (x:=(instructions d k)[12]!) (y:=field 6 5 0) rfl rfl (by decide)
  | 13 => exact transport (w:=(words d k)[13]!) (v:=0xf9401467#32) (x:=(instructions d k)[13]!) (y:=field 7 3 40) rfl rfl (by decide)
  | 14 => exact transport (w:=(words d k)[14]!) (v:=0xeb0600ff#32) (x:=(instructions d k)[14]!) (y:=.addSubShift .W64 .SUBS .xzr (r 7) (r 6) .LSL 0) rfl rfl (by decide)
  | 15 => exact transport (w:=(words d k)[15]!) (v:=0x54000703#32) (x:=(instructions d k)[15]!) (y:=.bCond .CC (224)) rfl rfl (by decide)
  | 16 => exact transport (w:=(words d k)[16]!) (v:=0xf9400c67#32) (x:=(instructions d k)[16]!) (y:=field 7 3 24) rfl rfl (by decide)
  | 17 => exact transport (w:=(words d k)[17]!) (v:=0x9b077cc6#32) (x:=(instructions d k)[17]!) (y:=.dataProc3 .W64 .MADD (r 6) (r 6) (r 7) .xzr) rfl rfl (by decide)
  | 18 => exact transport (w:=(words d k)[18]!) (v:=0xab060108#32) (x:=(instructions d k)[18]!) (y:=.addSubShift .W64 .ADDS (r 8) (r 8) (r 6) .LSL 0) rfl rfl (by decide)
  | 19 => exact transport (w:=(words d k)[19]!) (v:=0x54000682#32) (x:=(instructions d k)[19]!) (y:=.bCond .CS (208)) rfl rfl (by decide)
  | 20 => exact transport (w:=(words d k)[20]!) (v:=0xf9401065#32) (x:=(instructions d k)[20]!) (y:=field 5 3 32) rfl rfl (by decide)
  | 21 => exact transport (w:=(words d k)[21]!) (v:=0xeb05011f#32) (x:=(instructions d k)[21]!) (y:=.addSubShift .W64 .SUBS .xzr (r 8) (r 5) .LSL 0) rfl rfl (by decide)
  | 22 => exact transport (w:=(words d k)[22]!) (v:=0x9a8830a8#32) (x:=(instructions d k)[22]!) (y:=.condSelect .W64 .CSEL (r 8) (r 5) (r 8) .CC) rfl rfl (by decide)
  | 23 => exact transport (w:=(words d k)[23]!) (v:=0xb1001d08#32) (x:=(instructions d k)[23]!) (y:=.addSubImm .W64 .ADDS (r 8) (r 8) 0x7 false) rfl rfl (by decide)
  | 24 => exact transport (w:=(words d k)[24]!) (v:=0x540005e2#32) (x:=(instructions d k)[24]!) (y:=.bCond .CS (188)) rfl rfl (by decide)
  | 25 => exact transport (w:=(words d k)[25]!) (v:=0xd343fd08#32) (x:=(instructions d k)[25]!) (y:=.bitfield .W64 .UBFM (r 8) (r 8) 3 63) rfl rfl (by decide)
  | 26 => exact transport (w:=(words d k)[26]!) (v:=0xd37df108#32) (x:=(instructions d k)[26]!) (y:=.bitfield .W64 .UBFM (r 8) (r 8) 61 60) rfl rfl (by decide)
  | 27 => exact transport (w:=(words d k)[27]!) (v:=0xab080084#32) (x:=(instructions d k)[27]!) (y:=.addSubShift .W64 .ADDS (r 4) (r 4) (r 8) .LSL 0) rfl rfl (by decide)
  | 28 => exact transport (w:=(words d k)[28]!) (v:=0x54000562#32) (x:=(instructions d k)[28]!) (y:=.bCond .CS (172)) rfl rfl (by decide)
  | 29 => exact transport (w:=(words d k)[29]!) (v:=0x9100c063#32) (x:=(instructions d k)[29]!) (y:=immOp .ADD 3 3 0x30) rfl rfl (by decide)
  | 30 => exact transport (w:=(words d k)[30]!) (v:=0x17ffffe6#32) (x:=(instructions d k)[30]!) (y:=.b (-104)) rfl rfl (by decide)
  | 31 => exact transport (w:=(words d k)[31]!) (v:=0xf9400465#32) (x:=(instructions d k)[31]!) (y:=field 5 3 8) rfl rfl (by decide)
  | 32 => exact transport (w:=(words d k)[32]!) (v:=0xb4000485#32) (x:=(instructions d k)[32]!) (y:=.cbz .W64 false (r 5) (144)) rfl rfl (by decide)
  | 33 => exact transport (w:=(words d k)[33]!) (v:=0x8b050005#32) (x:=(instructions d k)[33]!) (y:=.addSubShift .W64 .ADD (r 5) (r 0) (r 5) .LSL 0) rfl rfl (by decide)
  | 34 => exact transport (w:=(words d k)[34]!) (v:=0xf94004a6#32) (x:=(instructions d k)[34]!) (y:=field 6 5 8) rfl rfl (by decide)
  | 35 => exact transport (w:=(words d k)[35]!) (v:=0xf94000a7#32) (x:=(instructions d k)[35]!) (y:=field 7 5 0) rfl rfl (by decide)
  | 36 => exact transport (w:=(words d k)[36]!) (v:=0x8b070007#32) (x:=(instructions d k)[36]!) (y:=.addSubShift .W64 .ADD (r 7) (r 0) (r 7) .LSL 0) rfl rfl (by decide)
  | 37 => exact transport (w:=(words d k)[37]!) (v:=0xf9400865#32) (x:=(instructions d k)[37]!) (y:=field 5 3 16) rfl rfl (by decide)
  | 38 => exact transport (w:=(words d k)[38]!) (v:=0xb40002a5#32) (x:=(instructions d k)[38]!) (y:=.cbz .W64 false (r 5) (84)) rfl rfl (by decide)
  | 39 => exact transport (w:=(words d k)[39]!) (v:=0x8b050005#32) (x:=(instructions d k)[39]!) (y:=.addSubShift .W64 .ADD (r 5) (r 0) (r 5) .LSL 0) rfl rfl (by decide)
  | 40 => exact transport (w:=(words d k)[40]!) (v:=0xf94000a5#32) (x:=(instructions d k)[40]!) (y:=field 5 5 0) rfl rfl (by decide)
  | 41 => exact transport (w:=(words d k)[41]!) (v:=0x8b050005#32) (x:=(instructions d k)[41]!) (y:=.addSubShift .W64 .ADD (r 5) (r 0) (r 5) .LSL 0) rfl rfl (by decide)
  | 42 => exact transport (w:=(words d k)[42]!) (v:=0xf9400c68#32) (x:=(instructions d k)[42]!) (y:=field 8 3 24) rfl rfl (by decide)
  | 43 => exact transport (w:=(words d k)[43]!) (v:=0xb4000326#32) (x:=(instructions d k)[43]!) (y:=.cbz .W64 false (r 6) (100)) rfl rfl (by decide)
  | 44 => exact transport (w:=(words d k)[44]!) (v:=0xf94034e9#32) (x:=(instructions d k)[44]!) (y:=field 9 7 104) rfl rfl (by decide)
  | 45 => exact transport (w:=(words d k)[45]!) (v:=0xb100053f#32) (x:=(instructions d k)[45]!) (y:=.addSubImm .W64 .ADDS .xzr (r 9) 1 false) rfl rfl (by decide)
  | 46 => exact transport (w:=(words d k)[46]!) (v:=0x540000e0#32) (x:=(instructions d k)[46]!) (y:=.bCond .EQ (28)) rfl rfl (by decide)
  | 47 => exact transport (w:=(words d k)[47]!) (v:=0x3940c0e9#32) (x:=(instructions d k)[47]!) (y:=.ldr .W32 .B8 false (r 9) (.Offset (r 7) 48)) rfl rfl (by decide)
  | 48 => exact transport (w:=(words d k)[48]!) (v:=0xf100093f#32) (x:=(instructions d k)[48]!) (y:=.addSubImm .W64 .SUBS .xzr (r 9) 0x2 false) rfl rfl (by decide)
  | 49 => exact transport (w:=(words d k)[49]!) (v:=0x540000c1#32) (x:=(instructions d k)[49]!) (y:=.bCond .NE (24)) rfl rfl (by decide)
  | 50 => exact transport (w:=(words d k)[50]!) (v:=0xf94000a9#32) (x:=(instructions d k)[50]!) (y:=field 9 5 0) rfl rfl (by decide)
  | 51 => exact transport (w:=(words d k)[51]!) (v:=0xeb08013f#32) (x:=(instructions d k)[51]!) (y:=.addSubShift .W64 .SUBS .xzr (r 9) (r 8) .LSL 0) rfl rfl (by decide)
  | 52 => exact transport (w:=(words d k)[52]!) (v:=0x54000069#32) (x:=(instructions d k)[52]!) (y:=.bCond .LS (12)) rfl rfl (by decide)
  | 53 => exact transport (w:=(words d k)[53]!) (v:=0xb1030084#32) (x:=(instructions d k)[53]!) (y:=.addSubImm .W64 .ADDS (r 4) (r 4) 0xc0 false) rfl rfl (by decide)
  | 54 => exact transport (w:=(words d k)[54]!) (v:=0x54000222#32) (x:=(instructions d k)[54]!) (y:=.bCond .CS (68)) rfl rfl (by decide)
  | 55 => exact transport (w:=(words d k)[55]!) (v:=0x910200e7#32) (x:=(instructions d k)[55]!) (y:=immOp .ADD 7 7 0x80) rfl rfl (by decide)
  | 56 => exact transport (w:=(words d k)[56]!) (v:=0x910020a5#32) (x:=(instructions d k)[56]!) (y:=immOp .ADD 5 5 0x8) rfl rfl (by decide)
  | 57 => exact transport (w:=(words d k)[57]!) (v:=0xd10004c6#32) (x:=(instructions d k)[57]!) (y:=immOp .SUB 6 6 0x1) rfl rfl (by decide)
  | 58 => exact transport (w:=(words d k)[58]!) (v:=0x17fffff1#32) (x:=(instructions d k)[58]!) (y:=.b (-60)) rfl rfl (by decide)
  | 59 => exact transport (w:=(words d k)[59]!) (v:=0xb4000126#32) (x:=(instructions d k)[59]!) (y:=.cbz .W64 false (r 6) (36)) rfl rfl (by decide)
  | 60 => exact transport (w:=(words d k)[60]!) (v:=0x3940c0e9#32) (x:=(instructions d k)[60]!) (y:=.ldr .W32 .B8 false (r 9) (.Offset (r 7) 48)) rfl rfl (by decide)
  | 61 => exact transport (w:=(words d k)[61]!) (v:=0xf102c13f#32) (x:=(instructions d k)[61]!) (y:=.addSubImm .W64 .SUBS .xzr (r 9) 0xb0 false) rfl rfl (by decide)
  | 62 => exact transport (w:=(words d k)[62]!) (v:=0x54000061#32) (x:=(instructions d k)[62]!) (y:=.bCond .NE (12)) rfl rfl (by decide)
  | 63 => exact transport (w:=(words d k)[63]!) (v:=0xb1018084#32) (x:=(instructions d k)[63]!) (y:=.addSubImm .W64 .ADDS (r 4) (r 4) 0x60 false) rfl rfl (by decide)
  | 64 => exact transport (w:=(words d k)[64]!) (v:=0x540000e2#32) (x:=(instructions d k)[64]!) (y:=.bCond .CS (28)) rfl rfl (by decide)
  | 65 => exact transport (w:=(words d k)[65]!) (v:=0x910300e7#32) (x:=(instructions d k)[65]!) (y:=immOp .ADD 7 7 0xc0) rfl rfl (by decide)
  | 66 => exact transport (w:=(words d k)[66]!) (v:=0xd10004c6#32) (x:=(instructions d k)[66]!) (y:=immOp .SUB 6 6 0x1) rfl rfl (by decide)
  | 67 => exact transport (w:=(words d k)[67]!) (v:=0x17fffff8#32) (x:=(instructions d k)[67]!) (y:=.b (-32)) rfl rfl (by decide)
  | 68 => exact transport (w:=(words d k)[68]!) (v:=0xf9000044#32) (x:=(instructions d k)[68]!) (y:=store 4 2 0) rfl rfl (by decide)
  | 69 => exact transport (w:=(words d k)[69]!) (v:=0xd2800000#32) (x:=(instructions d k)[69]!) (y:=movZ 0 0x0) rfl rfl (by decide)
  | 70 => exact transport (w:=(words d k)[70]!) (v:=0xd65f03c0#32) (x:=(instructions d k)[70]!) (y:=retInst) rfl rfl (by decide)
  | 71 => exact transport (w:=(words d k)[71]!) (v:=0xd2800080#32) (x:=(instructions d k)[71]!) (y:=movZ 0 0x4) rfl rfl (by decide)
  | 72 => exact transport (w:=(words d k)[72]!) (v:=0xd65f03c0#32) (x:=(instructions d k)[72]!) (y:=retInst) rfl rfl (by decide)
  | _ + 73 => omega

abbrev delta (e : Env) (a : Args) := distance e.base (addr a.table)
abbrev offset (a : Args) := (addr a.table).truncate 12
abbrev ops (e : Env) (a : Args) := instructions (delta e a) (offset a)

def program (e : Env) (a : Args) : Program := .ofWords e.base (words (delta e a) (offset a)).toList

structure Image (e : Env) (a : Args) : Prop where
  offset : e.entryOffset = 0
  size : e.textBytes = 292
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
    (hload : e.prog.CodeLoaded s.mem) (i : Fin 73)
    (hpc : s.pc = e.base + addr (4 * i.val)) :
    e.prog.fetchMem s.mem s.pc = some (ops e a)[i.val]! := by
  rw [hm.prog] at hload ⊢
  rw [hpc, program, fetch_word_at _ _ _ hload ⟨i.val,i.isLt⟩]
  have h := decodeWords (delta e a) (offset a) i
  rw [getElem!_pos _ i.val i.isLt] at h
  exact h

end Lantern.ARM64.UpgradeSize
