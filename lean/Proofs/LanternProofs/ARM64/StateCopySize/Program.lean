import LanternProofs.ARM64.lantern_seen_size.TailOps
import LanternProofs.StateCopySize
import LanternModels.ARM64.lantern_beacon_state_copy_sizeImage
import LanternProofs.ARM64.lantern_app_store_slot.Loop

namespace Lantern.ARM64.StateCopySize

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.StateCopySize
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
  #[highWord d,lowWord k,0xf9400064,0x91002063,0xf9400065,0xb40004a5,0x8b050005,0xf94004a6,
    0xf9400467,0xb4000067,0x9b077cc8,0x1400000a,0xf94000a5,0x8b050005,
    0xd2800008,0xb40000c6,0xf94000a7,0x8b070108,0x8b0700a5,0xd10004c6,
    0x17fffffb,0xf9400865,0x8b050025,0xf94000a6,0xf9401467,0xeb0600ff,
    0x54000263,0xf9400c67,0x9b077cc6,0xab060108,0x540001e2,0xf9401065,
    0xeb05011f,0x9a8830a8,0xb1001d08,0x54000142,0xd343fd08,0xd37df108,
    0xab080084,0x540000c2,0x9100c063,0x17ffffdb,0xf9000044,0xd2800000,
    0xd65f03c0,0xd2800080,0xd65f03c0]

theorem template (d : BitVec 21) (k : BitVec 12) : words d k =
  (lantern_beacon_state_copy_size.words0.set! 0 (highWord d)).set! 1 (lowWord k) := by rfl

def instructions (d : BitVec 21) (k : BitVec 12) : Array Instr :=
  #[.adr true (r 3) ((d.signExtend 64) <<< 12),.addSubImm .W64 .ADD (r 3) (r 3) k false,
    field 4 3 0,immOp .ADD 3 3 8,field 5 3 0,.cbz .W64 false (r 5) 148,
    sumReg 5 0 5,field 6 5 8,field 7 3 8,.cbz .W64 false (r 7) 12,
    .dataProc3 .W64 .MADD (r 8) (r 6) (r 7) .xzr,.b 40,field 5 5 0,sumReg 5 0 5,
    movZ 8 0,.cbz .W64 false (r 6) 24,field 7 5 0,sumReg 8 8 7,sumReg 5 5 7,
    immOp .SUB 6 6 1,.b (-20),field 5 3 16,sumReg 5 1 5,field 6 5 0,field 7 3 40,
    regOp .SUBS .xzr (r 7) (r 6),.bCond .CC 76,field 7 3 24,
    .dataProc3 .W64 .MADD (r 6) (r 6) (r 7) .xzr,regOp .ADDS (r 8) (r 8) (r 6),.bCond .CS 60,
    field 5 3 32,regOp .SUBS .xzr (r 8) (r 5),.condSelect .W64 .CSEL (r 8) (r 5) (r 8) .CC,
    immOp .ADDS 8 8 7,.bCond .CS 40,shr 8 8 3,shl 8 8 3,
    regOp .ADDS (r 4) (r 4) (r 8),.bCond .CS 24,immOp .ADD 3 3 48,.b (-148),
    store 4 2 0,movZ 0 0,retInst,movZ 0 4,retInst]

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
theorem decodeWords (d : BitVec 21) (k : BitVec 12) (i : Fin 47) :
    decode (words d k)[i.val]! = some (instructions d k)[i.val]! := by
  obtain ⟨i,h⟩ := i
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact decodehighWord d
  · exact decodelowWord k
  · exact transport (w:=(words d k)[2]!) (v:=0xf9400064#32)
      (x:=(instructions d k)[2]!) (y:=field 4 3 0) rfl rfl (by decide)
  · exact transport (w:=(words d k)[3]!) (v:=0x91002063#32)
      (x:=(instructions d k)[3]!) (y:=immOp .ADD 3 3 8) rfl rfl (by decide)
  · exact transport (w:=(words d k)[4]!) (v:=0xf9400065#32)
      (x:=(instructions d k)[4]!) (y:=field 5 3 0) rfl rfl (by decide)
  · exact transport (w:=(words d k)[5]!) (v:=0xb40004a5#32)
      (x:=(instructions d k)[5]!) (y:=.cbz .W64 false (r 5) 148) rfl rfl (by decide)
  · exact transport (w:=(words d k)[6]!) (v:=0x8b050005#32)
      (x:=(instructions d k)[6]!) (y:=sumReg 5 0 5) rfl rfl (by decide)
  · exact transport (w:=(words d k)[7]!) (v:=0xf94004a6#32)
      (x:=(instructions d k)[7]!) (y:=field 6 5 8) rfl rfl (by decide)
  · exact transport (w:=(words d k)[8]!) (v:=0xf9400467#32)
      (x:=(instructions d k)[8]!) (y:=field 7 3 8) rfl rfl (by decide)
  · exact transport (w:=(words d k)[9]!) (v:=0xb4000067#32)
      (x:=(instructions d k)[9]!) (y:=.cbz .W64 false (r 7) 12) rfl rfl (by decide)
  · exact transport (w:=(words d k)[10]!) (v:=0x9b077cc8#32)
      (x:=(instructions d k)[10]!) (y:=.dataProc3 .W64 .MADD (r 8) (r 6) (r 7) .xzr) rfl rfl (by decide)
  · exact transport (w:=(words d k)[11]!) (v:=0x1400000a#32)
      (x:=(instructions d k)[11]!) (y:=.b 40) rfl rfl (by decide)
  · exact transport (w:=(words d k)[12]!) (v:=0xf94000a5#32)
      (x:=(instructions d k)[12]!) (y:=field 5 5 0) rfl rfl (by decide)
  · exact transport (w:=(words d k)[13]!) (v:=0x8b050005#32)
      (x:=(instructions d k)[13]!) (y:=sumReg 5 0 5) rfl rfl (by decide)
  · exact transport (w:=(words d k)[14]!) (v:=0xd2800008#32)
      (x:=(instructions d k)[14]!) (y:=movZ 8 0) rfl rfl (by decide)
  · exact transport (w:=(words d k)[15]!) (v:=0xb40000c6#32)
      (x:=(instructions d k)[15]!) (y:=.cbz .W64 false (r 6) 24) rfl rfl (by decide)
  · exact transport (w:=(words d k)[16]!) (v:=0xf94000a7#32)
      (x:=(instructions d k)[16]!) (y:=field 7 5 0) rfl rfl (by decide)
  · exact transport (w:=(words d k)[17]!) (v:=0x8b070108#32)
      (x:=(instructions d k)[17]!) (y:=sumReg 8 8 7) rfl rfl (by decide)
  · exact transport (w:=(words d k)[18]!) (v:=0x8b0700a5#32)
      (x:=(instructions d k)[18]!) (y:=sumReg 5 5 7) rfl rfl (by decide)
  · exact transport (w:=(words d k)[19]!) (v:=0xd10004c6#32)
      (x:=(instructions d k)[19]!) (y:=immOp .SUB 6 6 1) rfl rfl (by decide)
  · exact transport (w:=(words d k)[20]!) (v:=0x17fffffb#32)
      (x:=(instructions d k)[20]!) (y:=.b (-20)) rfl rfl (by decide)
  · exact transport (w:=(words d k)[21]!) (v:=0xf9400865#32)
      (x:=(instructions d k)[21]!) (y:=field 5 3 16) rfl rfl (by decide)
  · exact transport (w:=(words d k)[22]!) (v:=0x8b050025#32)
      (x:=(instructions d k)[22]!) (y:=sumReg 5 1 5) rfl rfl (by decide)
  · exact transport (w:=(words d k)[23]!) (v:=0xf94000a6#32)
      (x:=(instructions d k)[23]!) (y:=field 6 5 0) rfl rfl (by decide)
  · exact transport (w:=(words d k)[24]!) (v:=0xf9401467#32)
      (x:=(instructions d k)[24]!) (y:=field 7 3 40) rfl rfl (by decide)
  · exact transport (w:=(words d k)[25]!) (v:=0xeb0600ff#32)
      (x:=(instructions d k)[25]!) (y:=regOp .SUBS .xzr (r 7) (r 6)) rfl rfl (by decide)
  · exact transport (w:=(words d k)[26]!) (v:=0x54000263#32)
      (x:=(instructions d k)[26]!) (y:=.bCond .CC 76) rfl rfl (by decide)
  · exact transport (w:=(words d k)[27]!) (v:=0xf9400c67#32)
      (x:=(instructions d k)[27]!) (y:=field 7 3 24) rfl rfl (by decide)
  · exact transport (w:=(words d k)[28]!) (v:=0x9b077cc6#32)
      (x:=(instructions d k)[28]!) (y:=.dataProc3 .W64 .MADD (r 6) (r 6) (r 7) .xzr) rfl rfl (by decide)
  · exact transport (w:=(words d k)[29]!) (v:=0xab060108#32)
      (x:=(instructions d k)[29]!) (y:=regOp .ADDS (r 8) (r 8) (r 6)) rfl rfl (by decide)
  · exact transport (w:=(words d k)[30]!) (v:=0x540001e2#32)
      (x:=(instructions d k)[30]!) (y:=.bCond .CS 60) rfl rfl (by decide)
  · exact transport (w:=(words d k)[31]!) (v:=0xf9401065#32)
      (x:=(instructions d k)[31]!) (y:=field 5 3 32) rfl rfl (by decide)
  · exact transport (w:=(words d k)[32]!) (v:=0xeb05011f#32)
      (x:=(instructions d k)[32]!) (y:=regOp .SUBS .xzr (r 8) (r 5)) rfl rfl (by decide)
  · exact transport (w:=(words d k)[33]!) (v:=0x9a8830a8#32)
      (x:=(instructions d k)[33]!) (y:=.condSelect .W64 .CSEL (r 8) (r 5) (r 8) .CC) rfl rfl (by decide)
  · exact transport (w:=(words d k)[34]!) (v:=0xb1001d08#32)
      (x:=(instructions d k)[34]!) (y:=immOp .ADDS 8 8 7) rfl rfl (by decide)
  · exact transport (w:=(words d k)[35]!) (v:=0x54000142#32)
      (x:=(instructions d k)[35]!) (y:=.bCond .CS 40) rfl rfl (by decide)
  · exact transport (w:=(words d k)[36]!) (v:=0xd343fd08#32)
      (x:=(instructions d k)[36]!) (y:=shr 8 8 3) rfl rfl (by decide)
  · exact transport (w:=(words d k)[37]!) (v:=0xd37df108#32)
      (x:=(instructions d k)[37]!) (y:=shl 8 8 3) rfl rfl (by decide)
  · exact transport (w:=(words d k)[38]!) (v:=0xab080084#32)
      (x:=(instructions d k)[38]!) (y:=regOp .ADDS (r 4) (r 4) (r 8)) rfl rfl (by decide)
  · exact transport (w:=(words d k)[39]!) (v:=0x540000c2#32)
      (x:=(instructions d k)[39]!) (y:=.bCond .CS 24) rfl rfl (by decide)
  · exact transport (w:=(words d k)[40]!) (v:=0x9100c063#32)
      (x:=(instructions d k)[40]!) (y:=immOp .ADD 3 3 48) rfl rfl (by decide)
  · exact transport (w:=(words d k)[41]!) (v:=0x17ffffdb#32)
      (x:=(instructions d k)[41]!) (y:=.b (-148)) rfl rfl (by decide)
  · exact transport (w:=(words d k)[42]!) (v:=0xf9000044#32)
      (x:=(instructions d k)[42]!) (y:=store 4 2 0) rfl rfl (by decide)
  · exact transport (w:=(words d k)[43]!) (v:=0xd2800000#32)
      (x:=(instructions d k)[43]!) (y:=movZ 0 0) rfl rfl (by decide)
  · exact transport (w:=(words d k)[44]!) (v:=0xd65f03c0#32)
      (x:=(instructions d k)[44]!) (y:=retInst) rfl rfl (by decide)
  · exact transport (w:=(words d k)[45]!) (v:=0xd2800080#32)
      (x:=(instructions d k)[45]!) (y:=movZ 0 4) rfl rfl (by decide)
  · exact transport (w:=(words d k)[46]!) (v:=0xd65f03c0#32)
      (x:=(instructions d k)[46]!) (y:=retInst) rfl rfl (by decide)

abbrev delta (e : Env) (a : Args) := distance e.base (addr a.table)
abbrev offset (a : Args) := (addr a.table).truncate 12
abbrev ops (e : Env) (a : Args) := instructions (delta e a) (offset a)

def program (e : Env) (a : Args) : Program := .ofWords e.base (words (delta e a) (offset a)).toList

structure Image (e : Env) (a : Args) : Prop where
  offset : e.entryOffset = 0
  size : e.textBytes = 188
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
    (hload : e.prog.CodeLoaded s.mem) (i : Fin 47)
    (hpc : s.pc = e.base + addr (4 * i.val)) :
    e.prog.fetchMem s.mem s.pc = some (ops e a)[i.val]! := by
  rw [hm.prog] at hload ⊢
  rw [hpc, program, fetch_word_at _ _ _ hload ⟨i.val,i.isLt⟩]
  have h := decodeWords (delta e a) (offset a) i
  rw [getElem!_pos _ i.val i.isLt] at h
  exact h

end Lantern.ARM64.StateCopySize
