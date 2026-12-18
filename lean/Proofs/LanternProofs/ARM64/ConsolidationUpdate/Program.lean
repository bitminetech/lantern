import LanternModels.ARM64.lantern_compute_consolidation_epoch_and_update_churnImage
import LanternProofs.ChurnUpdate
import LanternProofs.ARM64.ActivationChurn.Witness
import LanternProofs.ARM64.lantern_compute_fork_data_root.Equal

namespace Lantern.Proofs.ARM64.ConsolidationUpdate

open Arm64 Lantern.Models Lantern.Models.ARM64 Lantern.Contract
open Lantern.Reference Lantern.Reference.ChurnUpdate
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot (r get put load movZ regOp retInst event immOp)
open Lantern.ARM64.ForkDataRoot (field store)
open Lantern.Models.ARM64.lantern_compute_consolidation_epoch_and_update_churn

set_option maxRecDepth 16000
set_option maxHeartbeats 2100000

def words (pr : Preset) (later : Bool) : Array (BitVec 32) :=
  match pr,later with
  | .mainnet,false => words0
  | .mainnet,true => words1
  | .minimal,false => words2
  | .minimal,true => words3

def linkedArr (pr : Preset) (later : Bool) (b c : BitVec 64) :=
  (words pr later).set! 7 (blWord (callImm (b+28#64) c))

def linkedWords (pr : Preset) (later : Bool) (b c : BitVec 64) :=
  (linkedArr pr later b c).toList

theorem size (pr : Preset) (later : Bool) (b c : BitVec 64) :
    (linkedArr pr later b c).size = 49 := by cases pr <;> cases later <;> rfl

def off (pr : Preset) (later : Bool) : Nat :=
  queueOffset .consolidation pr (if later then .gloas else .electra)

abbrev enter : Instr := .stp .W64 (r 29) (r 30) (.PreIndex .sp (-64))
abbrev frame : Instr := .addSubImm .W64 .ADD (r 29) .sp 0 false
abbrev save (j : Nat) (o : BitVec 64) : Instr := .stp .W64 (r j) (r (j+1)) (.Offset .sp o)
abbrev popPair (j : Nat) (o : BitVec 64) : Instr := .ldp .W64 false (r j) (r (j+1)) (.Offset .sp o)
abbrev mv (d b : Nat) : Instr := .logicalShift .W64 .ORR (r d) .xzr (r b) .LSL 0
abbrev spReg (j : Nat) (o : BitVec 12) : Instr := .addSubImm .W64 .ADD (r j) .sp o false
abbrev stackWord (j : Nat) (o : BitVec 64) : Instr := .str .X64 (r j) (.Offset .sp o)
abbrev cmp (j k : Nat) : Instr := .addSubShift .W64 .SUBS .xzr (r j) (r k) .LSL 0
abbrev leave : Instr := .ldp .W64 false (r 29) (r 30) (.PostIndex .sp 64)

def ops (pr : Preset) (later : Bool) : Array Instr :=
  #[enter,frame,save 0 16,save 4 32,mv 1 2,mv 2 3,spReg 3 48,
    .bl 0,
    .addSubImm .W64 .SUBS .xzr (r 0) 1 false,.bCond .EQ 152,popPair 4 32,
    .cbz .W64 true (r 0) 132,popPair 0 16,field 1 1 0,.ldr .W64 .X64 false (r 2) (.Offset .sp 48),
    field 3 0 48,.bitfield .W64 .UBFM (r 3) (r 3) (ComputeEpochAtSlot.log2SlotsPerEpoch pr) 63,
    immOp .ADD 3 3 5,.moveWide .W64 .MOVZ (r 9) (BitVec.ofNat 16 (off pr later)) 0,
    .moveWide .W64 .MOVK (r 9) (BitVec.ofNat 16 (off pr later / 65536)) 16,
    .addSubShift .W64 .ADD (r 9) (r 0) (r 9) .LSL 0,
    .ldp .W64 false (r 6) (r 7) (.Offset (r 9) 0),cmp 7 3,
    .condSelect .W64 .CSEL (r 3) (r 7) (r 3) .CS,
    .condSelect .W64 .CSEL (r 6) (r 2) (r 6) .CC,cmp 1 6,.bCond .LS 52,
    .cbz .W64 false (r 2) 68,.addSubShift .W64 .SUB (r 10) (r 1) (r 6) .LSL 0,
    immOp .SUB 10 10 1,.dataProc2 .W64 .UDIV (r 10) (r 10) (r 2),immOp .ADD 10 10 1,
    .addSubShift .W64 .ADDS (r 3) (r 3) (r 10) .LSL 0,.bCond .CS 44,
    .dataProc3 .W64 .MADD (r 11) (r 10) (r 2) .xzr,.dataProc3 .W64 .UMULH (r 12) (r 10) (r 2) .xzr,
    .cbz .W64 true (r 12) 32,.addSubShift .W64 .ADDS (r 6) (r 6) (r 11) .LSL 0,
    .bCond .CS 24,.addSubShift .W64 .SUB (r 6) (r 6) (r 1) .LSL 0,
    .stp .W64 (r 6) (r 3) (.Offset (r 9) 0),store 3 4 0,.str .X64 .xzr (.Offset (r 5) 0),
    .b 12,movZ 10 4,store 10 5 0,movZ 0 0,leave,retInst]

theorem baseDecode (pr : Preset) (later : Bool) (i : Fin 49) (h : i.val ≠ 7) :
    decode (words pr later)[i.val]! = some (ops pr later)[i.val]! := by
  cases pr <;> cases later <;> decide +revert

theorem decoded (pr : Preset) (later : Bool) (b c : BitVec 64) (i : Fin 49) :
    decode ((linkedArr pr later b c)[i.val]'(by rw [size];exact i.isLt)) =
      some (if i.val = 7 then .bl ((callImm (b+28#64) c).signExtend 64 <<< 2) else (ops pr later)[i.val]!) := by
  have sz : (words pr later).size = 49 := by cases pr <;> cases later <;> rfl
  have idx : i.val < (words pr later).size := by rw [sz];exact i.isLt
  have loc : 7 < (words pr later).size := by rw [sz];decide
  unfold linkedArr Array.set!
  simp only [Array.setIfInBounds,loc, ↓reduceDIte,Array.getElem_set]
  split
  next h =>
    rw [ite_eq_left h.symm]
    exact BalanceChurn.decode_blWord _
  next h =>
    rw [ite_eq_right (Ne.symm h)]
    simpa only [getElem!_pos (words pr later) i.val idx] using baseDecode pr later i (Ne.symm h)

end Lantern.Proofs.ARM64.ConsolidationUpdate
