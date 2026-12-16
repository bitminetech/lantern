import LanternReference.AppendPendingDeposit
import LanternModels.ARM64.lantern_append_pending_depositImage
import LanternProofs.ARM64.lantern_seen_size.Execution
import LanternProofs.ARM64.lantern_app_store_slot.Loop

namespace Lantern.ARM64.AppendPendingDeposit

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.AppendPendingDeposit
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 12000
set_option maxHeartbeats 3800000



abbrev stepBound (_ : Lantern.Reference.Memory) (_ : Args) := 115

def words (k : Shape) := match k with
  | .mainnet => lantern_append_pending_deposit.words0
  | .mainnetG => lantern_append_pending_deposit.words1
  | .minimal => lantern_append_pending_deposit.words2
  | .minimalG => lantern_append_pending_deposit.words3


def cut (k : Shape) := if k.capped then 9 else 6

def readField (dst : Nat) (off : BitVec 64) : Instr :=
  .ldr .W64 .X64 false (r dst) (.Offset (r 9) off)

def lo (k : Shape) := movZ 9 (BitVec.ofNat 16 k.offset)
def hi (k : Shape) := Instr.moveWide .W64 .MOVK (r 9) (BitVec.ofNat 16 (k.offset / 65536)) 16
def limitValue : Instr := .moveWide .W64 .MOVZ (r 13) 2048 16
def publish : Instr := .str .X64 (r 11) (.Offset (r 9) 8)
def copyLoad : Instr := .ldr .W64 .X64 false (r 13) (.PostIndex (r 1) 8)
def copyStore : Instr := .str .X64 (r 13) (.PostIndex (r 10) 8)
def scale : Instr := .dataProc3 .W64 .MADD (r 10) (r 11) (r 14) (r 10)
def checkRoom : Instr := .addSubImm .W64 .SUBS .xzr (r 12) 192 false

def instrs (k : Shape) : Array Instr :=
  #[lo k,hi k,regOp .ADD (r 9) (r 0) (r 9), readField 10 0,readField 11 8,readField 12 16] ++
  (if k.capped then #[limitValue,regOp .SUBS .xzr (r 11) (r 13),.bCond .CS 60] else #[]) ++
  #[movZ 14 192,scale,regOp .SUB (r 12) (r 12) (r 10),checkRoom,.bCond .CC 40,
    immOp .ADD 11 11 1,publish,regOp .ADD (r 10) (r 0) (r 10),
    copyLoad,copyStore,immOp .SUBS 14 14 8,.bCond .NE (-12),movZ 0 0,retInst,movZ 0 1,retInst]

theorem wordCount (k : Shape) : (words k).size = cut k+16 := by cases k <;> decide

theorem decoded (k : Shape) (i : Fin (cut k+16)) :
    decode (words k)[i.val]! = some (instrs k)[i.val]! := by
  cases k <;> decide +revert

def program (k : Shape) (e : Env) : Program := .ofWords e.base (words k).toList

structure Image (k : Shape) (e : Env) : Prop where
  offset : e.entryOffset = 0
  size : e.textBytes = 4*(cut k+16)
  prog : e.prog = program k e
  mkEvent : e.mkEvent = event

def admitted (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Prop :=
  Image (shape a) e ∧ Admissible (argsList a) 0 (spec.readable m a) (spec.writable m a) e m

def floatingState (s : State) := (s.vregs, s.fpsr)

def machine : Lantern.Contract.Machine Args where
  Env := Env
  Final := State
  admissible := admitted
  stack := stack
  exec := Exec
  returned e f := Returned e f ∧ floatingState f = floatingState e.state
  samePublic := SamePublic

end Lantern.ARM64.AppendPendingDeposit
