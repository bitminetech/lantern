import LanternProofs.ARM64.PtcVote.Program

namespace Lantern.ARM64.PtcVote

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.PtcVote
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6144


open Lantern.Proofs.ARM64.lantern_seen_size (lsr lsrStep)
open Lantern.Reference.ProduceCopyBits (Write inRange cwWithin)


variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s : State} {k i : Nat}

theorem readStep (p : Program) (s : State) (n : Nat)
    (hc : s.mem.canRead (get s 12 + addr n) 1 = true) :
    p.evalInst (readByte n) s =
      (put s 13 ((s.mem.read8 (get s 12 + addr n)).zeroExtend 64)).advancePC := by
  change s.mem.canRead (s.readReg64 (.gpr 12#5) + addr n) 1 = true at hc
  simp [Program.evalInst,readByte,execInstWithSvc,execLdr,checkAddrSPAligned,checkRegSPAligned,
    evalAddrMode,AddrMode.baseReg,MemWidth.bytes,Memory.readSized,argReg,hc,State.writeReg]
  <;> rfl

theorem byteStep (p : Program) (s : State) (n : Nat)
    (hc : s.mem.canWrite (get s 12 + addr n) 1 = true) :
    p.evalInst (writeByte n) s =
      (s.setMem (s.mem.write8 (get s 12 + addr n) ((get s 13).setWidth 8))).advancePC := by
  change s.mem.canWrite (s.readReg64 (.gpr 12#5) + addr n) 1 = true at hc
  simp [Program.evalInst,writeByte,execInstWithSvc,execStr,checkAddrSPAligned,checkRegSPAligned,
    evalAddrMode,AddrMode.baseReg,MemWidth.bytes,Memory.writeSized,argReg,hc]
  <;> rfl

theorem cmpIStep (p : Program) (s : State) (j n : Nat) (lt : n < 4096) :
    p.evalInst (cmpImm j n) s =
      (s.setPState (AddWithCarry64 (get s j) (~~~(addr n)) true).2).advancePC := by
  have hh : (BitVec.ofNat 12 n).zeroExtend 64 = addr n := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_ofNat,Nat.mod_eq_of_lt lt,Nat.mod_eq_of_lt (by omega : n < 2^64)]
  simp [Program.evalInst,cmpImm,execInstWithSvc,evalAddSub,hh,State.writeReg]
  <;> rfl

theorem clearStep (p : Program) (s : State) :
    p.evalInst clearBit s = (put s 13 (((get s 13).setWidth 32 &&& ~~~((get s 11).setWidth 32)).zeroExtend 64)).advancePC := by
  simp [clearBit,Program.evalInst,execInstWithSvc,shiftVal,shift32,evalLogical,State.readReg,State.writeReg]
  <;> rfl
theorem mergeStep (p : Program) (s : State) (j : Nat) :
    p.evalInst (merge j) s = (put s 13 (((get s 13).setWidth 32 ||| (get s j).setWidth 32).zeroExtend 64)).advancePC := by
  simp [merge,Program.evalInst,execInstWithSvc,shiftVal,shift32,evalLogical,State.readReg,State.writeReg]
  <;> rfl

theorem readMember (p : Program) (s : State)
    (hc : s.mem.canRead (get s 1 + (get s 6 <<< 3)) 8 = true) :
    p.evalInst memberOp s =
      (put s 8 (s.mem.read64 (get s 1 + (get s 6 <<< 3)))).advancePC := by
  change s.mem.canRead (s.readReg64 (.gpr 1#5) + (s.readReg64 (.gpr 6#5) <<< 3)) 8 = true at hc
  simp [Program.evalInst,memberOp,execInstWithSvc,execLdr,checkAddrSPAligned,checkRegSPAligned,
    evalAddrMode,AddrMode.baseReg,MemWidth.bytes,Memory.readSized,argReg,extendVal,hc,State.writeReg]
  <;> rfl

end Lantern.ARM64.PtcVote
