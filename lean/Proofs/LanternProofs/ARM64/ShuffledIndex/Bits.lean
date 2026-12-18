import LanternProofs.ARM64.ShuffledIndex.Byte

namespace Lantern.ARM64.ShuffledIndex

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.ShuffledIndex
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep conditionLo subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3800000
set_option maxRecDepth 16000

open Lantern.Proofs.ARM64.lantern_sha256_short
  (linkedWords linkedArr linkedWords_length shaAddress shaOffset mkEvent fixEnv)
variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s t : State}
  {i p k n : Nat}

open Lantern.ARM64.ForkDataRoot (Stable platform field store)
open Lantern.Reference.ForkDataRoot (Wrote)


open EthLib.Consensus.Shuffle
variable {x y j : Nat}

abbrev lsr : Instr := .dataProc2 .W32 .LSRV (r 9) (r 9) (r 10)
abbrev tst : Instr := .logicalImm .W32 .ANDS .xzr (r 9) 0x100000001
abbrev select : Instr := .condSelect .W64 .CSEL (r 19) (r 21) (r 19) .NE
def flags (q : BitVec 64) : PState :=
  let val := (((q.truncate 32).zeroExtend 64) &&& 0x100000001#64).truncate 32
  {n := val.msb,z := val == 0#32,c := false,v := false}

theorem shiftByte (prog : Program) (s : State) (p : Nat) (b : UInt8)
    (vb : get s 9 = b.toBitVec.zeroExtend 64) (vp : get s 10 = addr (p%8)) :
    prog.evalInst lsr s =
      (put s 9 ((b.toBitVec.zeroExtend 32 >>> (p%8)).zeroExtend 64)).advancePC := by
  have shift : prog.evalInst lsr s = (put s 9 ((shift32 ((get s 9).truncate 32)
      .LSR ((get s 10).truncate 32).toNat).zeroExtend 64)).advancePC := by
    simp [Program.evalInst,lsr,execInstWithSvc,State.readReg,State.writeReg,State.readReg32,State.writeReg32,
      BitVec.truncate,BitVec.zeroExtend,shift32]
    apply congrArg (fun v => (put s 9 v).advancePC)
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth,BitVec.toNat_ushiftRight]
    have small : ((get s 9).toNat % 2^32) >>> ((get s 10).toNat % 32) < 2^32 :=
      Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) (Nat.mod_lt _ (by decide))
    change (((((get s 9).toNat % 2^32) % 2^64) >>> ((get s 10).toNat % 32)) % 2^32) % 2^64 =
      (((get s 9).toNat % 2^32) % 2^64) >>> ((get s 10).toNat % 32)
    rw [Nat.mod_eq_of_lt (by omega : (get s 9).toNat % 2^32 < 2^64),Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt (Nat.lt_trans small (by decide : 2^32 < 2^64))]
  rw [shift,vb,vp,shift32]
  have count : ((addr (p%8)).truncate 32).toNat % 32 = p%8 := by
    simp only [BitVec.truncate,BitVec.toNat_setWidth,BitVec.toNat_ofNat];omega
  rw [count]
  have val : (b.toBitVec.zeroExtend 64).truncate 32 = b.toBitVec.zeroExtend 32 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.truncate,BitVec.zeroExtend,BitVec.toNat_setWidth];omega
  rw [val]

theorem flagByte (prog : Program) (s : State) :
    prog.evalInst tst s = (s.setPState (flags (get s 9))).advancePC := by
  rfl

theorem matchBit (b : UInt8) (p : Nat) :
    ConditionHolds .NE (flags ((b.toBitVec.zeroExtend 32 >>> (p%8)).zeroExtend 64)) =
      ((b >>> (p%8).toUInt8 &&& 1) == 1) := by
  have z (b : UInt8) (k : Fin 8) :
      ConditionHolds .NE (flags ((b.toBitVec.zeroExtend 32 >>> k.val).zeroExtend 64)) =
        ((b >>> k.val.toUInt8 &&& 1) == 1) := by
    decide +revert
  exact z b ⟨p%8,by omega⟩

end Lantern.ARM64.ShuffledIndex
