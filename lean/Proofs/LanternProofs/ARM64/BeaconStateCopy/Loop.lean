import LanternProofs.ARM64.BeaconStateCopy.Tiny
import LanternProofs.ARM64.BeaconStateCopy.Pairs

namespace Lantern.ARM64.BeaconStateCopy

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.BeaconStateCopy
open Lantern.Reference.StateCopySize (Cursor Scan Part tableBytes cap addrPlus addrMinus addrMul addrNat leftShift rightShift notZero)
open Lantern.Reference.StateCopySize (byteIn)
open Lantern.Reference.StateCopySize (rounded limitTest sumOver allottedLt spaceEq spaceLt)
open Lantern.Proofs.BeaconStateCopy
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 16000000
set_option maxRecDepth 16000

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s t : State}
  {i p h pos n x y : Nat} {z : Part} {rs : List Part}

private theorem memPC (s : State) (v : BitVec 64) : (s.setPC v).mem = s.mem := rfl

open Lantern.Proofs.StoreCopy (Moved)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {src dst len idx off : Nat}


structure Kept (s t : State) : Prop where
  r0 : get t 0 = get s 0
  r1 : get t 1 = get s 1
  r2 : get t 2 = get s 2
  r3 : get t 3 = get s 3
  r4 : get t 4 = get s 4
  r8 : get t 8 = get s 8

theorem Kept.refl : Kept s s := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem Kept.trans {b : State} (k : Kept s t) (l : Kept t b) : Kept s b :=
  ⟨l.r0.trans k.r0,l.r1.trans k.r1,l.r2.trans k.r2,l.r3.trans k.r3,l.r4.trans k.r4,l.r8.trans k.r8⟩

structure Pointers (s : State) (src dst len idx : Nat) : Prop where
  srcReg : get s 10 = addr (src+idx)
  dstReg : get s 11 = addr (dst+idx)
  count : get s 12 = addr (len-idx)


theorem cmpCount (prog : Program) (s : State) (v : BitVec 12) :
    prog.evalInst (.addSubImm .W64 .SUBS .xzr (r 12) v false) s = flags s (get s 12) (v.zeroExtend 64) := by
  simp [Program.evalInst, execInstWithSvc, evalAddSub, State.writeReg,State.readReg,State.writeReg64,flags]
  <;> rfl

theorem cbnz (prog : Program) (s : State) (d : Nat) (off : BitVec 64) :
    prog.evalInst (.cbz .W64 true (r d) off) s =
      if get s d ≠ 0 then s.setPC (s.pc + off) else s.advancePC := by
  simp [Program.evalInst, execInstWithSvc, State.readReg, beq_iff_eq]

theorem lowerCC {x y : Nat} (hx : x < cap) (hy : y < cap) :
    ConditionHolds .CC (AddWithCarry64 (addr x) (~~~addr y) true).2 = decide (x < y) := by
  apply Bool.eq_iff_iff.mpr
  simp only [condCC,decide_eq_true_eq,BitVec.lt_def,addrNat hx,addrNat hy]

theorem higherCS {x y : Nat} (hx : x < cap) (hy : y < cap) :
    ConditionHolds .CS (AddWithCarry64 (addr x) (~~~addr y) true).2 = decide (y ≤ x) := by
  change (AddWithCarry64 _ _ true).2.c = _
  rw [subC,addrNat hx,addrNat hy]

end Lantern.ARM64.BeaconStateCopy
