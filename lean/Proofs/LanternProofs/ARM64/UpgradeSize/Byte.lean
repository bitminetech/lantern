import Std.Tactic.BVDecide
import LanternProofs.ARM64.UpgradeSize.Select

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

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s t : State}
  {i p h pos n x y : Nat} {z : Part} {rs : List Part}

private theorem memPC (s : State) (v : BitVec 64) : (s.setPC v).mem = s.mem := rfl

abbrev getOne : Instr := .ldr .W32 .B8 false (r 9) (.Offset (r 7) 48)
private theorem ldrb (prog : Program) (s : State)
    (hc : s.mem.canRead (get s 7 + 48) 1 = true) :
    prog.evalInst getOne s = (put s 9 ((s.mem.read8 (get s 7 + 48)).zeroExtend 64)).advancePC := by
  change s.mem.canRead (s.readReg64 (.gpr 7#5) + 48) 1 = true at hc
  have eq (v : BitVec 8) : ((v.zeroExtend 64).truncate 32).zeroExtend 64 = v.zeroExtend 64 := by
    apply BitVec.eq_of_toNat_eq
    change (((v.setWidth 64).setWidth 32).setWidth 64).toNat = (v.setWidth 64).toNat
    simp only [BitVec.toNat_setWidth]
    omega
  simp only [Program.evalInst,getOne,execInstWithSvc,execLdr,checkAddrSPAligned,
    checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,Arm64.Memory.readSized,
    r,argReg,show ∀ x : BitVec 64, x + 0 = x from BitVec.add_zero,hc,Bool.not_true,Bool.false_eq_true,ite_false]
  change (put s 9 (((s.mem.read8 (get s 7 + 48)).zeroExtend 64).truncate 32 |>.zeroExtend 64)).advancePC = _
  rw [eq]

theorem loadOne (ha : admitted e m a) (h : Ready e m a i s) (hi : i < 73)
    (code : (ops e a)[i]! = getOne) (g : Grant a false p)
    (loc : get s 7 + 48 = addr p) :
    ∃ t, Ready e m a (i+1) t ∧ Prefix e s t [(4*i,.byte p)] ∧
      get t 9 = (s.mem.read8 (addr p)).zeroExtend 64 ∧
      (∀ b, b < 31 → b ≠ 9 → get t b = get s b) ∧ t.mem = s.mem := by
  have can : s.mem.canRead (get s 7 + 48) 1 = true := by
    rw [loc];exact h.read _ (g.inside _ (byteIn g.fits (i:=0) (by decide)))
  exact register ha h hi code rfl rfl 9 (by decide) _ (by rw [ldrb _ _ can,loc])
    (.byte p) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,by
      change [DataAccess.mk false (get s 7 + 48) 1] = [DataAccess.mk false _ 1]
      rw [loc],rfl⟩)

theorem cmpCount (prog : Program) (s : State) (v : BitVec 12) :
    prog.evalInst (.addSubImm .W64 .SUBS .xzr (r 9) v false) s = flags s (get s 9) (v.zeroExtend 64) := by
  simp [Program.evalInst, execInstWithSvc, evalAddSub, State.writeReg,State.readReg,State.writeReg64,flags]
  <;> rfl

theorem neFlag (x y : BitVec 64) :
    ConditionHolds .NE (AddWithCarry64 x (~~~y) true).2 = decide (x ≠ y) := by
  change (!(AddWithCarry64 x (~~~y) true).2.z) = _
  rw [subZ]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true', beq_eq_false_iff_ne,decide_eq_true_eq]
  bv_omega

theorem leFlag (x y : BitVec 64) :
    ConditionHolds .LS (AddWithCarry64 x (~~~y) true).2 = decide (x.toNat ≤ y.toNat) := by
  have eq : x-y = 0#64 ↔ x = y := by bv_omega
  apply Bool.eq_iff_iff.mpr
  have iff : x = y ↔ x.toNat = y.toNat := ⟨fun h => congrArg _ h,BitVec.eq_of_toNat_eq⟩
  simp [ConditionHolds,subZ,subC,eq,iff] <;> omega

abbrev increment (s : State) (x : BitVec 64) :=
  (s.setPState (AddWithCarry64 x 1 false).2).advancePC

theorem cmn (prog : Program) (s : State) :
    prog.evalInst (.addSubImm .W64 .ADDS .xzr (r 9) 1 false) s = increment s (get s 9) := by
  simp [Program.evalInst, execInstWithSvc, evalAddSub, State.writeReg,State.readReg,State.writeReg64,increment]
  <;> rfl

theorem incFlag (s : State) (x : BitVec 64) :
    ConditionHolds .EQ (increment s x).pstate = decide (x = 18446744073709551615) := by
  change ((AddWithCarry64 x 1 false).1 == 0) = _
  rw [addWithCarry64_false_res]
  apply Bool.eq_iff_iff.mpr
  simp <;> bv_omega

theorem addRecord (p : Program) (s : State) (v : BitVec 12) :
    p.evalInst (.addSubImm .W64 .ADDS (r 4) (r 4) v false) s = adds s 4 (get s 4) (v.zeroExtend 64) := by
  simp [Program.evalInst,execInstWithSvc,State.readReg,evalAddSub,addWithCarry64_false_res,
    adds,State.writeReg] <;> rfl

end Lantern.ARM64.UpgradeSize
