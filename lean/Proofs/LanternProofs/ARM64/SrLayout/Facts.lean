import LanternProofs.ARM64.SrLayout.Steps

namespace Lantern.ARM64.SrLayout

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.SrLayout
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 16000000
set_option maxRecDepth 16000

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s t : State}
  {i p h pos n x y : Nat} {z : Row} {rs : List Row}

open Lantern.Proofs.ARM64.lantern_app_store_slot (subsRegStep)
open Lantern.Proofs.ARM64.lantern_seen_size (lslStep lsrStep)

abbrev flags (s : State) (x y : BitVec 64) :=
  (s.setPState (AddWithCarry64 x (~~~y) true).2).advancePC

theorem Ready.flags (h : Ready e m a i s) (x y : BitVec 64) :
    Ready e m a (i+1) (SrLayout.flags s x y) :=
  ⟨advancePcAt (s := s.setPState _) h.pc,h.running,h.sp,h.fp,h.saved,h.loaded,h.read,h.write,h.outside,h.perms,h.lazy,h.cells⟩

theorem Ready.hop (h : Ready e m a i s) (off : BitVec 64) {j : Nat}
    (hj : addr (4*i) + off = addr (4*j)) :
    Ready e m a j (s.setPC (s.pc+off)) :=
  ⟨by change s.pc + off = _;rw [h.pc,pcAt,pcAt,BitVec.add_assoc,hj],
    h.running,h.sp,h.fp,h.saved,h.loaded,h.read,h.write,h.outside,h.perms,h.lazy,h.cells⟩

theorem Ready.inc (h : Ready e m a i s) : Ready e m a (i+1) s.advancePC :=
  ⟨advancePcAt (s := s) h.pc,h.running,h.sp,h.fp,h.saved,h.loaded,h.read,h.write,h.outside,h.perms,h.lazy,h.cells⟩

theorem Ready.subs (h : Ready e m a i s) (x y : BitVec 64) :
    Ready e m a (i+1) (SrLayout.flags (put s 7 (x-y)) x y) := by
  refine ⟨advancePcAt (s := (put s 7 (x-y)).setPState _) h.pc,h.running,h.sp,h.fp,?_,
    h.loaded,h.read,h.write,h.outside,h.perms,h.lazy,h.cells⟩
  intro k lo hi
  change get (put s 7 (x-y)) k = _
  rw [getPutOther _ _ _ _ (by
    intro eq;have := congrArg BitVec.toNat eq;simp only [BitVec.toNat_ofNat] at this;omega),h.saved _ lo hi]

theorem addImm (p : Program) (s : State) (d x : Nat) (v : BitVec 12) :
    p.evalInst (immOp .ADD d x v) s = (put s d (get s x + v.zeroExtend 64)).advancePC := by
  simp [Program.evalInst,execInstWithSvc,evalAddSub,State.readReg,State.writeReg,addWithCarry64_false_res] <;> rfl

theorem subImm (p : Program) (s : State) (d x : Nat) (v : BitVec 12) :
    p.evalInst (immOp .SUB d x v) s = (put s d (get s x - v.zeroExtend 64)).advancePC := by
  simp [Program.evalInst,execInstWithSvc,evalAddSub,State.readReg,State.writeReg,subResult] <;> rfl

theorem mulStep (p : Program) (s : State) :
    p.evalInst (.dataProc3 .W64 .MADD (r 13) (r 7) (r 8) .xzr) s =
      (put s 13 (get s 7 * get s 8)).advancePC := by
  simp [Program.evalInst,execInstWithSvc,State.readReg,State.writeReg,show s.readReg64 .xzr = 0#64 from rfl,BitVec.zero_add] <;> rfl

theorem varStep (p : Program) (s : State) :
    p.evalInst (.dataProc2 .W64 .LSRV (r 7) (r 7) (r 8)) s =
      (put s 7 (get s 7 >>> ((get s 8).toNat % 64))).advancePC := by rfl

theorem copyStep (p : Program) (s : State) (dst src : Nat) :
    p.evalInst (copyReg dst src) s = (put s dst (get s src)).advancePC := by
  simp [Program.evalInst,copyReg,execInstWithSvc,shiftVal,shift64,evalLogical,show s.readReg64 .xzr = 0#64 from rfl,State.readReg,State.writeReg]
  <;> rfl


theorem cbz (prog : Program) (s : State) (d : Nat) (off : BitVec 64) :
    prog.evalInst (.cbz .W64 false (r d) off) s =
      if get s d = 0 then s.setPC (s.pc + off) else s.advancePC := by
  simp [Program.evalInst, execInstWithSvc, State.readReg, beq_iff_eq]

theorem cbnz (prog : Program) (s : State) (d : Nat) (off : BitVec 64) :
    prog.evalInst (.cbz .W64 true (r d) off) s =
      if get s d = 0 then s.advancePC else s.setPC (s.pc + off) := by
  simp [Program.evalInst, execInstWithSvc, State.readReg, beq_iff_eq]

theorem neStep (prog : Program) (s : State) (x y off : BitVec 64) :
    prog.evalInst (.bCond .NE off) (flags s x y) =
      if x = y then (flags s x y).advancePC else (flags s x y).setPC ((flags s x y).pc+off) := by
  rw [Lantern.Proofs.ARM64.lantern_app_store_slot.conditionNe]
  change (if (AddWithCarry64 x (~~~y) true).2.z = false then _ else _) = _
  rw [subZ]
  split <;> split <;> first | rfl | simp_all <;> bv_omega

theorem condCC (x y : BitVec 64) :
    ConditionHolds .CC (AddWithCarry64 x (~~~y) true).2 = decide (x < y) := by
  change (!(AddWithCarry64 x (~~~y) true).2.c) = _
  rw [subC]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, BitVec.lt_def, Nat.not_le]

theorem condLS (x y : BitVec 64) :
    ConditionHolds .LS (AddWithCarry64 x (~~~y) true).2 = decide (x.toNat ≤ y.toNat) := by
  simp only [ConditionHolds, subC, subZ]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true,Bool.not_eq_true',Bool.and_eq_false_iff, Bool.not_eq_false',
    decide_eq_false_iff_not,decide_eq_true_eq, beq_iff_eq]
  bv_omega


theorem checkOne (prog : Program) (s : State) :
    prog.evalInst (.addSubImm .W64 .SUBS .xzr (r 9) 1 false) s = flags s (get s 9) 1 := by
  simp [Program.evalInst, execInstWithSvc, evalAddSub, State.writeReg,State.readReg,State.writeReg64,flags]
  <;> rfl

theorem lsStep (prog : Program) (s : State) (x y off : BitVec 64) :
    prog.evalInst (.bCond .LS off) (flags s x y) =
      if x.toNat ≤ y.toNat then (flags s x y).setPC ((flags s x y).pc+off) else (flags s x y).advancePC := by
  change (if ConditionHolds .LS (AddWithCarry64 x (~~~y) true).2 then _ else _) = _
  simp only [condLS,decide_eq_true_eq]

theorem firstSelect (prog : Program) (s : State) (x y : BitVec 64) :
    prog.evalInst sel1 (flags (put s 7 (x-y)) x y) =
      (put (flags (put s 7 (x-y)) x y) 7 (if x.toNat < y.toNat then 0 else x-y)).advancePC := by
  have aux (t : State) : prog.evalInst sel1 t =
      (put t 7 (if t.pstate.c then get t 7 else 0)).advancePC := by
    simp [Program.evalInst,execInstWithSvc,sel1,ConditionHolds,State.readReg,State.writeReg] <;> rfl
  rw [aux]
  change (put _ 7 (if (AddWithCarry64 x (~~~y) true).2.c then get (put s 7 (x-y)) 7 else 0)).advancePC = _
  simp (config := {decide := true}) only [subC,decide_eq_true_eq,getPutSame]
  split <;> split <;> first | rfl | omega

theorem secondSelect (prog : Program) (s : State) (x y : BitVec 64)
    (rx : get s 7 = x) (ry : get s 8 = y) :
    prog.evalInst sel2 (flags s x y) =
      (put (flags s x y) 7 (if x.toNat < y.toNat then x else y)).advancePC := by
  have aux (t : State) : prog.evalInst sel2 t =
      (put t 7 (if ConditionHolds .CC t.pstate then get t 7 else get t 8)).advancePC := by
    simp [Program.evalInst,execInstWithSvc,sel2,ConditionHolds,State.readReg,State.writeReg] <;> rfl
  rw [aux]
  change (put _ 7 (if ConditionHolds .CC (AddWithCarry64 x (~~~y) true).2 then get s 7 else get s 8)).advancePC = _
  simp only [condCC,decide_eq_true_eq,BitVec.lt_def,rx,ry]

end Lantern.ARM64.SrLayout
