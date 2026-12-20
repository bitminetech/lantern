import LanternProofs.ARM64.AttestationScore.Steps

namespace Lantern.ARM64.AttestationScore

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.AttestationScore
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 16000000
set_option maxRecDepth 16000

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s t : State}
  {i p h pos n x y : Nat}

open Lantern.Proofs.ARM64.lantern_app_store_slot (subsRegStep)
open Lantern.Proofs.ARM64.lantern_seen_size (lslStep lsrStep)

abbrev flags (s : State) (x y : BitVec 64) :=
  (s.setPState (AddWithCarry64 x (~~~y) true).2).advancePC

theorem Ready.flags (h : Ready e m a i s) (x y : BitVec 64) :
    Ready e m a (i+1) (AttestationScore.flags s x y) :=
  ⟨advancePcAt (s := s.setPState _) h.pc,h.running,h.sp,h.fp,h.saved,h.loaded,h.read,h.write,h.outside,h.perms,h.lazy,h.cells⟩

theorem Ready.hop (h : Ready e m a i s) (off : BitVec 64) {j : Nat}
    (hj : addr (4*i) + off = addr (4*j)) :
    Ready e m a j (s.setPC (s.pc+off)) :=
  ⟨by change s.pc + off = _;rw [h.pc,pcAt,pcAt,BitVec.add_assoc,hj],
    h.running,h.sp,h.fp,h.saved,h.loaded,h.read,h.write,h.outside,h.perms,h.lazy,h.cells⟩

theorem Ready.inc (h : Ready e m a i s) : Ready e m a (i+1) s.advancePC :=
  ⟨advancePcAt (s := s) h.pc,h.running,h.sp,h.fp,h.saved,h.loaded,h.read,h.write,h.outside,h.perms,h.lazy,h.cells⟩

theorem addImm (p : Program) (s : State) (d x : Nat) (v : BitVec 12) :
    p.evalInst (immOp .ADD d x v) s = (put s d (get s x + v.zeroExtend 64)).advancePC := by
  simp [Program.evalInst,execInstWithSvc,evalAddSub,State.readReg,State.writeReg,addWithCarry64_false_res] <;> rfl

theorem subImm (p : Program) (s : State) (d x : Nat) (v : BitVec 12) :
    p.evalInst (immOp .SUB d x v) s = (put s d (get s x - v.zeroExtend 64)).advancePC := by
  simp [Program.evalInst,execInstWithSvc,evalAddSub,State.readReg,State.writeReg,subResult] <;> rfl

theorem mulStep (p : Program) (s : State) (d : Nat) :
    p.evalInst (.dataProc3 .W64 .MADD (r d) (r 6) (r 7) .xzr) s =
      (put s d (get s 6 * get s 7)).advancePC := by
  simp [Program.evalInst,execInstWithSvc,State.readReg,State.writeReg,show s.readReg64 .xzr = 0#64 from rfl,BitVec.zero_add] <;> rfl

theorem cbz (prog : Program) (s : State) (d : Nat) (off : BitVec 64) :
    prog.evalInst (.cbz .W64 false (r d) off) s =
      if get s d = 0 then s.setPC (s.pc + off) else s.advancePC := by
  simp [Program.evalInst, execInstWithSvc, State.readReg, beq_iff_eq]

theorem condCC (x y : BitVec 64) :
    ConditionHolds .CC (AddWithCarry64 x (~~~y) true).2 = decide (x < y) := by
  change (!(AddWithCarry64 x (~~~y) true).2.c) = _
  rw [subC]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, BitVec.lt_def, Nat.not_le]

abbrev chooseMin : Instr := .condSelect .W64 .CSEL (r 8) (r 5) (r 8) .CC

theorem secondSelect (prog : Program) (s : State) (x y : BitVec 64)
    (rx : get s 8 = x) (ry : get s 5 = y) :
    prog.evalInst chooseMin (flags s x y) =
      (put (flags s x y) 8 (if x.toNat < y.toNat then y else x)).advancePC := by
  have aux (t : State) : prog.evalInst chooseMin t =
      (put t 8 (if ConditionHolds .CC t.pstate then get t 5 else get t 8)).advancePC := by
    simp [Program.evalInst,execInstWithSvc,chooseMin,ConditionHolds,State.readReg,State.writeReg] <;> rfl
  rw [aux]
  change (put _ 8 (if ConditionHolds .CC (AddWithCarry64 x (~~~y) true).2 then get s 5 else get s 8)).advancePC = _
  simp only [condCC,decide_eq_true_eq,BitVec.lt_def,rx,ry]


abbrev adds (s : State) (d : Nat) (x y : BitVec 64) :=
  ((put s d (x+y)).setPState (AddWithCarry64 x y false).2).advancePC

theorem Ready.adds (h : Ready e m a i s) (d : Nat) (hd : d < 18) (x y : BitVec 64) :
    Ready e m a (i+1) (AttestationScore.adds s d x y) := by
  refine ⟨advancePcAt (s := (put s d (x+y)).setPState _) h.pc,h.running,h.sp,h.fp,?_,
    h.loaded,h.read,h.write,h.outside,h.perms,h.lazy,h.cells⟩
  intro k lo hi
  change get (put s d (x+y)) k = _
  rw [getPutOther _ _ _ _ (by
    intro eq;have := congrArg BitVec.toNat eq;simp only [BitVec.toNat_ofNat] at this;omega),h.saved _ lo hi]

theorem addsReg (p : Program) (s : State) (d k : Nat) :
    p.evalInst (regOp .ADDS (r d) (r d) (r k)) s = adds s d (get s d) (get s k) := by
  simp [Program.evalInst, execInstWithSvc, shiftVal, shift64, State.readReg, evalAddSub,
    addWithCarry64_false_res,adds,State.writeReg] <;> rfl

theorem addsImm (p : Program) (s : State) :
    p.evalInst (immOp .ADDS 8 8 7) s = adds s 8 (get s 8) (addr 7) := by
  simp [Program.evalInst,execInstWithSvc,State.readReg,evalAddSub,addWithCarry64_false_res,
    adds,State.writeReg] <;> rfl

theorem branch (p : Program) (s : State) (cc : CondCode) (disp : BitVec 64) (take : Bool)
    (h : ConditionHolds cc s.pstate = take) :
    p.evalInst (.bCond cc disp) s = s.setPC (if take then s.pc + disp else s.pc + 4) := by
  cases take <;> simp [Program.evalInst,execInstWithSvc,State.advancePC,State.setPC,h]

theorem carry (s : State) (d : Nat) (x y : Nat) (hx : x < cap) (hy : y < cap) :
    ConditionHolds .CS (adds s d (addr x) (addr y)).pstate = decide (cap ≤ x+y) := by
  change (AddWithCarry64 (addr x) (addr y) false).2.c = _
  rw [addWithCarry64_false_c,addrNat hx,addrNat hy]

theorem cmpCount4 (prog : Program) (s : State) (v : BitVec 12) :
    prog.evalInst (.addSubImm .W64 .SUBS .xzr (r 4) v false) s = flags s (get s 4) (v.zeroExtend 64) := by
  simp [Program.evalInst, execInstWithSvc, evalAddSub, State.writeReg,State.readReg,State.writeReg64,flags]
  <;> rfl

theorem cmpCount5 (prog : Program) (s : State) (v : BitVec 12) :
    prog.evalInst (.addSubImm .W64 .SUBS .xzr (r 5) v false) s = flags s (get s 5) (v.zeroExtend 64) := by
  simp [Program.evalInst, execInstWithSvc, evalAddSub, State.writeReg,State.readReg,State.writeReg64,flags]
  <;> rfl

theorem cmpCount10 (prog : Program) (s : State) (v : BitVec 12) :
    prog.evalInst (.addSubImm .W64 .SUBS .xzr (r 10) v false) s = flags s (get s 10) (v.zeroExtend 64) := by
  simp [Program.evalInst, execInstWithSvc, evalAddSub, State.writeReg,State.readReg,State.writeReg64,flags]
  <;> rfl

end Lantern.ARM64.AttestationScore
