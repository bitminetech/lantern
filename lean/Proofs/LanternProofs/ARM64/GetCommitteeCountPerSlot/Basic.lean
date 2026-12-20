import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.ARM64.GetCommitteeCountPerSlot.Frame

import LanternProofs.GetCommitteeCountPerSlot.Entries
import LanternProofs.ARM64.ActivationChurn.Witness
import LanternProofs.ARM64.lantern_compute_fork_data_root.Equal

namespace Lantern.Proofs.ARM64.GetCommitteeCountPerSlot

open Arm64 Lantern.Models Lantern.Models.ARM64 Lantern.Contract
open Lantern.Reference
open Lantern.Reference.GetCommitteeCountPerSlot
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot (r get put load movZ regOp retInst event immOp)
open Lantern.ARM64.ForkDataRoot (field store)
open Lantern.Models.ARM64.lantern_get_committee_count_per_slot

set_option maxRecDepth 16000
set_option maxHeartbeats 7000000


open Lantern.ARM64.ForkDataRoot (Stable)
open Lantern.Proofs.ARM64.lantern_app_store_slot (getPutSame getPutOther getNext getPc)
variable {e : Setup} {a : Args} {m : Lantern.Reference.Memory} {s t u : State} {i j p n : Nat}


open Lantern.Proofs.ARM64.lantern_app_store_slot (cmpStep subC subZ subOneStep)
open Lantern.ARM64
set_option linter.unusedSimpArgs false

private theorem loadField (p : Program) (s : State) (dst base : Nat) (off : BitVec 64)
    (hc : s.mem.canRead (get s base + off) 8 = true) :
    p.evalInst (field dst base off) s =
      (put s dst (s.mem.read64 (get s base + off))).advancePC := by
  change s.mem.canRead (s.readReg64 (.gpr (BitVec.ofNat 5 base)) + off) 8 = true at hc
  simp [Program.evalInst, execInstWithSvc, field, execLdr, checkAddrSPAligned, checkRegSPAligned,
    evalAddrMode, AddrMode.baseReg, MemWidth.bytes, Memory.readSized, argReg, hc]
  rfl

theorem readAt (ha : Admitted e m a) (h : Ready e i s) (hi : i < length e.pr / 4)
    (d b off : Nat) (small : d < 31) (code : inst e i = field d b (addr off))
    (sp : s.sp = addr (frame e)) (perm : s.mem.canRead (addr p) 8 = true) (loc : get s b + addr off = addr p) (v : Nat) (val : u64At s.mem.read8 p = v) :
    ∃ t, Ready e (i+1) t ∧ Segment e s t [ev e i (rd p 8)] ∧ get t d = addr v ∧
      (∀ k, k < 31 → k ≠ d → get t k = get s k) ∧ t.mem = s.mem ∧ t.sp = s.sp := by
  have data : s.mem.read64 (addr p) = addr v := by
    apply BitVec.eq_of_toNat_eq
    rw [read64_toNat_eq_u64At s.mem s.mem.read8 (fun _ => rfl),← val,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (ComputeForkVersion.u64At_lt _ _)]
  refine register ha h hi code rfl rfl d small _ ?_ _ ?_
  · rw [loadField _ _ _ _ _ (loc.symm ▸ perm),loc,data]
  · exact Event.mk.injEq .. |>.mpr ⟨h.pc,sp,congrArg (fun p => [DataAccess.mk false p 8]) loc,rfl⟩


theorem inRead (ha : Admitted e m a) (h : Ready e i s)
    (fit : Fits p 8) (rd : ∀ q, Within p 8 q → Readable a q) :
    s.mem.canRead (addr p) 8 = true :=
  canRead8_of_canRead1 _ _ fun _ hj => h.stable.read (ha.entry.readPerm _ (rd _ (ForkDataRoot.byteIn fit hj)))

def Jumped (e : Setup) (s : State) (i j : Nat) :=
  ∃ t, Ready e j t ∧ Segment e s t [ev e i] ∧ t.mem = s.mem ∧ t.sp = s.sp ∧ ∀ d, get t d = get s d

theorem takeBranch (ha : Admitted e m a) (h : Ready e i s) (hi : i < length e.pr / 4)
    (sp : s.sp = addr (frame e)) (cc : CondCode) (o : BitVec 64) (dest : atPC e i + o = atPC e j)
    (code : inst e i = .bCond cc o) (flag : Prop) [Decidable flag]
    (test : ConditionHolds cc s.pstate = true ↔ flag) :
    Jumped e s i (if flag then j else i+1) := by
  let t := s.setPC (atPC e (if flag then j else i+1))
  have cpu : e.env.prog.evalInst (.bCond cc o) s = t := by
    change (if ConditionHolds cc s.pstate then s.setPC (s.pc+o) else s.advancePC) = _
    unfold t
    by_cases yes : flag
    · rw [ite_eq_left (test.mpr yes),ite_eq_left yes,h.pc,dest]
    · rw [ite_eq_right (mt test.mp yes),ite_eq_right yes]
      exact congrArg s.setPC (forward h.pc)
  refine ⟨t,⟨rfl,h.running,h.stable⟩,
    one ha h hi code rfl rfl cpu ?_,rfl,rfl,fun _ => rfl⟩

  exact Event.mk.injEq .. |>.mpr ⟨h.pc,sp,rfl,rfl⟩

def cmpState (x y : BitVec 64) := (AddWithCarry64 x (~~~y) true).2
def guarded (s : State) := if ConditionHolds .LS s.pstate then cmpState (get s 3) (get s 11)
  else { n := false, z := false, c := true, v := false }

theorem lsCmp (x y : BitVec 64) :
    ConditionHolds .LS (cmpState x y) = decide (x.toNat ≤ y.toNat) := by
  change (!((cmpState x y).c && !(cmpState x y).z)) = _
  rw [cmpState,subC,subZ]
  have test : (x-y == 0) = decide (x.toNat = y.toNat) := by
    rw [Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq]
    exact ⟨by intro h;bv_omega,by intro h;bv_omega⟩
  rw [test,Bool.eq_iff_iff]
  simp only [Bool.not_eq_true',Bool.and_eq_false_imp,decide_eq_false_iff_not,decide_eq_true_eq,
    Bool.not_eq_false']
  omega

abbrev checkExit : Instr := .condCompareReg .W64 true (r 3) (r 11) 2 .LS
abbrev bump : Instr := .condSelect .W64 .CSINC (r 9) (r 9) (r 9) .CS

theorem checkExitStep (pg : Program) (s : State) :
    pg.evalInst checkExit s = (s.setPState (guarded s)).advancePC := by
  cases h : ConditionHolds .LS s.pstate <;>
    simp only [Program.evalInst,execInstWithSvc,checkExit,execCondCompare,guarded,h,
      Bool.false_eq_true,↓reduceIte,State.readReg,evalAddSub] <;> rfl

theorem bumpStep (pg : Program) (s : State) :
    pg.evalInst bump s = (put s 9 (if s.pstate.c then get s 9 else get s 9 + 1)).advancePC := by
  simp only [Program.evalInst,execInstWithSvc,bump,execCondSelect,State.readReg,State.writeReg]
  rfl

theorem guarded_iff (act ep ex : BitVec 64) :
    (if ConditionHolds .LS (cmpState act ep) then cmpState ep ex
      else { n := false,z := false,c := true,v := false }).c = false ↔
      act.toNat ≤ ep.toNat ∧ ep.toNat < ex.toNat := by
  rw [lsCmp]
  split
  · rw [cmpState,subC]
    simp only [decide_eq_true_eq,decide_eq_false_iff_not] at *
    omega
  · simp only [decide_eq_true_eq] at *
    simp_all


end Lantern.Proofs.ARM64.GetCommitteeCountPerSlot
