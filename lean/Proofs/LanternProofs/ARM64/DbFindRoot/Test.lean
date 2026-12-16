import LanternProofs.ARM64.DbFindRoot.Invoke

namespace Lantern.Proofs.ARM64.DbFindRoot

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.DbFindRoot Lantern.Contract
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000

set_option linter.unusedSimpArgs false

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {l : Site} {s t : State}


theorem eqMissing (ent : Entry m a) :
    addr (found m a) = -1#64 ↔ found m a = missing := by
  refine ⟨fun h => ?_,fun h => by rw [h];rfl⟩
  have hn := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt ent.foundLt] at hn
  exact hn

theorem cmn (x : BitVec 64) :
    ConditionHolds .EQ (AddWithCarry64 x 1#64 false).2 = decide (x = -1#64) := by
  change ((AddWithCarry64 x 1#64 false).1 == 0#64) = _
  rw [addWithCarry64_false_res]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq,decide_eq_true_eq]
  bv_omega

def testTrace (e : Env) (a : Args) :=
  [atStep e a 5 [⟨false,addr a.out,8⟩],atStep e a 6,atStep e a 7]

theorem test (v : Admit e m a) (ent : Entry m a) (c : Cursor e m a s 5)
    (db : s.readReg64 (argReg 6) = addr a.table) (out : s.readReg64 (argReg 7) = addr a.out)
    (held : HoldsU64 s.mem.read8 a.out (found m a)) :
    ∃ t, Cursor e m a t (if found m a = missing then 10 else 8) ∧
      Prefix e s t (testTrace e a) ∧ t.readReg64 (argReg 6) = addr a.table ∧
      t.readReg64 (argReg 7) = addr a.out ∧ t.readReg64 (argReg 0) = addr (found m a) := by
  have can : s.mem.canRead (addr a.out) 8 = true := by
    apply canRead8_of_canRead1
    intro j hj
    exact c.frame.readPerm _ (v.entry.writePerm _ (BaseReward.within_of_add ent.outFits hj)).1
  have ea : s.readReg64 (.gpr 7#5) + 0#64 = addr a.out := by rw [BitVec.add_zero];exact out
  obtain ⟨t,C,P,V,R⟩ := move (x:=i5) (d:=0#5) (ac:=[⟨false,addr a.out,8⟩])
    v c ⟨by decide,dec5⟩ rfl rfl (ValidatorReward.mkEvent_ldr_off s 0 7 _ _ ea) (by decide)
    (BaseReward.step_ldr_off e.prog s 0 7 (by decide) _ _ ea can)
  have val : t.readReg64 (.gpr 0#5) = addr (found m a) := by
    rw [V];apply BitVec.eq_of_toNat_eq
    rw [read64_toNat_eq_u64At _ _ (fun _ => rfl),BitVec.toNat_ofNat,Nat.mod_eq_of_lt held.1,held.2]
  let u := (t.setPState (AddWithCarry64 (addr (found m a)) 1#64 false).2).advancePC
  have cmp : e.prog.evalInst i6 t = u := by
    change (t.setPState (AddWithCarry64 (t.readReg64 (.gpr 0#5)) 1#64 false).2).advancePC = _
    rw [val]
  have p6 := one (x:=i6) (ac:=[]) v C ⟨by decide,dec6⟩ rfl rfl rfl
  rw [cmp] at p6
  have c7 : Cursor e m a u 7 := tick (d:=0#5) C (by decide) rfl rfl rfl rfl (fun _ _ => rfl)
  have p7 := one (x:=i7) (ac:=[]) v c7 ⟨by decide,dec7⟩ rfl rfl rfl
  have flag : ConditionHolds .EQ u.pstate = decide (found m a = missing) := by
    change ConditionHolds .EQ (AddWithCarry64 (addr (found m a)) 1#64 false).2 = _
    simp only [cmn,eqMissing ent]
  have br : e.prog.evalInst i7 u =
      if found m a = missing then u.setPC (u.pc+12#64) else u.advancePC := by
    change (if ConditionHolds .EQ u.pstate then u.setPC (u.pc+12#64) else u.advancePC) = _
    simp only [flag,decide_eq_true_eq]
  rw [br] at p7
  have db' := (R 6 (by decide)).trans db
  have out' := (R 7 (by decide)).trans out
  by_cases ok : found m a = missing
  · rw [ite_eq_left ok] at p7 ⊢
    refine ⟨u.setPC (u.pc+12#64),⟨C.run,?_,C.sp,C.preserved,C.kept,C.frame,C.outside⟩,
      P.append (p6.append p7),db',out',val⟩
    change u.pc + 12#64 = _
    rw [c7.pc,wrapperPC,BitVec.add_assoc];rfl
  · rw [ite_eq_right ok] at p7 ⊢
    refine ⟨u.advancePC,⟨C.run,?_,C.sp,C.preserved,C.kept,C.frame,C.outside⟩,
      P.append (p6.append p7),db',out',val⟩
    change u.pc + 4#64 = _
    rw [c7.pc,advancePc]

end Lantern.Proofs.ARM64.DbFindRoot
