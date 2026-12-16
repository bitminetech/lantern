import LanternProofs.ARM64.ProposerReward.Publish

namespace Lantern.Proofs.ARM64.ProposerReward

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.GetProposerReward Lantern.Contract
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000

set_option linter.unusedSimpArgs false

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {l : Site} {s t : State}

open GetTotalActiveBalance (validatorsPartOffset validatorsOffset validatorsCountOffset)

open ValidatorReward (ldrSpEvent mkEvent_str_off)
def suffixTrace (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  row e a 20 :: (if GetBaseReward.code m a = Status.OK then (calcTrace e a ++ writeTrace e a) ++ epilogue e a else epilogue e a)

set_option linter.constructorNameAsVariable false
theorem complete (h : Layout e a l) (v : Admit e m a) (ent : Entry m a)
    (r : Resume e m a t) : ∃ f, DWalk e.prog e.mkEvent 0 t f (suffixTrace e m a) ∧
    Returned e f ∧ result m a (f.readReg64 (argReg 0)).toNat f.mem.read8 ∧
    ∀ p, ¬Within a.out 8 p → ¬stack e p → f.mem.read8 p = m p := by
  let br := i5
  have fetch : e.prog.fetchMem t.mem t.pc = some br := by
    rw [r.pc]
    exact caller_fetchAt h.code ⟨5,by decide⟩ t.mem
      (h.code ▸ r.frame.loaded) _ (dec5 _ _)
  have event : e.mkEvent br t = row e a 20 := by
    rw [v.matching.mkEvent]
    change Event.mk t.pc t.sp [] none = _
    rw [r.pc,r.sp];rfl
  have same : (t.readReg64 (.gpr 0#5) == 0#64) = true ↔
      (t.readReg64 (argReg 0)).toNat = Status.OK := by
    rw [beq_iff_eq]
    exact ⟨fun hz => congrArg BitVec.toNat hz,fun hz => BitVec.eq_of_toNat_eq hz⟩
  by_cases good : (t.readReg64 (argReg 0)).toNat = Status.OK
  · have hz := same.mpr good
    have step : t.advancePC = e.prog.evalInst br t := by
      simp [br,i5,Program.evalInst,execInstWithSvc,State.readReg,hz]

    have c : Cursor e m a t.advancePC 6 := by
      refine ⟨r.run,?_,r.sp,?_,r.kept,r.frame⟩
      · change t.pc + 4#64 = _
        rw [r.pc,BitVec.add_assoc];rfl
      · exact r.preserved
    obtain ⟨u,cu,math,out,reg⟩ := compute v c (r.result good)
    obtain ⟨z,ex,wr,st,unch,mem₀,mz⟩ := publish v ent cu out
    obtain ⟨f,w,mem,back,ret⟩ := endCall v ex
    have cfg : GetBaseReward.code m a = Status.OK := r.st.symm.trans good
    have sf : (f.readReg64 (argReg 0)).toNat = Status.OK :=
      (congrArg BitVec.toNat back).trans (st.trans ((congrArg BitVec.toNat reg).trans good))
    have walk := BaseReward.dwalk_flat_step_state r.run fetch rfl rfl step ((math.append wr) _ _ w)
    refine ⟨f,?_,ret,?_,?_⟩
    · rw [event] at walk
      rw [suffixTrace,ite_eq_left cfg]
      exact walk
    · refine finish (f:=f.mem.read8) ent (sf.trans cfg.symm) ?_ ?_
      · exact fun bad => (bad sf).elim
      intro _
      rw [mem,mz]
      exact BaseReward.holdsU64_write64 _ _ _ ent.base.balance.2.2.2.2.2.2.2.1
        (Nat.lt_of_le_of_lt (Nat.div_le_self ..) (r.result good).1)
    · rw [mem];exact unch
  · have hz := mt same.mp good
    let z := t.setPC (t.pc + 24#64)
    have step : z = e.prog.evalInst br t := by
      simp [z,br,i5,Program.evalInst,execInstWithSvc,State.readReg,hz]
    have pc : z.pc = wrapperPC e (44) := by
      change t.pc + 24#64 = _
      rw [r.pc,BitVec.add_assoc]
      rfl
    have ex : Exit e a z := ⟨r.run,pc,r.sp,r.preserved,r.kept 0 (by decide),r.kept 1 (by decide),
      r.frame.perm,r.frame.lazy,r.frame.loaded⟩
    obtain ⟨f,w,mem,out,ret⟩ := endCall v ex
    have walk := BaseReward.dwalk_flat_step_state r.run fetch rfl rfl step w
    have cfg : GetBaseReward.code m a ≠ Status.OK := fun eq => good (r.st.trans eq)
    have st : (f.readReg64 (argReg 0)).toNat = GetBaseReward.code m a := (congrArg BitVec.toNat out).trans r.st
    have unchanged : ∀ p, ¬stack e p → f.mem.read8 p = m p :=
      fun p hp => by rw [mem];exact r.frame.preserved p hp
    refine ⟨f,?_,ret,?_,fun p _ => unchanged p⟩
    · rw [event] at walk
      rw [suffixTrace,ite_eq_right cfg]
      exact walk
    · with_reducible refine GetProposerReward.finish (f:=f.mem.read8) ent st ?_ ?_
      · exact fun _ p hp => unchanged p (fun hs => (v.entry.stackApart p hs).2.2 hp)
      · exact fun ok => (cfg (st.symm.trans ok)).elim

end Lantern.Proofs.ARM64.ProposerReward
