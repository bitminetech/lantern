import LanternProofs.ARM64.ValidatorReward.Publish

namespace Lantern.Proofs.ARM64.ValidatorReward

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.GetBaseReward Lantern.Contract
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000


set_option linter.unusedSimpArgs false

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {l : Site} {s t : State}

open GetTotalActiveBalance (validatorsPartOffset validatorsOffset validatorsCountOffset)

def middle (e : Env) (m : Lantern.Reference.Memory) (a : Args) (l : Site) :=
  extra e m a l ++ (readTrace e m a ++ (calcTrace e a ++ writeTrace e a))

def suffixTrace (e : Env) (m : Lantern.Reference.Memory) (a : Args) (l : Site) :=
  row e a 28 :: (if code m a = Status.OK then middle e m a l ++ epilogue e a else epilogue e a)

set_option linter.constructorNameAsVariable false
structure Completed (e : Env) (m : Lantern.Reference.Memory) (a : Args) (l : Site) (t f : State) : Prop where
  size : code m a = Status.OK → (extra e m a l).length ≤ 462
  walk : DWalk e.prog e.mkEvent 0 t f (suffixTrace e m a l)
  ret : Returned e f
  result : GetBaseReward.result m a (f.readReg64 (argReg 0)).toNat f.mem.read8
  unchanged : ∀ p, ¬Within a.out 8 p → ¬stack e p → f.mem.read8 p = m p

  perm : ∀ p, f.mem.perm p = e.state.mem.perm p
  lazy : ∀ p, e.state.mem.isLazyFree p = false → f.mem.isLazyFree p = false

theorem complete (h : Layout e a l) (v : Admit e m a) (ent : Entry m a)
    (r : Resume e m a t) : ∃ f, Completed e m a l t f := by
  let br := i7 (early a) a.preset
  have fetch : e.prog.fetchMem t.mem t.pc = some br := by
    rw [r.pc]
    exact caller_fetchAt h.code ⟨7,by cases early a <;> cases a.preset <;> decide⟩ t.mem
      (h.code ▸ r.frame.loaded) _ (dec7 _ _ _ _ _)
  have event : e.mkEvent br t = row e a 28 := by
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
      simp [br,i7,Program.evalInst,execInstWithSvc,State.readReg,hz]

    obtain ⟨s,ready,len,lift⟩ := prepare h v r good
    obtain ⟨b,C,path,x9⟩ := lookup v ent ready
    have arithmetic : ∃ u, Cursor e m a u (tail (early a) a.preset+8) ∧ Prefix e b u (calcTrace e a) ∧
        u.readReg64 (.gpr 9#5) = addr (reward m a) := by
      by_cases hk : early a = true
      · exact calc_phase0 v ent hk C x9
      · exact calc_later v (by simpa using hk) C x9
    obtain ⟨u,cu,math,out⟩ := arithmetic
    obtain ⟨z,ex,wr,st,unch,mem₀,mz⟩ := publish v ent cu out
    obtain ⟨f,w,mem,reg,ret⟩ := endCall v ex
    have cfg : code m a = Status.OK := r.st.symm.trans good
    have sf : (f.readReg64 (argReg 0)).toNat = Status.OK := (congrArg BitVec.toNat reg).trans st
    have cont : Prefix e t.advancePC z (middle e m a l) :=
      Prefix.append lift (Prefix.append path (Prefix.append math wr))
    have walk := BaseReward.dwalk_flat_step_state r.run fetch rfl rfl step (cont _ _ w)
    refine ⟨f,fun _ => len,?_,ret,?_,?_,by rw [mem];exact ex.perm,by rw [mem];exact ex.lazy⟩
    · rw [event] at walk
      rw [suffixTrace,ite_eq_left cfg]
      exact walk
    · with_reducible refine GetBaseReward.finish (f:=f.mem.read8) ent (sf.trans cfg.symm) ?_ ?_
      · exact fun bad => (bad sf).elim
      intro _
      rw [mem,mz]
      exact BaseReward.holdsU64_write64 _ _ _ ent.balance.2.2.2.2.2.2.2.1 (rewardFit ent cfg)
    · rw [mem];exact unch
  · have hz := mt same.mp good
    let z := t.setPC (t.pc + addr (4*(count (early a) a.preset - 9)))
    have step : z = e.prog.evalInst br t := by
      simp [z,br,i7,Program.evalInst,execInstWithSvc,State.readReg,hz]
    have pc : z.pc = wrapperPC e (4*(tail (early a) a.preset+11)) := by
      change t.pc + addr _ = _
      rw [r.pc,BitVec.add_assoc]
      cases early a <;> cases a.preset <;> rfl
    have ex : Exit e a z := ⟨r.run,pc,r.sp,r.preserved,r.kept 0 (by decide),r.kept 1 (by decide),
      r.frame.perm,r.frame.lazy,r.frame.loaded⟩
    obtain ⟨f,w,mem,out,ret⟩ := endCall v ex
    have walk := BaseReward.dwalk_flat_step_state r.run fetch rfl rfl step w
    have cfg : code m a ≠ Status.OK := fun eq => good (r.st.trans eq)
    have st : (f.readReg64 (argReg 0)).toNat = code m a := (congrArg BitVec.toNat out).trans r.st
    have unchanged : ∀ p, ¬stack e p → f.mem.read8 p = m p :=
      fun p hp => by rw [mem];exact r.frame.preserved p hp
    refine ⟨f,fun eq => (cfg eq).elim,?_,ret,?_,fun p _ => unchanged p,by rw [mem];exact ex.perm,by rw [mem];exact ex.lazy⟩
    · rw [event] at walk
      rw [suffixTrace,ite_eq_right cfg]
      exact walk
    · with_reducible refine GetBaseReward.finish (f:=f.mem.read8) ent st ?_ ?_
      · exact fun _ p hp => unchanged p (fun hs => (v.entry.stackApart p hs).2.2 hp)
      · exact fun ok => (cfg (st.symm.trans ok)).elim

end Lantern.Proofs.ARM64.ValidatorReward
