import LanternProofs.ARM64.BaseReward.Compute

namespace Lantern.Proofs.ARM64.BaseReward

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.GetBaseRewardPerIncrement Lantern.Contract
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem


variable {e : Contract.Env} {m : Lantern.Reference.Memory} {a : Args}
    {l : Site} {t : Arm64.State}

theorem written {u f : Arm64.State} (h : Layout e a l) (v : Valid e m a) (ent : Entry m a)
    (r : RootDone e m a t) (arith : Computed e m a t u f) : Exit e f := by
  have fit : Fits a.out 8 := ent.balance.2.2.2.2.2.2.2.1
  have preserve (p : BitVec 64) (hp : p = e.state.sp - 48#64 ∨ p = e.state.sp - 40#64) :
      f.mem.read64 p = t.mem.read64 p := by
    rw [arith.mem]
    apply read64_write64_disjoint
    intro i hi j hj eq
    have hs := inFrame v (p := p) (hp.imp_right fun h => .inl h) i hi
    rw [eq] at hs
    exact (v.stackApart _ hs).2.2 (within_of_add fit hj)
  refine ⟨arith.run,arith.pc,arith.sp,arith.saved,(preserve _ (.inl rfl)).trans r.saved.fp,
    (preserve _ (.inr rfl)).trans r.saved.lr,?_,?_,?_⟩
  · intro p; rw [arith.mem,perm_write64]; exact r.perm p
  · intro p hp; rw [arith.mem]
    exact isLazyFree_write64_false _ _ _ _ (r.lazy p hp)
  · rw [arith.mem]
    exact codeLoaded_write64_outside (rootLoaded h v r) (progBounds h).1 (progBounds h).2 _ _ fit v.dataApart

def suffixTrace (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args) (l : Site) :=
  ⟨e.base + 20#64,e.state.sp - 48#64,[],none⟩ ::
    (if BalanceCall.status m a = Status.OK then rootTrace e.base e.state.sp l.root ++
       (rootBody e l (total m a) ++ (mathTrace a e.base e.state.sp ++ epilogue e.base e.state.sp))
     else epilogue e.base e.state.sp)

set_option linter.constructorNameAsVariable false in
structure Completed (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (l : Site) (t f : Arm64.State) : Prop where
  bound : BalanceCall.status m a = Status.OK → (rootBody e l (total m a)).length ≤ 459
  walk : DWalk e.prog e.mkEvent 0 t f
    (suffixTrace e m a l)
  ret : Returned e f
  result : GetBaseRewardPerIncrement.result m a (f.readReg64 (argReg 0)).toNat f.mem.read8
  perm : ∀ p, f.mem.perm p = e.state.mem.perm p
  lazy : ∀ p, e.state.mem.isLazyFree p = false → f.mem.isLazyFree p = false
  unchanged : ∀ p, ¬Within a.out 8 p → ¬stack e p → f.mem.read8 p = m p

set_option linter.constructorNameAsVariable false in
theorem complete (h : Layout e a l) (v : Valid e m a) (ent : Entry m a)
    (r : Resume e m a t) : ∃ f, Completed e m a l t f := by
  have fetch : e.prog.fetchMem t.mem t.pc = some i5 := by
    rw [r.pc]
    exact caller_fetchAt h.code ⟨5,by decide⟩ t.mem (h.code ▸ reloaded h v r) _ (dec5 _ _ _)
  have event : e.mkEvent i5 t = ⟨e.base + 20#64,e.state.sp - 48#64,[],none⟩ := by
    rw [h.events]
    dsimp only [mkEvent,lantern_get_total_active_balance.mkEvent,i5,dataAccesses]
    rw [r.pc,r.sp]
  have same : (t.readReg64 (.gpr 0#5) == 0#64) = true ↔
      (t.readReg64 (argReg 0)).toNat = Status.OK := by
    rw [beq_iff_eq]
    exact ⟨fun hz => congrArg BitVec.toNat hz,fun hz => BitVec.eq_of_toNat_eq hz⟩
  by_cases good : (t.readReg64 (argReg 0)).toNat = Status.OK
  · have hz := same.mpr good
    have step : t.advancePC = e.prog.evalInst i5 t := by
      simp [Program.evalInst,execInstWithSvc,State.readReg,hz]
    obtain ⟨s,pre,lift⟩ := callRoot h v r
    obtain ⟨u,root,bound,nested⟩ := rootRun h v r pre good
    obtain ⟨z,arith⟩ := compute h v ent root
    obtain ⟨f,w,mem,out,ret⟩ := endCall h v (written h v ent root arith)
    have walk := dwalk_flat_step_state r.run fetch rfl rfl step (lift _ _ (nested _ _ (arith.lift _ _ w)))
    have cfg : Lantern.Reference.BalanceCall.status m a = Status.OK := r.st.symm.trans good
    have st : (f.readReg64 (argReg 0)).toNat = Status.OK := (congrArg BitVec.toNat out).trans arith.status
    have fit : Fits a.out 8 := ent.balance.2.2.2.2.2.2.2.1
    refine ⟨f,fun _ => bound,?_,ret,?_,?_,?_,?_⟩
    · rw [event] at walk
      rw [suffixTrace,ite_eq_left cfg]
      exact walk
    · with_reducible refine Lantern.Reference.GetBaseRewardPerIncrement.finish (f := f.mem.read8) (st.trans cfg.symm) ?_ ?_
      · exact fun bad => (bad st).elim
      intro _
      rw [mem,arith.mem]
      exact holdsU64_write64 _ _ _ fit arith.small
    · rw [mem]; exact (written h v ent root arith).perm
    · rw [mem]; exact (written h v ent root arith).lazy
    · intro p hp hs
      rw [mem,arith.mem,read8_write64_outside _ _ fit _ _ hp,root.outside p hs]
  · have hz := mt same.mp good
    let z := t.setPC (t.pc + 48#64)
    have step : z = e.prog.evalInst i5 t := by
      simp [z,Program.evalInst,execInstWithSvc,State.readReg,hz]
    have pc : z.pc = e.base + 68#64 := by
      change t.pc + 48#64 = _
      rw [r.pc,BitVec.add_assoc]; rfl
    have ex : Exit e z := ⟨r.run,pc,r.sp,r.preserved,r.saved.fp,r.saved.lr,r.perm,r.lazy,reloaded (t := t) h v r⟩
    obtain ⟨f,w,mem,out,ret⟩ := endCall h v ex
    have walk := dwalk_flat_step_state r.run fetch rfl rfl step w
    have cfg : Lantern.Reference.BalanceCall.status m a ≠ Status.OK := fun eq => good (r.st.trans eq)
    have st : (f.readReg64 (argReg 0)).toNat = Lantern.Reference.BalanceCall.status m a :=
      (congrArg BitVec.toNat out).trans r.st
    have unchanged : ∀ p, ¬stack e p → f.mem.read8 p = m p :=
      fun p hp => by rw [mem]; exact r.outside p hp
    refine ⟨f,fun eq => (cfg eq).elim,?_,ret,?_,by rw [mem]; exact ex.perm,by rw [mem]; exact ex.lazy,fun p _ => unchanged p⟩
    · rw [event] at walk
      rw [suffixTrace,ite_eq_right cfg]
      exact walk
    · with_reducible refine Lantern.Reference.GetBaseRewardPerIncrement.finish (f := f.mem.read8) st ?_ ?_
      · exact fun _ p hp => unchanged p (fun hs => (v.stackApart p hs).2.2 hp)
      · exact fun ok => (cfg (st.symm.trans ok)).elim

end Lantern.Proofs.ARM64.BaseReward
