import LanternProofs.ARM64.BuilderPaymentQuorum.Compute

namespace Lantern.Proofs.ARM64.BuilderPaymentQuorum

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.BuilderPaymentQuorum Lantern.Contract
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem


variable {k : Preset} {e : Contract.Env} {m : Lantern.Reference.Memory} {a : Args}
    {l : Site} {t : Arm64.State}

theorem written {u f : Arm64.State} (h : Layout k e a l) (v : Valid k e m a) (ent : Entry m a)
    (r : Resume e m a t) (arith : Computed k e m a t u f) : Exit e f := by
  have fit : Fits a.out 8 := ent.balance.2.2.2.2.2.2.2.1
  refine ⟨arith.run,arith.pc,arith.sp,arith.x18,?_,?_,?_,?_⟩
  · intro n hn
    rw [arith.mem,read64_write64_disjoint]
    · exact r.saved n hn
    intro i hi j hj eq
    have hs := cellIn v n (by omega) i hi
    rw [eq] at hs
    exact (v.stackApart _ hs).2.2 (within_of_add fit hj)
  · intro p; rw [arith.mem,perm_write64]; exact r.perm p
  · intro p hp; rw [arith.mem]
    exact isLazyFree_write64_false _ _ _ _ (r.lazy p hp)
  · rw [arith.mem]
    exact codeLoaded_write64_outside (reloaded h v r) (progBounds h).1 (progBounds h).2 _ _ fit v.dataApart

def suffixTrace (k : Preset) (a : Args) (base sp : BitVec 64) (st : Nat) :=
  ⟨base + 40#64,sp - 112#64,[],none⟩ ::
    (if st = Status.OK then loadTrace base sp ++ (mathTrace k a base sp ++ epilogue base sp)
     else epilogue base sp)

set_option linter.constructorNameAsVariable false in
structure Completed (k : Preset) (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (t f : Arm64.State) : Prop where
  walk : DWalk e.prog e.mkEvent 0 t f
    (suffixTrace k a e.base e.state.sp (Lantern.Reference.BalanceCall.status m a))
  ret : Returned e f
  result : BuilderPaymentQuorum.result m a (f.readReg64 (argReg 0)).toNat f.mem.read8
  perm : ∀ p, f.mem.perm p = e.state.mem.perm p
  lazy : ∀ p, e.state.mem.isLazyFree p = false → f.mem.isLazyFree p = false
  unchanged : ∀ p, ¬Within a.out 8 p → ¬stack e p → f.mem.read8 p = m p

set_option linter.constructorNameAsVariable false in
theorem complete (h : Layout k e a l) (v : Valid k e m a) (ent : Entry m a)
    (r : Resume e m a t) : ∃ f, Completed k e m a t f := by
  have fetch : e.prog.fetchMem t.mem t.pc = some i10 := by
    rw [r.pc]
    exact caller_fetchAt h.code ⟨10,by decide⟩ t.mem (h.code ▸ reloaded h v r) _ (dec10 k _ _)
  have event : e.mkEvent i10 t = ⟨e.base + 40#64,e.state.sp - 112#64,[],none⟩ := by
    rw [h.events]
    dsimp only [mkEvent,lantern_get_total_active_balance.mkEvent,i10,dataAccesses]
    rw [r.pc,r.sp]
  have same : (t.readReg64 (.gpr 0#5) == 0#64) = true ↔
      (t.readReg64 (argReg 0)).toNat = Status.OK := by
    rw [beq_iff_eq]
    exact ⟨fun hz => congrArg BitVec.toNat hz,fun hz => BitVec.eq_of_toNat_eq hz⟩
  by_cases good : (t.readReg64 (argReg 0)).toNat = Status.OK
  · have hz := same.mpr good
    have step : t.advancePC = e.prog.evalInst i10 t := by
      simp [Program.evalInst,execInstWithSvc,State.readReg,hz]
    obtain ⟨u,ld⟩ := load h v ent r good
    obtain ⟨z,arith⟩ := compute h v ent r good ld
    obtain ⟨f,w,mem,out,ret⟩ := endCall h v (written h v ent r arith)
    have walk := dwalk_flat_step_state r.run fetch rfl rfl step (ld.lift _ _ (arith.lift _ _ w))
    have cfg : Lantern.Reference.BalanceCall.status m a = Status.OK := r.st.symm.trans good
    have st : (f.readReg64 (argReg 0)).toNat = Status.OK := (congrArg BitVec.toNat out).trans arith.status
    have fit : Fits a.out 8 := ent.balance.2.2.2.2.2.2.2.1
    refine ⟨f,?_,ret,?_,?_,?_,?_⟩
    · rw [event] at walk
      rw [suffixTrace,ite_eq_left cfg]
      exact walk
    · with_reducible refine Lantern.Reference.BuilderPaymentQuorum.finish (f := f.mem.read8) (st.trans cfg.symm) ?_ ?_
      · exact fun bad => (bad st).elim
      intro _
      rw [mem,arith.mem]
      exact holdsU64_write64 _ _ _ fit arith.small
    · rw [mem]; exact (written h v ent r arith).perm
    · rw [mem]; exact (written h v ent r arith).lazy
    · intro p hp hs
      rw [mem,arith.mem,read8_write64_outside _ _ fit _ _ hp,r.outside p hs]
  · have hz := mt same.mp good
    let z := t.setPC (t.pc + 44#64)
    have step : z = e.prog.evalInst i10 t := by
      simp [z,Program.evalInst,execInstWithSvc,State.readReg,hz]
    have pc : z.pc = e.base + 84#64 := by
      change t.pc + 44#64 = _
      rw [r.pc,BitVec.add_assoc]; rfl
    have ex : Exit e z := ⟨r.run,pc,r.sp,r.x18,r.saved,r.perm,r.lazy,reloaded (t := t) h v r⟩
    obtain ⟨f,w,mem,out,ret⟩ := endCall h v ex
    have walk := dwalk_flat_step_state r.run fetch rfl rfl step w
    have cfg : Lantern.Reference.BalanceCall.status m a ≠ Status.OK := fun eq => good (r.st.trans eq)
    have st : (f.readReg64 (argReg 0)).toNat = Lantern.Reference.BalanceCall.status m a :=
      (congrArg BitVec.toNat out).trans r.st
    have unchanged : ∀ p, ¬stack e p → f.mem.read8 p = m p :=
      fun p hp => by rw [mem]; exact r.outside p hp
    refine ⟨f,?_,ret,?_,by rw [mem]; exact ex.perm,by rw [mem]; exact ex.lazy,fun p _ => unchanged p⟩
    · rw [event] at walk
      rw [suffixTrace,ite_eq_right cfg]
      exact walk
    · with_reducible refine Lantern.Reference.BuilderPaymentQuorum.finish (f := f.mem.read8) st ?_ ?_
      · exact fun _ p hp => unchanged p (fun hs => (v.stackApart p hs).2.2 hp)
      · exact fun ok => (cfg (st.symm.trans ok)).elim

end Lantern.Proofs.ARM64.BuilderPaymentQuorum
