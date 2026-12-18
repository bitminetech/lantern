import LanternProofs.ARM64.ActivationChurn.Compute

namespace Lantern.Proofs.ARM64.ActivationChurn

open Lantern.Proofs.ARM64.BalanceChurn (bv64_sub_off_add_j_toNat codeLoaded_write64_outside dwalk_flat_step_state holdsU64_write64 read64_write64_disjoint within_of_add)
open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.ActivationChurn Lantern.Contract
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem


variable {k : Kind} {e : Contract.Env} {m : Lantern.Reference.Memory} {a : Args}
    {l : Site} {t : Arm64.State}

theorem inFrame (v : Valid k e m a) {p : BitVec 64} (hp : p = e.state.sp - 48#64 ∨
    p = e.state.sp - 40#64 ∨ p = e.state.sp - 32#64 ∨ p = e.state.sp - 24#64 ∨ p = e.state.sp - 16#64 ∨ p = e.state.sp - 8#64) :
    ∀ j < 8, stack e (p + BitVec.ofNat 64 j) := by
  intro j hj
  have room := v.stackRoom
  unfold stack; rw [v.stackBytes]
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
  · have hn := bv64_sub_off_add_j_toNat e.state.sp (by omega) 48 (by decide) (by decide) j hj
    change (e.state.sp - 48#64 + BitVec.ofNat 64 j).toNat = _ at hn
    omega
  · have hn := bv64_sub_off_add_j_toNat e.state.sp (by omega) 40 (by decide) (by decide) j hj
    change (e.state.sp - 40#64 + BitVec.ofNat 64 j).toNat = _ at hn
    omega
  · have hn := bv64_sub_off_add_j_toNat e.state.sp (by omega) 32 (by decide) (by decide) j hj
    change (e.state.sp - 32#64 + BitVec.ofNat 64 j).toNat = _ at hn
    omega
  · have hn := bv64_sub_off_add_j_toNat e.state.sp (by omega) 24 (by decide) (by decide) j hj
    change (e.state.sp - 24#64 + BitVec.ofNat 64 j).toNat = _ at hn
    omega
  · have hn := bv64_sub_off_add_j_toNat e.state.sp (by omega) 16 (by decide) (by decide) j hj
    change (e.state.sp - 16#64 + BitVec.ofNat 64 j).toNat = _ at hn
    omega

  · have hn := bv64_sub_off_add_j_toNat e.state.sp (by omega) 8 (by decide) (by decide) j hj
    change (e.state.sp - 8#64 + BitVec.ofNat 64 j).toNat = _ at hn
    omega

def delta (k : Kind) : BitVec 64 := match k with | .balance => 36 | .exit => 32
abbrev branch (k : Kind) : Instr := .cbz .W64 true (.gpr 0#5) (delta k)

theorem written {u f : Arm64.State} (h : Layout k e a l) (v : Valid k e m a) (ent : Entry k m a)
    (r : Resume k e m a t) (arith : Computed k e m a t u f) : Exit k e f := by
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
    exact codeLoaded_write64_outside (reloaded h v r) (progBounds h).1 (progBounds h).2 _ _ fit v.dataApart

def suffixTrace (k : Kind) (a : Args) (base sp : BitVec 64) (st : Nat) :=
  ⟨base + BitVec.ofNat 64 (resumePC k),sp - 48#64,[],none⟩ ::
    (if st = Status.OK then loadTrace k base sp ++ (mathTrace k a base sp ++ epilogue k base sp)
     else epilogue k base sp)

set_option linter.constructorNameAsVariable false in
structure Completed (k : Kind) (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (t f : Arm64.State) : Prop where
  walk : DWalk e.prog e.mkEvent 0 t f
    (suffixTrace k a e.base e.state.sp (Lantern.Reference.BalanceCall.status m a.toBalance))
  ret : Returned e f
  result : ActivationChurn.result k m a (f.readReg64 (argReg 0)).toNat f.mem.read8
  unchanged : ∀ p, ¬Within a.out 8 p → ¬stack e p → f.mem.read8 p = m p
  perm : ∀ p, f.mem.perm p = e.state.mem.perm p
  lazy : ∀ p, e.state.mem.isLazyFree p = false → f.mem.isLazyFree p = false

set_option linter.constructorNameAsVariable false in
theorem complete (h : Layout k e a l) (v : Valid k e m a) (ent : Entry k m a)
    (r : Resume k e m a t) : ∃ f, Completed k e m a t f := by
  have fetch : e.prog.fetchMem t.mem t.pc = some (branch k) := by
    rw [r.pc]
    cases k
    · exact caller_fetchAt h.code ⟨6,by decide⟩ t.mem (h.code ▸ reloaded h v r) _ (BalanceCode.dec6 _ _)
    · exact caller_fetchAt h.code ⟨5,by decide⟩ t.mem (h.code ▸ reloaded h v r) _ (ExitCode.dec5 _ _)
  have event : e.mkEvent (branch k) t = ⟨e.base + BitVec.ofNat 64 (resumePC k),e.state.sp - 48#64,[],none⟩ := by
    rw [h.events]
    dsimp only [mkEvent,lantern_get_total_active_balance.mkEvent,branch,dataAccesses]
    rw [r.pc,r.sp]
  have same : (t.readReg64 (.gpr 0#5) == 0#64) = true ↔
      (t.readReg64 (argReg 0)).toNat = Status.OK := by
    rw [beq_iff_eq]
    exact ⟨fun hz => congrArg BitVec.toNat hz,fun hz => BitVec.eq_of_toNat_eq hz⟩
  by_cases good : (t.readReg64 (argReg 0)).toNat = Status.OK
  · have hz := same.mpr good
    have step : t.advancePC = e.prog.evalInst (branch k) t := by
      simp [Program.evalInst,execInstWithSvc,State.readReg,hz]
    obtain ⟨u,ld⟩ := load h v ent r good
    obtain ⟨z,arith⟩ := compute h v ent r good ld
    obtain ⟨f,w,mem,out,ret⟩ := endCall h v (written h v ent r arith)
    have walk := dwalk_flat_step_state r.run fetch rfl rfl step (ld.lift _ _ (arith.lift _ _ w))
    have cfg : Lantern.Reference.BalanceCall.status m a.toBalance = Status.OK := r.st.symm.trans good
    have st : (f.readReg64 (argReg 0)).toNat = Status.OK := (congrArg BitVec.toNat out).trans arith.status
    have fit : Fits a.out 8 := ent.balance.2.2.2.2.2.2.2.1
    have exit := written h v ent r arith
    refine ⟨f,?_,ret,?_,?_,by rw [mem];exact exit.perm,by rw [mem];exact exit.lazy⟩
    · rw [event] at walk
      rw [suffixTrace,ite_eq_left cfg]
      exact walk
    · with_reducible refine Lantern.Reference.ActivationCall.finish (f := f.mem.read8) (st.trans cfg.symm) ent ?_ ?_
      · exact fun bad => (bad st).elim
      intro _
      rw [mem,arith.mem]
      exact holdsU64_write64 _ _ _ fit arith.small
    · intro p hp hs
      rw [mem,arith.mem,read8_write64_outside _ _ fit _ _ hp,r.outside p hs]
  · have hz := mt same.mp good
    let z := t.setPC (t.pc + delta k)
    have step : z = e.prog.evalInst (branch k) t := by
      simp [z,Program.evalInst,execInstWithSvc,State.readReg,hz]
    have pc : z.pc = e.base + BitVec.ofNat 64 (tailPC k) := by
      change t.pc + delta k = _
      rw [r.pc,BitVec.add_assoc]; cases k <;> rfl
    have ex : Exit k e z := ⟨r.run,pc,r.sp,r.preserved,r.saved.fp,r.saved.lr,r.perm,r.lazy,reloaded (t := t) h v r⟩
    obtain ⟨f,w,mem,out,ret⟩ := endCall h v ex
    have walk := dwalk_flat_step_state r.run fetch rfl rfl step w
    have cfg : Lantern.Reference.BalanceCall.status m a.toBalance ≠ Status.OK := fun eq => good (r.st.trans eq)
    have st : (f.readReg64 (argReg 0)).toNat = Lantern.Reference.BalanceCall.status m a.toBalance :=
      (congrArg BitVec.toNat out).trans r.st
    have unchanged : ∀ p, ¬stack e p → f.mem.read8 p = m p :=
      fun p hp => by rw [mem]; exact r.outside p hp
    refine ⟨f,?_,ret,?_,fun p _ => unchanged p,by rw [mem];exact ex.perm,by rw [mem];exact ex.lazy⟩
    · rw [event] at walk
      rw [suffixTrace,ite_eq_right cfg]
      exact walk
    · with_reducible refine Lantern.Reference.ActivationCall.finish (f := f.mem.read8) st ent ?_ ?_
      · exact fun _ p hp => unchanged p (fun hs => (v.stackApart p hs).2.2 hp)
      · exact fun ok => (cfg (st.symm.trans ok)).elim

end Lantern.Proofs.ARM64.ActivationChurn
