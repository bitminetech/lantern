import LanternProofs.ARM64.ActivationChurn.Enter

namespace Lantern.Proofs.ARM64.ActivationChurn

open Lantern.Proofs.ARM64.BalanceChurn (bv64_sub_off_add_j_toNat dwalk_compose_call within_of_add)
open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.ActivationChurn Lantern.Contract
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem


variable {k : Kind} {e : Contract.Env} {m : Lantern.Reference.Memory} {a : Args}
    {l : Site} {s : Arm64.State}


def readTrace (k : Kind) (viewer : Contract.Env) (m : Lantern.Reference.Memory) (a : Args) :=
  Lantern.Proofs.ARM64.BalanceChurn.accesses viewer k m a

def pcTrace (k : Kind) (e : Contract.Env) (l : Site) (m : Lantern.Reference.Memory) (a : Args) :=
  (Lantern.Proofs.ARM64.BalanceChurn.preTrace l.target (e.state.sp - 48#64) l.callee).map Event.pc ++
    (Lantern.Proofs.ARM64.BalanceChurn.pcTrace l.toSite m a ++
      (Lantern.Proofs.ARM64.BalanceChurn.suffixTrace k a l.target (e.state.sp - 48#64) (Lantern.Reference.BalanceCall.status m a.toBalance)).map Event.pc)

structure Resume (k : Kind) (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args) (t : Arm64.State) : Prop where
  run : t.status = .Running
  pc : t.pc = e.base + BitVec.ofNat 64 (resumePC k)
  sp : t.sp = e.state.sp - 48#64
  preserved : ∀ j, 18 ≤ j → j ≤ 28 → t.readReg64 (argReg j) = e.state.readReg64 (argReg j)
  saved : Saved k e a t.mem
  perm : ∀ p, t.mem.perm p = e.state.mem.perm p
  lazy : ∀ p, e.state.mem.isLazyFree p = false → t.mem.isLazyFree p = false
  outside : ∀ p, ¬stack e p → t.mem.read8 p = m p
  st : (t.readReg64 (argReg 0)).toNat = Lantern.Reference.BalanceCall.status m a.toBalance
  result : (t.readReg64 (argReg 0)).toNat = Status.OK →
    HoldsU64 t.mem.read8 (tmp k e) (Lantern.Reference.BalanceChurn.rounded k m a)

structure Invocation (k : Kind) (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args) (l : Site)
    (t : Arm64.State) (tr : List Event) : Prop where
  post : Resume k e m a t
  reads : ∀ viewer, (∀ p, stack e p → stack viewer p) → dataBytes viewer false tr = readTrace k viewer m a
  writes : ∀ viewer, (∀ p, stack e p → stack viewer p) → dataBytes viewer true tr = []
  calls : Contract.calls e tr = ["lantern_get_total_active_balance","lantern_get_current_epoch","lantern_compute_epoch_at_slot"]
  stack : stackUse e tr ≤ 160
  steps : tr.length ≤ Lantern.Proofs.ARM64.BalanceChurn.stepBound m a
  pc : tr.map Event.pc = pcTrace k e l m a
  lift : ∀ f ev, DWalk e.prog e.mkEvent 0 t f ev →
    DWalk e.prog e.mkEvent 0 e.state f (preTrace k e.base e.state.sp l.target ++ (tr ++ ev))

private theorem restore (v : Valid k e m a) (pre : Pre k e a l s) (t : Arm64.State)
    (unch : ∀ p, ¬Within (tmp k e) 8 p → ¬stack (child k e l s) p → t.mem.read8 p = s.mem.read8 p) :
    Saved k e a t.mem := by
  have room := v.stackRoom
  have db := distBounds k
  have high := spNat v pre
  have read (d : Nat) (hd : dist k + 8 ≤ d) (ub : d ≤ 48) :
      t.mem.read64 (e.state.sp - BitVec.ofNat 64 d) = s.mem.read64 (e.state.sp - BitVec.ofNat 64 d) := by
    let b := e.state.sp - BitVec.ofNat 64 d
    have eq (j : Nat) (hj : j < 8) : t.mem.read8 (b + BitVec.ofNat 64 j) = s.mem.read8 (b + BitVec.ofNat 64 j) := by
      have hn := bv64_sub_off_add_j_toNat e.state.sp (by omega) d (by omega) ub j hj
      change (b + BitVec.ofNat 64 j).toNat = _ at hn
      apply unch
      · unfold Within; rw [tmpNat v]; omega
      · intro hp
        have : (b + BitVec.ofNat 64 j).toNat < s.sp.toNat := hp.2
        omega
    change t.mem.read64 b = s.mem.read64 b
    unfold Arm64.Memory.read64
    have eq0 : t.mem.read8 (b + 0#64) = s.mem.read8 (b + 0#64) := eq 0 (by cases k <;> decide)
    rw [eq0,eq 1 (by cases k <;> decide),eq 2 (by cases k <;> decide),eq 3 (by cases k <;> decide),eq 4 (by cases k <;> decide),eq 5 (by cases k <;> decide),
      eq 6 (by cases k <;> decide),eq 7 (by cases k <;> decide)]
  exact ⟨(read 48 (by cases k <;> decide) (by cases k <;> decide)).trans pre.saved.fp,
    (read 40 (by cases k <;> decide) (by cases k <;> decide)).trans pre.saved.lr,
    (read (cfgDist k) (by cases k <;> decide) (by cases k <;> decide)).trans pre.saved.cfg,
    (read (outDist k) (by cases k <;> decide) (by cases k <;> decide)).trans pre.saved.dst⟩



set_option linter.constructorNameAsVariable false in
set_option maxHeartbeats 600000 in
private theorem resumed {t : Arm64.State} {tr : List Event} (v : Valid k e m a) (pre : Pre k e a l s)
    (inp : Lantern.Reference.ActivationCall.Inputs k m s.mem.read8 a)
    (walk : DWalk (child k e l s).prog (child k e l s).mkEvent 0 s t tr)
    (en : Lantern.Reference.BalanceChurn.Entry k s.mem.read8 (args k e a))
    (ok : Lantern.Reference.BalanceChurn.result k s.mem.read8 (args k e a) (t.readReg64 (argReg 0)).toNat t.mem.read8)
    (unch : ∀ p, ¬Within (tmp k e) 8 p → ¬stack (child k e l s) p → t.mem.read8 p = s.mem.read8 p)
    (pe : ∀ p, t.mem.perm p = s.mem.perm p)
    (la : ∀ p, s.mem.isLazyFree p = false → t.mem.isLazyFree p = false)
    (ret : Returned (child k e l s) t) : Resume k e m a t := by
  have res : (t.readReg64 (argReg 0)).toNat = Lantern.Reference.BalanceCall.status m a.toBalance ∧
      ((t.readReg64 (argReg 0)).toNat = Status.OK → HoldsU64 t.mem.read8 (tmp k e) (Lantern.Reference.BalanceChurn.rounded k m a)) := by
    with_reducible
      simp only [args] at ok en
      exact inp.returned (tmp := tmp k e) (code := (t.readReg64 (argReg 0)).toNat) (f := t.mem.read8) en ok
  have post : Resume k e m a t := by
    have pc : t.pc = s.readReg64 (argReg 30) := ret.1
    have sp : t.sp = s.sp := ret.2.1
    refine ⟨walk.alive,pc.trans pre.lr,sp.trans pre.sp,?_,restore v pre t unch,
      fun p => (pe p).trans (pre.perm p),fun p hp => la p (pre.lazy p hp),?_,res.1,res.2⟩
    · intro j lo hi
      apply Eq.trans _ (pre.rest j (by omega) hi)
      by_cases j18 : j = 18
      · subst j; exact ret.2.2.2
      · exact ret.2.2.1 j (by omega) (by omega)
    · intro p hp
      rw [unch p (fun ht => hp (tmpIn v p ht)) (fun hs => hp (stackSub v pre p hs)),
        pre.outside p hp,v.memory p]
  exact post


private theorem noWrites {viewer : Contract.Env} (incl : ∀ p, stack e p → stack viewer p) {tr : List Event} (v : Valid k e m a) (ent : Entry k m a)
    (h : Layout k e a l)
    (wr : dataBytes viewer true tr = Lantern.Proofs.ARM64.BalanceChurn.stores viewer s.mem.read8 (args k e a)) :
    dataBytes viewer true tr = [] := by
  rw [wr]
  unfold Lantern.Proofs.ARM64.BalanceChurn.stores
  split
  · apply List.filter_eq_nil_iff.mpr
    intro p hp
    simp only [List.mem_map,List.mem_range] at hp
    obtain ⟨j,hj,rfl⟩ := hp
    have hs := tmpIn v _ (within_of_add (tmpSlot h v ent).fits hj)
    change ¬Lantern.Proofs.ARM64.BalanceChurn.visible viewer (addr (tmp k e) + BitVec.ofNat 64 j) = true
    simp [Lantern.Proofs.ARM64.BalanceChurn.visible,incl _ hs]
  · rfl

theorem statusEq {n : Lantern.Reference.Memory} (inp : Lantern.Reference.ActivationCall.Inputs k m n a) (u : Nat) :
    Lantern.Reference.BalanceCall.status m a.toBalance = Lantern.Reference.BalanceCall.status n (Lantern.Reference.ActivationCall.redirect a u).toBalance := by
  change _ = Lantern.Reference.BalanceCall.status n (Lantern.Reference.BalanceCall.redirect a.toBalance u)
  unfold Lantern.Reference.BalanceCall.status
  rw [Lantern.Reference.BalanceCall.redirected_sum,inp.base.scratch,inp.base.required,inp.base.total]
  rfl

private theorem samePC (inp : Lantern.Reference.ActivationCall.Inputs k m s.mem.read8 a) :
    Lantern.Proofs.ARM64.BalanceChurn.pcTrace l.toSite m a = Lantern.Proofs.ARM64.BalanceChurn.pcTrace l.toSite s.mem.read8 (args k e a) := by
  let b := (args k e a).toBalance
  unfold Lantern.Proofs.ARM64.BalanceChurn.pcTrace
  dsimp only
  have sq : GetTotalActiveBalance.scratchSize m a.toBalance =
      GetTotalActiveBalance.scratchSize s.mem.read8 b := inp.base.scratch
  have rq : GetTotalActiveBalance.requiredScratchSize m a.toBalance =
      GetTotalActiveBalance.requiredScratchSize s.mem.read8 b := inp.base.required
  have ov : decide (lantern_get_total_active_balance.overflows m a.toBalance) = decide (lantern_get_total_active_balance.overflows s.mem.read8 b) := by
    rw [decide_eq_decide]
    unfold lantern_get_total_active_balance.overflows
    rw [inp.base.total]
    exact Iff.of_eq (congrArg (fun z => 2 ^ 64 ≤ z)
      (Lantern.Reference.BalanceCall.redirected_sum s.mem.read8 a.toBalance (tmp k e)).symm)
  rw [sq,rq,ov,Lantern.Proofs.ARM64.BalanceChurn.visitsEq (c := b) inp.base rfl rfl]
  rfl



theorem suffixPC (k : Kind) (a b : Args) (x y : BitVec 64) (st : Nat) :
    (Lantern.Proofs.ARM64.BalanceChurn.suffixTrace k a x y st).map Event.pc = (Lantern.Proofs.ARM64.BalanceChurn.suffixTrace k b x y st).map Event.pc := by
  unfold Lantern.Proofs.ARM64.BalanceChurn.suffixTrace
  split <;> rfl

set_option linter.constructorNameAsVariable false in
set_option maxHeartbeats 1000000 in
theorem invoke (h : Layout k e a l) (v : Valid k e m a) (ent : Entry k m a)
    (pre : Pre k e a l s) : ∃ t tr, Invocation k e m a l t tr := by
  obtain ⟨ce,ca,lk⟩ := enter h v ent pre
  let c := child k e l s
  let b := args k e a
  have inp := inputEq v ent pre

  obtain ⟨t,tr,walk,ret,obs,unch,pe,la,ok⟩ :=
    Lantern.Proofs.ARM64.BalanceChurn.evalIn lk ca ce e (stackSub v pre)
  have count : GetTotalActiveBalance.validatorsCount m a.toBalance =
      GetTotalActiveBalance.validatorsCount s.mem.read8 b.toBalance := inp.base.count
  have post := resumed v pre inp (t := t) (tr := tr) walk ce ok unch pe la ret
  refine ⟨t,tr,post,?_,?_,obs.calls,?_,?_,?_,?_⟩
  · intro viewer inc
    obtain ⟨u,ys,w,_,o,_⟩ := Lantern.Proofs.ARM64.BalanceChurn.evalIn lk ca ce viewer
      (fun p hp => inc p (stackSub v pre p hp))
    obtain ⟨rfl,rfl⟩ := DWalk.unique walk w
    rw [o.reads]
    unfold readTrace Lantern.Proofs.ARM64.BalanceChurn.accesses Lantern.Proofs.ARM64.BalanceChurn.readTrace
    rw [Lantern.Proofs.ARM64.BalanceChurn.readEq (c := b.toBalance) inp.base rfl rfl rfl,statusEq inp (tmp k e)]
    rfl
  · intro viewer inc
    obtain ⟨u,ys,w,_,o,_⟩ := Lantern.Proofs.ARM64.BalanceChurn.evalIn lk ca ce viewer
      (fun p hp => inc p (stackSub v pre p hp))
    obtain ⟨rfl,rfl⟩ := DWalk.unique walk w
    exact noWrites (s := s) inc v ent h o.writes
  · apply stackUse_le_of_all
    intro ev hev
    have st : (s.sp - ev.low).toNat ≤ 112 :=
      Lantern.Proofs.ARM64.BalanceChurn.mem_stackUse_le_of_foldl (e := c) (evs := tr) (bound := 112) obs.stack ev hev
    have eq : s.sp = e.state.sp - 48#64 := pre.sp
    rw [eq] at st
    bv_omega
  · have bound : tr.length ≤ Lantern.Proofs.ARM64.BalanceChurn.stepBound s.mem.read8 b := obs.steps
    unfold Lantern.Proofs.ARM64.BalanceChurn.stepBound lantern_get_total_active_balance.stepBound at bound ⊢
    rw [count]
    exact bound

  · rw [obs.control]
    unfold Lantern.Proofs.ARM64.BalanceChurn.control pcTrace
    change (Lantern.Proofs.ARM64.BalanceChurn.preTrace l.target s.sp l.callee).map Event.pc ++
      (Lantern.Proofs.ARM64.BalanceChurn.pcTrace l.toSite s.mem.read8 b ++
        (Lantern.Proofs.ARM64.BalanceChurn.suffixTrace k b l.target s.sp (Lantern.Reference.BalanceCall.status s.mem.read8 b.toBalance)).map Event.pc) = _
    rw [pre.sp,samePC (s := s) (e := e) (l := l) inp,statusEq inp (tmp k e),suffixPC k b a]
    <;> rfl
  · intro f ev cont
    apply pre.lift
    rw [h.code,h.events]
    exact dwalk_compose_call (Nat.le_refl 1) (w1 := Lantern.Proofs.ARM64.BalanceChurn.linkedWords k l.target l.callee)
      (base1 := l.target) walk (by rw [← h.code,← h.events]; exact cont)


end Lantern.Proofs.ARM64.ActivationChurn
