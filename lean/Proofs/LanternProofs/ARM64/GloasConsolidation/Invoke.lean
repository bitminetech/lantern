import LanternProofs.ARM64.GloasConsolidation.Enter

namespace Lantern.Proofs.ARM64.GloasConsolidation

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.GloasConsolidation Lantern.Contract
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem


variable {k : Kind} {e : Contract.Env} {m : Lantern.Reference.Memory} {a : Args}
    {l : Site} {s : Arm64.State}

theorem mem_stackUse_le_of_foldl {e : Contract.Env} {evs : List Event} {bound : Nat}
    (h : Contract.stackUse e evs ≤ bound) :
    ∀ ev ∈ evs, (e.state.sp - ev.low).toNat ≤ bound := by
  have aux : ∀ (l : List Event) (acc : Nat),
      (l.map fun ev => (e.state.sp - ev.low).toNat).foldl max acc ≤ bound →
      ∀ ev ∈ l, (e.state.sp - ev.low).toNat ≤ bound := by
    intro l acc hfold ev hev
    induction l generalizing acc with
    | nil => cases hev
    | cons x xs ih =>
      simp only [List.map_cons, List.foldl_cons] at hfold
      have hmax_le : ∀ (ys : List Nat) (a : Nat), a ≤ ys.foldl max a := by
        intro ys; induction ys with
        | nil => intro a; exact Nat.le_refl _
        | cons y ys ihy =>
          intro a; simp only [List.foldl_cons]
          exact Nat.le_trans (Nat.le_max_left a y) (ihy (max a y))
      rcases List.mem_cons.mp hev with rfl | hmem
      · exact Nat.le_trans (Nat.le_max_right acc _) (Nat.le_trans (hmax_le _ _) hfold)
      · exact ih _ hfold hmem
  exact aux evs 0 h


def readTrace (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args) :=
  ((lantern_get_total_active_balance.fullReads m a.toBalance).flatMap DataAccess.addresses).filter
    (fun p => !decide (stack e p) && !decide (image e p))

def pcTrace (l : Site) (m : Lantern.Reference.Memory) (a : Args) :=
  let b := a.toBalance
  lantern_get_total_active_balance.controlPCs l.callee l.epoch l.slot a.preset
    (decide (GetTotalActiveBalance.scratchSize m b < GetTotalActiveBalance.requiredScratchSize m b))
    (decide (lantern_get_total_active_balance.overflows m b))
    (GetTotalActiveBalance.checkedVisits m b 0 0 (GetTotalActiveBalance.validatorsCount m b))

open GetTotalActiveBalance in
theorem visitsEq {m n : Lantern.Reference.Memory} {b c : GetTotalActiveBalance.Args}
    (hb : Lantern.Reference.BalanceCall.Inputs m n b) (st : b.state = c.state) (pr : b.preset = c.preset) :
    checkedVisits m b 0 0 (validatorsCount m b) = checkedVisits n c 0 0 (validatorsCount n c) := by
  have vc : validatorsCount m b = validatorsCount n c := by
    rw [hb.count]; unfold validatorsCount; rw [st,pr]
  have num : checkedVisits m b 0 0 (validatorsCount m b) =
      checkedVisits n c 0 0 (validatorsCount n c) := by
    rw [hb.visits]
    have eq : ∀ len i acc, checkedVisits n b i acc len = checkedVisits n c i acc len := by
      intro len
      induction len with
      | zero => intros; rfl
      | succ len ih =>
        intro i acc
        have act : isActiveAt n b i = isActiveAt n c i := by
          unfold isActiveAt validatorActivationEpoch validatorExitEpoch currentEpoch
          simp only [st,pr]
        have eff : validatorEffectiveBalance n b i = validatorEffectiveBalance n c i := by
          unfold validatorEffectiveBalance; simp only [st,pr]
        rw [checkedVisits,checkedVisits,act,eff,ih]
    rw [eq,← hb.count,vc]
  exact num

open GetTotalActiveBalance in
theorem readEq {m n : Lantern.Reference.Memory} {b c : GetTotalActiveBalance.Args}
    (hb : Lantern.Reference.BalanceCall.Inputs m n b) (st : b.state = c.state) (pr : b.preset = c.preset)
    (sc : b.scratch = c.scratch) :
    lantern_get_total_active_balance.fullReads m b = lantern_get_total_active_balance.fullReads n c := by
  have vc : validatorsCount m b = validatorsCount n c := by
    rw [hb.count]; unfold validatorsCount; rw [st,pr]
  have ss : scratchSize m b = scratchSize n c := by
    rw [hb.scratch]; unfold scratchSize; rw [sc]
  have rs : requiredScratchSize m b = requiredScratchSize n c := by
    unfold requiredScratchSize; rw [vc]
  have num := visitsEq hb st pr
  have addrEq (i : Nat) : validatorAddr m b i = validatorAddr n c i := by
    have off := hb.offset
    unfold validatorsPartOffset at off
    unfold validatorAddr validatorAddrAt
    rw [off,st,pr]
  have lr : ∀ len i, lantern_get_total_active_balance.loopReads m b i len = lantern_get_total_active_balance.loopReads n c i len := by
    intro len
    induction len with
    | zero => intros; rfl
    | succ len ih =>
      intro i
      simp only [lantern_get_total_active_balance.loopReads,lantern_get_total_active_balance.iterReads,addrEq,ih]
  unfold lantern_get_total_active_balance.fullReads
  rw [ss,rs,num,lr,st,sc,pr]

structure Resume (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args) (t : Arm64.State) : Prop where
  run : t.status = .Running
  pc : t.pc = e.base + 24#64
  sp : t.sp = e.state.sp - 48#64
  preserved : ∀ j, 18 ≤ j → j ≤ 28 → t.readReg64 (argReg j) = e.state.readReg64 (argReg j)
  saved : Saved e a t.mem
  perm : ∀ p, t.mem.perm p = e.state.mem.perm p
  lazy : ∀ p, e.state.mem.isLazyFree p = false → t.mem.isLazyFree p = false
  outside : ∀ p, ¬stack e p → t.mem.read8 p = m p
  st : (t.readReg64 (argReg 0)).toNat = Lantern.Reference.BalanceCall.status m a.toBalance
  result : (t.readReg64 (argReg 0)).toNat = Status.OK →
    HoldsU64 t.mem.read8 (tmp e) (GetTotalActiveBalance.expectedTotalActiveBalance m a.toBalance)

structure Invocation (e viewer : Contract.Env) (m : Lantern.Reference.Memory) (a : Args) (l : Site)
    (t : Arm64.State) (tr : List Event) : Prop where
  post : Resume e m a t
  reads : dataBytes viewer false tr = readTrace viewer m a
  writes : dataBytes viewer true tr = []
  calls : Contract.calls e tr = ["lantern_get_current_epoch","lantern_compute_epoch_at_slot"]
  stack : stackUse e tr ≤ 112
  steps : tr.length ≤ lantern_get_total_active_balance.stepBound m a.toBalance
  pc : tr.map Event.pc = pcTrace l m a
  lift : ∀ f ev, DWalk e.prog e.mkEvent 0 t f ev →
    DWalk e.prog e.mkEvent 0 e.state f (preTrace e.base e.state.sp l.callee ++ (tr ++ ev))

private theorem restore (v : Valid k e m a) (pre : Pre e a l s) (t : Arm64.State)
    (unch : ∀ p, ¬Within (tmp e) 8 p → ¬stack (child e l s) p → t.mem.read8 p = s.mem.read8 p) :
    Saved e a t.mem := by
  have room := v.stackRoom
  have high := spNat v pre
  have read (d : Nat) (hd : 24 ≤ d) (ub : d ≤ 48) :
      t.mem.read64 (e.state.sp - BitVec.ofNat 64 d) = s.mem.read64 (e.state.sp - BitVec.ofNat 64 d) := by
    let b := e.state.sp - BitVec.ofNat 64 d
    have eq (j : Nat) (hj : j < 8) : t.mem.read8 (b + BitVec.ofNat 64 j) = s.mem.read8 (b + BitVec.ofNat 64 j) := by
      have hn := bv64_sub_off_add_j_toNat e.state.sp (by omega) d (by omega) ub j hj
      change (b + BitVec.ofNat 64 j).toNat = _ at hn
      apply unch
      · unfold Within tmp; rw [bv64_sub16_toNat _ (by omega)]; omega
      · intro hp
        have : (b + BitVec.ofNat 64 j).toNat < s.sp.toNat := hp.2
        omega
    change t.mem.read64 b = s.mem.read64 b
    unfold Arm64.Memory.read64
    have eq0 : t.mem.read8 (b + 0#64) = s.mem.read8 (b + 0#64) := eq 0 (by decide)
    rw [eq0,eq 1 (by decide),eq 2 (by decide),eq 3 (by decide),eq 4 (by decide),eq 5 (by decide),
      eq 6 (by decide),eq 7 (by decide)]
  exact ⟨(read 48 (by decide) (by decide)).trans pre.saved.fp,
    (read 40 (by decide) (by decide)).trans pre.saved.lr,
    (read 32 (by decide) (by decide)).trans pre.saved.cfg,
    (read 24 (by decide) (by decide)).trans pre.saved.dst⟩


set_option linter.constructorNameAsVariable false in
private theorem resultOfCall {m n : Lantern.Reference.Memory} {b : GetTotalActiveBalance.Args}
    {st : Lantern.Reference.Address → Prop} {slot : Nat} {r : Lantern.Contract.Run}
    (inp : Lantern.Reference.BalanceCall.Inputs m n b)
    (ok : GetTotalActiveBalance.spec.Guarantees .arm64 lantern_get_total_active_balance.stepBound st n (Lantern.Reference.BalanceCall.redirect b slot) r) :
    r.status = Lantern.Reference.BalanceCall.status m b ∧ (r.status = Status.OK →
      HoldsU64 r.after slot (GetTotalActiveBalance.expectedTotalActiveBalance m b)) := by
  with_reducible
    have h := Spec.Guarantees.result ok
    simp only [GetTotalActiveBalance.spec] at h
    exact Lantern.Reference.BalanceCall.Inputs.returned (f := r.after) (code := r.status) (tmp := slot) inp h

private theorem resumed {t : Arm64.State} {tr : List Event} (v : Valid k e m a) (pre : Pre e a l s)
    (inp : Lantern.Reference.BalanceCall.Inputs m s.mem.read8 a.toBalance)
    (walk : DWalk (child e l s).prog (child e l s).mkEvent 0 s t tr)
    (ok : GetTotalActiveBalance.spec.Guarantees .arm64 lantern_get_total_active_balance.stepBound (stack (child e l s))
      s.mem.read8 (args e a) (project (child e l s) t tr))
    (pe : ∀ p, t.mem.perm p = s.mem.perm p)
    (la : ∀ p, s.mem.isLazyFree p = false → t.mem.isLazyFree p = false)
    (ret : Returned (child e l s) t) : Resume e m a t := by
  let c := child e l s
  have unch : ∀ p, ¬Within (tmp e) 8 p → ¬stack c p → t.mem.read8 p = s.mem.read8 p :=
    fun p hp hs => ok.unchanged p hp (fun hz => hz) hs
  have res := resultOfCall (r := project c t tr) (st := stack c) (slot := tmp e) inp ok
  have post : Resume e m a t := by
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
    (h : Layout k e a l) (test : Prop) [Decidable test]
    (wr : dataBytes viewer true tr = if test then [] else
      (DataAccess.addresses ⟨true,addr (tmp e),8⟩).filter fun p => !decide (stack viewer p) && !decide (image viewer p)) :
    dataBytes viewer true tr = [] := by
  rw [wr]
  split
  · rfl
  · rw [List.filter_eq_nil_iff]
    intro p hp
    simp only [DataAccess.addresses,List.mem_map,List.mem_range] at hp
    obtain ⟨j,hj,rfl⟩ := hp
    have hs := tmpIn v _ (within_of_add (tmpSlot h v ent).fits hj)
    simp [incl _ hs]


private theorem samePC {tr : List Event} (inp : Lantern.Reference.BalanceCall.Inputs m s.mem.read8 a.toBalance)
    (pc : tr.map Event.pc = lantern_get_total_active_balance.controlPCs l.callee l.epoch l.slot (args e a).preset
      (decide (GetTotalActiveBalance.scratchSize s.mem.read8 (args e a) <
        GetTotalActiveBalance.requiredScratchSize s.mem.read8 (args e a)))
      (decide (lantern_get_total_active_balance.overflows s.mem.read8 (args e a)))
      (GetTotalActiveBalance.checkedVisits s.mem.read8 (args e a) 0 0
        (GetTotalActiveBalance.validatorsCount s.mem.read8 (args e a)))) :
    tr.map Event.pc = pcTrace l m a := by
  let b := args e a
  rw [pc]
  unfold pcTrace
  dsimp only
  have sq : GetTotalActiveBalance.scratchSize m a.toBalance =
      GetTotalActiveBalance.scratchSize s.mem.read8 b := inp.scratch
  have rq : GetTotalActiveBalance.requiredScratchSize m a.toBalance =
      GetTotalActiveBalance.requiredScratchSize s.mem.read8 b := inp.required
  have ov : decide (lantern_get_total_active_balance.overflows m a.toBalance) = decide (lantern_get_total_active_balance.overflows s.mem.read8 b) := by
    rw [decide_eq_decide]
    unfold lantern_get_total_active_balance.overflows
    rw [inp.total]
    exact Iff.of_eq (congrArg (fun z => 2 ^ 64 ≤ z)
      (Lantern.Reference.BalanceCall.redirected_sum s.mem.read8 a.toBalance (tmp e)).symm)
  rw [sq,rq,ov,visitsEq (c := b) inp rfl rfl]
  rfl


set_option maxHeartbeats 1000000 in
theorem invoke {viewer : Contract.Env} (incl : ∀ p, stack e p → stack viewer p)
    (h : Layout k e a l) (v : Valid k e m a) (ent : Entry k m a)
    (pre : Pre e a l s) : ∃ t tr, Invocation e viewer m a l t tr := by
  obtain ⟨ce,ca,lk⟩ := enter h v ent pre
  let c := child e l s
  let b := args e a
  have inp := inputEq v ent pre
  obtain ⟨t,tr,walk,pc,rd,wr,cls,_,ok,ret,pe,la⟩ :=
    lantern_get_total_active_balance.evalIn c s.mem.read8 b ce ca l.epoch l.slot lk viewer (fun p st => incl p (stackSub v pre p st))
  have count : GetTotalActiveBalance.validatorsCount m a.toBalance =
      GetTotalActiveBalance.validatorsCount s.mem.read8 b := inp.count
  have post := resumed v pre inp (t := t) (tr := tr) walk ok pe la ret
  refine ⟨t,tr,post,?_,?_,cls,?_,?_,?_,?_⟩
  · unfold readTrace
    rw [readEq (c := b) inp rfl rfl rfl]
    exact rd
  · exact noWrites incl v ent h _ wr
  · apply stackUse_le_of_all
    intro ev hev
    have st : (s.sp - ev.low).toNat ≤ 64 :=
      mem_stackUse_le_of_foldl (e := c) (evs := tr) (bound := 64) ok.stack ev hev
    have eq : s.sp = e.state.sp - 48#64 := pre.sp
    rw [eq] at st
    bv_omega
  · have bound : tr.length ≤ lantern_get_total_active_balance.stepBound s.mem.read8 b := ok.steps
    unfold lantern_get_total_active_balance.stepBound at bound ⊢
    rw [count]
    exact bound
  · exact samePC (e := e) (s := s) (l := l) inp pc
  · intro f ev cont
    apply pre.lift
    rw [h.code,h.events]
    exact dwalk_compose_call (Nat.le_refl 1) (w1 := lantern_get_total_active_balance.linkedWords l.preset l.callee l.epoch)
      (base1 := l.callee) walk (by rw [← h.code,← h.events]; exact cont)

end Lantern.Proofs.ARM64.GloasConsolidation
