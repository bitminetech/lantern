import LanternProofs.ARM64.ValidatorReward.Bounds

namespace Lantern.Proofs.ARM64.ValidatorReward

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.GetBaseReward Lantern.Contract
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000


set_option linter.unusedSimpArgs false
variable {e d : Contract.Env} {m n : Lantern.Reference.Memory} {a : Args}
    {l : Site} {f g : Arm64.State}

def machine : Machine Args where
  Env := Contract.Env
  Final := Arm64.State
  admissible e m a := Admit e m a ∧ ∃ l, Layout e a l
  stack := stack
  exec := Exec
  returned := Returned
  samePublic e d := SamePublic e d ∧
    ∀ a, (∃ l, Layout e a l) → (∃ l, Layout d a l) →
      ∃ l, Layout e a l ∧ Layout d a l


open BaseReward (span8 spanWithin visible)
open GetTotalActiveBalance (validatorsOffset validatorsCountOffset)
variable {t : State} {tr : List Event}
structure Observed (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (l : Site) (xs : List Event) : Prop where
  reads : dataBytes e false xs = accesses e m a
  writes : dataBytes e true xs = stores e m a
  calls : Contract.calls e xs = names m a
  stack : stackUse e xs ≤ bound a
  steps : xs.length ≤ stepBound m a
  control : xs.map Event.pc = ValidatorReward.control e m a l

theorem observed (h : Layout e a l) (v : Admit e m a) (inv : Invocation e m a l t tr)
    (bound : code m a = Status.OK → (extra e m a l).length ≤ 462) :
    Observed e m a l (trace e m a l tr) := by
  have ⟨rd,wr⟩ := visibleTrace v inv
  refine ⟨rd,wr,callTrace h inv,stackTrace v inv,boundTrace inv bound,?_⟩
  rw [trace,List.map_append,List.map_append,inv.pc]
  rfl

private theorem checkReads (he : Entry m a) (e : Env) (p : BitVec 64)
    (hp : p ∈ accesses e m a) : readable m a p := by
  unfold accesses at hp
  rcases List.mem_append.mp hp with bal|extra
  · exact .inl (lantern_get_total_active_balance.observedReads m a.toArgs e he.balance p bal)
  split at extra
  · simp only [List.mem_append] at extra
    rcases extra with index|off|cnt|loc
    · exact .inr (spanWithin he.fits index)
    · have le : validatorsOffset a.preset + 8 ≤ GetTotalActiveBalance.beaconStateMinBytes a.preset :=
        by cases a.preset <;> decide
      have fit := he.balance.2.1;unfold Fits at fit
      exact offset_read p (spanWithin (by unfold Fits;omega) off)
    · have le : validatorsCountOffset a.preset + 8 ≤ GetTotalActiveBalance.beaconStateMinBytes a.preset :=
        by cases a.preset <;> decide
      have fit := he.balance.2.1;unfold Fits at fit
      have w := spanWithin (u:=a.state+validatorsCountOffset a.preset) (by unfold Fits;omega) cnt
      refine .inl (.inl ?_)
      unfold Within at *;omega
    · exact location_read he p (spanWithin (location_fit he) loc)
  · cases extra

private theorem checkWrites (he : Entry m a) (e : Contract.Env) (p : BitVec 64)
    (hp : p ∈ stores e m a) : Within a.out 8 p := by
  unfold stores at hp
  split at hp
  · exact spanWithin he.balance.2.2.2.2.2.2.2.1 hp
  · cases hp


theorem stackBound (a : Args) : spec.stackBound .arm64 m a = bound a := by
  simp only [spec,bound,early,decide_eq_true_eq,GetTotalActiveBalance.stackBytes]
  split <;> rfl

set_option linter.constructorNameAsVariable false in
theorem evaluate (h : Layout e a l) (v : Admit e m a) (ent : Entry m a) :
    ∃ f tr, DWalk e.prog e.mkEvent 0 e.state f tr ∧ Returned e f ∧
      Observed e m a l tr ∧ spec.Guarantees .arm64 stepBound (stack e) m a (project e f tr) := by

  obtain ⟨t,xs,inv⟩ := invoke h v ent
  obtain ⟨f,done'⟩ := complete h v ent inv.post
  have obs := observed h v inv done'.size
  refine ⟨f,trace e m a l xs,inv.lift _ _ done'.walk,done'.ret,obs,?_⟩
  refine {
    result := ?_
    writes := fun p hp => .inl (checkWrites ent e p (obs.writes ▸ hp))
    reads := fun p hp => .inl (checkReads ent e p (obs.reads ▸ hp))
    unchanged := fun p nw _ ns => done'.unchanged p nw ns
    rollback := fun _ _ hp => hp.elim
    noFailedEffects := fun _ => rfl
    calls := by
      intro c hc
      change c ∈ Contract.calls e _ at hc
      rw [obs.calls] at hc

      by_cases k : early a = true <;> by_cases ok : BalanceCall.status m a.toArgs = Status.OK <;>
        simp [names,BaseReward.names,k,ok,spec,GetBaseRewardPerIncrement.spec,GetTotalActiveBalance.spec] at hc ⊢ <;>
        grind
    stack := by rw [stackBound];exact obs.stack
    steps := obs.steps
    effects := rfl }
  with_reducible
    simp only [spec,project]
    exact done'.result

theorem equal : spec.Equal .arm64 stepBound machine := by
  intro e m a ent adm
  obtain ⟨v,l,h⟩ : Admit e m a ∧ ∃ l, Layout e a l := adm
  obtain ⟨f,xs,walk,ret,_,ok⟩ := evaluate h v ent
  refine ⟨⟨f,project e f xs,xs,walk,rfl⟩,?_⟩
  intro g run ex
  obtain ⟨ys,other,rfl⟩ := ex
  obtain ⟨rfl,rfl⟩ := DWalk.unique other walk
  exact ⟨ok,ret⟩

theorem agreement {xs ys : List Event} (h : Layout e a l) (h' : Layout d a l)
    (v : Admit e m a) (v' : Admit d n a)
    (he : Entry m a) (he' : Entry n a) (pub : SamePublic e d)
    (agree : ∀ p, readable m a p → m p = n p)
    (run : DWalk e.prog e.mkEvent 0 e.state f xs)
    (run' : DWalk d.prog d.mkEvent 0 d.state g ys) :
    xs.map Event.pc = ys.map Event.pc ∧ dataBytes e false xs = dataBytes d false ys ∧
    dataBytes e true xs = dataBytes d true ys ∧ calls e xs = calls d ys := by
  obtain ⟨_,_,w,_,obs,_⟩ := evaluate h v he
  obtain ⟨_,_,w',_,obs',_⟩ := evaluate h' v' he'
  obtain ⟨rfl,rfl⟩ := DWalk.unique w run
  obtain ⟨rfl,rfl⟩ := DWalk.unique w' run'

  have inp := BalanceCall.inputs (m₂:=n) he.balance (fun p hp => agree p (.inl hp))
  have status := inp.status_eq
  have st : code m a = code n a := status
  have loc := locationEq he agree
  obtain ⟨base,text,_,size,_,sp,_⟩ := pub
  have fb : frameBase e a = frameBase d a := by rw [frameBase,frameBase,sp]
  have mask : visible e = visible d := by
    funext p
    simp only [visible,stack,image,sp,size,base,text]
  have reads : BaseReward.readTrace e m a.toArgs = BaseReward.readTrace d n a.toArgs := by
    change List.filter (visible e) _ = List.filter (visible d) _
    rw [mask,BaseReward.readEq (c:=a.toArgs) inp rfl rfl rfl]
  have value : total m a = total n a := by
    simp only [total,GetTotalActiveBalance.expectedTotalActiveBalance,inp.total]
  have root : rootBody e a l (total m a) = rootBody d a l (total n a) := by
    unfold rootBody
    have args : rootArgs e a = rootArgs d a := by simp only [rootArgs,tmp,fb]
    rw [value,args]
    exact BaseReward.sameEvents _ _ rfl (congrArg addr fb)
  have pcs : BaseReward.pcTrace l.toSite m a.toArgs = BaseReward.pcTrace l.toSite n a.toArgs :=
    lantern_get_total_active_balance.pcs_congr inp _ _ _
  have helper : helperPC e m a l = helperPC d n a l := by
    unfold helperPC
    split
    · exact pcs
    · exact sameControl (c:=canonical e a l) (d:=canonical d a l) rfl (congrArg addr fb)
        l.toSite status pcs value
  refine ⟨?_,?_,?_,?_⟩
  · rw [obs.control,obs'.control]
    simp only [control,helper,suffixTrace,preTrace,saveTrace,reserveEvent,savedArgs,middle,extra,rootTrace,readTrace,argTrace,headerTrace,calcTrace,writeTrace,epilogue,atStep,row,root,st,wrapperPC,base,sp,fb,loc,opPos,tmp]
  · rw [obs.reads,obs'.reads]
    simp only [accesses,reads,span8,mask,loc,st]
  · rw [obs.writes,obs'.writes]
    simp only [stores,st,span8,mask]
  · rw [obs.calls,obs'.calls]
    simp only [names,BaseReward.names,status]

theorem publicTrace : spec.PublicTrace machine := by
  intro e d m n a f g r s he he' ha hb pub bytes ex ey
  obtain ⟨l,h,h'⟩ := pub.2 a ha.2 hb.2
  obtain ⟨xs,run,rfl⟩ := ex
  obtain ⟨ys,run',rfl⟩ := ey
  obtain ⟨pc,rd,wr,cls⟩ := agreement h h' ha.1 hb.1 he he' pub.1 (fun p hp => bytes p hp (fun z => z))
    run run'
  exact ⟨rd,wr,cls,rfl,by simpa only [project,List.length_map] using congrArg List.length pc⟩

def controlExecution (e : Contract.Env) (f : Arm64.State) (pcs : List (BitVec 64)) : Prop :=
  ∃ tr, DWalk e.prog e.mkEvent 0 e.state f tr ∧ pcs = tr.map Event.pc

theorem controlTrace :
    ∀ (e d : machine.Env) (m n : Lantern.Reference.Memory) (a : Args)
      (f g : machine.Final) (xs ys : List Lantern.Reference.Address),
      spec.entry m a → spec.entry n a →
      machine.admissible e m a → machine.admissible d n a → machine.samePublic e d →
      (∀ p, spec.readable m a p → ¬spec.secret m a p → m p = n p) →
      controlExecution e f xs → controlExecution d g ys → xs = ys := by
  intro e d m n a f g xs ys he he' ha hb pub bytes ex ey
  obtain ⟨l,h,h'⟩ := pub.2 a ha.2 hb.2
  obtain ⟨_,run,rfl⟩ := ex
  obtain ⟨_,run',rfl⟩ := ey
  exact (agreement h h' ha.1 hb.1 he he' pub.1 (fun p hp => bytes p hp (fun z => z)) run run').1

end Lantern.Proofs.ARM64.ValidatorReward
