import LanternProofs.ARM64.BaseReward.Trace

namespace Lantern.Proofs.ARM64.BaseReward

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.GetBaseRewardPerIncrement Lantern.Contract
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem


variable {e d : Contract.Env} {m n : Lantern.Reference.Memory} {a : Args}
    {l : Site} {f g : Arm64.State}

def machine : Machine Args where
  Env := Contract.Env
  Final := Arm64.State
  admissible e m a := Valid e m a ∧ ∃ l, Layout e a l
  stack := stack
  exec := Exec
  returned := Returned
  samePublic e d := SamePublic e d ∧
    ∀ a, (∃ l, Layout e a l) → (∃ l, Layout d a l) →
      ∃ l, Layout e a l ∧ Layout d a l

private theorem checkReads (he : Entry m a) (e : Contract.Env) (p : BitVec 64)
    (hp : p ∈ accesses e m a) : readable m a p := by
  exact lantern_get_total_active_balance.observedReads m a e he.balance p hp

private theorem checkWrites (he : Entry m a) (e : Contract.Env) (p : BitVec 64)
    (hp : p ∈ stores e m a) : Within a.out 8 p := by
  unfold stores at hp
  split at hp
  · exact spanWithin he.balance.2.2.2.2.2.2.2.1 hp
  · cases hp

set_option linter.constructorNameAsVariable false in
theorem evalIn (h : Layout e a l) (v : Valid e m a) (ent : Entry m a)
    (viewer : Contract.Env) (incl : ∀ p, stack e p → stack viewer p) :
    ∃ f tr, DWalk e.prog e.mkEvent 0 e.state f tr ∧ Returned e f ∧
      Observed e viewer m a l tr ∧
      (∀ p, ¬Within a.out 8 p → ¬stack e p → f.mem.read8 p = m p) ∧
      (∀ p, f.mem.perm p = e.state.mem.perm p) ∧
      (∀ p, e.state.mem.isLazyFree p = false → f.mem.isLazyFree p = false) ∧
      result m a (f.readReg64 (argReg 0)).toNat f.mem.read8 := by
  obtain ⟨s,pre⟩ := beginCall h v
  obtain ⟨t,xs,inv⟩ := invoke incl h v ent pre
  obtain ⟨f,done'⟩ := complete h v ent inv.post
  refine ⟨f,trace e m a l xs,inv.lift _ _ done'.walk,done'.ret,observed incl h v inv done'.bound,
      done'.unchanged,done'.perm,done'.lazy,?_⟩
  with_reducible exact done'.result

set_option linter.constructorNameAsVariable false in
theorem evaluate (h : Layout e a l) (v : Valid e m a) (ent : Entry m a) :
    ∃ f tr, DWalk e.prog e.mkEvent 0 e.state f tr ∧ Returned e f ∧
      Observed e e m a l tr ∧ spec.Guarantees .arm64 stepBound (stack e) m a (project e f tr) := by
  obtain ⟨s,pre⟩ := beginCall h v
  obtain ⟨t,xs,inv⟩ := invoke (viewer := e) (fun _ st => st) h v ent pre
  obtain ⟨f,done'⟩ := complete h v ent inv.post
  have obs := observed (fun _ st => st) h v inv done'.bound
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
      unfold names at hc
      split at hc <;> simp [spec,GetTotalActiveBalance.spec] at hc ⊢
      · exact hc
      · rcases hc with rfl|rfl|rfl <;> simp
    stack := obs.stack
    steps := obs.steps
    effects := rfl }
  with_reducible
    simp only [spec,project]
    exact done'.result

theorem equal : spec.Equal .arm64 stepBound machine := by
  intro e m a ent adm
  obtain ⟨v,l,h⟩ : Valid e m a ∧ ∃ l, Layout e a l := adm
  obtain ⟨f,xs,walk,ret,_,ok⟩ := evaluate h v ent
  refine ⟨⟨f,project e f xs,xs,walk,rfl⟩,?_⟩
  intro g run ex
  obtain ⟨ys,other,rfl⟩ := ex
  obtain ⟨rfl,rfl⟩ := DWalk.unique other walk
  exact ⟨ok,ret⟩

theorem agreement {xs ys : List Event} (h : Layout e a l) (h' : Layout d a l)
    (v : Valid e m a) (v' : Valid d n a)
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
  have inp := Lantern.Reference.BalanceCall.inputs (m₂ := n) he.balance (fun p hp => agree p hp)
  have status := inp.status_eq
  obtain ⟨base,text,_,size,_,sp,_⟩ := pub
  have mask : visible e = visible d := by
    funext p
    simp only [visible,stack,image,sp,size,base,text]
  have reads : readTrace e m a = readTrace d n a := by
    change List.filter (visible e) _ = List.filter (visible d) _
    rw [mask,readEq (c := a) inp rfl rfl rfl]
  have value : total m a = total n a := by
    simp only [total,GetTotalActiveBalance.expectedTotalActiveBalance,inp.total]
  have root : rootBody e l (total m a) = rootBody d l (total n a) := by
    unfold rootBody
    have args : rootArgs e = rootArgs d := by simp only [rootArgs,tmp,sp]
    rw [value,args]
    exact sameEvents _ _ rfl (congrArg (· - 48#64) sp)
  refine ⟨?_,?_,?_,?_⟩
  · have eq : pcTrace l m a = pcTrace l n a := lantern_get_total_active_balance.pcs_congr inp _ _ _
    rw [obs.control,obs'.control]
    simp only [control,eq,suffixTrace,base,sp,status,root]
  · rw [obs.reads,obs'.reads]
    exact reads
  · rw [obs.writes,obs'.writes,stores,stores,status]
    simp only [span8,mask]
  · rw [obs.calls,obs'.calls]
    simp only [names,status]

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

end Lantern.Proofs.ARM64.BaseReward
