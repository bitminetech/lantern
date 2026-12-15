import LanternProofs.ARM64.BalanceChurn.Trace

namespace Lantern.Proofs.ARM64.BalanceChurn

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.BalanceChurn Lantern.Contract
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem


variable {k : Kind} {e d : Contract.Env} {m n : Lantern.Reference.Memory} {a : Args}
    {l : Site} {f g : Arm64.State}

def machine (k : Kind) : Machine Args where
  Env := Contract.Env
  Final := Arm64.State
  admissible e m a := Valid k e m a ∧ ∃ l, Layout k e a l
  stack := stack
  exec := Exec
  returned := Returned
  samePublic e d := SamePublic e d ∧
    ∀ a, (∃ l, Layout k e a l) → (∃ l, Layout k d a l) →
      ∃ l, Layout k e a l ∧ Layout k d a l

private theorem checkReads (he : Entry k m a) (e : Contract.Env) (p : BitVec 64)
    (hp : p ∈ accesses e k m a) : readable k m a p := by
  unfold accesses at hp
  rcases List.mem_append.mp hp with before|after
  · exact .inl (lantern_get_total_active_balance.observedReads m a.toBalance e he.balance p before)
  · split at after
    · rcases List.mem_append.mp after with left|right
      · exact .inr (.inl (spanWithin (configFit he _ (.inl rfl)) left))
      · exact .inr (.inr (spanWithin (configFit he _ (.inr rfl)) right))
    · cases after

private theorem checkWrites (he : Entry k m a) (e : Contract.Env) (p : BitVec 64)
    (hp : p ∈ stores e m a) : Within a.out 8 p := by
  unfold stores at hp
  split at hp
  · exact spanWithin he.balance.2.2.2.2.2.2.2.1 hp
  · cases hp

set_option linter.constructorNameAsVariable false in
theorem evalIn (h : Layout k e a l) (v : Valid k e m a) (ent : Entry k m a)
    (viewer : Contract.Env) (incl : ∀ p, stack e p → stack viewer p) :
    ∃ f tr, DWalk e.prog e.mkEvent 0 e.state f tr ∧ Returned e f ∧
      Observed e viewer k m a l tr ∧
      (∀ p, ¬Within a.out 8 p → ¬stack e p → f.mem.read8 p = m p) ∧
      (∀ p, f.mem.perm p = e.state.mem.perm p) ∧
      (∀ p, e.state.mem.isLazyFree p = false → f.mem.isLazyFree p = false) ∧
      result k m a (f.readReg64 (argReg 0)).toNat f.mem.read8 := by
  obtain ⟨s,pre⟩ := beginCall h v
  obtain ⟨t,xs,inv⟩ := invoke incl h v ent pre
  obtain ⟨f,done'⟩ := complete h v ent inv.post
  refine ⟨f,trace e k m a l xs,inv.lift _ _ done'.walk,done'.ret,observed incl h v inv,
      done'.unchanged,done'.perm,done'.lazy,?_⟩
  with_reducible exact done'.result

set_option linter.constructorNameAsVariable false in
theorem evaluate (h : Layout k e a l) (v : Valid k e m a) (ent : Entry k m a) :
    ∃ f tr, DWalk e.prog e.mkEvent 0 e.state f tr ∧ Returned e f ∧
      Observed e e k m a l tr ∧ (spec k).Guarantees .arm64 stepBound (stack e) m a (project e f tr) := by
  obtain ⟨s,pre⟩ := beginCall h v
  obtain ⟨t,xs,inv⟩ := invoke (viewer := e) (fun _ st => st) h v ent pre
  obtain ⟨f,done'⟩ := complete h v ent inv.post
  have obs := observed (fun _ st => st) h v inv
  refine ⟨f,trace e k m a l xs,inv.lift _ _ done'.walk,done'.ret,obs,?_⟩
  refine {
    result := ?_
    writes := fun p hp => .inl (checkWrites ent e p (obs.writes ▸ hp))
    reads := fun p hp => .inl (checkReads ent e p (obs.reads ▸ hp))
    unchanged := fun p nw _ ns => done'.unchanged p nw ns
    rollback := fun _ _ hp => hp.elim
    noFailedEffects := fun _ => rfl
    calls := fun c hc => obs.calls ▸ hc
    stack := obs.stack
    steps := obs.steps
    effects := rfl }
  with_reducible
    simp only [spec,project]
    exact done'.result

theorem equal (k : Kind) : (spec k).Equal .arm64 stepBound (machine k) := by
  intro e m a ent adm
  obtain ⟨v,l,h⟩ : Valid k e m a ∧ ∃ l, Layout k e a l := adm
  obtain ⟨f,xs,walk,ret,_,ok⟩ := evaluate h v ent
  refine ⟨⟨f,project e f xs,xs,walk,rfl⟩,?_⟩
  intro g run ex
  obtain ⟨ys,other,rfl⟩ := ex
  obtain ⟨rfl,rfl⟩ := DWalk.unique other walk
  exact ⟨ok,ret⟩

theorem agreement {xs ys : List Event} (h : Layout k e a l) (h' : Layout k d a l)
    (v : Valid k e m a) (v' : Valid k d n a)
    (he : Entry k m a) (he' : Entry k n a) (pub : SamePublic e d)
    (agree : ∀ p, readable k m a p → m p = n p)
    (run : DWalk e.prog e.mkEvent 0 e.state f xs)
    (run' : DWalk d.prog d.mkEvent 0 d.state g ys) :
    xs.map Event.pc = ys.map Event.pc ∧ dataBytes e false xs = dataBytes d false ys ∧
    dataBytes e true xs = dataBytes d true ys ∧ calls e xs = calls d ys := by
  obtain ⟨_,_,w,_,obs,_⟩ := evaluate h v he
  obtain ⟨_,_,w',_,obs',_⟩ := evaluate h' v' he'
  obtain ⟨rfl,rfl⟩ := DWalk.unique w run
  obtain ⟨rfl,rfl⟩ := DWalk.unique w' run'
  have inp := Lantern.Reference.BalanceCall.inputs (m₂ := n) he.balance (fun p hp => agree p (.inl hp))
  have status := inp.status_eq
  obtain ⟨base,text,_,size,_,sp,_⟩ := pub
  have mask : visible e = visible d := by
    funext p
    simp only [visible,stack,image,sp,size,base,text]
  have reads : readTrace e m a = readTrace d n a := by
    change List.filter (visible e) _ = List.filter (visible d) _
    rw [mask,readEq (c := a.toBalance) inp rfl rfl rfl]
  refine ⟨?_,?_,?_,obs.calls.trans obs'.calls.symm⟩
  · rw [obs.control,obs'.control,control,control,base,sp,status]
    have eq : pcTrace l m a = pcTrace l n a := lantern_get_total_active_balance.pcs_congr inp _ _ _
    rw [eq]
  · rw [obs.reads,obs'.reads,accesses,accesses,reads,status]
    simp only [span8,mask]
  · rw [obs.writes,obs'.writes,stores,stores,status]
    simp only [span8,mask]

theorem publicTrace (k : Kind) : (spec k).PublicTrace (machine k) := by
  intro e d m n a f g r s he he' ha hb pub bytes ex ey
  obtain ⟨l,h,h'⟩ := pub.2 a ha.2 hb.2
  obtain ⟨xs,run,rfl⟩ := ex
  obtain ⟨ys,run',rfl⟩ := ey
  obtain ⟨pc,rd,wr,cls⟩ := agreement h h' ha.1 hb.1 he he' pub.1 (fun p hp => bytes p hp (fun z => z))
    run run'
  exact ⟨rd,wr,cls,rfl,by simpa only [project,List.length_map] using congrArg List.length pc⟩

def controlExecution (e : Contract.Env) (f : Arm64.State) (pcs : List (BitVec 64)) : Prop :=
  ∃ tr, DWalk e.prog e.mkEvent 0 e.state f tr ∧ pcs = tr.map Event.pc

theorem controlTrace (k : Kind) :
    ∀ (e d : (machine k).Env) (m n : Lantern.Reference.Memory) (a : Args)
      (f g : (machine k).Final) (xs ys : List Lantern.Reference.Address),
      (spec k).entry m a → (spec k).entry n a →
      (machine k).admissible e m a → (machine k).admissible d n a → (machine k).samePublic e d →
      (∀ p, (spec k).readable m a p → ¬(spec k).secret m a p → m p = n p) →
      controlExecution e f xs → controlExecution d g ys → xs = ys := by
  intro e d m n a f g xs ys he he' ha hb pub bytes ex ey
  obtain ⟨l,h,h'⟩ := pub.2 a ha.2 hb.2
  obtain ⟨_,run,rfl⟩ := ex
  obtain ⟨_,run',rfl⟩ := ey
  exact (agreement h h' ha.1 hb.1 he he' pub.1 (fun p hp => bytes p hp (fun z => z)) run run').1

end Lantern.Proofs.ARM64.BalanceChurn
