import LanternProofs.ARM64.BuilderPaymentQuorum.Trace

namespace Lantern.Proofs.ARM64.BuilderPaymentQuorum

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.BuilderPaymentQuorum Lantern.Contract
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem


variable {k : Preset} {e d : Contract.Env} {m n : Lantern.Reference.Memory} {a : Args}
    {l : Site} {f g : Arm64.State}

def machine : Machine Args where
  Env := Contract.Env
  Final := Arm64.State
  admissible e m a := Valid a.preset e m a ∧ ∃ l, Layout a.preset e a l
  stack := stack
  exec := Exec
  returned := Returned
  samePublic e d := SamePublic e d ∧
    ∀ a, (∃ l, Layout a.preset e a l) → (∃ l, Layout a.preset d a l) →
      ∃ l, Layout a.preset e a l ∧ Layout a.preset d a l

private theorem checkReads (he : Entry m a) (e : Contract.Env) (p : BitVec 64)
    (hp : p ∈ accesses e k m a) : readable m a p := by

  exact lantern_get_total_active_balance.observedReads m a e he.balance p hp

private theorem checkWrites (he : Entry m a) (e : Contract.Env) (p : BitVec 64)
    (hp : p ∈ stores e m a) : Within a.out 8 p := by
  unfold stores at hp
  split at hp
  · exact spanWithin he.balance.2.2.2.2.2.2.2.1 hp
  · cases hp

set_option linter.constructorNameAsVariable false in
theorem evalIn (h : Layout k e a l) (v : Valid k e m a) (ent : Entry m a)
    (viewer : Contract.Env) (incl : ∀ p, stack e p → stack viewer p) :
    ∃ f tr, DWalk e.prog e.mkEvent 0 e.state f tr ∧ Returned e f ∧
      Observed e viewer k m a l tr ∧
      (∀ p, ¬Within a.out 8 p → ¬stack e p → f.mem.read8 p = m p) ∧
      (∀ p, f.mem.perm p = e.state.mem.perm p) ∧
      (∀ p, e.state.mem.isLazyFree p = false → f.mem.isLazyFree p = false) ∧
      result m a (f.readReg64 (argReg 0)).toNat f.mem.read8 := by
  obtain ⟨s,pre⟩ := beginCall h v
  obtain ⟨t,xs,inv⟩ := invoke incl h v ent pre
  obtain ⟨f,done'⟩ := complete h v ent inv.post
  refine ⟨f,trace e k m a l xs,inv.lift _ _ done'.walk,done'.ret,observed incl h v inv,
      done'.unchanged,done'.perm,done'.lazy,?_⟩
  with_reducible exact done'.result

set_option linter.constructorNameAsVariable false in
private theorem guarantee {xs : List Event} (ent : Entry m a)
    (obs : Observed e e k m a l xs)
    (unch : ∀ p, ¬Within a.out 8 p → ¬stack e p → f.mem.read8 p = m p)
    (done : result m a (f.readReg64 (argReg 0)).toNat f.mem.read8) :
    spec.Guarantees .arm64 stepBound (stack e) m a (project e f xs) := by
  refine {
    result := ?_
    writes := fun p hp => .inl (checkWrites ent e p (obs.writes ▸ hp))
    reads := fun p hp => .inl (checkReads (k := k) ent e p (obs.reads ▸ hp))
    unchanged := fun p nw _ ns => unch p nw ns
    rollback := fun _ _ hp => hp.elim
    noFailedEffects := fun _ => rfl
    calls := fun c hc => obs.calls ▸ hc
    stack := obs.stack
    steps := obs.steps
    effects := rfl }
  with_reducible
    simp only [spec,project]
    exact done

set_option linter.constructorNameAsVariable false in
set_option maxHeartbeats 850000 in
theorem evaluate (h : Layout k e a l) (v : Valid k e m a) (ent : Entry m a) :
    ∃ f tr, DWalk e.prog e.mkEvent 0 e.state f tr ∧ Returned e f ∧
      Observed e e k m a l tr ∧ spec.Guarantees .arm64 stepBound (stack e) m a (project e f tr) := by
  obtain ⟨s,pre⟩ := beginCall h v
  obtain ⟨t,xs,inv⟩ := invoke (viewer := e) (fun _ st => st) h v ent pre
  obtain ⟨f,done'⟩ := complete h v ent inv.post
  have obs := observed (fun _ st => st) h v inv
  refine ⟨f,trace e k m a l xs,inv.lift _ _ done'.walk,done'.ret,obs,?_⟩
  apply guarantee ent obs done'.unchanged
  exact done'.result

theorem equal : spec.Equal .arm64 stepBound machine := by
  intro e m a ent adm
  obtain ⟨v,l,h⟩ : Valid a.preset e m a ∧ ∃ l, Layout a.preset e a l := adm
  obtain ⟨f,xs,walk,ret,_,ok⟩ := evaluate h v ent
  refine ⟨⟨f,project e f xs,xs,walk,rfl⟩,?_⟩
  intro g run ex
  obtain ⟨ys,other,rfl⟩ := ex
  obtain ⟨rfl,rfl⟩ := DWalk.unique other walk
  exact ⟨ok,ret⟩

theorem agreement {xs ys : List Event} (h : Layout k e a l) (h' : Layout k d a l)
    (v : Valid k e m a) (v' : Valid k d n a)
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
  refine ⟨?_,?_,?_,obs.calls.trans obs'.calls.symm⟩
  · rw [obs.control,obs'.control,control,control,base,sp,status]
    have eq : pcTrace l m a = pcTrace l n a := lantern_get_total_active_balance.pcs_congr inp _ _ _
    rw [eq]
  · rw [obs.reads,obs'.reads,accesses,accesses,reads]
  · rw [obs.writes,obs'.writes,stores,stores,status]
    simp only [span8,mask]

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

end Lantern.Proofs.ARM64.BuilderPaymentQuorum
