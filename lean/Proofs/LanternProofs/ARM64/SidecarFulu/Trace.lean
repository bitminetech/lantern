import LanternProofs.ARM64.SidecarFulu.Equal

namespace Lantern.Proofs.ARM64.SidecarFulu

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.VerifyDataColumnSidecar
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option maxRecDepth 12000

set_option maxRecDepth 16000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false


variable {e : Env} {a : Args} {m : Lantern.Reference.Memory}
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (get r put getPutSame getPutOther getNext getPc regOp cmpStep subC subZ movZ movZStep)
open Lantern.ARM64.SidecarGloas (field loadField getPS apartReg)


structure Same (e f : Env) (xs ys : List Event) : Prop where
  pcs : xs.map Event.pc = ys.map Event.pc
  bytes : xs.flatMap Event.accesses = ys.flatMap Event.accesses
  called : calls e xs = calls f ys

theorem Same.append {e f xs ys us vs} (h : Same e f xs ys) (k : Same e f us vs) :
    Same e f (xs ++ us) (ys ++ vs) := by
  refine ⟨by rw [List.map_append,List.map_append,h.pcs,k.pcs],
    by rw [List.flatMap_append,List.flatMap_append,h.bytes,k.bytes],?_⟩
  simp only [calls,List.filterMap_append]
  exact congr (congrArg List.append h.called) k.called

private theorem quiet {f : Env} {xs ys : List Event} (hx : ∀ x ∈ xs, x.target = none)
    (hy : ∀ y ∈ ys, y.target = none) : calls e xs = calls f ys := by
  have noneOf (z : Env) (l : List Event) (h : ∀ x ∈ l, x.target = none) : calls z l = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro c hc
    obtain ⟨x,hx,hc⟩ := List.mem_filterMap.mp hc
    simp [h x hx] at hc
  rw [noneOf e xs hx,noneOf f ys hy]

open GetBlobParameters (blobScheduleCount blobEntryEpoch)
open lantern_get_blob_parameters (pcs loopPCs loopAccesses)

private theorem calleeSame {f : Env} {n : Lantern.Reference.Memory} {c xs ys}
    (hx : Observed e m a c xs) (hy : Observed f n a c ys) (base : frameBase e = frameBase f)
    (ep : epoch m a = epoch n a) (sc : SameSchedule m n a.source) : Same e f xs ys := by
  obtain ⟨u,su,xp,xpc,xa⟩ := hx.log
  obtain ⟨v,sv,yp,ypc,ya⟩ := hy.log
  have eq : u64At u (tmp e) = u64At v (tmp f) := xp.trans (ep.trans yp.symm)
  have cnt := su.count.symm.trans (sc.count.trans sv.count)
  have same (k : Nat) (lt : k < blobScheduleCount u a.source) :
      blobEntryEpoch u a.source k = blobEntryEpoch v a.source k := by
    rw [← su.first k (by rwa [su.count]), ← sv.first k (by rwa [← sc.count,su.count]),
      sc.first k (by rwa [su.count])]
  have loop (k) (le : k ≤ blobScheduleCount u a.source) :
      loopPCs c u (inputs e a) k = loopPCs c v (inputs f a) k ∧
      loopAccesses u (inputs e a) k = loopAccesses v (inputs f a) k := by
    induction k with
    | zero => simp [loopPCs,loopAccesses,inputs,params,tmp,base]
    | succ k ih =>
      have arg : inputs e a = inputs f a := by simp [inputs,params,tmp,base]
      have test : (blobEntryEpoch u (inputs e a).config k ≤ u64At u (inputs e a).epoch) =
          (blobEntryEpoch v (inputs f a).config k ≤ u64At v (inputs f a).epoch) :=
        congr (congrArg Nat.le (same k le)) eq
      obtain ⟨p,b⟩ := ih (by omega)
      rw [arg] at test p b ⊢
      simp only [loopPCs,loopAccesses,test,p,b,and_self]
  obtain ⟨p,b⟩ := loop _ (Nat.le_refl _)
  refine ⟨?_,?_,quiet hx.silent hy.silent⟩
  · rw [xpc,ypc,pcs,pcs]
    exact congrArg (List.append _) (p.trans (congrArg (loopPCs c v (inputs f a)) cnt))
  · rw [xa,ya,b,cnt,show tmp e = tmp f by rw [tmp,tmp,base]]

private theorem sameTrace {f : Env} {n : Lantern.Reference.Memory} {c xs ys}
    (he : Entry m a) (hf : a.era = .fulu)
    (l : Layout e a c) (r : Layout f a c) (hp : SamePublic e f)
    (hm : ∀ p, readable m a p → m p = n p)
    (h : Result e m a c xs) (k : Result f n a c ys) :
    Same e f (trace e a c xs (outcome m a)) (trace f a c ys (outcome n a)) := by
  obtain ⟨ep,sc,way⟩ := sameInputs he hf hm
  have sp := hp.2.2.2.2.2.1
  have base : frameBase e = frameBase f := by unfold frameBase;rw [sp]
  have hx := h.1
  have hy := k.1
  rw [way] at hx ⊢
  clear h k
  generalize outcome n a = o at hx hy ⊢
  have pre : Same e f (startTrace e a) (startTrace f a) := by
    constructor <;> simp [startTrace,saveTrace,saveRow,reserveEvent,row,wrapperPC,sp,base,hp.1,calls]
  have check : Same e f (checks e a o) (checks f a o) := by
    cases o <;> constructor <;> simp [checks,row,wrapperPC,base,hp.1,calls]
  have last : Same e f (endTrace e a) (endTrace f a) := by
    constructor <;> simp [endTrace,restoreTrace,restoreRow,returnTrace,row,wrapperPC,sp,base,hp.1,calls]
  unfold trace
  apply pre.append
  apply check.append
  split
  · exact last
  · rename_i diff
    have na := fun t => diff (Or.inl t)
    have nb := fun t => diff (Or.inr t)
    have called := calleeSame (hx na nb) (hy na nb) base ep sc
    have init : Same e f (setupTrace e a) (setupTrace f a) := by
      constructor <;> simp [setupTrace,row,wrapperPC,tmp,base,hp.1,calls]
    have call : Same e f [row e 88 [] (some c)] [row f 88 [] (some c)] := by
      constructor <;> simp [row,wrapperPC,hp.1,calls,l.name,r.name]
    have post : Same e f (postTrace e a o) (postTrace f a o) := by
      cases o <;> simp only [postTrace] <;> first | exact last | apply Same.append _ last
      all_goals constructor <;> simp [row,wrapperPC,hp.1,base,calls]
    exact init.append ((call.append called).append post)

def controlExecution (z : Env × BitVec 64) (f : State) (pc : List Lantern.Reference.Address) :=
  ∃ xs, DWalk z.1.prog z.1.mkEvent 0 z.1.state f xs ∧ pc = xs.map Event.pc

theorem publicTrace : contract.PublicTrace machine := by
  intro z w m n a f g r t he hn ha hb hp hm h k
  change Env × BitVec 64 at z w
  change SamePublic z.1 w.1 ∧ z.2 = w.2 at hp
  obtain ⟨a1,l⟩ : Admit z.1 m a ∧ Layout z.1 a z.2 := ha
  obtain ⟨a2,r⟩ : Admit w.1 n a ∧ Layout w.1 a w.2 := hb
  rw [← hp.2] at r
  obtain ⟨xs,u⟩ := execution a1 l he.1 he.2
  obtain ⟨ys,v⟩ := execution a2 r hn.1 hn.2
  have same := sameTrace he.2 he.1 l r hp.1 (fun p h => hm p h (fun q => q)) u v
  obtain ⟨_,wu,_⟩ := u.2
  obtain ⟨_,wv,_⟩ := v.2
  generalize trace z.1 a z.2 xs (outcome m a) = ev at wu same
  generalize trace w.1 a z.2 ys (outcome n a) = ev' at wv same
  obtain ⟨xx,wx,rfl⟩ := h
  obtain ⟨yy,wy,rfl⟩ := k
  rw [(DWalk.unique wx wu).2,(DWalk.unique wy wv).2]

  have hd (b : Bool) :
      dataBytes z.1 b ev =
        dataBytes w.1 b ev' := by
    have p := hp.1
    simp only [dataBytes,same.bytes,stack,image,p.1,p.2.1,p.2.2.2.1,p.2.2.2.2.2.1]
  exact ⟨hd false,hd true,same.called,rfl,by simpa [project] using congrArg List.length same.pcs⟩

theorem controlTrace : VerifyDataColumnSidecar.ControlTrace contract machine controlExecution := by
  intro z w m n a f g r t he hn ha hb hp hm h k
  change Env × BitVec 64 at z w
  change SamePublic z.1 w.1 ∧ z.2 = w.2 at hp
  obtain ⟨a1,l⟩ : Admit z.1 m a ∧ Layout z.1 a z.2 := ha
  obtain ⟨a2,r⟩ : Admit w.1 n a ∧ Layout w.1 a w.2 := hb
  rw [← hp.2] at r
  obtain ⟨xs,u⟩ := execution a1 l he.1 he.2
  obtain ⟨ys,v⟩ := execution a2 r hn.1 hn.2
  have same := sameTrace he.2 he.1 l r hp.1 (fun p h => hm p h (fun q => q)) u v
  obtain ⟨_,wu,_⟩ := u.2
  obtain ⟨_,wv,_⟩ := v.2
  generalize trace z.1 a z.2 xs (outcome m a) = ev at wu same
  generalize trace w.1 a z.2 ys (outcome n a) = ev' at wv same
  obtain ⟨xx,wx,rfl⟩ := h
  obtain ⟨yy,wy,rfl⟩ := k
  rw [(DWalk.unique wx wu).2,(DWalk.unique wy wv).2]
  exact same.pcs

end Lantern.Proofs.ARM64.SidecarFulu
