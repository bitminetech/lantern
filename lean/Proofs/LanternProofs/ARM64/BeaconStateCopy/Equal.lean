import LanternProofs.StateRelocationFootprint
import LanternProofs.ARM64.BeaconStateCopy.Blocks

namespace Lantern.ARM64.BeaconStateCopy

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.BeaconStateCopy
open Lantern.Reference.StateCopySize (Cursor Scan Part tableBytes cap addrPlus addrMinus addrMul addrNat leftShift rightShift notZero)
open Lantern.Proofs.BeaconStateCopy
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 16000000
set_option maxRecDepth 16000

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s t : State}
  {i p h pos n x y : Nat} {z : Part} {rs : List Part}

private def Runs (e : Env) (m : Lantern.Reference.Memory) (a : Args) (s : State) (log : List Event) :=
  ∃ f, DWalk e.prog e.mkEvent 0 s f log ∧ (machine).returned e f ∧
    (spec).result m a (get f 0).toNat f.mem.read8 ∧
    (∀ p, ¬Writable a p → f.mem.read8 p = m p) ∧
    (∀ q, f.mem.perm q = e.state.mem.perm q) ∧
      (∀ q, e.state.mem.isLazyFree q = false → f.mem.isLazyFree q = false) ∧
      (∀ q, ¬Writable a q → f.mem.cells q = e.state.mem.cells q)

def lastPC (a : Args) := if status a.need a.capacity = 0 then 96 else if status a.need a.capacity = 1 then 98 else 100
def routeLog (a : Args) := path a .arm64 ++ [(4*lastPC a,Touch.none)]
def footprint (e : Env) (a : Args) := (routeLog a).map (observe e)

theorem execution (ha : machine.admissible e m a) (he : Entry m a) :
    Runs e m a e.state (footprint e a) := by
  have h := ha.2
  have start : (backend e m a).start e.state :=
    ⟨⟨by simpa only [pcAt,ha.1.offset] using h.pc,h.running,rfl,VectorFrame.refl _,fun _ _ _ => rfl,
      h.loaded,h.readPerm,fun q hq => (h.writePerm q hq).2,fun q _ => h.memory q,fun _ => rfl,fun _ g => g,fun _ _ => rfl⟩,
      h.argRegs 0 (by simp [argsList]),h.argRegs 1 (by simp [argsList]),h.argRegs 2 (by simp [argsList]),
      funext h.memory⟩
  obtain ⟨t,⟨ht,val⟩,res,frame,seg⟩ := (blocks ha he).run he start
  change Ready e m a (lastPC a) t at ht
  have lim : lastPC a < 101 := by unfold lastPC;split <;> first | decide | split <;> decide
  have op : (ops e a)[lastPC a]! = retInst := by unfold lastPC;split <;> first | rfl | split <;> rfl
  have hit := (fetch ha.1 ht.loaded ⟨lastPC a,lim⟩ ht.pc).trans (congrArg some op)
  let f := t.setPC (ret e)
  have last : e.prog.evalInst retInst t = f := by
    rw [retStep,ht.saved 30 (by decide) (by decide)]
    rfl
  have tail := DWalk.last (s := t) (prog := e.prog) (mkEv := e.mkEvent) ht.running
    hit (by rfl) (by rw [last];exact ht.running)
  have obs : e.mkEvent retInst t = observe e (4*lastPC a,Touch.none) := by
    rw [ha.1.mkEvent]
    exact Event.mk.injEq .. |>.mpr ⟨ht.pc,ht.sp,rfl,rfl⟩
  rw [last,obs] at tail
  rw [footprint,routeLog,List.map_append]
  refine ⟨f,seg tail,⟨⟨rfl,ht.sp,?_,ht.saved 18 (by decide) (by decide)⟩,⟨ht.vectors.1,ht.vectors.2⟩⟩,
    ?_,frame,ht.perms,ht.lazy,ht.cells⟩
  · intro j lo up
    exact ht.saved j (by omega) (by omega)
  · unfold f
    rw [getPc,val,addrNat (resultFits a)]
    exact res

theorem allowed (e : Env) (he : Entry m a) (w : Bool) (q : Lantern.Reference.Address)
    (h : q ∈ dataBytes e w (footprint e a)) :
    if w then spec.writable m a q else spec.readable m a q := by
  obtain ⟨xx,hx,hq⟩ := List.mem_flatMap.mp (List.mem_filter.mp h).1
  obtain ⟨hx,hw⟩ := List.mem_filter.mp hx
  rw [← beq_iff_eq.mp hw]
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  obtain ⟨ev,hev,hxx⟩ := List.mem_flatMap.mp hx
  obtain ⟨⟨i,k⟩,hi,rfl⟩ := List.mem_map.mp hev
  have ok : Safe a (routeLog a) := Safe.join (pathSafe .arm64 he) (by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    subst x;trivial)
  have good := ok _ hi
  cases k with
  | none => cases hxx
  | read p =>
    obtain rfl := List.mem_singleton.mp hxx
    exact Grant.byte (show Grant a false p 8 from good) (List.mem_range.mp hj)
  | write p =>
    obtain rfl := List.mem_singleton.mp hxx
    exact Grant.byte (show Grant a true p 8 from good) (List.mem_range.mp hj)
  | byte wr p =>
    obtain rfl := List.mem_singleton.mp hxx
    exact Grant.byte (show Grant a wr p 1 from good) (List.mem_range.mp hj)
  | pair wr p =>
    have g : Grant a wr p 32 := good
    rcases List.mem_cons.mp hxx with hm | hm
    · cases hm
      exact g.byte (j:=j) (by have h : j < 16 := (List.mem_range.mp hj);omega)
    · cases List.mem_singleton.mp hm
      exact g.back.byte (List.mem_range.mp hj)
  | repeatMove src dst n =>
    have g : Grant a false src n ∧ Grant a true dst n := good
    rcases List.mem_cons.mp hxx with hm | hm
    · cases hm
      exact g.1.byte (List.mem_range.mp hj)
    · cases List.mem_singleton.mp hm
      exact g.2.byte (List.mem_range.mp hj)

theorem lengthBound (e : Env) (_he : Entry m a) : (footprint e a).length ≤ stepBound m a := by
  simp only [budget,stepBound,footprint,List.length_map,routeLog,List.length_append,List.length_cons,List.length_nil]
  exact Nat.le_refl _

private theorem callFree (e : Env) (a : Args) : calls e (footprint e a) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro c h
  obtain ⟨v,hv,hc⟩ := List.mem_filterMap.mp h
  obtain ⟨⟨i,u⟩,_,rfl⟩ := List.mem_map.mp hv
  cases u <;> cases hc

private theorem stackZero (e : Env) (a : Args) : stackUse e (footprint e a) = 0 := by
  have allSp : ∀ ev ∈ footprint e a, ev.low = e.state.sp := by
    intro ev hv
    obtain ⟨⟨i,u⟩,_,rfl⟩ := List.mem_map.mp hv
    cases u <;> rfl
  have fold (l : List Event) (h : ∀ ev ∈ l, ev.low = e.state.sp) :
      (l.map fun ev => (e.state.sp - ev.low).toNat).foldl max 0 = 0 := by
    induction l with
    | nil => rfl
    | cons ev rest ih =>
      simp only [List.map_cons,List.foldl_cons,h ev (List.mem_cons_self ..),BitVec.sub_self]
      change (rest.map _).foldl max 0 = _
      exact ih (fun ev hm => h ev (List.mem_cons_of_mem _ hm))
  exact fold _ allSp

private theorem samePath {e f : Env} (a : Args) (hb : e.base = f.base)
    (hs : e.state.sp = f.state.sp) : footprint e a = footprint f a := by
  apply List.map_congr_left
  rintro ⟨i,k⟩ _
  cases k <;> simp only [observe,hb,hs]

attribute [local irreducible] footprint

theorem equal : (spec).Equal .arm64 stepBound (machine) := by
  intro e m a he ha
  obtain ⟨t, walk, retOk, postOk, frame, _⟩ := execution ha he
  refine ⟨⟨t, project e t (footprint e a), footprint e a, walk, rfl⟩, ?_⟩
  intro f run ex
  obtain ⟨trace, hw, rfl⟩ := ex
  obtain ⟨rfl, rfl⟩ := DWalk.unique hw walk
  refine ⟨⟨postOk, fun q hq => Or.inl (allowed e he true q hq),
    fun q hq => Or.inl (allowed e he false q hq), fun q hq _ _ => frame q hq,

    fun _ _ h => h.elim, fun _ => rfl, ?_, ?_, ?_, rfl⟩, retOk⟩
  · intro c hc
    change c ∈ calls e (footprint e a) at hc
    rw [callFree e a] at hc
    exact (List.not_mem_nil hc).elim
  · exact Nat.le_of_eq (stackZero e a)
  · exact lengthBound e he

theorem publicTrace : (spec).PublicTrace (machine) := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ run₁ run₂ he₁ he₂ ha₁ ha₂ hp _ ex₁ ex₂
  obtain ⟨_, hw₁, _⟩ := execution ha₁ he₁
  obtain ⟨_, hw₂, _⟩ := execution ha₂ he₂
  obtain ⟨t₁, hx₁, rfl⟩ := ex₁
  obtain ⟨t₂, hx₂, rfl⟩ := ex₂
  rw [(DWalk.unique hx₁ hw₁).2, (DWalk.unique hx₂ hw₂).2]
  rcases hp with ⟨hb, hz, _, hk, _, hs, _⟩
  have ht := samePath a hb hs
  have hd (w : Bool) : dataBytes e₁ w (footprint e₁ a) = dataBytes e₂ w (footprint e₂ a) := by
    rw [ht]
    simp only [dataBytes,stack,image,hb,hz,hk,hs]
  refine ⟨hd false,hd true,?_,?_,?_⟩
  · exact (callFree e₁ a).trans (callFree e₂ a).symm
  · rfl
  · exact congrArg List.length ht

def controlExecution (e : Env) (f : State) (pcs : List Lantern.Reference.Address) : Prop :=
  ∃ trace, DWalk e.prog e.mkEvent 0 e.state f trace ∧ pcs = trace.map Event.pc

abbrev ControlTrace := Lantern.Reference.BeaconStateCopy.ControlTrace (machine) controlExecution

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hp _ ex₁ ex₂
  obtain ⟨_, hw₁, _⟩ := execution ha₁ he₁
  obtain ⟨_, hw₂, _⟩ := execution ha₂ he₂
  obtain ⟨t₁, hx₁, rfl⟩ := ex₁
  obtain ⟨t₂, hx₂, rfl⟩ := ex₂
  rw [(DWalk.unique hx₁ hw₁).2, (DWalk.unique hx₂ hw₂).2]
  rw [samePath a hp.1 hp.2.2.2.2.2.1]

end Lantern.ARM64.BeaconStateCopy
