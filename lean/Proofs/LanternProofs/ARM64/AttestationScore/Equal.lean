import LanternProofs.ARM64.AttestationScore.Blocks

namespace Lantern.ARM64.AttestationScore

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.AttestationScore
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 16000000
set_option maxRecDepth 16000

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s t : State}
  {i p h pos n x y : Nat}

private def Runs (e : Env) (m : Lantern.Reference.Memory) (a : Args) (s : State) (log : List Event) :=
  ∃ f, DWalk e.prog e.mkEvent 0 s f log ∧ (machine).returned e f ∧
    (spec).result m a (get f 0).toNat f.mem.read8 ∧
    (∀ p, ¬Writable a p → f.mem.read8 p = m p) ∧
    (∀ q, f.mem.perm q = e.state.mem.perm q) ∧
      (∀ q, e.state.mem.isLazyFree q = false → f.mem.isLazyFree q = false) ∧
      (∀ q, ¬Writable a q → f.mem.cells q = e.state.mem.cells q)

def lastPC (m : Lantern.Reference.Memory) (a : Args) := (match ref m a with | .ok _ => 78 | .overflow => 80 | .unknown => 82)
def routeLog (m : Lantern.Reference.Memory) (a : Args) := path m a .arm64 ++ [(4*lastPC m a,Touch.none)]
def footprint (e : Env) (m : Lantern.Reference.Memory) (a : Args) := (routeLog m a).map (observe e)

theorem execution (ha : machine.admissible e m a) (he : Entry m a) :
    Runs e m a e.state (footprint e m a) := by
  have h := ha.2
  have start : (backend e m a).start e.state :=
    ⟨⟨by simpa only [pcAt,ha.1.offset] using h.pc,h.running,rfl,rfl,fun _ _ _ => rfl,
      h.loaded,h.readPerm,fun q hq => (h.writePerm q hq).2,fun q _ => h.memory q,fun _ => rfl,fun _ g => g,fun _ _ => rfl⟩,
      h.argRegs 0 (by simp [argsList]),h.argRegs 1 (by simp [argsList]),
      h.argRegs 2 (by simp [argsList]),funext h.memory⟩
  obtain ⟨t,⟨ht,val⟩,res,frame,seg⟩ := (blocks ha he).run he start
  change Ready e m a (lastPC m a) t at ht
  have lim : lastPC m a < 83 := by unfold lastPC;cases ref m a <;> simp only [Answer.status] <;> decide
  have op : (ops e a)[lastPC m a]! = retInst := by unfold lastPC;cases ref m a <;> rfl
  have hit := (fetch ha.1 ht.loaded ⟨lastPC m a,lim⟩ ht.pc).trans (congrArg some op)
  let f := t.setPC (ret e)
  have last : e.prog.evalInst retInst t = f := by
    rw [retStep,ht.saved 30 (by decide) (by decide)]
    rfl
  have tail := DWalk.last (s := t) (prog := e.prog) (mkEv := e.mkEvent) ht.running
    hit (by rfl) (by rw [last];exact ht.running)
  have obs : e.mkEvent retInst t = observe e (4*lastPC m a,Touch.none) := by
    rw [ha.1.mkEvent]
    exact Event.mk.injEq .. |>.mpr ⟨ht.pc,ht.sp,rfl,rfl⟩
  rw [last,obs] at tail
  rw [footprint,routeLog,List.map_append]
  refine ⟨f,seg tail,⟨⟨rfl,ht.sp,?_,ht.saved 18 (by decide) (by decide)⟩,ht.fp⟩,
    ?_,frame,ht.perms,ht.lazy,ht.cells⟩
  · intro j lo up
    exact ht.saved j (by omega) (by omega)
  · unfold f
    rw [getPc,val,addrNat (show (ref m a).status < cap by cases ref m a <;> simp only [Answer.status] <;> decide)]
    exact res

theorem allowed (e : Env) (he : Entry m a) (w : Bool) (q : Lantern.Reference.Address)
    (h : q ∈ dataBytes e w (footprint e m a)) :
    if w then spec.writable m a q else spec.readable m a q := by
  obtain ⟨xx,hx,hq⟩ := List.mem_flatMap.mp (List.mem_filter.mp h).1
  obtain ⟨hx,hw⟩ := List.mem_filter.mp hx
  rw [← beq_iff_eq.mp hw]
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  obtain ⟨ev,hev,hxx⟩ := List.mem_flatMap.mp hx
  obtain ⟨⟨i,k⟩,hi,rfl⟩ := List.mem_map.mp hev
  have ok : Safe a (routeLog m a) := safeAppend (pathSafe .arm64 he).1 (by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    subst x;trivial)
  have good := ok _ hi
  cases k with
  | none => cases hxx
  | read p =>
    obtain rfl := List.mem_singleton.mp hxx
    exact Grant.byte (show Grant a false p from good) (List.mem_range.mp hj)
  | write p =>
    obtain rfl := List.mem_singleton.mp hxx
    exact Grant.byte (show Grant a true p from good) (List.mem_range.mp hj)

theorem lengthBound (e : Env) (he : Entry m a) : (footprint e m a).length ≤ stepBound m a := by
  have b := (pathSafe .arm64 he).2
  simp only [stepBound,footprint,List.length_map,routeLog,List.length_append,List.length_cons,List.length_nil]
  omega

private theorem callFree (e : Env) (m : Lantern.Reference.Memory) (a : Args) : calls e (footprint e m a) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro c h
  obtain ⟨v,hv,hc⟩ := List.mem_filterMap.mp h
  obtain ⟨⟨i,u⟩,_,rfl⟩ := List.mem_map.mp hv
  cases u <;> cases hc

private theorem stackZero (e : Env) (m : Lantern.Reference.Memory) (a : Args) : stackUse e (footprint e m a) = 0 := by
  have allSp : ∀ ev ∈ footprint e m a, ev.low = e.state.sp := by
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

private theorem samePath {e f : Env} (a : Args) {m₁ m₂ : Lantern.Reference.Memory}
    (he : Entry m₁ a) (hm : Same m₁ m₂ a) (hb : e.base = f.base)
    (hs : e.state.sp = f.state.sp) : footprint e m₁ a = footprint f m₂ a := by
  obtain ⟨route,out⟩ := sameResult .arm64 he hm
  unfold footprint routeLog lastPC
  rw [route,out]
  apply List.map_congr_left
  rintro ⟨i,k⟩ _
  cases k <;> simp only [observe,hb,hs]

attribute [local irreducible] footprint

theorem equal : (spec).Equal .arm64 stepBound (machine) := by
  intro e m a he ha
  obtain ⟨t, walk, retOk, postOk, frame, _⟩ := execution ha he
  refine ⟨⟨t, project e t (footprint e m a), footprint e m a, walk, rfl⟩, ?_⟩
  intro f run ex
  obtain ⟨trace, hw, rfl⟩ := ex
  obtain ⟨rfl, rfl⟩ := DWalk.unique hw walk
  refine ⟨⟨postOk, fun q hq => Or.inl (allowed e he true q hq),
    fun q hq => Or.inl (allowed e he false q hq), fun q hq _ _ => frame q hq,

    fun _ _ h => h.elim, fun _ => rfl, ?_, ?_, ?_, rfl⟩, retOk⟩
  · intro c hc
    change c ∈ calls e (footprint e m a) at hc
    rw [callFree e m a] at hc
    exact (List.not_mem_nil hc).elim
  · exact Nat.le_of_eq (stackZero e m a)
  · exact lengthBound e he

theorem publicTrace : (spec).PublicTrace (machine) := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ run₁ run₂ he₁ he₂ ha₁ ha₂ hp hmem ex₁ ex₂
  obtain ⟨_, hw₁, _⟩ := execution ha₁ he₁
  obtain ⟨_, hw₂, _⟩ := execution ha₂ he₂
  obtain ⟨t₁, hx₁, rfl⟩ := ex₁
  obtain ⟨t₂, hx₂, rfl⟩ := ex₂
  rw [(DWalk.unique hx₁ hw₁).2, (DWalk.unique hx₂ hw₂).2]
  rcases hp with ⟨hb, hz, _, hk, _, hs, _⟩
  have ht := samePath a he₁ hmem hb hs
  have hd (w : Bool) : dataBytes e₁ w (footprint e₁ m₁ a) = dataBytes e₂ w (footprint e₂ m₂ a) := by
    rw [ht]
    simp only [dataBytes,stack,image,hb,hz,hk,hs]
  refine ⟨hd false,hd true,?_,?_,?_⟩
  · exact (callFree e₁ m₁ a).trans (callFree e₂ m₂ a).symm
  · rfl
  · exact congrArg List.length ht

def controlExecution (e : Env) (f : State) (pcs : List Lantern.Reference.Address) : Prop :=
  ∃ trace, DWalk e.prog e.mkEvent 0 e.state f trace ∧ pcs = trace.map Event.pc

abbrev ControlTrace := Lantern.Reference.AttestationScore.ControlTrace (machine) controlExecution

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hp hmem ex₁ ex₂
  obtain ⟨_, hw₁, _⟩ := execution ha₁ he₁
  obtain ⟨_, hw₂, _⟩ := execution ha₂ he₂
  obtain ⟨t₁, hx₁, rfl⟩ := ex₁
  obtain ⟨t₂, hx₂, rfl⟩ := ex₂
  rw [(DWalk.unique hx₁ hw₁).2, (DWalk.unique hx₂ hw₂).2]
  rw [samePath a he₁ hmem hp.1 hp.2.2.2.2.2.1]

end Lantern.ARM64.AttestationScore
