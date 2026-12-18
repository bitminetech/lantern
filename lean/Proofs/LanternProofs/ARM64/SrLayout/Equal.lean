import LanternProofs.ARM64.SrLayout.Tail

namespace Lantern.ARM64.SrLayout

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.SrLayout
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 16000000
set_option maxRecDepth 16000

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s t : State}
  {i p h pos n x y : Nat} {z : Row} {rs : List Row}

private def Runs (e : Env) (m : Lantern.Reference.Memory) (a : Args) (s : State) (log : List Event) :=
  ∃ f, DWalk e.prog e.mkEvent 0 s f log ∧ (machine).returned e f ∧
    (spec).result m a (get f 0).toNat f.mem.read8 ∧
    (∀ p, ¬Writable a p → f.mem.read8 p = m p) ∧
    (∀ q, f.mem.perm q = e.state.mem.perm q) ∧
      (∀ q, e.state.mem.isLazyFree q = false → f.mem.isLazyFree q = false) ∧
      (∀ q, ¬Writable a q → f.mem.cells q = e.state.mem.cells q)

private theorem apartReg {k j : Nat} (lo : 18 ≤ k) (hi : k ≤ 30) (small : j < 18) :
    BitVec.ofNat 5 k ≠ BitVec.ofNat 5 j := by
  intro heq
  have h := congrArg BitVec.toNat heq
  simp only [BitVec.toNat_ofNat] at h
  omega

private def quiet (e : Env) (i : Nat) : Event := ⟨pcAt e i,e.state.sp,[],none⟩

private theorem done (ha : admitted e m a) (i : Nat) (status : BitVec 16) (hi : i+1 < 60)
    (hz : (instrs)[i]! = movZ 0 status) (hr : (instrs)[i+1]! = retInst)
    (s : State) (ps : s.pc = pcAt e i) (run : s.status = .Running)
    (sp : s.sp = e.state.sp) (fp : floatingState s = floatingState e.state)
    (saved : ∀ j, 18 ≤ j → j ≤ 30 → get s j = get e.state j)
    (hc : e.prog.CodeLoaded s.mem)
    (rd : ∀ p, Readable a p → s.mem.canRead p 1 = true)
    (wr : ∀ p, Writable a p → s.mem.canWrite p 1 = true)
    (post : result m a (status.zeroExtend 64).toNat s.mem.read8 ∧
      (∀ p, ¬Writable a p → s.mem.read8 p = m p) ∧
      (∀ q, s.mem.perm q = e.state.mem.perm q) ∧
      (∀ q, e.state.mem.isLazyFree q = false → s.mem.isLazyFree q = false) ∧
      (∀ q, ¬Writable a q → s.mem.cells q = e.state.mem.cells q)) :
    Runs e m a s [quiet e i,quiet e (i+1)] := by
  let d := (put s 0 (status.zeroExtend 64)).advancePC
  let f := d.setPC (ret e)
  have pd : d.pc = pcAt e (i+1) := advancePcAt (s := put s 0 (status.zeroExtend 64)) ps
  have w := one (i:=i) (s:=s) (t:=d) ha ⟨ps,run,sp,fp,saved,hc,rd,wr,post.2.1,post.2.2.1,post.2.2.2.1,post.2.2.2.2⟩ (by omega) hz rfl rfl
    (movZStep ..) .none (Event.mk.injEq .. |>.mpr ⟨ps,sp,rfl,rfl⟩)
  have keep (j : Nat) (lo : 18 ≤ j) (up : j ≤ 30) : get d j = get e.state j := by
    unfold d
    rw [getNext,getPutOther _ _ _ _ (apartReg lo up (by decide : 0 < 18)),saved j lo up]
  have last : e.prog.evalInst retInst d = f := by
    rw [retStep,keep 30 (by decide) (by decide)]
    rfl
  have hit := fetchAtWord (s := d) (i := ⟨i+1,hi⟩) ha.1 hc pd
  rw [hr] at hit
  have tail := DWalk.last (s := d) (prog := e.prog) (mkEv := e.mkEvent) run
    hit (by rfl) (by rw [last];exact run)
  have obs : e.mkEvent retInst d = quiet e (i+1) := by
    rw [ha.1.mkEvent]
    exact Event.mk.injEq .. |>.mpr ⟨pd,sp,rfl,rfl⟩
  rw [last,obs] at tail
  refine ⟨f,w tail,⟨⟨rfl,sp,?_,keep 18 (by decide) (by decide)⟩,fp⟩,?_⟩
  · intro j lo up
    exact keep j (by omega) (by omega)
  · have value : get f 0 = status.zeroExtend 64 := by
      unfold f d; rw [getPc,getNext,getPutSame _ _ _ (by decide)]
    rw [value]
    exact post

def routeLog (a : Args) := path a .arm64 ++ [(232,Touch.none),(236,Touch.none)]
def footprint (e : Env) (a : Args) := (routeLog a).map (observe e)

theorem execution (ha : machine.admissible e m a) (he : Entry m a) :
    Runs e m a e.state (footprint e a) := by
  have h := ha.2
  have start : (backend e m a).start e.state :=
    ⟨⟨by simpa only [pcAt,ha.1.offset] using h.pc,h.running,rfl,rfl,fun _ _ _ => rfl,
      h.loaded,h.readPerm,fun q hq => (h.writePerm q hq).2,fun q _ => h.memory q,fun _ => rfl,fun _ g => g,fun _ _ => rfl⟩,
      h.argRegs 0 (by simp [argsList]),h.argRegs 1 (by simp [argsList]),h.argRegs 2 (by simp [argsList]),h.argRegs 3 (by simp [argsList]),
      funext h.memory⟩
  obtain ⟨t,ht,res,seg⟩ := (blocks ha he).run he start
  change Ready e m a 58 t at ht
  obtain ⟨f,walk,rest⟩ := done ha 58 0 (by decide) rfl rfl t ht.pc ht.running ht.sp ht.fp
    ht.saved ht.loaded ht.read ht.write ⟨res,ht.outside,ht.perms,ht.lazy,ht.cells⟩
  rw [footprint,routeLog,List.map_append]
  exact ⟨f,seg walk,rest⟩

theorem allowed (e : Env) (he : Entry m a) (w : Bool) (q : Lantern.Reference.Address)
    (h : q ∈ dataBytes e w (footprint e a)) :
    if w then spec.writable m a q else spec.readable m a q := by
  obtain ⟨xx,hx,hq⟩ := List.mem_flatMap.mp (List.mem_filter.mp h).1
  obtain ⟨hx,hw⟩ := List.mem_filter.mp hx
  rw [← beq_iff_eq.mp hw]
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  obtain ⟨ev,hev,hxx⟩ := List.mem_flatMap.mp hx
  obtain ⟨⟨i,k⟩,hi,rfl⟩ := List.mem_map.mp hev
  have ok : Safe a (routeLog a) := safeAppend (pathSafe .arm64 he).1 (by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl <;> trivial)
  have good := ok _ hi
  cases k with
  | none => cases hxx
  | read p =>
    obtain rfl := List.mem_singleton.mp hxx
    exact Grant.byte (show Grant a false p from good) (List.mem_range.mp hj)
  | write p =>
    obtain rfl := List.mem_singleton.mp hxx
    exact Grant.byte (show Grant a true p from good) (List.mem_range.mp hj)

theorem lengthBound (e : Env) (he : Entry m a) : (footprint e a).length ≤ stepBound m a := by
  have b := (pathSafe .arm64 he).2
  simp only [stepBound,footprint,List.length_map,routeLog,List.length_append,List.length_cons,List.length_nil]
  omega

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

abbrev ControlTrace := Lantern.Reference.SrLayout.ControlTrace (machine) controlExecution

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hp _ ex₁ ex₂
  obtain ⟨_, hw₁, _⟩ := execution ha₁ he₁
  obtain ⟨_, hw₂, _⟩ := execution ha₂ he₂
  obtain ⟨t₁, hx₁, rfl⟩ := ex₁
  obtain ⟨t₂, hx₂, rfl⟩ := ex₂
  rw [(DWalk.unique hx₁ hw₁).2, (DWalk.unique hx₂ hw₂).2]
  rw [samePath a hp.1 hp.2.2.2.2.2.1]

end Lantern.ARM64.SrLayout
