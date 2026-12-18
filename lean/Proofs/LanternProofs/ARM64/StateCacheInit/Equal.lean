import LanternProofs.ARM64.StateCacheInit.Walk
namespace Lantern.ARM64.StateCacheInit

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.StateCacheInit
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_node_eth1_check
  (value putValue putOther putPC putMemPC pcNext putMemValue putSameMem wordCanRead wordCanWrite
   read64_eq_of_read8_eq read64_write64 r movz setFp iRet saves restores put putMem moveZero retStep
   step_stp_sp_pre step_stp_sp_off step_ldp_sp_off step_ldp_sp_post step_add_imm_zero)
open Lantern.Proofs.ARM64.lantern_app_store_slot (event immOp regOp)

set_option maxHeartbeats 1800000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {i : Nat}

def Good (e : Env) (a : Args) (d : DataAccess) :=
  ∀ q ∈ d.addresses, stack e q ∨ Writable a q ∨ (d.write = false ∧ Readable a q)

def Valid (e : Env) (a : Args) (ev : Event) :=
  (ev.low = low e ∨ ev.low = e.state.sp) ∧ (ev.target = none ∨ ev.target = some (target e)) ∧
    ∀ d ∈ ev.accesses, Good e a d

def Safe (e : Env) (a : Args) (l : List Event) := ∀ ev ∈ l, Valid e a ev

theorem safeApp {l r : List Event} : Safe e a (l++r) ↔ Safe e a l ∧ Safe e a r := by
  simp [Safe]
  grind

theorem safeCons {x : Event} {l : List Event} : Safe e a (x::l) ↔ Valid e a x ∧ Safe e a l := by
  simp [Safe]

theorem nilSafe : Safe e a [] := by simp [Safe]
theorem silentOK : Valid e a (frameEvent e i []) := ⟨.inl rfl,.inl rfl,fun _ h => (List.not_mem_nil h).elim⟩
theorem callOK {k : Bool} : Valid e a (callEvent e k) := ⟨.inl rfl,.inr rfl,fun _ h => (List.not_mem_nil h).elim⟩

theorem pairOK (ha : admitted e m a) {n : Nat} (hn : n+16 ≤ 48)
    {sp : BitVec 64} (hs : sp = low e ∨ sp = e.state.sp) (w : Bool) :
    Valid e a ⟨e.base+addr (4*i),sp,pairAccess e w n,none⟩ := by
  refine ⟨hs,.inl rfl,?_⟩
  intro d hd q hq
  left
  change d ∈ pairAccess e w n at hd
  simp only [pairAccess,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl <;> obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  · exact stackWordByte ha n j (by omega) (List.mem_range.mp hj)
  · exact stackWordByte ha (n+8) j (by omega) (List.mem_range.mp hj)

theorem safeNested (he : Entry m a) (ha : admitted e m a) {b : Bool} (ready : Ready a b) :
    Safe e a (callEvent e b :: nestedLog e a b) ∧
    (nestedLog e a b).length ≤ Lantern.Reference.SrLayout.budget a.seed.plan := by
  have ent := child he (tempOK ha) ready (b:=m) (fun _ _ => rfl)
  refine ⟨safeCons.mpr ⟨callOK,?_⟩,SrLayout.lengthBound (nested e {e.state with sp := low e}) ent⟩
  intro ev hv
  obtain ⟨⟨pc,k⟩,hk,rfl⟩ := List.mem_map.mp hv
  refine ⟨.inl rfl,.inl rfl,?_⟩
  intro d hd q hq
  have ok : Lantern.Reference.SrLayout.Safe (plan e a b) (SrLayout.routeLog (plan e a b)) :=
    Lantern.Reference.SrLayout.safeAppend (Lantern.Reference.SrLayout.pathSafe .arm64 ent).1 (by
      intro x hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl | rfl <;> trivial)
  have good := ok _ hk
  cases k with
  | none => cases hd
  | read p =>
    cases List.mem_singleton.mp hd
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
    exact .inr (.inr ⟨rfl,.inl (Lantern.Reference.SrLayout.Grant.byte
      (show Lantern.Reference.SrLayout.Grant (plan e a b) false p from good) (List.mem_range.mp hj))⟩)
  | write p =>
    cases List.mem_singleton.mp hd
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
    have w : Lantern.Reference.SrLayout.Writable (a.plan (stackBase e+32) b) _ :=
      Lantern.Reference.SrLayout.Grant.byte
        (show Lantern.Reference.SrLayout.Grant (plan e a b) true p from good) (List.mem_range.mp hj)
    rcases writePlan ready w with g | g
    · exact .inl (stackByte ha (by decide) g)
    · exact .inr (.inl g.2)

theorem safety (he : Entry m a) (ha : admitted e m a) :
    Safe e a (footprint e a) ∧ (footprint e a).length ≤ stepBound m a := by
  have initial : Safe e a (beforeCall e) := by
    simp only [beforeCall,safeCons]
    exact ⟨pairOK (i:=0) (n:=0) ha (by decide) (.inr rfl) true,silentOK,
      pairOK (i:=2) (n:=16) ha (by decide) (.inl rfl) true,silentOK,silentOK,silentOK,silentOK,nilSafe⟩
  have endOK (i : Nat) : Safe e a (epilogue e i) :=
    safeCons.mpr ⟨pairOK (i:=i) (n:=0) ha (by decide) (.inl rfl) false,
      safeCons.mpr ⟨⟨.inr rfl,.inl rfl,fun _ h => (List.not_mem_nil h).elim⟩,nilSafe⟩⟩
  have single (i : Nat) (x : DataAccess) (h : Good e a x) : Valid e a (frameEvent e i [x]) :=
    ⟨.inl rfl,.inl rfl,fun _ g => (List.mem_singleton.mp g).symm ▸ h⟩
  have checked : Safe e a (checkLog e a) := by
    simp only [checkLog,safeCons]
    refine ⟨pairOK (i:=8) (n:=16) ha (by decide) (.inl rfl) false,single _ _ ?_,single _ _ ?_,
      silentOK,silentOK,nilSafe⟩
    · intro q h
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
      exact .inl (stackWordByte ha 32 j (by decide) (List.mem_range.mp hj))
    · intro q h
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
      refine .inr (.inr ⟨rfl,.inr ?_⟩)
      change Within a.cache 8 (addr a.cache+addr j)
      rw [← BitVec.ofNat_add]
      exact Lantern.Reference.SrLayout.byteIn he.input.sizeFit (List.mem_range.mp hj)
  obtain ⟨first,h₁⟩ := safeNested (b:=false) he ha (by simp [Ready])
  unfold footprint
  by_cases small : a.room < a.need
  · rw [ite_eq_left small]
    refine ⟨safeApp.mpr ⟨safeApp.mpr ⟨safeApp.mpr ⟨initial,first⟩,checked⟩,
      safeCons.mpr ⟨silentOK,endOK _⟩⟩,?_⟩
    simp only [beforeCall,checkLog,epilogue,List.length_append,List.length_cons,
      List.length_nil,stepBound,budget]
    omega
  have ok := Nat.le_of_not_lt small
  obtain ⟨second,h₂⟩ := safeNested (b:=true) he ha (fun _ => ok)
  have write (n : Nat) (l : n+8 ≤ 24) : Good e a ⟨true,addr (a.cache+n),8⟩ := by
    intro q h
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
    have j8 : j < 8 := List.mem_range.mp hj
    have := needBounds a
    have fit := he.roomFit
    unfold Fits at fit
    refine .inr (.inl ?_)
    change Within a.cache a.room (addr (a.cache+n) + addr j)
    unfold Within
    rw [← BitVec.ofNat_add,Lantern.Reference.SrLayout.addrNat (by omega)]
    omega
  have putOK : Safe e a (writes e a) := by
    simp only [writes,safeCons]
    refine ⟨single _ _ ?_,single _ _ (write 8 (by decide)),single _ _ (write 16 (by decide)),
      silentOK,silentOK,silentOK,silentOK,nilSafe⟩
    intro q h
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
    exact .inr (.inr ⟨rfl,.inl (he.input.countWord.byte (List.mem_range.mp hj))⟩)
  rw [ite_eq_right small]
  refine ⟨safeApp.mpr ⟨safeApp.mpr ⟨safeApp.mpr ⟨initial,first⟩,checked⟩,
    safeApp.mpr ⟨safeApp.mpr ⟨putOK,second⟩,endOK _⟩⟩,?_⟩
  simp only [beforeCall,checkLog,writes,epilogue,List.length_append,List.length_cons,
    List.length_nil,stepBound,budget]
  omega

theorem allowed {l} (hs : Safe e a l) (w : Bool) (q : Lantern.Reference.Address)
    (inside : q ∈ dataBytes e w l) : Writable a q ∨ (w = false ∧ Readable a q) := by
  obtain ⟨raw, exposed⟩ := List.mem_filter.mp inside
  obtain ⟨d, belongs, hq⟩ := List.mem_flatMap.mp raw
  obtain ⟨hd, kind⟩ := List.mem_filter.mp belongs
  obtain ⟨ev,hev,access⟩ := List.mem_flatMap.mp hd
  rw [← beq_iff_eq.mp kind]
  rcases (hs ev hev).2.2 d access q hq with bad | ok
  · simp [bad] at exposed
  · exact ok

theorem equal : spec.Equal .arm64 stepBound machine := by
  intro e m a he ha
  obtain ⟨hs,len⟩ := safety he ha
  obtain ⟨t,walk,retOk,status,mem⟩ := execution ha he
  refine ⟨⟨t,project e t (footprint e a),footprint e a,walk,rfl⟩,?_⟩
  intro f run ex
  obtain ⟨l,hw,rfl⟩ := ex
  obtain ⟨rfl,rfl⟩ := DWalk.unique hw walk
  refine ⟨⟨status,?_,?_,fun q hw _ ns => mem q hw ns,
    fun _ _ h => h.elim,fun _ => rfl,?_,?_,len,rfl⟩,retOk⟩
  · intro q hq
    rcases allowed hs true q hq with ok | ⟨bad,_⟩
    · exact .inl ok
    · contradiction
  · intro q hq
    rcases allowed hs false q hq with ok | ⟨_,ok⟩
    · exact .inr (.inl ok)
    · exact .inl ok
  · intro name hname
    obtain ⟨ev,hev,eq⟩ := List.mem_filterMap.mp (show name ∈ calls e (footprint e a) from hname)
    rcases (hs ev hev).2.1 with h | h
    · rw [h] at eq;contradiction
    · rw [h,Option.map_some,ha.1.name] at eq
      exact List.mem_singleton.mpr (Option.some.inj eq).symm
  · apply stackUse_le_of_all
    intro ev hev
    rcases (hs ev hev).1 with h | h
    · rw [h,lowEq ha,show e.state.sp - (e.state.sp-48) = 48#64 by bv_omega]
      exact Nat.le_refl _
    · rw [h,BitVec.sub_self];exact Nat.zero_le _

theorem sameEvents {e₁ e₂ : Env} (a : Args) (hp : SamePublic e₁ e₂) :
    footprint e₁ a = footprint e₂ a := by
  have base := hp.1
  have sp := hp.2.2.2.2.2.1
  have lo : low e₁ = low e₂ := by simp only [low,stackBase,sp]
  have fr : frameEvent e₁ = frameEvent e₂ := by unfold frameEvent;rw [base,lo]
  have pa : pairAccess e₁ = pairAccess e₂ := by funext w n;simp only [pairAccess,slot,stackBase,sp]
  have call : callEvent e₁ = callEvent e₂ := by funext b;simp only [callEvent,target,lo,base]
  have mid : nestedLog e₁ a = nestedLog e₂ a := by
    funext k
    have eq : plan e₁ a k = plan e₂ a k := by simp only [plan,stackBase,sp]
    unfold nestedLog
    rw [eq]
    apply List.map_congr_left
    intro x _
    simp only [SrLayout.observe,nested,target,lo,base]
  simp only [footprint,beforeCall,call,checkLog,writes,epilogue,mid,fr,pa,base,sp,slot,stackBase]

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ run₁ run₂ he₁ he₂ ha₁ ha₂ hp _ ex₁ ex₂
  obtain ⟨_,hw₁,_⟩ := execution ha₁ he₁
  obtain ⟨_,hw₂,_⟩ := execution ha₂ he₂
  obtain ⟨t₁,hx₁,rfl⟩ := ex₁
  obtain ⟨t₂,hx₂,rfl⟩ := ex₂
  rw [(DWalk.unique hx₁ hw₁).2,(DWalk.unique hx₂ hw₂).2]
  have hs := (safety he₁ ha₁).1
  rw [← sameEvents a hp]
  generalize footprint e₁ a = l at hs ⊢
  have hd (w : Bool) : dataBytes e₁ w l = dataBytes e₂ w l := by
    simp only [dataBytes,stack,image,hp.1,hp.2.1,hp.2.2.2.1,hp.2.2.2.2.2.1]
  refine ⟨hd false,hd true,?_,rfl,rfl⟩
  change calls e₁ l = calls e₂ l
  clear hd
  unfold calls
  induction l with
  | nil => rfl
  | cons ev tail ih =>
    obtain ⟨hv,ht⟩ := safeCons.mp hs
    rw [List.filterMap_cons,List.filterMap_cons,ih ht]
    rcases hv.2.1 with eq | eq
    · rw [eq];rfl
    · have h : target e₁ = target e₂ := by unfold target;rw [hp.1]
      simp only [eq,Option.map_some,ha₁.1.name,show e₂.calleeName (target e₁) = "lantern_sr_layout" by rw [h,ha₂.1.name]]

def controlExecution (e : Env) (f : State) (pcs : List Lantern.Reference.Address) : Prop :=
  ∃ trace, DWalk e.prog e.mkEvent 0 e.state f trace ∧ pcs = trace.map Event.pc

abbrev ControlTrace := Lantern.Reference.StateCacheInit.ControlTrace machine controlExecution

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hp _ ex₁ ex₂
  obtain ⟨_, hw₁, _⟩ := execution ha₁ he₁
  obtain ⟨_, hw₂, _⟩ := execution ha₂ he₂
  obtain ⟨t₁, hx₁, rfl⟩ := ex₁
  obtain ⟨t₂, hx₂, rfl⟩ := ex₂
  rw [(DWalk.unique hx₁ hw₁).2, (DWalk.unique hx₂ hw₂).2]
  exact congrArg (List.map Event.pc) (sameEvents a hp)

end Lantern.ARM64.StateCacheInit
