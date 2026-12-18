import LanternProofs.RISCV64.StateCacheInit.Walk
noncomputable section
namespace Lantern.Proofs.RISCV64.StateCacheInit

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.StateCacheInit
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)

open lantern_zero_deltas (csave crestore cimm cmove caddi wideAdd ret auipcInst jalrInst)
variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n : Nat}
  {m b : Lantern.Reference.Memory} {a : Args}
def Good (e : Env) (a : Args) (d : DataAccess) :=
  ∀ q ∈ d.addresses, stack e q ∨ Writable a q ∨ (d.write = false ∧ Readable a q)

def Valid (e : Env) (a : Args) (ev : Event) :=
  (ev.sp = low e ∨ ev.sp = e.cpu.reg 2) ∧ (ev.target = none ∨ ev.target = some (target e)) ∧
    ∀ d ∈ ev.accesses, Good e a d

def Safe (e : Env) (a : Args) (l : List Event) := ∀ ev ∈ l, Valid e a ev

theorem safeApp {l r : List Event} : Safe e a (l++r) ↔ Safe e a l ∧ Safe e a r := by
  simp [Safe]
  grind

theorem safeCons {x : Event} {l : List Event} : Safe e a (x::l) ↔ Valid e a x ∧ Safe e a l := by
  simp [Safe]

theorem nilSafe : Safe e a [] := by simp [Safe]
theorem silentOK : Valid e a (quiet e i) := ⟨.inl rfl,.inl rfl,fun _ h => (List.not_mem_nil h).elim⟩
theorem callOK {k : Bool} : Valid e a (callEvent e k) := ⟨.inl rfl,.inr rfl,fun _ h => (List.not_mem_nil h).elim⟩

theorem frameOK (ha : admitted e m a) (wr : Bool) : Valid e a (frameEvent e i wr) := by
  refine ⟨.inl rfl,.inl rfl,?_⟩
  intro d hd q hq
  cases List.mem_singleton.mp hd
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  exact .inl (slotByte ha (n:=32) (by decide) (List.mem_range.mp hj))

theorem highOK : Valid e a (row e i (e.cpu.reg 2) []) :=
  ⟨.inr rfl,.inl rfl,fun _ h => (List.not_mem_nil h).elim⟩

theorem safeNested (he : Entry m a) (ha : admitted e m a) {b : Bool} (ready : Lantern.Reference.StateCacheInit.Ready a b) :
    Safe e a (callEvent e b :: nestedLog e a b) ∧
    (nestedLog e a b).length ≤ Lantern.Reference.SrLayout.budget a.seed.plan := by
  have ent := child he (tempOK ha) ready (b:=m) (fun _ _ => rfl)
  refine ⟨safeCons.mpr ⟨callOK,?_⟩,SrLayout.lengthBound (view e) ent⟩
  intro ev hv
  obtain ⟨⟨pc,k⟩,hk,rfl⟩ := List.mem_map.mp hv
  refine ⟨.inl (viewSp e),.inl rfl,?_⟩
  intro d hd q hq
  have ok : Lantern.Reference.SrLayout.Safe (plan e a b) (SrLayout.routeLog (plan e a b)) :=
    Lantern.Reference.SrLayout.safeAppend (Lantern.Reference.SrLayout.pathSafe .riscv64 ent).1 (by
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
    have w : Lantern.Reference.SrLayout.Writable (a.plan (bottom e+16) b) _ :=
      Lantern.Reference.SrLayout.Grant.byte
        (show Lantern.Reference.SrLayout.Grant (plan e a b) true p from good) (List.mem_range.mp hj)
    rcases writePlan ready w with g | g
    · exact .inl (withinSlot ha (by decide) g)
    · exact .inr (.inl g.2)

theorem safety (he : Entry m a) (ha : admitted e m a) :
    Safe e a (events e a) ∧ (events e a).length ≤ stepBound m a := by
  have slotOK (i n : Nat) (bound : n+8 ≤ 48) (w : Bool) :
      Valid e a (rwEvent e i w (bottom e+n)) := by
    refine ⟨.inl rfl,.inl rfl,?_⟩
    intro d hd q hq
    cases List.mem_singleton.mp hd
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
    exact .inl (slotByte ha bound (List.mem_range.mp hj))
  have initial : Safe e a (beforeCall e) := by
    simp only [beforeCall,safeCons]
    exact ⟨highOK,frameOK ha true,slotOK 4 0 (by decide) true,slotOK 6 8 (by decide) true,
      silentOK,silentOK,silentOK,silentOK,silentOK,nilSafe⟩
  have endOK (i : Nat) : Safe e a (epilogue e i) :=
    safeCons.mpr ⟨frameOK ha false,safeCons.mpr ⟨silentOK,safeCons.mpr ⟨highOK,nilSafe⟩⟩⟩
  have single (i p : Nat) (w : Bool) (h : Good e a ⟨w,addr p,8⟩) : Valid e a (rwEvent e i w p) :=
    ⟨.inl rfl,.inl rfl,fun _ g => (List.mem_singleton.mp g).symm ▸ h⟩
  have checked : Safe e a (checkLog e a) := by
    simp only [checkLog,safeCons]
    refine ⟨slotOK 28 0 (by decide) false,slotOK 30 8 (by decide) false,single _ _ _ ?_,
      slotOK 36 16 (by decide) false,silentOK,nilSafe⟩
    intro q h
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
    refine .inr (.inr ⟨rfl,.inr ?_⟩)
    change Within a.cache 8 (addr a.cache+addr j)
    rw [← BitVec.ofNat_add]
    exact Lantern.Reference.SrLayout.byteIn he.input.sizeFit (List.mem_range.mp hj)
  obtain ⟨first,h₁⟩ := safeNested (b:=false) he ha (by simp [Lantern.Reference.StateCacheInit.Ready])
  unfold events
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
    refine ⟨single _ _ _ ?_,single _ _ _ (write 8 (by decide)),single _ _ _ (write 16 (by decide)),
      silentOK,silentOK,silentOK,silentOK,silentOK,nilSafe⟩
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

theorem equal : spec.Equal .riscv64 stepBound machine := by
  intro e m a he ha
  obtain ⟨hs,len⟩ := safety he ha
  obtain ⟨t,walk,retOk,res,frame⟩ := execution e m a he ha
  have ex : e.execRun e.sail e.cpu t.sail t.cpu (events e a) := by rw [ha.1.execRun];exact walk
  refine ⟨⟨t,project e t.cpu (events e a),events e a,ex,rfl⟩,?_⟩
  intro f run hx
  obtain ⟨l,hw,rfl⟩ := hx
  rw [ha.1.execRun] at hw
  obtain ⟨sail,cpu,rfl⟩ := Walk.unique hw walk
  have eq : f = t := by
    change Final at f
    cases f;cases t;congr
  subst f
  refine ⟨⟨res,?_,?_,fun q hw _ ns => frame q ns hw,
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
    obtain ⟨ev,hev,eq⟩ := List.mem_filterMap.mp (show name ∈ calls e (events e a) from hname)
    rcases (hs ev hev).2.1 with h | h
    · rw [h] at eq;contradiction
    · rw [h,Option.map_some,ha.1.name] at eq
      exact List.mem_singleton.mpr (Option.some.inj eq).symm
  · apply stackUse_le_of_all
    intro ev hev
    rcases (hs ev hev).1 with h | h
    · rw [h,lowEq ha,show e.cpu.reg 2 - (e.cpu.reg 2#5-48) = 48#64 by bv_omega]
      exact Nat.le_refl _
    · rw [h,BitVec.sub_self];exact Nat.zero_le _

theorem sameEvents {e₁ e₂ : Env} (a : Args) (hp : SamePublic e₁ e₂) :
    events e₁ a = events e₂ a := by
  have base := hp.1
  have sp := hp.2.2.2.2.2.2.1
  have sp' : e₁.cpu.reg 2#5 = e₂.cpu.reg 2#5 := sp
  have mid : nestedLog e₁ a = nestedLog e₂ a := by
    funext k
    have eq : plan e₁ a k = plan e₂ a k := by simp only [plan,bottom,top,sp']
    unfold nestedLog
    rw [eq]
    apply List.map_congr_left
    intro x _
    have hb : (view e₁).base = (view e₂).base := by change target e₁ = target e₂;unfold target;rw [base]
    simp only [SrLayout.observe,SrLayout.row,SrLayout.low,viewSp,low,bottom,top,sp',hb]
  simp only [events,beforeCall,epilogue,checkLog,writes,rd,rwEvent,quiet,row,frameEvent,slot,low,bottom,top,callEvent,
    mid,target,base,sp,sp']

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ run₁ run₂ he₁ he₂ ha₁ ha₂ hp _ ex₁ ex₂
  obtain ⟨_,hw₁,_⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨_,hw₂,_⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨t₁,hx₁,rfl⟩ := ex₁
  obtain ⟨t₂,hx₂,rfl⟩ := ex₂
  rw [ha₁.1.execRun] at hx₁
  rw [ha₂.1.execRun] at hx₂
  rw [(Walk.unique hx₁ hw₁).2.2,(Walk.unique hx₂ hw₂).2.2]
  have hs := (safety he₁ ha₁).1
  rw [← sameEvents a hp]
  generalize events e₁ a = l at hs ⊢
  have hd (w : Bool) : dataBytes e₁ w l = dataBytes e₂ w l := by
    simp only [dataBytes,stack,image,hp.1,hp.2.1,hp.2.2.2.1,hp.2.2.2.2.2.2.1]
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

def controlExecution (e : Env) (f : Final)
    (pcs : List Lantern.Reference.Address) : Prop :=
  ∃ trace : List (Event), e.execRun e.sail e.cpu f.sail f.cpu trace ∧ pcs = trace.map Event.pc

/-- The two genuine, return-delimited traces retire the same instruction addresses. -/
abbrev ControlTrace := Lantern.Reference.StateCacheInit.ControlTrace machine controlExecution

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hpub _ hex₁ hex₂
  obtain ⟨es₁, hw₁, rfl⟩ := hex₁
  obtain ⟨es₂, hw₂, rfl⟩ := hex₂
  obtain ⟨_,w₁,_⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨_,w₂,_⟩ := execution e₂ m₂ a he₂ ha₂
  rw [ha₁.1.execRun] at hw₁
  rw [ha₂.1.execRun] at hw₂
  have h₁ := (Walk.unique hw₁ w₁).2.2
  have h₂ := (Walk.unique hw₂ w₂).2.2
  change Env at e₁ e₂
  rw [h₁, h₂]
  exact congrArg (List.map Event.pc) (sameEvents a hpub)

end Lantern.Proofs.RISCV64.StateCacheInit
