import LanternProofs.ARM64.ActivationChurn.Return

namespace Lantern.Proofs.ARM64.ActivationChurn

open Lantern.Proofs.ARM64.BalanceChurn (bv64_sub48_sub_self bv64_sub_self within_of_add)
open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.ActivationChurn Lantern.Contract
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem


variable {k : Kind} {e : Contract.Env} {m : Lantern.Reference.Memory} {a : Args}
    {l : Site} {t f : Arm64.State} {tr : List Event}

def visible (e : Contract.Env) (p : BitVec 64) : Bool :=
  !decide (stack e p) && !decide (image e p)

def span8 (e : Contract.Env) (p : BitVec 64) :=
  ((List.range 8).map (fun j => p + BitVec.ofNat 64 j)).filter (visible e)

theorem frame8In {viewer : Contract.Env} (inc : ∀ p, stack e p → stack viewer p) (v : Valid k e m a) {p : BitVec 64} (hp : p = e.state.sp - 48#64 ∨
    p = e.state.sp - 40#64 ∨ p = e.state.sp - 32#64 ∨ p = e.state.sp - 24#64 ∨ p = e.state.sp - 16#64 ∨ p = e.state.sp - 8#64) :
    span8 viewer p = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro q h
  simp only [List.mem_map,List.mem_range] at h
  rcases h with ⟨j,hj,rfl⟩
  simp [visible,inc _ (inFrame v hp j hj)]

theorem spanWithin {u : Nat} (fit : Fits u 8) {p : BitVec 64} (h : p ∈ span8 e (addr u)) :
    Within u 8 p := by
  simp only [span8,List.mem_filter,List.mem_map,List.mem_range] at h
  obtain ⟨⟨j,hj,rfl⟩,_⟩ := h
  exact within_of_add fit hj

def accesses (e : Contract.Env) (k : Kind) (m : Lantern.Reference.Memory) (a : Args) :=
  readTrace k e m a ++
    if Lantern.Reference.BalanceCall.status m a.toBalance = Status.OK then
      span8 e (addr (a.config + capOffset k))
    else []

def stores (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args) :=
  if Lantern.Reference.BalanceCall.status m a.toBalance = Status.OK then span8 e (addr a.out) else []

def control (e : Contract.Env) (k : Kind) (m : Lantern.Reference.Memory) (a : Args) (l : Site) :=
  (preTrace k e.base e.state.sp l.target).map Event.pc ++
    (pcTrace k e l m a ++
      (suffixTrace k a e.base e.state.sp (Lantern.Reference.BalanceCall.status m a.toBalance)).map Event.pc)

def trace (e : Contract.Env) (k : Kind) (m : Lantern.Reference.Memory) (a : Args) (l : Site)
    (tr : List Event) :=
  preTrace k e.base e.state.sp l.target ++ (tr ++ suffixTrace k a e.base e.state.sp (Lantern.Reference.BalanceCall.status m a.toBalance))

theorem dataAppend (e : Contract.Env) (w : Bool) (xs ys : List Event) :
    dataBytes e w (xs ++ ys) = dataBytes e w xs ++ dataBytes e w ys := by
  simp only [dataBytes,List.flatMap_append,List.filter_append]

theorem visibleTraceIn {viewer : Contract.Env} (inc : ∀ p, stack e p → stack viewer p)
    (v : Valid k e m a) (inv : Invocation k e m a l t tr) :
    dataBytes viewer false (trace e k m a l tr) = accesses viewer k m a ∧
    dataBytes viewer true (trace e k m a l tr) = stores viewer m a := by
  have s48 := frame8In inc v (p := e.state.sp - 48#64) (by simp)
  have s40 := frame8In inc v (p := e.state.sp - 40#64) (by simp)
  have s32 := frame8In inc v (p := e.state.sp - 32#64) (by simp)
  have s24 := frame8In inc v (p := e.state.sp - 24#64) (by simp)
  have s16 := frame8In inc v (p := e.state.sp - 16#64) (by simp)

  have s8 := frame8In inc v (p := e.state.sp - 8#64) (by simp)
  simp only [trace,dataAppend,inv.reads viewer inc,inv.writes viewer inc,accesses,stores,suffixTrace]
  cases k <;> split <;> simp only [preTrace,dist,loadTrace,mathTrace,epilogue,dataBytes,
    List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.filter_cons,List.filter_nil,
    List.filter_append,List.nil_append,List.append_nil,show (true == false) = false from rfl,
    show (false == true) = false from rfl,beq_self_eq_true,Bool.false_eq_true,ite_false,ite_true]
  all_goals unfold span8 visible at s48
  all_goals unfold span8 visible at s40
  all_goals unfold span8 visible at s32
  all_goals unfold span8 visible at s24
  all_goals unfold span8 visible at s16
  all_goals unfold span8 visible at s8

  all_goals simp only [DataAccess.addresses,span8,s48,s40,s32,s24,s16,s8,
    List.nil_append,List.append_nil,true_and]
  all_goals exact ⟨rfl,rfl⟩

theorem callTrace (h : Layout k e a l) (inv : Invocation k e m a l t tr) :
    calls e (trace e k m a l tr) = (spec k).callees := by
  have cl := inv.calls
  unfold calls at cl
  unfold trace calls
  rw [List.filterMap_append,List.filterMap_append,cl]
  unfold suffixTrace
  have callee := h.callee
  cases k <;> split <;> simp [preTrace,mathTrace,epilogue,loadTrace,callee,spec,Lantern.Reference.BalanceChurn.spec,GetTotalActiveBalance.spec]

theorem stackTrace (inv : Invocation k e m a l t tr) :
    stackUse e (trace e k m a l tr) ≤ 160 := by
  apply stackUse_le_of_all
  intro ev hev
  simp only [trace,List.mem_append] at hev
  rcases hev with before|inside|after
  · cases k <;> simp only [preTrace,List.mem_cons,List.not_mem_nil,or_false] at before
    · rcases before with rfl|rfl|rfl|rfl|rfl|rfl <;> (simp only [bv64_sub48_sub_self,bv64_sub_self] <;> decide)
    · rcases before with rfl|rfl|rfl|rfl|rfl <;> (simp only [bv64_sub48_sub_self,bv64_sub_self] <;> decide)
  · exact Lantern.Proofs.ARM64.BalanceChurn.mem_stackUse_le_of_foldl inv.stack ev inside
  · unfold suffixTrace at after
    cases k <;> split at after <;>
      simp only [loadTrace,mathTrace,epilogue,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at after
    · rcases after with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        (simp only [bv64_sub48_sub_self,bv64_sub_self] <;> decide)
    · rcases after with rfl|rfl|rfl <;> (simp only [bv64_sub48_sub_self,bv64_sub_self] <;> decide)
    · rcases after with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        (simp only [bv64_sub48_sub_self,bv64_sub_self] <;> decide)
    · rcases after with rfl|rfl|rfl <;> (simp only [bv64_sub48_sub_self,bv64_sub_self] <;> decide)

theorem boundTrace (inv : Invocation k e m a l t tr) :
    (trace e k m a l tr).length ≤ stepBound m a := by
  have st := inv.steps
  unfold trace suffixTrace stepBound
  cases k <;> split <;> simp only [preTrace,dist,loadTrace,mathTrace,epilogue,List.length_append,List.length_cons,List.length_nil] <;> omega

structure Observed (e : Contract.Env) (k : Kind) (m : Lantern.Reference.Memory) (a : Args)
    (l : Site) (xs : List Event) : Prop where
  reads : dataBytes e false xs = accesses e k m a
  writes : dataBytes e true xs = stores e m a
  calls : Contract.calls e xs = (spec k).callees
  stack : stackUse e xs ≤ 160
  steps : xs.length ≤ stepBound m a
  control : xs.map Event.pc = ActivationChurn.control e k m a l

theorem observed (h : Layout k e a l) (v : Valid k e m a) (inv : Invocation k e m a l t tr) :
    Observed e k m a l (trace e k m a l tr) := by
  have ⟨rd,wr⟩ := visibleTraceIn (viewer := e) (fun _ hp => hp) v inv
  refine ⟨rd,wr,callTrace h inv,stackTrace inv,boundTrace inv,?_⟩
  rw [trace,List.map_append,List.map_append,inv.pc]
  rfl

end Lantern.Proofs.ARM64.ActivationChurn
