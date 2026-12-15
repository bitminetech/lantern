import LanternProofs.ARM64.BuilderPaymentQuorum.Return

namespace Lantern.Proofs.ARM64.BuilderPaymentQuorum

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.BuilderPaymentQuorum Lantern.Contract
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem


variable {k : Preset} {e viewer : Contract.Env} {m : Lantern.Reference.Memory} {a : Args}
    {l : Site} {t f : Arm64.State} {tr : List Event}

def visible (e : Contract.Env) (p : BitVec 64) : Bool :=
  !decide (stack e p) && !decide (image e p)

def span8 (e : Contract.Env) (p : BitVec 64) :=
  ((List.range 8).map (fun j => p + BitVec.ofNat 64 j)).filter (visible e)

theorem frame8 (incl : ∀ p, stack e p → stack viewer p) (v : Valid k e m a)
    (i : Nat) (hi : i < 13) : span8 viewer (cell e i) = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro q h
  simp only [List.mem_map,List.mem_range] at h
  rcases h with ⟨j,hj,rfl⟩
  simp [visible,incl _ (cellIn v i hi j hj)]

theorem spanWithin {u : Nat} (fit : Fits u 8) {p : BitVec 64} (h : p ∈ span8 e (addr u)) :
    Within u 8 p := by
  simp only [span8,List.mem_filter,List.mem_map,List.mem_range] at h
  obtain ⟨⟨j,hj,rfl⟩,_⟩ := h
  exact within_of_add fit hj

def accesses (e : Contract.Env) (_k : Preset) (m : Lantern.Reference.Memory) (a : Args) :=
  readTrace e m a

def stores (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args) :=
  if Lantern.Reference.BalanceCall.status m a = Status.OK then span8 e (addr a.out) else []

def control (e : Contract.Env) (k : Preset) (m : Lantern.Reference.Memory) (a : Args) (l : Site) :=
  (preTrace e.base e.state.sp l.callee).map Event.pc ++
    (pcTrace l m a ++
      (suffixTrace k a e.base e.state.sp (Lantern.Reference.BalanceCall.status m a)).map Event.pc)

def trace (e : Contract.Env) (k : Preset) (m : Lantern.Reference.Memory) (a : Args) (l : Site)
    (tr : List Event) :=
  preTrace e.base e.state.sp l.callee ++ (tr ++ suffixTrace k a e.base e.state.sp (Lantern.Reference.BalanceCall.status m a))

theorem dataAppend (e : Contract.Env) (w : Bool) (xs ys : List Event) :
    dataBytes e w (xs ++ ys) = dataBytes e w xs ++ dataBytes e w ys := by
  simp only [dataBytes,List.flatMap_append,List.filter_append]

theorem visibleTrace (incl : ∀ p, stack e p → stack viewer p) (v : Valid k e m a) (inv : Invocation e viewer m a l t tr) :
    dataBytes viewer false (trace e k m a l tr) = accesses viewer k m a ∧
    dataBytes viewer true (trace e k m a l tr) = stores viewer m a := by
  have s112 : span8 viewer (e.state.sp - 112#64) = [] := frame8 incl v 0 (by decide)
  have s104 : span8 viewer (e.state.sp - 104#64) = [] := frame8 incl v 1 (by decide)
  have s96 : span8 viewer (e.state.sp - 96#64) = [] := frame8 incl v 2 (by decide)
  have s88 : span8 viewer (e.state.sp - 88#64) = [] := frame8 incl v 3 (by decide)
  have s80 : span8 viewer (e.state.sp - 80#64) = [] := frame8 incl v 4 (by decide)
  have s72 : span8 viewer (e.state.sp - 72#64) = [] := frame8 incl v 5 (by decide)
  have s64 : span8 viewer (e.state.sp - 64#64) = [] := frame8 incl v 6 (by decide)
  have s56 : span8 viewer (e.state.sp - 56#64) = [] := frame8 incl v 7 (by decide)
  have s48 : span8 viewer (e.state.sp - 48#64) = [] := frame8 incl v 8 (by decide)
  have s40 : span8 viewer (e.state.sp - 40#64) = [] := frame8 incl v 9 (by decide)
  have s32 : span8 viewer (e.state.sp - 32#64) = [] := frame8 incl v 10 (by decide)
  have s24 : span8 viewer (e.state.sp - 24#64) = [] := frame8 incl v 11 (by decide)
  have s16 : span8 viewer (e.state.sp - 16#64) = [] := frame8 incl v 12 (by decide)
  simp only [trace,dataAppend,inv.reads,inv.writes,accesses,stores,suffixTrace]
  split <;> simp only [preTrace,loadTrace,mathTrace,epilogue,retTrace,dataBytes,
    List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.filter_cons,List.filter_nil,
    List.filter_append,List.nil_append,List.append_nil,show (true == false) = false from rfl,
    show (false == true) = false from rfl,beq_self_eq_true,Bool.false_eq_true,ite_false,ite_true]
  all_goals unfold span8 visible at s16
  all_goals unfold span8 visible at s24
  all_goals unfold span8 visible at s32
  all_goals unfold span8 visible at s40
  all_goals unfold span8 visible at s48
  all_goals unfold span8 visible at s56
  all_goals unfold span8 visible at s64
  all_goals unfold span8 visible at s72
  all_goals unfold span8 visible at s80
  all_goals unfold span8 visible at s88
  all_goals unfold span8 visible at s96
  all_goals unfold span8 visible at s104
  all_goals unfold span8 visible at s112
  all_goals simp only [DataAccess.addresses,span8,s16,s24,s32,s40,s48,s56,s64,s72,s80,s88,s96,s104,s112,
    List.nil_append,List.append_nil,true_and]
  rfl

theorem callTrace (h : Layout k e a l) (inv : Invocation e viewer m a l t tr) :
    calls e (trace e k m a l tr) = spec.callees := by
  have cl := inv.calls
  unfold calls at cl
  unfold trace calls
  rw [List.filterMap_append,List.filterMap_append,cl]
  unfold suffixTrace
  split <;> simp [preTrace,mathTrace,epilogue,retTrace,loadTrace,h.name,spec,GetTotalActiveBalance.spec]

theorem stackTrace (inv : Invocation e viewer m a l t tr) (k : Preset) :
    stackUse e (trace e k m a l tr) ≤ 176 := by
  apply stackUse_le_of_all
  intro ev hev
  simp only [trace,List.mem_append] at hev
  rcases hev with before|inside|after
  · simp only [preTrace,List.mem_cons,List.not_mem_nil,or_false] at before
    rcases before with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      (simp only [bv64_sub112_sub_self,bv64_sub_self] <;> decide)
  · exact mem_stackUse_le_of_foldl inv.stack ev inside
  · unfold suffixTrace at after
    split at after

    · simp only [loadTrace,mathTrace,epilogue,retTrace,List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at after
      rcases after with rfl|rfl|((rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)|(rfl|rfl|rfl|rfl|rfl|rfl|rfl)) <;>
        (simp only [bv64_sub112_sub_self,bv64_sub_self] <;> decide)
    · simp only [epilogue,retTrace,List.mem_cons,List.not_mem_nil,or_false] at after
      rcases after with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> (simp only [bv64_sub112_sub_self,bv64_sub_self] <;> decide)

theorem boundTrace (inv : Invocation e viewer m a l t tr) (k : Preset) :
    (trace e k m a l tr).length ≤ stepBound m a := by
  have st := inv.steps
  unfold trace suffixTrace stepBound
  split <;> simp only [preTrace,loadTrace,mathTrace,epilogue,retTrace,List.length_append,List.length_cons,List.length_nil] <;> omega

structure Observed (e viewer : Contract.Env) (k : Preset) (m : Lantern.Reference.Memory) (a : Args)
    (l : Site) (xs : List Event) : Prop where
  reads : dataBytes viewer false xs = accesses viewer k m a
  writes : dataBytes viewer true xs = stores viewer m a
  calls : Contract.calls e xs = spec.callees
  stack : stackUse e xs ≤ 176
  steps : xs.length ≤ stepBound m a
  control : xs.map Event.pc = BuilderPaymentQuorum.control e k m a l

theorem observed (incl : ∀ p, stack e p → stack viewer p) (h : Layout k e a l) (v : Valid k e m a) (inv : Invocation e viewer m a l t tr) :
    Observed e viewer k m a l (trace e k m a l tr) := by
  have ⟨rd,wr⟩ := visibleTrace incl v inv
  refine ⟨rd,wr,callTrace h inv,stackTrace inv k,boundTrace inv k,?_⟩
  rw [trace,List.map_append,List.map_append,inv.pc]
  rfl

end Lantern.Proofs.ARM64.BuilderPaymentQuorum
