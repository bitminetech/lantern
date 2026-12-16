import LanternProofs.ARM64.BaseReward.Return

namespace Lantern.Proofs.ARM64.BaseReward

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.GetBaseRewardPerIncrement Lantern.Contract
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem


variable {e viewer : Contract.Env} {m : Lantern.Reference.Memory} {a : Args}
    {l : Site} {t f : Arm64.State} {tr : List Event}

def visible (e : Contract.Env) (p : BitVec 64) : Bool :=
  !decide (stack e p) && !decide (image e p)

def span8 (e : Contract.Env) (p : BitVec 64) :=
  ((List.range 8).map (fun j => p + BitVec.ofNat 64 j)).filter (visible e)

theorem frame8 (incl : ∀ p, stack e p → stack viewer p) (v : Valid e m a) {p : BitVec 64} (hp : p = e.state.sp - 48#64 ∨
    p = e.state.sp - 40#64 ∨ p = e.state.sp - 32#64 ∨ p = e.state.sp - 24#64 ∨ p = e.state.sp - 16#64) :
    span8 viewer p = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro q h
  simp only [List.mem_map,List.mem_range] at h
  rcases h with ⟨j,hj,rfl⟩
  simp [visible,incl _ (inFrame v hp j hj)]

theorem spanWithin {u : Nat} (fit : Fits u 8) {p : BitVec 64} (h : p ∈ span8 e (addr u)) :
    Within u 8 p := by
  simp only [span8,List.mem_filter,List.mem_map,List.mem_range] at h
  obtain ⟨⟨j,hj,rfl⟩,_⟩ := h
  exact within_of_add fit hj

abbrev accesses := readTrace

def names (m : Lantern.Reference.Memory) (a : Args) :=
  ["lantern_get_total_active_balance","lantern_get_current_epoch","lantern_compute_epoch_at_slot"] ++
    if BalanceCall.status m a = Status.OK then ["lantern_integer_squareroot"] else []

open _root_.Lantern.ARM64.lantern_integer_squareroot in
theorem rootFacts (e : Contract.Env) (l : Site) (n : Nat) :
    (rootBody e l n).flatMap Event.accesses =
      [⟨false,e.state.sp - 24#64,8⟩,⟨true,e.state.sp - 16#64,8⟩] ∧
    (rootBody e l n).filterMap (fun x => x.target.map e.calleeName) = [] ∧
    ∀ x ∈ rootBody e l n, x.low = e.state.sp - 48#64 := by
  have atSP (v : BitVec 64) : BitVec.ofNat 64 v.toNat = v := by simp
  have outEq := atSP (e.state.sp - 16#64)
  have inEq := atSP (e.state.sp - 24#64)
  simp only [BitVec.toNat_sub,BitVec.toNat_ofNat] at outEq inEq
  let c := rootEnv e l { e.state with sp := e.state.sp - 48#64 }
  have loop (j : Nat) :
      (loopEvents c (rootArgs e) j).flatMap Event.accesses = [⟨true,e.state.sp - 16#64,8⟩] ∧
      (loopEvents c (rootArgs e) j).filterMap (fun x => x.target.map e.calleeName) = [] ∧
      ∀ x ∈ loopEvents c (rootArgs e) j, x.low = e.state.sp - 48#64 := by
    induction j with
    | zero => simp [loopEvents,finalEvents,flatEvent,c,rootEnv,rootArgs]; exact outEq
    | succ j ih =>
      simp only [loopEvents,List.flatMap_append,List.filterMap_append,ih.1,ih.2.1]
      simp [flatEvent,c,rootEnv] at ih ⊢
      exact ih.2.2
  change (rootEvents c _ _).flatMap _ = _ ∧ (rootEvents c _ _).filterMap _ = _ ∧
    ∀ x ∈ rootEvents c (rootArgs e) n, _
  unfold rootEvents
  split
  · simp [flatEvent,finalEvents,c,rootEnv,rootArgs,tmp]
    exact ⟨inEq,outEq⟩
  · have ih := loop (IntegerSquareroot.newtonCount n n ((n+1)/2))
    simp only [List.flatMap_append,List.filterMap_append,ih.1,ih.2.1]
    simp [flatEvent,c,rootEnv,rootArgs,tmp] at ih ⊢
    exact ⟨inEq,ih.2.2⟩

def stores (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args) :=
  if Lantern.Reference.BalanceCall.status m a = Status.OK then span8 e (addr a.out) else []

def control (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args) (l : Site) :=
  (preTrace e.base e.state.sp l.callee).map Event.pc ++
    (pcTrace l m a ++
      (suffixTrace e m a l).map Event.pc)

def trace (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args) (l : Site)
    (tr : List Event) :=
  preTrace e.base e.state.sp l.callee ++ (tr ++ suffixTrace e m a l)

theorem dataAppend (e : Contract.Env) (w : Bool) (xs ys : List Event) :
    dataBytes e w (xs ++ ys) = dataBytes e w xs ++ dataBytes e w ys := by
  simp only [dataBytes,List.flatMap_append,List.filter_append]

theorem visibleTrace (incl : ∀ p, stack e p → stack viewer p) (v : Valid e m a) (inv : Invocation e viewer m a l t tr) :
    dataBytes viewer false (trace e m a l tr) = accesses viewer m a ∧
    dataBytes viewer true (trace e m a l tr) = stores viewer m a := by
  have s48 := frame8 incl v (p := e.state.sp - 48#64) (by simp)
  have s40 := frame8 incl v (p := e.state.sp - 40#64) (by simp)
  have s32 := frame8 incl v (p := e.state.sp - 32#64) (by simp)
  have s24 := frame8 incl v (p := e.state.sp - 24#64) (by simp)
  have s16 := frame8 incl v (p := e.state.sp - 16#64) (by simp)

  simp only [trace,dataAppend,inv.reads,inv.writes,stores,suffixTrace]
  split <;> simp only [preTrace,rootTrace,mathTrace,epilogue,dataBytes,(rootFacts e l (total m a)).1,
    List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.filter_cons,List.filter_nil,
    List.filter_append,List.nil_append,List.append_nil,show (true == false) = false from rfl,
    show (false == true) = false from rfl,beq_self_eq_true,Bool.false_eq_true,ite_false,ite_true]
  all_goals unfold span8 visible at s48
  all_goals unfold span8 visible at s40
  all_goals unfold span8 visible at s32
  all_goals unfold span8 visible at s24
  all_goals unfold span8 visible at s16

  all_goals simp only [DataAccess.addresses,span8,s48,s40,s32,s24,s16,
    List.nil_append,List.append_nil,true_and]
  rfl

theorem callTrace (h : Layout e a l) (inv : Invocation e viewer m a l t tr) :
    calls e (trace e m a l tr) = names m a := by
  have cl := inv.calls
  unfold calls at cl
  unfold trace calls
  rw [List.filterMap_append,List.filterMap_append,cl]
  unfold suffixTrace
  unfold names
  split <;> simp [preTrace,mathTrace,epilogue,rootTrace,h.name,h.rootName,(rootFacts e l (total m a)).2.1]

theorem stackTrace (inv : Invocation e viewer m a l t tr) :
    stackUse e (trace e m a l tr) ≤ 112 := by
  apply stackUse_le_of_all
  intro ev hev
  simp only [trace,List.mem_append] at hev
  rcases hev with before|inside|after
  · simp only [preTrace,List.mem_cons,List.not_mem_nil,or_false] at before
    rcases before with rfl|rfl|rfl|rfl|rfl <;>
      (simp only [bv64_sub48_sub_self,bv64_sub_self] <;> decide)
  · exact mem_stackUse_le_of_foldl inv.stack ev inside
  · unfold suffixTrace at after
    split at after
    · simp only [rootTrace,mathTrace,epilogue,List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at after
      rcases after with rfl|(rfl|rfl|rfl)|(root|((rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)|(rfl|rfl))) <;>
        first | (simp only [bv64_sub48_sub_self,bv64_sub_self] <;> decide) |
          (rw [(rootFacts e l (total m a)).2.2 _ root,bv64_sub48_sub_self]; decide)
    · simp only [epilogue,List.mem_cons,List.not_mem_nil,or_false] at after
      rcases after with rfl|rfl|rfl <;> (simp only [bv64_sub48_sub_self,bv64_sub_self] <;> decide)

theorem boundTrace (inv : Invocation e viewer m a l t tr)
    (bound : BalanceCall.status m a = Status.OK → (rootBody e l (total m a)).length ≤ 459) :
    (trace e m a l tr).length ≤ stepBound m a := by
  have st := inv.steps
  unfold trace suffixTrace stepBound
  split <;> simp only [preTrace,rootTrace,mathTrace,epilogue,List.length_append,List.length_cons,List.length_nil] <;> first | omega | (rename_i ok; have := bound ok; omega)

structure Observed (e viewer : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (l : Site) (xs : List Event) : Prop where
  reads : dataBytes viewer false xs = accesses viewer m a
  writes : dataBytes viewer true xs = stores viewer m a
  calls : Contract.calls e xs = names m a
  stack : stackUse e xs ≤ 112
  steps : xs.length ≤ stepBound m a
  control : xs.map Event.pc = BaseReward.control e m a l

theorem observed (incl : ∀ p, stack e p → stack viewer p) (h : Layout e a l) (v : Valid e m a) (inv : Invocation e viewer m a l t tr)
    (bound : BalanceCall.status m a = Status.OK → (rootBody e l (total m a)).length ≤ 459) :
    Observed e viewer m a l (trace e m a l tr) := by
  have ⟨rd,wr⟩ := visibleTrace incl v inv
  refine ⟨rd,wr,callTrace h inv,stackTrace inv,boundTrace inv bound,?_⟩
  rw [trace,List.map_append,List.map_append,inv.pc]
  rfl

end Lantern.Proofs.ARM64.BaseReward
