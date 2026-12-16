import LanternProofs.ARM64.ValidatorReward.Return

namespace Lantern.Proofs.ARM64.ValidatorReward

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.GetBaseReward Lantern.Contract
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000


set_option linter.unusedSimpArgs false

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {l : Site} {s t : State}

open GetTotalActiveBalance (validatorsPartOffset validatorsOffset validatorsCountOffset)

variable {tr : List Event}
open BaseReward (span8 visible dataAppend)

def stepBound (m : Lantern.Reference.Memory) (a : Args) :=
  494 + BaseReward.stepBound m a.toArgs

def trace (e : Env) (m : Lantern.Reference.Memory) (a : Args) (l : Site) (xs : List Event) :=
  preTrace e a l ++ (xs ++ suffixTrace e m a l)

def control (e : Env) (m : Lantern.Reference.Memory) (a : Args) (l : Site) :=
  (preTrace e a l).map Event.pc ++ (helperPC e m a l ++ (suffixTrace e m a l).map Event.pc)

def names (m : Lantern.Reference.Memory) (a : Args) :=
  (if early a then [] else ["lantern_get_base_reward_per_increment"]) ++ BaseReward.names m a.toArgs

def accesses (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  BaseReward.readTrace e m a.toArgs ++
    if code m a = Status.OK then span8 e (addr a.index) ++
      (span8 e (addr (a.state+validatorsOffset a.preset)) ++
       (span8 e (addr (a.state+validatorsCountOffset a.preset)) ++ span8 e (addr (location m a)))) else []

def stores (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  if code m a = Status.OK then span8 e (addr a.out) else []

open _root_.Lantern.ARM64.lantern_integer_squareroot in
theorem rootFacts (e : Contract.Env) (a : Args) (l : Site) (n : Nat) :
    (rootBody e a l n).flatMap Event.accesses =
      [⟨false,addr (tmp e a),8⟩,⟨true,addr (frameBase e a+48),8⟩] ∧
    (rootBody e a l n).filterMap (fun x => x.target.map e.calleeName) = [] ∧
    ∀ x ∈ rootBody e a l n, x.low = addr (frameBase e a) := by
  let c := rootEnv e l { e.state with sp := addr (frameBase e a) }
  have loop (j : Nat) :
      (loopEvents c (rootArgs e a) j).flatMap Event.accesses = [⟨true,addr (frameBase e a+48),8⟩] ∧
      (loopEvents c (rootArgs e a) j).filterMap (fun x => x.target.map e.calleeName) = [] ∧
      ∀ x ∈ loopEvents c (rootArgs e a) j, x.low = addr (frameBase e a) := by
    induction j with
    | zero => simp [loopEvents,finalEvents,flatEvent,c,rootEnv,BaseReward.rootEnv,rootArgs];rfl
    | succ j ih =>
      simp only [loopEvents,List.flatMap_append,List.filterMap_append,ih.1,ih.2.1]
      simp [flatEvent,c,rootEnv,BaseReward.rootEnv] at ih ⊢
      exact ih.2.2
  change (rootEvents c _ _).flatMap _ = _ ∧ (rootEvents c _ _).filterMap _ = _ ∧
    ∀ x ∈ rootEvents c (rootArgs e a) n, _
  unfold rootEvents
  split
  · simp [flatEvent,finalEvents,c,rootEnv,BaseReward.rootEnv,rootArgs,tmp]
    exact ⟨rfl,rfl⟩

  · have ih := loop (IntegerSquareroot.newtonCount n n ((n+1)/2))
    simp only [List.flatMap_append,List.filterMap_append,ih.1,ih.2.1]
    simp [flatEvent,c,rootEnv,BaseReward.rootEnv,rootArgs,tmp] at ih ⊢
    exact ⟨rfl,ih.2.2⟩


theorem spanEmpty (e : Env) {b : Nat} (ft : Fits b 8)
    (incl : ∀ p, Within b 8 p → stack e p) :
    span8 e (addr b) = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro q hq
  simp only [List.mem_map,List.mem_range] at hq
  obtain ⟨j,hj,rfl⟩ := hq
  simp [visible,incl _ (BaseReward.within_of_add ft hj)]

theorem slotEmpty (v : Admit e m a) (k : Nat) (hk : k + 8 ≤ 48) :
    span8 e (addr (frameBase e a+k)) = [] :=
  spanEmpty e (slotFits v hk) (slotInside v hk)

theorem visibleTraceIn {viewer : Env} (incl : ∀ p, stack e p → stack viewer p)
    (v : Admit e m a) (inv : InvocationIn e viewer m a l t tr) :
    dataBytes viewer false (trace e m a l tr) = accesses viewer m a ∧
    dataBytes viewer true (trace e m a l tr) = stores viewer m a := by
  have empty (k : Nat) (hk : k+8 ≤ 48) : span8 viewer (addr (frameBase e a+k)) = [] :=
    spanEmpty viewer (slotFits v hk) (fun p hp => incl p (slotInside v hk p hp))
  have b0 : span8 viewer (addr (frameBase e a)) = [] := empty 0 (by decide)
  have b8 := empty 8 (by decide)
  have b16 := empty 16 (by decide)
  have b24 := empty 24 (by decide)
  have b32 := empty 32 (by decide)
  have b40 := empty 40 (by decide)


  simp only [trace,dataAppend,inv.reads,inv.writes,stores,accesses,suffixTrace]
  have rt := (rootFacts e a l (total m a)).1
  split
  case' isTrue =>
    cases k : early a
    all_goals simp only [preTrace,saveTrace,reserveEvent,savedArgs,middle,extra,rootTrace,readTrace,argTrace,headerTrace,calcTrace,writeTrace,epilogue,atStep,row,k,opPos,tmp,Bool.false_eq_true,ite_true,ite_false]
    all_goals split
  all_goals simp only [preTrace,saveTrace,reserveEvent,savedArgs,epilogue,atStep,row,dataBytes,rt,
    List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.filter_cons,List.filter_nil,
    List.filter_append,List.nil_append,List.append_nil,show (true == false) = false from rfl,
    show (false == true) = false from rfl,beq_self_eq_true,Bool.false_eq_true,ite_false,ite_true]
  all_goals unfold span8 visible at b0 b8 b16 b24 b32 b40
  all_goals try (have b48 := spanEmpty viewer (rootFit v k) (fun p hp => incl p (rootIn v k p hp)); unfold span8 visible at b48; simp only [DataAccess.addresses,span8,visible,b48] )
  all_goals simp only [DataAccess.addresses,span8,visible,tmp,b0,b8,b16,b24,b32,b40,
    List.nil_append,List.append_nil,true_and,List.append_assoc]
  all_goals exact ⟨rfl,rfl⟩


theorem visibleTrace (v : Admit e m a) (inv : Invocation e m a l t tr) :
    dataBytes e false (trace e m a l tr) = accesses e m a ∧
    dataBytes e true (trace e m a l tr) = stores e m a :=
  visibleTraceIn (fun _ st => st) v inv

end Lantern.Proofs.ARM64.ValidatorReward
