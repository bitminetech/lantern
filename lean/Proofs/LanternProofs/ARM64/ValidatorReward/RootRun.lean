import LanternProofs.ARM64.ValidatorReward.RootEnter

namespace Lantern.Proofs.ARM64.ValidatorReward

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.GetBaseReward Lantern.Contract
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000


set_option linter.unusedSimpArgs false

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {l : Site} {s t : State}

def operand (m : Lantern.Reference.Memory) (a : Args) :=
  if early a then IntegerSquareroot.ref (total m a) else response m a

def opPos (e : Env) (a : Args) :=
  if early a then frameBase e a + 48 else tmp e a

structure Ready (e : Env) (m : Lantern.Reference.Memory) (a : Args) (s : State) : Prop where
  run : s.status = .Running
  pc : s.pc = wrapperPC e (4 * start (early a))
  sp : s.sp = addr (frameBase e a)
  preserved : ∀ j, 18 ≤ j → j ≤ 28 → s.readReg64 (argReg j) = e.state.readReg64 (argReg j)
  kept : saved e a s.mem
  frame : FrameMemory e m s.mem
  value : s.mem.read64 (addr (opPos e a)) = addr (operand m a)
  upper : operand m a < 2^64
  pos : early a = true → 0 < operand m a

open _root_.Lantern.ARM64.lantern_integer_squareroot in
def rootBody (e : Env) (a : Args) (l : Site) (n : Nat) :=
  rootEvents (rootEnv e l { e.state with sp := addr (frameBase e a) }) (rootArgs e a) n

theorem rootRun (h : Layout e a l) (v : Admit e m a)
    (r : Resume e m a t) (pre : AtRoot e a l t s) (old : early a = true)
    (ok : (t.readReg64 (argReg 0)).toNat = Status.OK) :
    ∃ u, Ready e m a u ∧ (rootBody e a l (total m a)).length ≤ 459 ∧
      ∀ f ev, DWalk e.prog e.mkEvent 0 u f ev →
        DWalk e.prog e.mkEvent 1 s f (rootBody e a l (total m a) ++ ev) := by
  have data := r.result ok
  rw [response,ite_eq_left old] at data
  let c := rootEnv e l s
  obtain ⟨u,xs,walk,trace,len,_,_,_,_,_,mem,pc,sp,pres,x18,_⟩ :=
    _root_.Lantern.ARM64.lantern_integer_squareroot.exec_run
      (e := c) (m := t.mem.read8) (a := rootArgs e a) (rootEntry v old) (rootAdmissible h v old r pre)
  have inp : u64At t.mem.read8 (rootArgs e a).n = total m a := data.2
  have val : u.mem = t.mem.write64 (addr (frameBase e a + 48)) (addr (IntegerSquareroot.ref (total m a))) := by
    rw [mem,inp]
    change s.mem.write64 _ _ = _
    rw [pre.mem];rfl
  have same : xs = rootBody e a l (total m a) := by
    rw [trace,inp]
    exact BaseReward.sameEvents _ _ rfl pre.sp
  rw [same] at walk len
  have pe : ∀ p, u.mem.perm p = e.state.mem.perm p := by
    intro p;rw [val,perm_write64];exact r.frame.perm p
  have la : ∀ p, e.state.mem.isLazyFree p = false → u.mem.isLazyFree p = false := by
    intro p hp;rw [val];exact isLazyFree_write64_false _ _ _ _ (r.frame.lazy p hp)
  refine ⟨u,⟨walk.alive,?_,sp.trans pre.sp,?_,?_,?_,?_,?_,?_⟩,len,?_⟩
  · rw [old];exact pc.trans pre.ra
  · intro j lo hi
    apply Eq.trans _ (pre.preserved j lo hi)
    by_cases hj : j = 18
    · subst j; exact x18
    · exact pres j (by omega) (by omega)
  · intro k hk
    rw [val,readBeforeWrite _ _ (rootFit v old) (slotFits v (k:=8*k) (by omega)) (.inl (by omega))]
    exact r.kept k hk
  · refine recover v _ ?_ pe la
    intro p hp
    have hn : ∀ i < 8, p ≠ addr (frameBase e a + 48) + BitVec.ofNat 64 i := by
      intro i hi eq
      apply hp
      rw [eq]; exact rootIn v old _ (BaseReward.within_of_add (rootFit v old) hi)
    rw [val,BaseReward.read8_write64_ne_of_forall _ _ _ _ hn]
    exact r.frame.preserved p hp
  · simp only [opPos,operand,old,ite_true,val];exact readStored _ _ _ (rootFit v old)
  · simp only [operand,old,ite_true];exact IntegerSquareroot.ref_lt _ data.1
  · intro _
    simp only [operand,old,ite_true]
    exact GetBaseRewardPerIncrement.positive m a.toArgs data.1
  · intro f ev cont
    rw [h.code,v.matching.mkEvent]
    exact BaseReward.dwalk_compose_call (Nat.le_refl 1) (w1 := BaseReward.rootWords.toList) (base1 := l.root)
      walk (by rw [← h.code,← v.matching.mkEvent]; exact cont)

def extra (e : Env) (m : Lantern.Reference.Memory) (a : Args) (l : Site) : List Event :=
  if early a then rootTrace e a l ++ rootBody e a l (total m a) else []

theorem prepare (h : Layout e a l) (v : Admit e m a)
    (r : Resume e m a t) (ok : (t.readReg64 (argReg 0)).toNat = Status.OK) :
    ∃ u, Ready e m a u ∧ (extra e m a l).length ≤ 462 ∧
      ∀ f ev, DWalk e.prog e.mkEvent 0 u f ev →
        DWalk e.prog e.mkEvent 0 t.advancePC f (extra e m a l ++ ev) := by
  cases k : early a with
  | true =>
    obtain ⟨s,pre,call⟩ := callRoot h v r k
    obtain ⟨u,done',len,lift⟩ := rootRun h v r pre k ok
    simp only [extra,k,ite_true,List.length_append,List.append_assoc]
    exact ⟨u,done',show 3 + _ ≤ 462 from by omega,fun f ev w => call _ _ (lift f ev w)⟩
  | false =>
    have data := r.result ok
    simp only [extra,k,Bool.false_eq_true,ite_false,List.length_nil,List.nil_append]
    refine ⟨t.advancePC,⟨r.run,?_,r.sp,?_,r.kept,r.frame,?_,?_,?_⟩,by decide,fun _ _ w => w⟩
    · change t.pc + 4#64 = _
      rw [r.pc,k,BaseReward.bv64_add_add _ 28#64 4#64 32#64 rfl];rfl
    · intro i lo hi;rw [BaseReward.readReg64_advancePC];exact r.preserved i lo hi
    · simp only [opPos,operand,k,Bool.false_eq_true,ite_false]
      apply BitVec.eq_of_toNat_eq
      change (t.mem.read64 _).toNat = _
      rw [read64_toNat_eq_u64At _ _ (fun _ => rfl),BitVec.toNat_ofNat,Nat.mod_eq_of_lt data.1]
      exact data.2
    · simpa only [operand,k,Bool.false_eq_true,ite_false] using data.1
    · intro h;cases k.symm.trans h

end Lantern.Proofs.ARM64.ValidatorReward
