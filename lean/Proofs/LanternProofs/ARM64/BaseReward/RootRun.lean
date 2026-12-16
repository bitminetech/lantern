import LanternProofs.ARM64.BaseReward.RootEnter

namespace Lantern.Proofs.ARM64.BaseReward

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.GetBaseRewardPerIncrement Lantern.Contract
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem


variable {e : Contract.Env} {m : Lantern.Reference.Memory} {a : Args}
    {l : Site} {t : Arm64.State}

theorem inFrame (v : Valid e m a) {p : BitVec 64} (hp : p = e.state.sp - 48#64 ∨
    p = e.state.sp - 40#64 ∨ p = e.state.sp - 32#64 ∨ p = e.state.sp - 24#64 ∨ p = e.state.sp - 16#64) :
    ∀ j < 8, stack e (p + BitVec.ofNat 64 j) := by
  intro j hj
  have room := v.stackRoom
  unfold stack; rw [v.stackBytes]
  rcases hp with rfl|rfl|rfl|rfl|rfl
  · have hn := bv64_sub_off_add_j_toNat e.state.sp (by omega) 48 (by decide) (by decide) j hj
    change (e.state.sp - 48#64 + BitVec.ofNat 64 j).toNat = _ at hn
    omega
  · have hn := bv64_sub_off_add_j_toNat e.state.sp (by omega) 40 (by decide) (by decide) j hj
    change (e.state.sp - 40#64 + BitVec.ofNat 64 j).toNat = _ at hn
    omega
  · have hn := bv64_sub_off_add_j_toNat e.state.sp (by omega) 32 (by decide) (by decide) j hj
    change (e.state.sp - 32#64 + BitVec.ofNat 64 j).toNat = _ at hn
    omega
  · have hn := bv64_sub_off_add_j_toNat e.state.sp (by omega) 24 (by decide) (by decide) j hj
    change (e.state.sp - 24#64 + BitVec.ofNat 64 j).toNat = _ at hn
    omega
  · have hn := bv64_sub_off_add_j_toNat e.state.sp (by omega) 16 (by decide) (by decide) j hj
    change (e.state.sp - 16#64 + BitVec.ofNat 64 j).toNat = _ at hn
    omega

def total (m : Lantern.Reference.Memory) (a : Args) := GetTotalActiveBalance.expectedTotalActiveBalance m a
def divisor (m : Lantern.Reference.Memory) (a : Args) := IntegerSquareroot.ref (total m a)

structure RootDone (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args) (s : Arm64.State) : Prop where
  run : s.status = .Running
  pc : s.pc = e.base + 36#64
  sp : s.sp = e.state.sp - 48#64
  preserved : ∀ j, 18 ≤ j → j ≤ 28 → s.readReg64 (argReg j) = e.state.readReg64 (argReg j)
  saved : Saved e a s.mem
  perm : ∀ p, s.mem.perm p = e.state.mem.perm p
  lazy : ∀ p, e.state.mem.isLazyFree p = false → s.mem.isLazyFree p = false
  outside : ∀ p, ¬stack e p → s.mem.read8 p = m p
  root : s.mem.read64 (e.state.sp - 16#64) = BitVec.ofNat 64 (divisor m a)
  lower : 0 < divisor m a
  upper : divisor m a < 2 ^ 64

open _root_.Lantern.ARM64.lantern_integer_squareroot in
def rootBody (e : Contract.Env) (l : Site) (n : Nat) :=
  rootEvents (rootEnv e l { e.state with sp := e.state.sp - 48#64 }) (rootArgs e) n

open _root_.Lantern.ARM64.lantern_integer_squareroot in
theorem sameEvents {c d : Contract.Env} (a : IntegerSquareroot.Args) (n : Nat)
    (hb : c.base = d.base) (hs : c.state.sp = d.state.sp) : rootEvents c a n = rootEvents d a n := by
  have same : ∀ k, loopEvents c a k = loopEvents d a k := by
    intro k
    induction k with
    | zero => simp only [loopEvents, finalEvents, flatEvent,hb,hs]
    | succ k ih => simp only [loopEvents,flatEvent,hb,hs,ih]
  simp only [rootEvents,finalEvents,flatEvent,hb,hs,same]

set_option maxHeartbeats 800000 in
theorem rootRun {s : Arm64.State} (h : Layout e a l) (v : Valid e m a)
    (r : Resume e m a t) (pre : AtRoot e l t s)
    (ok : (t.readReg64 (argReg 0)).toNat = Status.OK) :
    ∃ u, RootDone e m a u ∧ (rootBody e l (total m a)).length ≤ 459 ∧
      ∀ f ev, DWalk e.prog e.mkEvent 0 u f ev →
        DWalk e.prog e.mkEvent 1 s f (rootBody e l (total m a) ++ ev) := by
  have data := r.result ok
  let c := rootEnv e l s
  obtain ⟨u,xs,walk,trace,len,_,_,_,_,_,mem,pc,sp,pres,x18,_⟩ :=
    _root_.Lantern.ARM64.lantern_integer_squareroot.exec_run
      (e := c) (m := t.mem.read8) (a := rootArgs e) (rootEntry v) (rootAdmissible h v r pre)
  have inp : u64At t.mem.read8 (rootArgs e).n = total m a := data.2
  have dest : addr (rootArgs e).out = e.state.sp - 16#64 := by
    simp only [rootArgs,addr,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  have val : u.mem = t.mem.write64 (e.state.sp - 16#64) (BitVec.ofNat 64 (divisor m a)) := by
    rw [mem,inp]
    change s.mem.write64 (addr (rootArgs e).out) (BitVec.ofNat 64 (divisor m a)) = _
    rw [pre.mem,dest]
  have same : xs = rootBody e l (total m a) := by
    rw [trace,inp]
    exact sameEvents _ _ rfl pre.sp
  rw [same] at walk len
  have room := v.stackRoom
  have keep (j : Nat) (lo : 32 ≤ j) (hi : j ≤ 48) :
      u.mem.read64 (e.state.sp - BitVec.ofNat 64 j) = t.mem.read64 (e.state.sp - BitVec.ofNat 64 j) := by
    rw [val]
    exact read64_write64_disjoint _ _ _ _ (bv64_sub_slot_disj _ (by omega) j 16 (by omega) hi
      (by decide) (by decide) (by omega))
  refine ⟨u,⟨walk.alive,pc.trans pre.ra,sp.trans pre.sp,?_,
    ⟨(keep 48 (by decide) (by decide)).trans r.saved.fp,(keep 40 (by decide) (by decide)).trans r.saved.lr,
    (keep 32 (by decide) (by decide)).trans r.saved.dst⟩,?_,?_,?_,?_,positive m a data.1,IntegerSquareroot.ref_lt _ data.1⟩,len,?_⟩
  · intro j lo hi
    apply Eq.trans _ (pre.preserved j lo hi)
    by_cases hj : j = 18
    · subst j; exact x18
    · exact pres j (by omega) (by omega)
  · intro p; rw [val,perm_write64]; exact r.perm p
  · intro p hp; rw [val]; exact isLazyFree_write64_false _ _ _ _ (r.lazy p hp)
  · intro p hp
    have hn : ∀ i < 8, p ≠ e.state.sp - 16#64 + BitVec.ofNat 64 i := by
      intro i hi eq
      apply hp
      rw [eq]; exact inFrame v (.inr (.inr (.inr (.inr rfl)))) i hi
    rw [val,read8_write64_ne_of_forall _ _ _ _ hn]
    exact r.outside p hp
  · rw [val,read64_write64]
  · intro f ev cont
    rw [h.code,h.events]
    exact dwalk_compose_call (Nat.le_refl 1) (w1 := rootWords.toList) (base1 := l.root)
      walk (by rw [← h.code,← h.events]; exact cont)

end Lantern.Proofs.ARM64.BaseReward
