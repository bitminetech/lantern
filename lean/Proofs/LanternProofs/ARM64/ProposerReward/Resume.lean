import LanternProofs.ARM64.ProposerReward.Children

namespace Lantern.Proofs.ARM64.ProposerReward

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.GetProposerReward Lantern.Contract
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000

set_option linter.unusedSimpArgs false

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {l : Site} {s t : State}

structure Resume (e : Env) (m : Lantern.Reference.Memory) (a : Args) (t : State) : Prop where
  run : t.status = .Running
  pc : t.pc = e.base + 20#64
  sp : t.sp = addr (frameBase e a)
  preserved : ∀ j, 18 ≤ j → j ≤ 28 → t.readReg64 (argReg j) = e.state.readReg64 (argReg j)
  kept : saved e a t.mem
  frame : FrameMemory e m t.mem
  st : (t.readReg64 (argReg 0)).toNat = GetBaseReward.code m a
  result : (t.readReg64 (argReg 0)).toNat = Status.OK →
    HoldsU64 t.mem.read8 (tmp e a) (GetBaseReward.reward m a)

theorem recover (v : Admit e m a) (mem : Arm64.Memory)
    (out : ∀ p, ¬stack e p → mem.read8 p = m p)
    (pe : ∀ p, mem.perm p = e.state.mem.perm p)
    (la : ∀ p, e.state.mem.isLazyFree p = false → mem.isLazyFree p = false) :
    FrameMemory e m mem := by
  refine ⟨out,fun p => BaseReward.canRead_of_perm_mono pe la p 1,
    fun p hp => (BaseReward.canWrite_of_perm_eq pe p 1).trans hp,?_,pe,la⟩
  refine BaseReward.codeLoaded_of_mem_eq v.entry.loaded (fun i hi => ?_) pe la
  rw [v.entry.memory]
  apply out
  apply fun hs => (v.entry.stackApart _ hs).1 ?_
  have placed := v.entry.placed
  rw [← v.codeSize] at hi
  obtain ⟨c,h⟩ := v.matching.words
  have hb : e.prog.base = e.base := by rw [h]; rfl
  unfold image Within
  rw [hb, BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : i < 2^64),
    Nat.mod_eq_of_lt (by omega)]
  omega

theorem resumed (v : Admit e m a) {c : Env} (pre : Pre e m a l c.state)
    (limit : own a + c.stackBytes ≤ bound a)
    (run : t.status = .Running) (ret : Returned c t)
    (unch : ∀ p, ¬Within (tmp e a) 8 p → ¬stack c p → t.mem.read8 p = c.state.mem.read8 p)
    (pe : ∀ p, t.mem.perm p = c.state.mem.perm p)
    (la : ∀ p, c.state.mem.isLazyFree p = false → t.mem.isLazyFree p = false)
    (res : (t.readReg64 (argReg 0)).toNat = GetBaseReward.code m a ∧
      ((t.readReg64 (argReg 0)).toNat = Status.OK → HoldsU64 t.mem.read8 (tmp e a) (GetBaseReward.reward m a))) :
    Resume e m a t := by
  refine ⟨run,ret.1.trans pre.lr,ret.2.1.trans pre.sp,?_,?_,?_,res.1,res.2⟩
  · intro j lo hi
    apply Eq.trans _ (pre.rest j (by omega) hi)
    by_cases j18 : j = 18
    · subst j; exact ret.2.2.2
    · exact ret.2.2.1 j (by omega) (by omega)
  · intro k hk
    apply Eq.trans _ (pre.kept k hk)
    apply readWordAgree
    intro j hj
    have w := within_addr (slotFits v (k:=8*k) (by omega)) hj
    have sp := spNat v pre
    apply unch <;> unfold Within at w
    · unfold Within tmp; omega
    · unfold stack;omega
  · apply recover v _ _ (fun p => (pe p).trans (pre.frame.perm p))
      (fun p hp => la p (pre.frame.lazy p hp))
    intro p hp
    rw [unch p (fun ht => hp (tmpIn v p ht)) (fun hs => hp (stackSub v pre limit p hs)),
      pre.frame.preserved p hp]

theorem invisible (v : Admit e m a) :
    BaseReward.span8 e (addr (tmp e a)) = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro q hq
  simp only [List.mem_map,List.mem_range] at hq
  obtain ⟨j,hj,rfl⟩ := hq
  have hs := tmpIn v _ (BaseReward.within_of_add (slotFits v (k:=24) (by decide)) hj)
  simp [BaseReward.visible,tmp,hs]

theorem stackLift (v : Admit e m a) (pre : Pre e m a l s)
    {tr : List Event} {n : Nat} (limit : own a + n ≤ bound a)
    (le : ∀ ev ∈ tr, (s.sp - ev.low).toNat ≤ n) :
    stackUse e tr ≤ bound a := by
  apply stackUse_le_of_all
  intro ev hev
  have diff := le ev hev
  have cmp := spNat v pre
  have rm := room v
  have eq : e.state.sp = s.sp + BitVec.ofNat 64 (own a) := by
    apply BitVec.eq_of_toNat_eq
    have := e.state.sp.isLt
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : own a < 2^64),
      Nat.mod_eq_of_lt (by omega)]
    omega
  rw [eq,show s.sp + BitVec.ofNat 64 (own a) - ev.low =
    (s.sp - ev.low) + BitVec.ofNat 64 (own a) from by bv_omega,BitVec.toNat_add,BitVec.toNat_ofNat]
  exact Nat.le_trans (Nat.mod_le ..) (Nat.le_trans (Nat.add_le_add diff (Nat.mod_le ..)) (by omega))

end Lantern.Proofs.ARM64.ProposerReward
