import LanternProofs.ARM64.ValidatorReward.Invoke

namespace Lantern.Proofs.ARM64.ValidatorReward

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.GetBaseReward Lantern.Contract
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000


set_option linter.unusedSimpArgs false

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {l : Site} {s t : State}

open BaseReward (codeLoaded_of_mem_eq canRead_of_perm_mono canWrite_of_perm_eq rootWords)

def rootArgs (e : Env) (a : Args) : IntegerSquareroot.Args :=
  ⟨tmp e a,frameBase e a + 48⟩

def rootEnv (e : Env) (l : Site) := BaseReward.rootEnv e l.toSite

structure AtRoot (e : Env) (a : Args) (l : Site) (t s : State) : Prop where
  run : s.status = .Running
  pc : s.pc = l.root
  sp : s.sp = addr (frameBase e a)
  n : s.readReg64 (argReg 0) = addr (tmp e a)
  dest : s.readReg64 (argReg 1) = addr (frameBase e a + 48)
  ra : s.readReg64 (argReg 30) = e.base + 44#64
  mem : s.mem = t.mem
  preserved : ∀ j, 18 ≤ j → j ≤ 28 → s.readReg64 (argReg j) = e.state.readReg64 (argReg j)

theorem earlyRoom (v : Admit e m a) (old : early a = true) :
    frameBase e a + 64 = e.state.sp.toNat := by
  simpa only [own,old,ite_true] using (room v).1

theorem rootFit (v : Admit e m a) (old : early a = true) :
    Fits (frameBase e a + 48) 8 := by
  have := earlyRoom v old
  have := e.state.sp.isLt
  unfold Fits;omega

theorem rootEntry (v : Admit e m a) (old : early a = true) :
    IntegerSquareroot.spec.entry t.mem.read8 (rootArgs e a) := by
  have al := (frameAlign v).1
  exact ⟨(frameAlign v).2,show (frameBase e a + 48) % 8 = 0 from by omega,
    slotFits v (k:=40) (by decide),rootFit v old,.inl (Nat.le_refl _)⟩

theorem rootIn (v : Admit e m a) (old : early a = true) (p : Lantern.Reference.Address)
    (hp : Within (frameBase e a + 48) 8 p) : stack e p := by
  have := earlyRoom v old
  unfold stack
  rw [v.entry.stackBytes,bound,ite_eq_left old]
  unfold Within at hp
  omega

theorem rootAdmissible {s : Arm64.State} (h : Layout e a l) (v : Admit e m a) (old : early a = true)
    (r : Resume e m a t) (pre : AtRoot e a l t s) :
    _root_.Lantern.ARM64.lantern_integer_squareroot.machine.admissible
      (rootEnv e l s) t.mem.read8 (rootArgs e a) := by
  have rm := earlyRoom v old
  have no (p : Lantern.Reference.Address) (hp : stack (rootEnv e l s) p) : False := by
    change s.sp.toNat - 0 ≤ p.toNat ∧ p.toNat < s.sp.toNat at hp
    omega
  refine ⟨⟨_,List.mem_cons_self,rfl,rfl,rfl,rfl,fun _ _ => rfl,?_⟩,?_,h.rootFits,pre.run,
    ?_,?_,by simp [IntegerSquareroot.argList],?_,?_,?_,rfl,Nat.zero_le _,
    fun p hp => (no p hp).elim,fun p hp hi => (h.rootApart p hi).1 (rootIn v old p hp),
    fun p hp => (no p hp).elim,?_,?_⟩
  · funext i st
    cases i <;> rfl
  · change (Arm64.Program.ofWords l.root rootWords.toList).CodeLoaded s.mem
    rw [pre.mem]
    refine codeLoaded_of_mem_eq h.rootLoaded (fun i hi => ?_) r.frame.perm r.frame.lazy
    rw [v.entry.memory]
    apply r.frame.preserved
    apply (h.rootApart _ ?_).1
    change i < 80 at hi
    have := h.rootFits
    unfold Fits at this
    change Within l.root.toNat 80 (l.root + BitVec.ofNat 64 i)
    unfold Within
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2^64),
      Nat.mod_eq_of_lt (by omega)]; omega
  · simp [rootEnv,BaseReward.rootEnv,pre.pc]
  · intro p; simp only [rootEnv,BaseReward.rootEnv,pre.mem]
  · intro j hj
    change j < 2 at hj
    match j with
    | 0 => exact pre.n
    | 1 => exact pre.dest
    | n + 2 => omega
  · intro x hx
    change x ∈ [tmp e a,frameBase e a+48] at hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    have := e.state.sp.isLt
    unfold tmp at hx
    rcases hx with rfl|rfl <;> omega
  · change s.sp.toNat % 16 = 0
    have := e.state.sp.isLt
    rw [pre.sp,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : frameBase e a < 2 ^ 64)]
    exact (frameAlign v).1
  · intro p hp
    change s.mem.canRead p 1 = true
    rw [pre.mem]
    exact canRead_of_perm_mono r.frame.perm r.frame.lazy p 1 (v.entry.stackPerm p (tmpIn v p hp)).1
  · intro p hp
    change s.mem.canRead p 1 = true ∧ s.mem.canWrite p 1 = true
    rw [pre.mem,canWrite_of_perm_eq r.frame.perm]
    have ok := v.entry.stackPerm p (rootIn v old p hp)
    exact ⟨canRead_of_perm_mono r.frame.perm r.frame.lazy p 1 ok.1,ok.2⟩

end Lantern.Proofs.ARM64.ValidatorReward
