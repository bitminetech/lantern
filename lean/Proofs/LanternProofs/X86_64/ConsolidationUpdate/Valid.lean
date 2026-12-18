import LanternProofs.X86_64.ConsolidationUpdate.Child

namespace Lantern.Proofs.X86_64.ConsolidationUpdate

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.ChurnUpdate
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.ChurnUpdate
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


variable {l : Site}
theorem valid (ha : admitted e m a) (hl : Layout e a l)
    (h : Call e m a s) {w : Env} {rd : Val → Prop}
    (cpu : w.cpu = s) (base : w.base = target e a) (entry : w.entryOffset = 0)
    (valid : w.valid) (ld : w.loaded s.mem)
    (auth : w.authority = e.authority) (size : w.textSize = if later a then 80 else 69)
    (bound : w.bound = 168 ∨ w.bound = 216)
    (reads : ∀ p, rd p → readable a p) :
    Admissible (Lantern.Reference.BalanceChurn.argsList (childArgs a (tmp e))) rd (Within (tmp e) 8) w s.mem.read := by
  have v := ha.2.1
  have stack' := stackSub ha h cpu bound
  have sub (p : Val) (hp : stack w p) : stack e p := inStack ha (stack' p hp).1
  have perm (p : Val) (cp : code w p) := hl.perm p (by rw [← base,← size];exact cp)
  have sep : ∀ p, stack e p → ¬code w p := fun p hp q => (perm p q).2.2 (v.stackPerm _ hp).2
  have r := room ha
  have sn : (s.regs.get .rsp).toNat = low e := by
    rw [h.sp,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by unfold low;omega)]
  refine ⟨valid,by rw [cpu];exact ld,by rw [cpu];exact h.live,by rw [cpu,base,entry,h.pc];exact (BitVec.add_zero _).symm,
    by rw [cpu];exact fun _ => rfl,by change 4 ≤ 6;decide,?_,?_,by rw [cpu];exact h.df,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro z hz
    change z ∈ [a.state,a.config,a.scratch,tmp e] at hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl
    · exact v.argFit _ (by simp [argsList])
    · exact v.argFit _ (by simp [argsList])
    · exact v.argFit _ (by simp [argsList])
    · unfold tmp low;omega
  · rw [cpu]
    intro i hi
    change i < 4 at hi
    match i with
    | 0 => exact h.state
    | 1 => exact h.cfg
    | 2 => exact h.scratch
    | 3 => exact h.dest
    | n+4 => omega
  · rw [cpu,sn]
    have := v.aligned
    unfold low;omega
  · rw [cpu,sn]
    unfold low;omega
  · rw [cpu,h.sp,h.ret]
    exact bytesLoaded_canonical_at (initial ha) 39 (by rw [bodySize];decide)
  · intro p hp
    refine ⟨sep p (sub p hp),fun u => (v.stackApart p (sub p hp)).2.1 (reads p u),?_⟩
    have := (stack' p hp).2
    unfold Within tmp;omega
  · exact fun p hp => sep p (tmpIn ha hp)
  · rw [auth];exact fun p hp => ⟨(perm p hp).1,(perm p hp).2.1⟩
  · rw [auth];exact fun p hp => v.stackPerm p (sub p hp)
  · rw [auth];exact fun p hp => v.readPerm p (reads p hp)
  · rw [auth];exact fun p hp => v.stackPerm p (tmpIn ha hp)

theorem enter (ha : admitted e m a) (he : Entry .consolidation m a)
    (hl : Layout e a l) (h : Call e m a s) :
    if later a then Lantern.Proofs.X86_64.GloasConsolidation.Valid a.preset (lateEnv e a l s) s.mem.read (childArgs a (tmp e))
    else Lantern.Proofs.X86_64.EarlierConsolidation.Valid (earlyEnv e a l s) s.mem.read (childArgs a (tmp e)) := by
  have inp := h.inputs ha he
  have ld := transport ha hl h
  unfold sub at ld
  by_cases g : a.fork = .gloas
  · have late : later a = true := decide_eq_true g
    rw [ite_eq_left late] at ld ⊢
    refine valid ha hl h rfl rfl rfl trivial ld rfl (by rw [ite_eq_left late];rfl) (.inl rfl) ?_
    intro p hp
    apply inp.read he (tmp:=tmp e)
    unfold Lantern.Reference.GetConsolidationChurnLimit.readable
    rw [ite_eq_left (show (childArgs a (tmp e)).fork = .gloas from g)]
    exact hp
  · have early : ¬later a = true := by simp [later,g]
    rw [ite_eq_right early] at ld ⊢
    refine valid ha hl h rfl rfl rfl trivial ld rfl (by rw [ite_eq_right early];rfl) (.inr rfl) ?_
    intro p hp
    apply inp.read he (tmp:=tmp e)
    unfold Lantern.Reference.GetConsolidationChurnLimit.readable
    rw [ite_eq_right (show (childArgs a (tmp e)).fork ≠ .gloas from g)]
    exact hp

end Lantern.Proofs.X86_64.ConsolidationUpdate
