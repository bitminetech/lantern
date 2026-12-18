import LanternProofs.X86_64.ConsolidationUpdate.Safe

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


variable {l : Site} {tr : Log}
def reads (a : Args) (b : Reference.Memory) (t : Nat) (q : Reference.Address) :=
  Lantern.Reference.GetConsolidationChurnLimit.readable b (childArgs a t) q

theorem childRead (he : Entry .consolidation m a) (inp : SameConsolidation m s.mem.read a) {t : Nat} {p : Reference.Address}
    (hr : reads a s.mem.read t p) : readable a p := by
  exact inp.read he (tmp:=t) hr

theorem childSafe (ha : admitted e m a) (he : Entry .consolidation m a) (hl : Layout e a l)
    (h : Call e m a s) (w : childView e a l s t tr) : SafeLog e a (obs s tr) := by
  have inp := h.inputs ha he
  have ent := inp.enter he (tmpSlot ha he hl.separate)
  have adm := enter ha he hl h
  have layer := nestedLayout ha hl h
  unfold Lantern.Reference.GetConsolidationChurnLimit.Entry at ent
  rw [show (childArgs a (tmp e)).fork = a.fork from rfl] at ent
  unfold layers at layer
  unfold childView at w
  have depth (x : Cpu) (b : (s.regs.get .rsp + 8 - x.regs.get .rsp).toNat ≤ 216) : shallow e x := by
    unfold shallow
    rw [h.sp] at b
    rw [lowAddr ha]
    bv_omega
  by_cases g : a.fork = .gloas
  · have gl : later a = true := decide_eq_true g
    rw [ite_eq_left g] at ent
    rw [ite_eq_left gl] at adm layer w
    refine ⟨?_,?_,?_⟩
    · intro write q hq
      cases write
      · left
        have eq : dataBytes e false (obs s tr) = _ := w.part.readsEq
        rw [eq] at hq
        apply childRead (t:=tmp e) he inp
        unfold reads Lantern.Reference.GetConsolidationChurnLimit.readable
        rw [ite_eq_left (show (childArgs a (tmp e)).fork = .gloas from g)]
        exact Lantern.Proofs.X86_64.GloasConsolidation.checkReadsIn (viewer:=e) layer adm ent q hq
      · have eq : dataBytes e true (obs s tr) = _ := w.part.writesEq
        rw [eq] at hq
        have slot : Within (tmp e) 8 q := Lantern.Proofs.X86_64.GloasConsolidation.checkWrites (k:=a.preset) ent q hq
        have mem := eq.symm ▸ hq
        have hm := (List.mem_filter.mp (show q ∈ dataBytes e true (obs s tr) from mem)).2
        simp [tmpIn ha slot] at hm
    · intro x hx
      apply depth
      exact Nat.le_trans (w.part.bound x hx) (by decide)
    · intro c hc
      have eq : calls e (obs s tr) = _ := w.part.callsEq
      rw [eq] at hc
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
      rcases hc with rfl|rfl <;> simp [spec,Lantern.Reference.GetConsolidationChurnLimit.spec,Lantern.Reference.ActivationChurn.spec,Lantern.Reference.BalanceChurn.spec,GetTotalActiveBalance.spec]
  · have gl : ¬later a = true := by simp [later,g]
    rw [ite_eq_right g] at ent
    have ent : Lantern.Reference.EarlierConsolidation.Entry s.mem.read (childArgs a (tmp e)) := ⟨ent,g⟩
    rw [ite_eq_right gl] at adm layer w
    refine ⟨?_,?_,?_⟩
    · intro write q hq
      cases write
      · left
        have eq : dataBytes e false (obs s tr) = _ := w.part.readsEq
        rw [eq] at hq
        apply childRead (t:=tmp e) he inp
        unfold reads Lantern.Reference.GetConsolidationChurnLimit.readable
        rw [ite_eq_right (show (childArgs a (tmp e)).fork ≠ .gloas from g)]
        exact Lantern.Proofs.X86_64.EarlierConsolidation.checkReadsIn (viewer:=e) layer adm ent q hq
      · have eq : dataBytes e true (obs s tr) = _ := w.part.writesEq
        rw [eq] at hq
        have slot : Within (tmp e) 8 q := Lantern.Proofs.X86_64.EarlierConsolidation.checkWrites ent q hq
        have mem := eq.symm ▸ hq
        have hm := (List.mem_filter.mp (show q ∈ dataBytes e true (obs s tr) from mem)).2
        simp [tmpIn ha slot] at hm
    · intro x hx
      apply depth
      exact Nat.le_trans (w.part.bound x hx) (by decide)
    · intro c hc
      have eq : calls e (obs s tr) = _ := w.part.callsEq
      rw [eq] at hc
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
      rcases hc with rfl|rfl|rfl <;> simp [spec,Lantern.Reference.GetConsolidationChurnLimit.spec,Lantern.Reference.ActivationChurn.spec,Lantern.Reference.BalanceChurn.spec,GetTotalActiveBalance.spec]

def stepBound (m : Memory) (a : Args) := 64 + Lantern.Proofs.X86_64.EarlierConsolidation.stepBound m a.toLimit
theorem childSteps (ha : admitted e m a) (he : Entry .consolidation m a)
    (h : Call e m a s) (w : childView e a l s t tr) :
    tr.length ≤ Lantern.Proofs.X86_64.EarlierConsolidation.stepBound m a.toLimit := by
  have eq : GetTotalActiveBalance.validatorsCount m a.toBalance =
      GetTotalActiveBalance.validatorsCount s.mem.read (childArgs a (tmp e)).toBalance :=
    (h.inputs ha he).limits.base.count
  unfold Lantern.Proofs.X86_64.EarlierConsolidation.stepBound Lantern.Proofs.X86_64.BalanceChurn.stepBound lantern_get_total_active_balance.stepBound
  rw [eq]
  unfold childView at w
  split at w
  · exact Nat.le_trans w.len (by unfold Lantern.Proofs.X86_64.GloasConsolidation.stepBound lantern_get_total_active_balance.stepBound;omega)
  · exact w.len

theorem childRun (hl : Layout e a l) (w : childView e a l s t tr) :
    Run e.fetch s tr t ∧ closes 0 tr = true := by
  refine ⟨Lantern.Proofs.X86_64.BalanceChurn.run_mono (subFetch hl s) ?_,?_⟩
  · unfold sub childView at *
    split at w
    next g => rw [ite_eq_left g];exact w.part.run
    next g => rw [ite_eq_right g];exact w.part.run
  · unfold childView at w
    split at w <;> exact w.closed

end Lantern.Proofs.X86_64.ConsolidationUpdate
