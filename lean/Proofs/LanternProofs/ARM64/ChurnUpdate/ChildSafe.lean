import LanternProofs.ARM64.ChurnUpdate.Safe

namespace Lantern.Proofs.ARM64.ChurnUpdate

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.ChurnUpdate Lantern.Proofs.ChurnUpdate
open Lantern.Proofs.ARM64.lantern_get_total_active_balance (mkEvent)
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep conditionLo subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3800000
set_option maxRecDepth 16000

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s t : State}
  {i p k n : Nat}

open Lantern.ARM64.ForkDataRoot (Stable platform field store)
open Lantern.Reference.ForkDataRoot (Wrote)
open Lantern.ARM64


variable {l : Site} {tr : List Event}

theorem childAccess {b : Lantern.Reference.BalanceChurn.Args} {k : Lantern.Reference.BalanceChurn.Kind} (he : Lantern.Reference.BalanceChurn.Entry k m b)
    (e : Env) (p : BitVec 64) (hp : p ∈ Lantern.Proofs.ARM64.BalanceChurn.accesses e k m b) : Lantern.Reference.BalanceChurn.readable k m b p := by
  unfold Lantern.Proofs.ARM64.BalanceChurn.accesses at hp
  rcases List.mem_append.mp hp with before|after
  · exact .inl (lantern_get_total_active_balance.observedReads m b.toBalance e he.balance p before)
  · split at after
    · rcases List.mem_append.mp after with left|right
      · exact .inr (.inl (Lantern.Proofs.ARM64.BalanceChurn.spanWithin (Lantern.Proofs.ARM64.BalanceChurn.configFit he _ (.inl rfl)) left))
      · exact .inr (.inr (Lantern.Proofs.ARM64.BalanceChurn.spanWithin (Lantern.Proofs.ARM64.BalanceChurn.configFit he _ (.inr rfl)) right))
    · cases after

theorem activationAccess {b : Lantern.Reference.BalanceChurn.Args} {k : Lantern.Reference.BalanceChurn.Kind} (he : Lantern.Reference.BalanceChurn.Entry k m b)
    (e : Env) (p : BitVec 64) (hp : p ∈ Lantern.Proofs.ARM64.ActivationChurn.accesses e k m b) : Lantern.Reference.ActivationChurn.readable k m b p := by
  unfold Lantern.Proofs.ARM64.ActivationChurn.accesses at hp
  rcases List.mem_append.mp hp with before|after
  · exact .inl (childAccess he e p before)
  · split at after
    · exact .inr (Lantern.Proofs.ARM64.ActivationChurn.spanWithin (Lantern.Proofs.ARM64.ActivationChurn.configFit he _ rfl) after)
    · cases after

theorem childSafe (ha : admitted e m a) (he : Entry .exit m a) (hl : Layout e a l)
    (h : Call e m a s) (w : Ran e a l s t tr) : Safe e a tr := by
  constructor
  · intro write q hq
    cases write
    · left
      rw [w.reads] at hq
      have inp := h.inputs ha he
      have ent := inp.enter he (tmpSlot ha he hl.separate)
      apply childRead (t:=tmp e) he inp
      unfold limitKind at ent
      simp only [childReads] at hq
      unfold reads
      by_cases g : a.fork = .gloas
      · simp only [later,g,decide_true,ite_true] at ent hq ⊢
        exact childAccess ent e q hq
      · simp only [later,g,decide_false,Bool.false_eq_true,ite_false] at ent hq ⊢
        exact activationAccess ent e q hq
    · rw [w.writes] at hq;cases hq
  · intro v hv
    have hw : (s.sp - v.low).toNat ≤ depth a :=
      Lantern.Proofs.ARM64.BalanceChurn.mem_stackUse_le_of_foldl (e := sub e a l s) (evs := tr) (bound := depth a) w.stack v hv
    have hd : depth a ≤ 160 := by unfold depth;split <;> decide
    rw [h.sp,← lowAddr ha] at hw
    have := Nat.le_trans hw hd
    bv_omega
  · intro c hc
    rw [w.calls] at hc
    unfold childCalls at hc
    split at hc
    · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ hc))
    · exact List.Mem.tail _ (List.Mem.tail _ hc)

def stepBound (m : Reference.Memory) (a : Args) := 49 + Lantern.Proofs.ARM64.ActivationChurn.stepBound m a.toLimit

theorem childSteps (ha : admitted e m a) (he : Entry .exit m a)
    (h : Call e m a s) (w : Ran e a l s t tr) : tr.length ≤ Lantern.Proofs.ARM64.ActivationChurn.stepBound m a.toLimit := by
  have eq : GetTotalActiveBalance.validatorsCount m a.toBalance =
      GetTotalActiveBalance.validatorsCount s.mem.read8 (childArgs a (tmp e)).toBalance :=
    (h.inputs ha he).limits.base.count
  unfold Lantern.Proofs.ARM64.ActivationChurn.stepBound Lantern.Proofs.ARM64.BalanceChurn.stepBound lantern_get_total_active_balance.stepBound
  rw [eq]
  exact w.steps

end Lantern.Proofs.ARM64.ChurnUpdate
