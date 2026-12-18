import LanternProofs.ChurnQueue
import LanternReference.ChurnUpdate

namespace Lantern.Proofs.ChurnUpdate

open Lantern.Reference Lantern.Reference.ChurnUpdate Lantern.Models
open ChurnQueue (Input)

variable {k : Kind} {m b : Memory} {a : Args}

def rate (k : Kind) (m : Memory) (a : Args) :=
  match k with
  | .exit => if a.fork = Fork.gloas then BalanceChurn.rounded .exit m a.toLimit
      else ActivationChurn.limit .balance m a.toLimit
  | .consolidation => if a.fork = Fork.gloas then GetConsolidationChurnLimit.rounded m a.toLimit
      else GetConsolidationChurnLimit.difference m a.toLimit

def current (m : Memory) (a : Args) := GetTotalActiveBalance.currentEpoch m a.toBalance
def input (k : Kind) (m : Memory) (a : Args) : Input :=
  ⟨u64At m (queue k a+8), current m a + 5, rate k m a, u64At m (queue k a), u64At m a.amount⟩

theorem firstLt (m : Memory) (a : Args) : current m a + 5 < 2^64 := by
  unfold current GetTotalActiveBalance.currentEpoch
  rw [ComputeEpochAtSlot.ref_eq_div _ _ (GetTotalActiveBalance.u64At_lt _ _)]
  have ht := GetTotalActiveBalance.u64At_lt m (a.state + GetTotalActiveBalance.beaconStateSlotOffset)
  have h : ComputeEpochAtSlot.slotsPerEpoch a.preset = 32 ∨
      ComputeEpochAtSlot.slotsPerEpoch a.preset = 8 := by cases a.preset <;> decide
  rcases h with h|h <;> rw [h] <;> omega

theorem firstEq (m : Memory) (a : Args) : first m a = .ok (current m a + 5) :=
  ComputeActivationExitEpoch.ref_eq_ok a.preset _ (firstLt m a)

def safe (m : Memory) (a : Args) := GetTotalActiveBalance.sumActiveBalances m a.toBalance < 2^64

theorem limitOk (e : Entry k m a) (ok : safe m a) :
    ∃ v, limit k m a.toLimit = .ok v ∧ v.toNat = rate k m a := by
  have en := e.limit
  cases k
  · simp only [limitEntry] at en
    simp only [limit,rate]
    by_cases g : a.fork = Fork.gloas
    · rw [ite_eq_left g] at en
      rw [ite_eq_left g,ite_eq_left g]
      exact BalanceChurn.refOk en ok
    · rw [ite_eq_right g] at en
      rw [ite_eq_right g,ite_eq_right g]
      exact ActivationChurn.refOk en ok
  · simp only [limitEntry,GetConsolidationChurnLimit.Entry] at en
    simp only [limit,rate]
    by_cases g : a.fork = Fork.gloas
    · rw [ite_eq_left g] at en ⊢
      exact GetConsolidationChurnLimit.refOk en ok
    · rw [ite_eq_right g] at en ⊢
      exact GetConsolidationChurnLimit.earlierOk g en ok

theorem bounded (e : Entry k m a) (ok : safe m a) : (input k m a).Bounded := by
  obtain ⟨v,_,hv⟩ := limitOk e ok
  refine ⟨GetTotalActiveBalance.u64At_lt _ _, firstLt m a, ?_,
    GetTotalActiveBalance.u64At_lt _ _, GetTotalActiveBalance.u64At_lt _ _⟩
  change rate k m a < 2^64
  rw [← hv]
  exact v.toBitVec.isLt

theorem overflow (k : Kind) (bad : ¬safe m a) :
    reference k m a = .error (.balanceOverflow (GetTotalActiveBalance.sumActiveBalances m a.toBalance)) := by
  have ov := Nat.le_of_not_gt bad
  have hl : limit k m a.toLimit =
      .error (.balanceOverflow (GetTotalActiveBalance.sumActiveBalances m a.toBalance)) := by
    cases k
    · simp only [limit]
      split
      · exact BalanceChurn.refOverflow .exit m a.toLimit ov
      · exact ActivationChurn.refOverflow .balance m a.toLimit ov
    · exact GetConsolidationChurnLimit.refOverflow m a.toLimit ov
  rw [reference,firstEq,hl]
  rfl

def project (v : Except EthLib.Consensus.AccessorError (UInt64 × UInt64)) :=
  v.map fun p => (p.1.toNat,p.2.toNat)

theorem agreement (e : Entry k m a) (ok : safe m a) :
    project (reference k m a) = EthLib.Consensus.liftArith (input k m a).evaluate := by
  obtain ⟨v,hv,hr⟩ := limitOk e ok
  rw [← Input.agreement (bounded e ok),reference,firstEq,hv]
  unfold Input.eth
  rw [show UInt64.ofNat (input k m a).rate = v by
    change UInt64.ofNat (rate k m a) = v
    rw [← hr,UInt64.ofNat_toNat]]
  simp only [input,project,EthLib.Consensus.liftArith,Except.mapError,Bind.bind,Except.bind]
  cases EthLib.Consensus.churnQueue (UInt64.ofNat (u64At m (queue k a+8)))
    (UInt64.ofNat (current m a + 5)) v (UInt64.ofNat (u64At m (queue k a))) (UInt64.ofNat (u64At m a.amount)) <;> rfl

end Lantern.Proofs.ChurnUpdate
