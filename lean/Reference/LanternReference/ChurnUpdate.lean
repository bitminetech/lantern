import LanternReference.GetConsolidationChurnLimit
import LanternReference.ComputeActivationExitEpoch

namespace Lantern.Reference.ChurnUpdate

open Lantern.Models Lantern.Contract

inductive Kind where
  | exit
  | consolidation
  deriving Repr, DecidableEq

structure Args extends toLimit : BalanceChurn.Args where
  amount : Nat
  verdict : Nat
  deriving Repr, DecidableEq

def argsList (a : Args) := [a.state,a.amount,a.config,a.scratch,a.out,a.verdict]

def queueOffset (k : Kind) (p : Preset) (f : Fork) : Nat :=
  (if p = .minimal then 0x2898 else 0x29c298) +
    (if f = .gloas then 16 else 0) + (if k = .consolidation then 16 else 0)

def queue (k : Kind) (a : Args) := a.state + queueOffset k a.preset a.fork

def limitEntry (k : Kind) (m : Memory) (a : BalanceChurn.Args) : Prop :=
  match k with
  | .exit => BalanceChurn.Entry (if a.fork = Fork.gloas then .exit else .balance) m a
  | .consolidation => GetConsolidationChurnLimit.Entry m a

structure Entry (k : Kind) (m : Memory) (a : Args) : Prop where
  limit : limitEntry k m a.toLimit
  forks : a.fork = .electra ∨ a.fork = .fulu ∨ a.fork = Fork.gloas
  amountFit : Fits a.amount 8
  amountAligned : a.amount % 8 = 0
  verdictFit : Fits a.verdict 8
  verdictAligned : a.verdict % 8 = 0
  stateConfig : Apart a.state a.stateBytes a.config BalanceChurn.configBytes
  stateAmount : Apart a.state a.stateBytes a.amount 8
  stateVerdict : Apart a.state a.stateBytes a.verdict 8
  scratchAmount : Apart a.scratch a.scratchBytes a.amount 8
  scratchVerdict : Apart a.scratch a.scratchBytes a.verdict 8
  outAmount : Apart a.out 8 a.amount 8
  outVerdict : Apart a.out 8 a.verdict 8
  verdictConfig : Apart a.verdict 8 a.config BalanceChurn.configBytes
  verdictAmount : Apart a.verdict 8 a.amount 8

def argumentByte (a : Args) (p : Address) :=
  BalanceChurn.argumentByte a.toLimit p ∨ Within a.amount 8 p ∨ Within a.verdict 8 p

def readable (a : Args) (p : Address) :=
  Within a.state a.stateBytes p ∨ Within a.scratch 8 p ∨
  Within a.config BalanceChurn.configBytes p ∨ Within a.amount 8 p

def writable (k : Kind) (a : Args) (p : Address) :=
  Within (queue k a) 16 p ∨ Within a.out 8 p ∨ Within a.verdict 8 p

def limit (k : Kind) (m : Memory) (a : BalanceChurn.Args) :=
  match k with
  | .exit => if a.fork = Fork.gloas then BalanceChurn.ref .exit m a
    else ActivationChurn.ref .balance m a
  | .consolidation => GetConsolidationChurnLimit.ref m a

def first (m : Memory) (a : Args) :=
  ComputeActivationExitEpoch.ref a.preset (GetTotalActiveBalance.currentEpoch m a.toBalance)

/-- Project the two updated queue fields and the returned epoch. Each operation
uses the same ETHLIB queue and differs in the per-epoch limit and state offsets. -/
def reference (k : Kind) (m : Memory) (a : Args) :
    Except EthLib.Consensus.AccessorError (UInt64 × UInt64) := do
  let start ← EthLib.Consensus.liftArith (first m a)
  let rate ← limit k m a.toLimit
  EthLib.Consensus.liftArith (EthLib.Consensus.churnQueue
    (UInt64.ofNat (u64At m (queue k a + 8))) (UInt64.ofNat start) rate
    (UInt64.ofNat (u64At m (queue k a))) (UInt64.ofNat (u64At m a.amount)))

def same (m b : Memory) (base size : Nat) := ∀ p, Within base size p → b p = m p

def result (k : Kind) (m : Memory) (a : Args) (s : Nat) (b : Memory) :=
  if GetTotalActiveBalance.scratchSize m a.toBalance <
      GetTotalActiveBalance.requiredScratchSize m a.toBalance then
    s = Status.BUFFER_TOO_SMALL ∧ same m b a.out 8 ∧ same m b a.verdict 8 ∧ same m b a.state a.stateBytes
  else s = Status.OK ∧
    match reference k m a with
    | .error _ => HoldsU64 b a.verdict Status.INVALID_OVERFLOW ∧
      same m b a.state a.stateBytes ∧ same m b a.out 8
    | .ok (epoch,left) => HoldsU64 b a.verdict 0 ∧ HoldsU64 b a.out epoch.toNat ∧
      HoldsU64 b (queue k a) left.toNat ∧ HoldsU64 b (queue k a + 8) epoch.toNat

def spec (k : Kind) : Spec Args where
  name := match k with
    | .exit => "lantern_compute_exit_epoch_and_update_churn"
    | .consolidation => "lantern_compute_consolidation_epoch_and_update_churn"
  entry := Entry k
  readable _ := readable
  writable _ := writable k
  state _ a := Within a.state a.stateBytes
  resourceFootprint _ _ _ := False
  result := result k
  sufficient m a := GetTotalActiveBalance.sufficient m a.toBalance
  secret _ _ _ := False
  callees := match k with
    | .exit => ["lantern_get_activation_exit_churn_limit","lantern_get_exit_churn_limit",
      "lantern_get_balance_churn_limit","lantern_get_total_active_balance",
      "lantern_get_current_epoch","lantern_compute_epoch_at_slot"]
    | .consolidation => "lantern_get_consolidation_churn_limit" ::
      GetConsolidationChurnLimit.spec.callees
  effects _ _ _ es := es = []
  stackBound isa _ _ := 288 + GetTotalActiveBalance.stackBytes isa

set_option maxHeartbeats 600000 in
set_option linter.constructorNameAsVariable false in
theorem capacity (k : Kind) : (spec k).CapacityRulesOutTooSmall := by
  intro m a s b _ enough ok
  dsimp only [spec,GetTotalActiveBalance.sufficient] at enough
  dsimp only [spec,result] at ok
  rw [ite_eq_right (Nat.not_lt.mpr enough)] at ok
  rw [ok.1]
  decide

end Lantern.Reference.ChurnUpdate
