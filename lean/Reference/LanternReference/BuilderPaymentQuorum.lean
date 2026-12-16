import EthLib.Consensus.Builders
import LanternReference.GetTotalActiveBalance

namespace Lantern.Reference.BuilderPaymentQuorum

open Lantern.Contract Lantern.Models

abbrev Args := GetTotalActiveBalance.Args

def argsList (a : Args) := [a.state,a.scratch,a.out]

structure Entry (m : Memory) (a : Args) : Prop where
  fork : a.fork = .gloas
  balance : GetTotalActiveBalance.entry m a

abbrev readable := GetTotalActiveBalance.readable
abbrev argumentByte := GetTotalActiveBalance.argumentByte

def ref (m : Memory) (a : Args) :=
  EthLib.Consensus.getBuilderPaymentQuorumThreshold (GetTotalActiveBalance.stateAt a.preset m a.state)

def slots : Preset → Nat
  | .mainnet => 32
  | .minimal => 8

def quorum (p : Preset) (n : Nat) := n / slots p * 6 / 10

theorem fitsProduct (p : Preset) {n : Nat} (h : n < 2^64) :
    n / slots p * 6 < 2^64 := by
  cases p <;> simp only [slots] <;> omega

theorem fitsQuorum (p : Preset) {n : Nat} (h : n < 2^64) :
    quorum p n < 2^64 :=
  Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (fitsProduct p h)

def result (m : Memory) (a : Args) (status : Nat) (f : Memory) : Prop :=
  if GetTotalActiveBalance.scratchSize m a < GetTotalActiveBalance.requiredScratchSize m a then
    status = Status.BUFFER_TOO_SMALL ∧ GetTotalActiveBalance.preservesOutput m f a
  else if 2^64 ≤ GetTotalActiveBalance.sumActiveBalances m a then
    status = Status.INVALID_OVERFLOW ∧ GetTotalActiveBalance.preservesOutput m f a ∧
    ref m a = .error (.balanceOverflow (GetTotalActiveBalance.sumActiveBalances m a))
  else status = Status.OK ∧ ∃ v, ref m a = .ok v ∧ HoldsU64 f a.out v.toNat

def spec : Spec Args where
  name := "lantern_get_builder_payment_quorum_threshold"
  entry := Entry
  readable := readable
  writable := fun _ a => Within a.out 8
  state _ _ _ := False
  resourceFootprint _ _ _ := False
  result := result
  sufficient := fun m a => GetTotalActiveBalance.sufficient m a
  secret _ _ _ := False
  callees := "lantern_get_total_active_balance" :: GetTotalActiveBalance.spec.callees
  effects _ _ _ effs := effs = []
  stackBound isa _ _ := 112 + GetTotalActiveBalance.stackBytes isa

set_option maxHeartbeats 310000 in
set_option linter.constructorNameAsVariable false in
theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro m a status f _ enough ok
  dsimp only [spec,GetTotalActiveBalance.sufficient] at enough
  dsimp only [spec,result] at ok
  rw [ite_eq_right (Nat.not_lt.mpr enough)] at ok
  by_cases ov : 2 ^ 64 ≤ GetTotalActiveBalance.sumActiveBalances m a
  · rw [ite_eq_left ov] at ok
    intro bad
    exact (show Status.INVALID_OVERFLOW ≠ Status.BUFFER_TOO_SMALL by decide) (ok.1.symm.trans bad)
  · rw [ite_eq_right ov] at ok
    intro bad
    exact (show Status.OK ≠ Status.BUFFER_TOO_SMALL by decide) (ok.1.symm.trans bad)

attribute [irreducible] ref

theorem refOverflow (m : Memory) (a : Args)
    (ov : 2^64 ≤ GetTotalActiveBalance.sumActiveBalances m a) :
    ref m a = .error (.balanceOverflow (GetTotalActiveBalance.sumActiveBalances m a)) := by
  have h := GetTotalActiveBalance.getTotalActiveBalance_eq m a
  rw [ite_eq_left ov] at h

  simp only [ref,EthLib.Consensus.getBuilderPaymentQuorumThreshold,h,Bind.bind,Except.bind]

theorem refOk {m : Memory} {a : Args} (ok : GetTotalActiveBalance.sumActiveBalances m a < 2^64) :
    ∃ v, ref m a = .ok v ∧
      v.toNat = quorum a.preset (GetTotalActiveBalance.expectedTotalActiveBalance m a) := by
  have h := GetTotalActiveBalance.getTotalActiveBalance_eq m a
  rw [ite_eq_right (Nat.not_le_of_lt ok)] at h
  have ht := GetTotalActiveBalance.expectedTotalActiveBalance_lt m a ok
  let per := UInt64.ofNat (GetTotalActiveBalance.expectedTotalActiveBalance m a) /
    (GetTotalActiveBalance.toEthLibPreset a.preset).SLOTS_PER_EPOCH
  have val : per.toNat = GetTotalActiveBalance.expectedTotalActiveBalance m a / slots a.preset := by
    unfold per
    rw [UInt64.toNat_div,UInt64.toNat_ofNat_of_lt' ht]
    have eq : (GetTotalActiveBalance.toEthLibPreset a.preset).SLOTS_PER_EPOCH.toNat = slots a.preset := by
      cases a.preset <;> rfl
    rw [eq]
  have fit : per.toNat * (6 : UInt64).toNat < 2^64 := by
    rw [val]
    exact fitsProduct _ ht
  refine ⟨per * 6 / 10,?_,?_⟩
  · simp only [ref,EthLib.Consensus.getBuilderPaymentQuorumThreshold,h,Bind.bind,Except.bind,
      EthLib.Consensus.liftArith,EthLib.Base.Uint64.mulChecked,
      Except.mapError,Pure.pure,Except.pure]
    have checked :
        (UInt64.ofNat (GetTotalActiveBalance.expectedTotalActiveBalance m a) /
          (GetTotalActiveBalance.toEthLibPreset a.preset).SLOTS_PER_EPOCH).toNat *
          EthLib.Consensus.BUILDER_PAYMENT_THRESHOLD_NUMERATOR.toNat < 2^64 := fit
    rw [ite_eq_left checked]
    rfl
  · rw [UInt64.toNat_div,UInt64.toNat_mul,Nat.mod_eq_of_lt fit,val]
    rfl

end Lantern.Reference.BuilderPaymentQuorum
