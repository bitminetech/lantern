import EthLib.Consensus.Accessors
import LanternReference.Common
import LanternReference.GetValidatorChurnLimit

/-!
EthLib-backed reference and ISA-independent `Lantern.Contract.Spec` for
`lantern_get_validator_activation_churn_limit` (`docs/reference/epoch-processing.md`,
`EthLib.Consensus.Accessors.getValidatorActivationChurnLimit`).

Role: L1. Calls `lantern_get_validator_churn_limit` (`deneb` × `mainnet`/`minimal`).
Status `LANTERN_OK` (0) always.
Arguments: `(state, config, out)` where `state` points to a `BeaconState` buffer,
`config` points to a `Config` buffer with non-zero `CHURN_LIMIT_QUOTIENT`, and
`out` points to an 8-byte `u64` output buffer.
-/
namespace Lantern.Reference.GetValidatorActivationChurnLimit

open Lantern.Reference
open Lantern.Contract
open Lantern.Models

/-- ABI and preset arguments of `lantern_get_validator_activation_churn_limit(state, config, out)`. -/
structure Args where
  preset : Preset
  state : Nat
  config : Nat
  out : Nat
  deriving DecidableEq, Repr

/-- Pointer arguments in core ABI order (`state`, `config`, `out`). -/
def argsList (a : Args) : List Nat := [a.state, a.config, a.out]

/-- Convert `Args` to callee `GetValidatorChurnLimit.Args` with an arbitrary output buffer. -/
def toChurnArgs (a : Args) (out' : Nat := a.out) : GetValidatorChurnLimit.Args :=
  ⟨a.preset, a.state, a.config, out'⟩

/-- Byte offset of `MAX_PER_EPOCH_ACTIVATION_CHURN_LIMIT` in `Config` (`include/lantern.inc`: `168`). -/
def maxPerEpochActivationChurnLimitOffset : Nat := 168

/-- Read `config.MAX_PER_EPOCH_ACTIVATION_CHURN_LIMIT` from memory. -/
def maxPerEpochActivationChurnLimit (m : Memory) (a : Args) : Nat :=
  u64At m (a.config + maxPerEpochActivationChurnLimitOffset)

/-- Expected callee result `lantern_get_validator_churn_limit(state, config)`. -/
def expectedChurnLimit (m : Memory) (a : Args) : Nat :=
  GetValidatorChurnLimit.expectedChurnLimit m (toChurnArgs a)

/-- Expected `get_validator_activation_churn_limit` result:
`min(MAX_PER_EPOCH_ACTIVATION_CHURN_LIMIT, get_validator_churn_limit(state, config))`. -/
def expectedActivationChurnLimit (m : Memory) (a : Args) : Nat :=
  min (maxPerEpochActivationChurnLimit m a) (expectedChurnLimit m a)

theorem expectedActivationChurnLimit_lt (m : Memory) (a : Args) :
    expectedActivationChurnLimit m a < 2 ^ 64 := by
  unfold expectedActivationChurnLimit
  have hmax : maxPerEpochActivationChurnLimit m a < 2 ^ 64 := GetValidatorChurnLimit.u64At_lt m _
  omega

/-- Construct an `EthLib.Consensus.Config` carrying `MIN_PER_EPOCH_CHURN_LIMIT`,
`CHURN_LIMIT_QUOTIENT`, and `MAX_PER_EPOCH_ACTIVATION_CHURN_LIMIT` from memory at `cfg`. -/
def configAt (m : Memory) (cfg : Nat) : EthLib.Consensus.Config :=
  { GetValidatorChurnLimit.configAt m cfg with
    MAX_PER_EPOCH_ACTIVATION_CHURN_LIMIT :=
      UInt64.ofNat (u64At m (cfg + maxPerEpochActivationChurnLimitOffset)) }

/-- Caller must: same preconditions as `lantern_get_validator_churn_limit`. -/
def entry (m : Memory) (a : Args) : Prop :=
  GetValidatorChurnLimit.entry m (toChurnArgs a)

private theorem getValidatorChurnLimit_configAt_eq
    (m : Memory) (cfg : Nat) (st : EthLib.Consensus.BeaconState p .glamsterdam) :
    EthLib.Consensus.getValidatorChurnLimit (configAt m cfg) st =
      EthLib.Consensus.getValidatorChurnLimit (GetValidatorChurnLimit.configAt m cfg) st := by
  unfold EthLib.Consensus.getValidatorChurnLimit
  rfl

theorem getValidatorActivationChurnLimit_stateAt_eq (m : Memory) (a : Args) (hent : entry m a) :
    EthLib.Consensus.getValidatorActivationChurnLimit (configAt m a.config)
      (GetValidatorChurnLimit.stateAt a.preset m a.state) =
      .ok (UInt64.ofNat (expectedActivationChurnLimit m a)) := by
  have hchurn :
      EthLib.Consensus.getValidatorChurnLimit (configAt m a.config)
        (GetValidatorChurnLimit.stateAt a.preset m a.state) =
      .ok (UInt64.ofNat (expectedChurnLimit m a)) :=
    (getValidatorChurnLimit_configAt_eq m a.config _).trans
      (GetValidatorChurnLimit.getValidatorChurnLimit_stateAt_eq m (toChurnArgs a) hent)
  unfold EthLib.Consensus.getValidatorActivationChurnLimit
  rw [hchurn]
  dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
  apply congrArg Except.ok
  apply UInt64.toNat_inj.mp
  have hcap_lt : maxPerEpochActivationChurnLimit m a < 2 ^ 64 := GetValidatorChurnLimit.u64At_lt m _
  have hch_lt : expectedChurnLimit m a < 2 ^ 64 :=
    GetValidatorChurnLimit.expectedChurnLimit_lt m (toChurnArgs a)
  have hexp_lt : expectedActivationChurnLimit m a < 2 ^ 64 := expectedActivationChurnLimit_lt m a
  have hcap_toNat : (configAt m a.config).MAX_PER_EPOCH_ACTIVATION_CHURN_LIMIT.toNat =
      maxPerEpochActivationChurnLimit m a := by
    change (UInt64.ofNat (maxPerEpochActivationChurnLimit m a)).toNat = _
    exact UInt64.toNat_ofNat_of_lt' hcap_lt
  have hch_toNat : (UInt64.ofNat (expectedChurnLimit m a)).toNat = expectedChurnLimit m a :=
    UInt64.toNat_ofNat_of_lt' hch_lt
  have hmin : (min (configAt m a.config).MAX_PER_EPOCH_ACTIVATION_CHURN_LIMIT
      (UInt64.ofNat (expectedChurnLimit m a))).toNat =
      min (configAt m a.config).MAX_PER_EPOCH_ACTIVATION_CHURN_LIMIT.toNat
        (UInt64.ofNat (expectedChurnLimit m a)).toNat := by
    by_cases hle : (configAt m a.config).MAX_PER_EPOCH_ACTIVATION_CHURN_LIMIT ≤
        UInt64.ofNat (expectedChurnLimit m a)
    · have hle' : (configAt m a.config).MAX_PER_EPOCH_ACTIVATION_CHURN_LIMIT.toNat ≤
          (UInt64.ofNat (expectedChurnLimit m a)).toNat := hle
      have h1 : min (configAt m a.config).MAX_PER_EPOCH_ACTIVATION_CHURN_LIMIT
          (UInt64.ofNat (expectedChurnLimit m a)) =
          (configAt m a.config).MAX_PER_EPOCH_ACTIVATION_CHURN_LIMIT := by
        change (if (configAt m a.config).MAX_PER_EPOCH_ACTIVATION_CHURN_LIMIT ≤
            UInt64.ofNat (expectedChurnLimit m a)
            then (configAt m a.config).MAX_PER_EPOCH_ACTIVATION_CHURN_LIMIT
            else UInt64.ofNat (expectedChurnLimit m a)) = _
        rw [ite_eq_left hle]
      rw [h1, Nat.min_eq_left hle']
    · have hlt' : (UInt64.ofNat (expectedChurnLimit m a)).toNat <
          (configAt m a.config).MAX_PER_EPOCH_ACTIVATION_CHURN_LIMIT.toNat := by
        have : ¬ (configAt m a.config).MAX_PER_EPOCH_ACTIVATION_CHURN_LIMIT.toNat ≤
            (UInt64.ofNat (expectedChurnLimit m a)).toNat := hle
        omega
      have h1 : min (configAt m a.config).MAX_PER_EPOCH_ACTIVATION_CHURN_LIMIT
          (UInt64.ofNat (expectedChurnLimit m a)) =
          UInt64.ofNat (expectedChurnLimit m a) := by
        change (if (configAt m a.config).MAX_PER_EPOCH_ACTIVATION_CHURN_LIMIT ≤
            UInt64.ofNat (expectedChurnLimit m a)
            then (configAt m a.config).MAX_PER_EPOCH_ACTIVATION_CHURN_LIMIT
            else UInt64.ofNat (expectedChurnLimit m a)) = _
        rw [ite_eq_right hle]
      rw [h1, Nat.min_eq_right (Nat.le_of_lt hlt')]
  rw [hmin, hcap_toNat, hch_toNat, UInt64.toNat_ofNat_of_lt' hexp_lt]
  rfl

/-- Declared readable footprint: the `state` fixed prefix, `state.validators` array,
and `config`. -/
def readable (m : Memory) (a : Args) (p : Address) : Prop :=
  GetValidatorChurnLimit.readable m (toChurnArgs a) p

/-- Declared writable footprint: the 8-byte `out` buffer. -/
def writable (_m : Memory) (a : Args) (p : Address) : Prop :=
  Within a.out 8 p

/-- Reference behaviour: always returns `LANTERN_OK` (`0`) and writes the validator
activation churn limit matching `EthLib.Consensus.Accessors.getValidatorActivationChurnLimit`
as an 8-byte little-endian `u64` to `out`. -/
def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  status = Status.OK ∧
  ∃ outVal,
    EthLib.Consensus.getValidatorActivationChurnLimit (configAt m a.config)
      (GetValidatorChurnLimit.stateAt a.preset m a.state) = .ok outVal ∧
    HoldsU64 m' a.out outVal.toNat

theorem result_iff {m : Memory} {a : Args} {status : Nat} {m' : Memory} (hent : entry m a) :
    result m a status m' ↔
      status = Status.OK ∧ HoldsU64 m' a.out (expectedActivationChurnLimit m a) := by
  unfold result
  rw [getValidatorActivationChurnLimit_stateAt_eq m a hent]
  constructor
  · rintro ⟨hs, outVal, hok, hhold⟩
    cases hok
    have hto : (UInt64.ofNat (expectedActivationChurnLimit m a)).toNat =
        expectedActivationChurnLimit m a :=
      UInt64.toNat_ofNat_of_lt' (expectedActivationChurnLimit_lt m a)
    exact ⟨hs, hto ▸ hhold⟩
  · rintro ⟨hs, hhold⟩
    have hto : (UInt64.ofNat (expectedActivationChurnLimit m a)).toNat =
        expectedActivationChurnLimit m a :=
      UInt64.toNat_ofNat_of_lt' (expectedActivationChurnLimit_lt m a)
    exact ⟨hs, _, rfl, hto.symm ▸ hhold⟩

/-- Function contract for `lantern_get_validator_activation_churn_limit` (`ARCHITECTURE.md` section 8). -/
def spec : Spec Args where
  name := "lantern_get_validator_activation_churn_limit"
  entry := entry
  readable := readable
  writable := writable
  state _ _ _ := False
  resourceFootprint _ _ _ := False
  result := result
  sufficient _ _ := True
  secret _ _ _ := False
  callees := ["lantern_get_validator_churn_limit"]
  effects _ _ _ effs := effs = []
  stackBound
    | .x86_64, _, _ => 56
    | .arm64, _, _ => 48
    | .riscv64, _, _ => 48

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro m a s m' _ _ h
  rw [h.1]
  decide

/-! ### Memory-Agreement Congruence Helpers for Callee Composition -/

namespace Congruence

private theorem u64At_eq_of_agree {m₁ m₂ : Memory} {a : Nat}
    (h : ∀ j < 8, m₁ (addr (a + j)) = m₂ (addr (a + j))) :
    u64At m₁ a = u64At m₂ a := by
  have h0 := h 0 (by omega); have h1 := h 1 (by omega)
  have h2 := h 2 (by omega); have h3 := h 3 (by omega)
  have h4 := h 4 (by omega); have h5 := h 5 (by omega)
  have h6 := h 6 (by omega); have h7 := h 7 (by omega)
  simp only [u64At, readLE, byteAt, addr, Nat.add_zero] at h0 h1 h2 h3 h4 h5 h6 h7 ⊢
  simp only [Nat.add_assoc]
  rw [h0, h1, h2, h3, h4, h5, h6, h7]

private theorem within_add_lt {base len off j : Nat} (hfit : Fits base len)
    (hoff : off + 8 ≤ len) (hj : j < 8) :
    Within base len (addr (base + off + j)) := by
  unfold Fits at hfit
  unfold Within
  have hlt : base + off + j < 2 ^ 64 := by omega
  rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  omega

theorem expectedChurnLimit_eq_of_agree {m₁ m₂ : Memory} {a : Args} {out₁ out₂ : Nat}
    (hfit_st : Fits a.state (GetValidatorChurnLimit.beaconStateMinBytes a.preset))
    (hfit_part : Fits (a.state + GetValidatorChurnLimit.validatorsPartOffset m₁ (toChurnArgs a))
      (GetValidatorChurnLimit.validatorMemBytes * GetValidatorChurnLimit.validatorsCount m₁ (toChurnArgs a)))
    (hfit_cfg : Fits a.config GetValidatorChurnLimit.configSize)
    (hagree : ∀ p, readable m₁ a p → m₁ p = m₂ p) :
    GetValidatorChurnLimit.expectedChurnLimit m₁ (toChurnArgs a out₁) =
      GetValidatorChurnLimit.expectedChurnLimit m₂ (toChurnArgs a out₂) := by
  have hslot_fits : GetValidatorChurnLimit.beaconStateSlotOffset + 8 ≤
      GetValidatorChurnLimit.beaconStateMinBytes a.preset := by cases a.preset <;> decide
  have hoff_fits : GetValidatorChurnLimit.validatorsOffset a.preset + 8 ≤
      GetValidatorChurnLimit.beaconStateMinBytes a.preset := by cases a.preset <;> decide
  have hcnt_fits : GetValidatorChurnLimit.validatorsCountOffset a.preset + 8 ≤
      GetValidatorChurnLimit.beaconStateMinBytes a.preset := by cases a.preset <;> decide
  have hslot_eq : GetValidatorChurnLimit.stateSlotAt m₁ a.state =
      GetValidatorChurnLimit.stateSlotAt m₂ a.state :=
    u64At_eq_of_agree fun j hj => hagree _ (Or.inl (within_add_lt hfit_st hslot_fits hj))
  have hcur_eq : GetValidatorChurnLimit.currentEpochAt a.preset m₁ a.state =
      GetValidatorChurnLimit.currentEpochAt a.preset m₂ a.state := by
    unfold GetValidatorChurnLimit.currentEpochAt; rw [hslot_eq]
  have hpo_eq : GetValidatorChurnLimit.validatorsPartOffsetAt a.preset m₁ a.state =
      GetValidatorChurnLimit.validatorsPartOffsetAt a.preset m₂ a.state :=
    u64At_eq_of_agree fun j hj => hagree _ (Or.inl (within_add_lt hfit_st hoff_fits hj))
  have hvc_eq : GetValidatorChurnLimit.validatorsCountAt a.preset m₁ a.state =
      GetValidatorChurnLimit.validatorsCountAt a.preset m₂ a.state :=
    u64At_eq_of_agree fun j hj => hagree _ (Or.inl (within_add_lt hfit_st hcnt_fits hj))
  have hact_rem : ∀ rem idx acc,
      idx + rem ≤ GetValidatorChurnLimit.validatorsCount m₁ (toChurnArgs a) →
      GetValidatorChurnLimit.activeCountRem a.preset m₁ a.state idx rem acc =
        GetValidatorChurnLimit.activeCountRem a.preset m₂ a.state idx rem acc := by
    intro rem
    induction rem with
    | zero => intro idx acc _; rfl
    | succ rem ih =>
      intro idx acc hle
      have hidx : idx < GetValidatorChurnLimit.validatorsCount m₁ (toChurnArgs a) := by omega
      have h128 : GetValidatorChurnLimit.validatorMemBytes = 128 := rfl
      have hmul : GetValidatorChurnLimit.validatorMemBytes * idx + 128 ≤
          GetValidatorChurnLimit.validatorMemBytes * GetValidatorChurnLimit.validatorsCount m₁ (toChurnArgs a) := by
        calc GetValidatorChurnLimit.validatorMemBytes * idx + 128
            = GetValidatorChurnLimit.validatorMemBytes * (idx + 1) := by rw [h128, Nat.mul_add, Nat.mul_one]
          _ ≤ GetValidatorChurnLimit.validatorMemBytes * GetValidatorChurnLimit.validatorsCount m₁ (toChurnArgs a) :=
              Nat.mul_le_mul_left _ hidx
      have hva : GetValidatorChurnLimit.validatorAddrAt a.preset m₁ a.state idx =
          GetValidatorChurnLimit.validatorAddrAt a.preset m₂ a.state idx := by
        unfold GetValidatorChurnLimit.validatorAddrAt; rw [hpo_eq]
      have hae_eq : GetValidatorChurnLimit.validatorActivationEpochAt a.preset m₁ a.state idx =
          GetValidatorChurnLimit.validatorActivationEpochAt a.preset m₂ a.state idx := by
        unfold GetValidatorChurnLimit.validatorActivationEpochAt
        rw [← hva]
        apply u64At_eq_of_agree
        intro j hj
        apply hagree
        right; left
        have hfit_p : a.state + GetValidatorChurnLimit.validatorsPartOffsetAt a.preset m₁ a.state +
            GetValidatorChurnLimit.validatorMemBytes * GetValidatorChurnLimit.validatorsCount m₁ (toChurnArgs a) ≤ 2 ^ 64 := hfit_part
        have hlt : GetValidatorChurnLimit.validatorAddrAt a.preset m₁ a.state idx +
            GetValidatorChurnLimit.validatorActivationEpochOffset + j < 2 ^ 64 := by
          unfold GetValidatorChurnLimit.validatorAddrAt GetValidatorChurnLimit.validatorActivationEpochOffset
          omega
        change a.state + GetValidatorChurnLimit.validatorsPartOffsetAt a.preset m₁ a.state ≤
            (addr (GetValidatorChurnLimit.validatorAddrAt a.preset m₁ a.state idx +
              GetValidatorChurnLimit.validatorActivationEpochOffset + j)).toNat ∧
          (addr (GetValidatorChurnLimit.validatorAddrAt a.preset m₁ a.state idx +
              GetValidatorChurnLimit.validatorActivationEpochOffset + j)).toNat <
            a.state + GetValidatorChurnLimit.validatorsPartOffsetAt a.preset m₁ a.state +
              GetValidatorChurnLimit.validatorMemBytes * GetValidatorChurnLimit.validatorsCount m₁ (toChurnArgs a)
        rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
        unfold GetValidatorChurnLimit.validatorAddrAt GetValidatorChurnLimit.validatorActivationEpochOffset
        omega
      have hee_eq : GetValidatorChurnLimit.validatorExitEpochAt a.preset m₁ a.state idx =
          GetValidatorChurnLimit.validatorExitEpochAt a.preset m₂ a.state idx := by
        unfold GetValidatorChurnLimit.validatorExitEpochAt
        rw [← hva]
        apply u64At_eq_of_agree
        intro j hj
        apply hagree
        right; left
        have hfit_p : a.state + GetValidatorChurnLimit.validatorsPartOffsetAt a.preset m₁ a.state +
            GetValidatorChurnLimit.validatorMemBytes * GetValidatorChurnLimit.validatorsCount m₁ (toChurnArgs a) ≤ 2 ^ 64 := hfit_part
        have hlt : GetValidatorChurnLimit.validatorAddrAt a.preset m₁ a.state idx +
            GetValidatorChurnLimit.validatorExitEpochOffset + j < 2 ^ 64 := by
          unfold GetValidatorChurnLimit.validatorAddrAt GetValidatorChurnLimit.validatorExitEpochOffset
          omega
        change a.state + GetValidatorChurnLimit.validatorsPartOffsetAt a.preset m₁ a.state ≤
            (addr (GetValidatorChurnLimit.validatorAddrAt a.preset m₁ a.state idx +
              GetValidatorChurnLimit.validatorExitEpochOffset + j)).toNat ∧
          (addr (GetValidatorChurnLimit.validatorAddrAt a.preset m₁ a.state idx +
              GetValidatorChurnLimit.validatorExitEpochOffset + j)).toNat <
            a.state + GetValidatorChurnLimit.validatorsPartOffsetAt a.preset m₁ a.state +
              GetValidatorChurnLimit.validatorMemBytes * GetValidatorChurnLimit.validatorsCount m₁ (toChurnArgs a)
        rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
        unfold GetValidatorChurnLimit.validatorAddrAt GetValidatorChurnLimit.validatorExitEpochOffset
        omega
      have his : GetValidatorChurnLimit.isActiveAt a.preset m₁ a.state idx =
          GetValidatorChurnLimit.isActiveAt a.preset m₂ a.state idx := by
        unfold GetValidatorChurnLimit.isActiveAt; rw [hcur_eq, hae_eq, hee_eq]
      simp only [GetValidatorChurnLimit.activeCountRem, his]
      exact ih (idx + 1) _ (by omega)
  have hact_eq : GetValidatorChurnLimit.activeCount m₁ (toChurnArgs a out₁) =
      GetValidatorChurnLimit.activeCount m₂ (toChurnArgs a out₂) := by
    unfold GetValidatorChurnLimit.activeCount
    change GetValidatorChurnLimit.activeCountRem a.preset m₁ a.state 0
        (GetValidatorChurnLimit.validatorsCount m₁ (toChurnArgs a)) 0 =
      GetValidatorChurnLimit.activeCountRem a.preset m₂ a.state 0
        (GetValidatorChurnLimit.validatorsCountAt a.preset m₂ a.state) 0
    rw [← hvc_eq]
    exact hact_rem (GetValidatorChurnLimit.validatorsCount m₁ (toChurnArgs a)) 0 0 (Nat.le_of_eq (Nat.zero_add _))
  have hmin_eq : GetValidatorChurnLimit.minPerEpochChurnLimit m₁ (toChurnArgs a out₁) =
      GetValidatorChurnLimit.minPerEpochChurnLimit m₂ (toChurnArgs a out₂) :=
    u64At_eq_of_agree fun j hj => hagree _ (Or.inr (Or.inr (within_add_lt hfit_cfg (by decide) hj)))
  have hq_eq : GetValidatorChurnLimit.churnLimitQuotient m₁ (toChurnArgs a out₁) =
      GetValidatorChurnLimit.churnLimitQuotient m₂ (toChurnArgs a out₂) :=
    u64At_eq_of_agree fun j hj => hagree _ (Or.inr (Or.inr (within_add_lt hfit_cfg (by decide) hj)))
  unfold GetValidatorChurnLimit.expectedChurnLimit
  rw [hmin_eq, hact_eq, hq_eq]

end Congruence

end Lantern.Reference.GetValidatorActivationChurnLimit
