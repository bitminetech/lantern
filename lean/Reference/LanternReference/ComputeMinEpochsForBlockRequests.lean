import EthLib.Consensus.ReqResp.Messages
import EthLib.Base.Proofs.Uint64
import LanternReference.Common

/-!
EthLib-backed reference and ISA-independent `Lantern.Contract.Spec` for
`lantern_compute_min_epochs_for_block_requests` (`docs/reference/networking.md`,
`Role: L1`, `ARCHITECTURE.md` sections 3, 6, 8).

For `phase0..fulu`:
  `MIN_VALIDATOR_WITHDRAWABILITY_DELAY + CHURN_LIMIT_QUOTIENT // 2`
For `gloas` (`EthLib.Base.Fork.glamsterdam`):
  `MIN_VALIDATOR_WITHDRAWABILITY_DELAY +
    ((3 * CHURN_LIMIT_QUOTIENT_GLOAS * CONSOLIDATION_CHURN_LIMIT_QUOTIENT) //
     (2 * CONSOLIDATION_CHURN_LIMIT_QUOTIENT + 3 * CHURN_LIMIT_QUOTIENT_GLOAS)) // 2`

Backed by `EthLib.Consensus.Config.computeMinEpochsForBlockRequests`, returning
`Status.OK` (`0`) and writing the `u64` result to `out` on `.ok`, or returning
`Status.INVALID_OVERFLOW` (`4`) and leaving memory unchanged on `.error`.
-/
namespace Lantern.Reference.ComputeMinEpochsForBlockRequests

open Lantern.Reference
open Lantern.Contract
open Lantern.Models

/-- `Config` field byte offsets and total size (`include/lantern.inc`). -/
def CONFIG_MIN_VALIDATOR_WITHDRAWABILITY_DELAY : Nat := 128
def CONFIG_CHURN_LIMIT_QUOTIENT : Nat := 160
def CONFIG_CHURN_LIMIT_QUOTIENT_GLOAS : Nat := 1368
def CONFIG_CONSOLIDATION_CHURN_LIMIT_QUOTIENT : Nat := 1376
def CONFIG_SIZE : Nat := 1928

/-- ABI and fork arguments for `lantern_compute_min_epochs_for_block_requests(config, out)`. -/
structure Args where
  fork : Fork
  config : Nat
  out : Nat
  deriving DecidableEq, Repr

/-- Pointer arguments in core ABI order (`config`, `out`). -/
def argsList (a : Args) : List Nat := [a.config, a.out]

private theorem readLE_lt (m : Memory) (a : Nat) : ∀ w, readLE m a w < 256 ^ w
  | 0 => by simp [readLE]
  | w + 1 => by
    have ih := readLE_lt m (a + 1) w
    have hb : (byteAt m a).toNat < 256 := (byteAt m a).toBitVec.isLt
    simp only [readLE, Nat.pow_succ]
    omega

theorem u64At_lt (m : Memory) (a : Nat) : u64At m a < 2 ^ 64 := by
  have h := readLE_lt m a 8
  have e : (256 : Nat) ^ 8 = 2 ^ 64 := by decide
  rwa [e] at h

/-- `MIN_VALIDATOR_WITHDRAWABILITY_DELAY` read from `config` at offset `128`. -/
def delayAt (m : Memory) (a : Args) : Nat :=
  u64At m (a.config + CONFIG_MIN_VALIDATOR_WITHDRAWABILITY_DELAY)

/-- `CHURN_LIMIT_QUOTIENT` read from `config` at offset `160`. -/
def churnAt (m : Memory) (a : Args) : Nat :=
  u64At m (a.config + CONFIG_CHURN_LIMIT_QUOTIENT)

/-- `CHURN_LIMIT_QUOTIENT_GLOAS` read from `config` at offset `1368`. -/
def churnGloasAt (m : Memory) (a : Args) : Nat :=
  u64At m (a.config + CONFIG_CHURN_LIMIT_QUOTIENT_GLOAS)

/-- `CONSOLIDATION_CHURN_LIMIT_QUOTIENT` read from `config` at offset `1376`. -/
def consolidationChurnAt (m : Memory) (a : Args) : Nat :=
  u64At m (a.config + CONFIG_CONSOLIDATION_CHURN_LIMIT_QUOTIENT)

/-- Construct an `EthLib.Consensus.Config` carrying the memory fields read by this function. -/
def configAt (m : Memory) (a : Nat) : EthLib.Consensus.Config :=
  { EthLib.Consensus.Config.mainnet with
    MIN_VALIDATOR_WITHDRAWABILITY_DELAY :=
      UInt64.ofNat (u64At m (a + CONFIG_MIN_VALIDATOR_WITHDRAWABILITY_DELAY))
    CHURN_LIMIT_QUOTIENT :=
      UInt64.ofNat (u64At m (a + CONFIG_CHURN_LIMIT_QUOTIENT))
    CHURN_LIMIT_QUOTIENT_GLOAS :=
      UInt64.ofNat (u64At m (a + CONFIG_CHURN_LIMIT_QUOTIENT_GLOAS))
    CONSOLIDATION_CHURN_LIMIT_QUOTIENT :=
      UInt64.ofNat (u64At m (a + CONFIG_CONSOLIDATION_CHURN_LIMIT_QUOTIENT)) }

/-- EthLib reference result. -/
def ref (m : Memory) (a : Args) : Except EthLib.Base.ArithError EthLib.Consensus.Epoch :=
  (configAt m a.config).computeMinEpochsForBlockRequests (forkToEthLib a.fork)

/-- Mathematical pre-Gloas reference (`phase0..fulu`) returning `none` on `u64` overflow. -/
def preGloasSpec (D churn : Nat) : Option Nat :=
  if D + churn / 2 < 2 ^ 64 then some (D + churn / 2) else none

/-- Mathematical Gloas reference returning `none` on `u64` overflow or zero denominator. -/
def gloasSpec (D E C : Nat) : Option Nat :=
  if 3 * E < 2 ^ 64 then
    if (3 * E) * C < 2 ^ 64 then
      if 2 * C < 2 ^ 64 then
        if 2 * C + 3 * E < 2 ^ 64 then
          if 2 * C + 3 * E = 0 then none
          else
            let q := ((3 * E) * C) / (2 * C + 3 * E)
            if D + q / 2 < 2 ^ 64 then some (D + q / 2) else none
        else none
      else none
    else none
  else none

/-- Fork-dispatched mathematical reference value (`some v` for `OK`, `none` for `INVALID_OVERFLOW`). -/
def specVal (m : Memory) (a : Args) : Option Nat :=
  if a.fork = .gloas then
    gloasSpec (delayAt m a) (churnGloasAt m a) (consolidationChurnAt m a)
  else
    preGloasSpec (delayAt m a) (churnAt m a)

/-- Collapse `Except ArithError Epoch` into `Option Nat` matching status mapping. -/
def toOption : Except EthLib.Base.ArithError EthLib.Consensus.Epoch → Option Nat
  | .ok ep => some ep.toNat
  | .error _ => none

private theorem glamsterdam_le_iff (fk : Fork) :
    (EthLib.Base.Fork.glamsterdam ≤ forkToEthLib fk) ↔ fk = .gloas := by
  cases fk <;> decide

private theorem toNat_ofNat_u64 (m : Memory) (off : Nat) :
    (UInt64.ofNat (u64At m off)).toNat = u64At m off :=
  UInt64.toNat_ofNat_of_lt' (u64At_lt m off)

private theorem u64_div2_toNat (x : UInt64) : (x / 2).toNat = x.toNat / 2 := by
  rw [UInt64.toNat_div]; rfl

theorem toOption_ref_eq_specVal (m : Memory) (a : Args) :
    toOption (ref m a) = specVal m a := by
  unfold toOption ref EthLib.Consensus.Config.computeMinEpochsForBlockRequests specVal
  by_cases hgl : a.fork = .gloas
  · have hle : EthLib.Base.Fork.glamsterdam ≤ forkToEthLib .gloas := by decide
    simp only [hgl, ↓reduceIte, hle]
    unfold gloasSpec
    have hD : (configAt m a.config).MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat = delayAt m a :=
      toNat_ofNat_u64 m _
    have hE : (configAt m a.config).CHURN_LIMIT_QUOTIENT_GLOAS.toNat = churnGloasAt m a :=
      toNat_ofNat_u64 m _
    have hC : (configAt m a.config).CONSOLIDATION_CHURN_LIMIT_QUOTIENT.toNat = consolidationChurnAt m a :=
      toNat_ofNat_u64 m _
    have h3 : (3 : UInt64).toNat = 3 := rfl
    have h2 : (2 : UInt64).toNat = 2 := rfl
    unfold EthLib.Base.Uint64.mulChecked EthLib.Base.Uint64.addChecked EthLib.Base.Uint64.divChecked
    by_cases h1 : 3 * churnGloasAt m a < 2 ^ 64
    · have h1u : (3 : UInt64).toNat * (configAt m a.config).CHURN_LIMIT_QUOTIENT_GLOAS.toNat < 2 ^ 64 := by
        rw [h3, hE]; exact h1
      have h1_val : ((3 : UInt64) * (configAt m a.config).CHURN_LIMIT_QUOTIENT_GLOAS).toNat =
          3 * churnGloasAt m a := by
        rw [UInt64.toNat_mul, h3, hE, Nat.mod_eq_of_lt h1]
      simp only [h1, ↓reduceIte, h1u, bind, Except.bind]
      by_cases h2c : (3 * churnGloasAt m a) * consolidationChurnAt m a < 2 ^ 64
      · have h2u : ((3 : UInt64) * (configAt m a.config).CHURN_LIMIT_QUOTIENT_GLOAS).toNat *
            (configAt m a.config).CONSOLIDATION_CHURN_LIMIT_QUOTIENT.toNat < 2 ^ 64 := by
          rw [h1_val, hC]; exact h2c
        have h2_val : (((3 : UInt64) * (configAt m a.config).CHURN_LIMIT_QUOTIENT_GLOAS) *
            (configAt m a.config).CONSOLIDATION_CHURN_LIMIT_QUOTIENT).toNat =
            (3 * churnGloasAt m a) * consolidationChurnAt m a := by
          rw [UInt64.toNat_mul, h1_val, hC, Nat.mod_eq_of_lt h2c]
        simp only [h2c, ↓reduceIte, h2u]
        by_cases h3c : 2 * consolidationChurnAt m a < 2 ^ 64
        · have h3u : (2 : UInt64).toNat * (configAt m a.config).CONSOLIDATION_CHURN_LIMIT_QUOTIENT.toNat < 2 ^ 64 := by
            rw [h2, hC]; exact h3c
          have h3_val : ((2 : UInt64) * (configAt m a.config).CONSOLIDATION_CHURN_LIMIT_QUOTIENT).toNat =
              2 * consolidationChurnAt m a := by
            rw [UInt64.toNat_mul, h2, hC, Nat.mod_eq_of_lt h3c]
          simp only [h3c, ↓reduceIte, h3u]
          by_cases h4c : 2 * consolidationChurnAt m a + 3 * churnGloasAt m a < 2 ^ 64
          · have h4u : ((2 : UInt64) * (configAt m a.config).CONSOLIDATION_CHURN_LIMIT_QUOTIENT).toNat +
                ((3 : UInt64) * (configAt m a.config).CHURN_LIMIT_QUOTIENT_GLOAS).toNat < 2 ^ 64 := by
              rw [h3_val, h1_val]; exact h4c
            have h4_val : (((2 : UInt64) * (configAt m a.config).CONSOLIDATION_CHURN_LIMIT_QUOTIENT) +
                ((3 : UInt64) * (configAt m a.config).CHURN_LIMIT_QUOTIENT_GLOAS)).toNat =
                2 * consolidationChurnAt m a + 3 * churnGloasAt m a := by
              rw [UInt64.toNat_add, h3_val, h1_val, Nat.mod_eq_of_lt h4c]
            simp only [h4c, ↓reduceIte, h4u]
            by_cases h5c : 2 * consolidationChurnAt m a + 3 * churnGloasAt m a = 0
            · have h5u : ((2 : UInt64) * (configAt m a.config).CONSOLIDATION_CHURN_LIMIT_QUOTIENT) +
                  ((3 : UInt64) * (configAt m a.config).CHURN_LIMIT_QUOTIENT_GLOAS) = 0 := by
                apply UInt64.toNat_inj.mp
                rw [h4_val, h5c]; rfl
              simp only [h5c, ↓reduceIte, h5u]
            · have h5u : ((2 : UInt64) * (configAt m a.config).CONSOLIDATION_CHURN_LIMIT_QUOTIENT) +
                  ((3 : UInt64) * (configAt m a.config).CHURN_LIMIT_QUOTIENT_GLOAS) ≠ 0 := by
                intro heq
                apply h5c
                rw [← h4_val, heq]; rfl
              have hq_val : ((((3 : UInt64) * (configAt m a.config).CHURN_LIMIT_QUOTIENT_GLOAS) *
                    (configAt m a.config).CONSOLIDATION_CHURN_LIMIT_QUOTIENT) /
                    (((2 : UInt64) * (configAt m a.config).CONSOLIDATION_CHURN_LIMIT_QUOTIENT) +
                    ((3 : UInt64) * (configAt m a.config).CHURN_LIMIT_QUOTIENT_GLOAS))).toNat =
                  ((3 * churnGloasAt m a) * consolidationChurnAt m a) /
                    (2 * consolidationChurnAt m a + 3 * churnGloasAt m a) := by
                rw [UInt64.toNat_div, h2_val, h4_val]
              have hq2_val : (((((3 : UInt64) * (configAt m a.config).CHURN_LIMIT_QUOTIENT_GLOAS) *
                    (configAt m a.config).CONSOLIDATION_CHURN_LIMIT_QUOTIENT) /
                    (((2 : UInt64) * (configAt m a.config).CONSOLIDATION_CHURN_LIMIT_QUOTIENT) +
                    ((3 : UInt64) * (configAt m a.config).CHURN_LIMIT_QUOTIENT_GLOAS))) / 2).toNat =
                  (((3 * churnGloasAt m a) * consolidationChurnAt m a) /
                    (2 * consolidationChurnAt m a + 3 * churnGloasAt m a)) / 2 := by
                rw [u64_div2_toNat, hq_val]
              simp only [h5c, ↓reduceIte, h5u]
              by_cases h6c : delayAt m a +
                  ((((3 * churnGloasAt m a) * consolidationChurnAt m a) /
                    (2 * consolidationChurnAt m a + 3 * churnGloasAt m a)) / 2) < 2 ^ 64
              · have h6u : (configAt m a.config).MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat +
                    (((((3 : UInt64) * (configAt m a.config).CHURN_LIMIT_QUOTIENT_GLOAS) *
                      (configAt m a.config).CONSOLIDATION_CHURN_LIMIT_QUOTIENT) /
                      (((2 : UInt64) * (configAt m a.config).CONSOLIDATION_CHURN_LIMIT_QUOTIENT) +
                      ((3 : UInt64) * (configAt m a.config).CHURN_LIMIT_QUOTIENT_GLOAS))) / 2).toNat < 2 ^ 64 := by
                  rw [hD, hq2_val]; exact h6c
                simp only [h6c, ↓reduceIte, h6u]
                rw [Option.some.injEq, UInt64.toNat_add, hD, hq2_val, Nat.mod_eq_of_lt h6c]
              · have h6u : ¬((configAt m a.config).MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat +
                    (((((3 : UInt64) * (configAt m a.config).CHURN_LIMIT_QUOTIENT_GLOAS) *
                      (configAt m a.config).CONSOLIDATION_CHURN_LIMIT_QUOTIENT) /
                      (((2 : UInt64) * (configAt m a.config).CONSOLIDATION_CHURN_LIMIT_QUOTIENT) +
                      ((3 : UInt64) * (configAt m a.config).CHURN_LIMIT_QUOTIENT_GLOAS))) / 2).toNat < 2 ^ 64) := by
                  rw [hD, hq2_val]; exact h6c
                simp only [h6c, ↓reduceIte, h6u]
          · have h4u : ¬(((2 : UInt64) * (configAt m a.config).CONSOLIDATION_CHURN_LIMIT_QUOTIENT).toNat +
                ((3 : UInt64) * (configAt m a.config).CHURN_LIMIT_QUOTIENT_GLOAS).toNat < 2 ^ 64) := by
              rw [h3_val, h1_val]; exact h4c
            simp only [h4c, ↓reduceIte, h4u]
        · have h3u : ¬((2 : UInt64).toNat * (configAt m a.config).CONSOLIDATION_CHURN_LIMIT_QUOTIENT.toNat < 2 ^ 64) := by
            rw [h2, hC]; exact h3c
          simp only [h3c, ↓reduceIte, h3u]
      · have h2u : ¬(((3 : UInt64) * (configAt m a.config).CHURN_LIMIT_QUOTIENT_GLOAS).toNat *
            (configAt m a.config).CONSOLIDATION_CHURN_LIMIT_QUOTIENT.toNat < 2 ^ 64) := by
          rw [h1_val, hC]; exact h2c
        simp only [h2c, ↓reduceIte, h2u]
    · have h1u : ¬((3 : UInt64).toNat * (configAt m a.config).CHURN_LIMIT_QUOTIENT_GLOAS.toNat < 2 ^ 64) := by
        rw [h3, hE]; exact h1
      simp only [h1, ↓reduceIte, h1u, bind, Except.bind]
  · have hle : ¬(EthLib.Base.Fork.glamsterdam ≤ forkToEthLib a.fork) := by
      rw [glamsterdam_le_iff]; exact hgl
    simp only [hgl, ↓reduceIte, hle]
    unfold preGloasSpec EthLib.Base.Uint64.addChecked
    have hD : (configAt m a.config).MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat = delayAt m a :=
      toNat_ofNat_u64 m _
    have hQ : (configAt m a.config).CHURN_LIMIT_QUOTIENT.toNat = churnAt m a :=
      toNat_ofNat_u64 m _
    have hQ2 : ((configAt m a.config).CHURN_LIMIT_QUOTIENT / 2).toNat = churnAt m a / 2 := by
      rw [u64_div2_toNat, hQ]
    by_cases hsum : delayAt m a + churnAt m a / 2 < 2 ^ 64
    · have hsu : (configAt m a.config).MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat +
          ((configAt m a.config).CHURN_LIMIT_QUOTIENT / 2).toNat < 2 ^ 64 := by
        rw [hD, hQ2]; exact hsum
      simp only [hsum, ↓reduceIte, hsu, Option.some.injEq]
      rw [UInt64.toNat_add, hD, hQ2, Nat.mod_eq_of_lt hsum]
    · have hsu : ¬((configAt m a.config).MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat +
          ((configAt m a.config).CHURN_LIMIT_QUOTIENT / 2).toNat < 2 ^ 64) := by
        rw [hD, hQ2]; exact hsum
      simp only [hsum, ↓reduceIte, hsu]

theorem specVal_lt {m : Memory} {a : Args} {v : Nat} (hv : specVal m a = some v) : v < 2 ^ 64 := by
  unfold specVal at hv
  by_cases hgl : a.fork = .gloas
  · simp only [hgl, ↓reduceIte, gloasSpec] at hv
    split at hv
    · split at hv
      · split at hv
        · split at hv
          · split at hv
            · cases hv
            · split at hv
              · simp only [Option.some.injEq] at hv; subst hv; assumption
              · cases hv
          · cases hv
        · cases hv
      · cases hv
    · cases hv
  · simp only [hgl, ↓reduceIte, preGloasSpec] at hv
    split at hv
    · simp only [Option.some.injEq] at hv; subst hv; assumption
    · cases hv

private theorem ref_ne_underflow (m : Memory) (a : Args) (u1 u2 : UInt64) :
    ref m a ≠ .error (.underflow u1 u2) := by
  have h0 := toOption_ref_eq_specVal m a
  intro h
  -- Prove directly via EthLib.Base.Uint64 definitions
  have hmul : ∀ x y : UInt64, ∀ k : UInt64 → Except EthLib.Base.ArithError EthLib.Consensus.Epoch,
      (∀ z, k z ≠ .error (.underflow u1 u2)) →
      (EthLib.Base.Uint64.mulChecked x y >>= k) ≠ .error (.underflow u1 u2) := by
    intro x y k hk
    unfold EthLib.Base.Uint64.mulChecked
    by_cases hc : x.toNat * y.toNat < 2 ^ 64
    · simp only [hc, ↓reduceIte, bind, Except.bind]; exact hk _
    · simp only [hc, ↓reduceIte, bind, Except.bind]; intro hc2; cases hc2
  have hadd : ∀ x y : UInt64, ∀ k : UInt64 → Except EthLib.Base.ArithError EthLib.Consensus.Epoch,
      (∀ z, k z ≠ .error (.underflow u1 u2)) →
      (EthLib.Base.Uint64.addChecked x y >>= k) ≠ .error (.underflow u1 u2) := by
    intro x y k hk
    unfold EthLib.Base.Uint64.addChecked
    by_cases hc : x.toNat + y.toNat < 2 ^ 64
    · simp only [hc, ↓reduceIte, bind, Except.bind]; exact hk _
    · simp only [hc, ↓reduceIte, bind, Except.bind]; intro hc2; cases hc2
  have hdiv : ∀ x y : UInt64, ∀ k : UInt64 → Except EthLib.Base.ArithError EthLib.Consensus.Epoch,
      (∀ z, k z ≠ .error (.underflow u1 u2)) →
      (EthLib.Base.Uint64.divChecked x y >>= k) ≠ .error (.underflow u1 u2) := by
    intro x y k hk
    unfold EthLib.Base.Uint64.divChecked
    by_cases hc : y = 0
    · simp only [hc, ↓reduceIte, bind, Except.bind]; intro hc2; cases hc2
    · simp only [hc, ↓reduceIte, bind, Except.bind]; exact hk _
  have hadd0 : ∀ x y : UInt64,
      EthLib.Base.Uint64.addChecked x y ≠ .error (.underflow u1 u2) := by
    intro x y
    unfold EthLib.Base.Uint64.addChecked
    by_cases hc : x.toNat + y.toNat < 2 ^ 64
    · simp only [hc, ↓reduceIte]; intro hc2; cases hc2
    · simp only [hc, ↓reduceIte]; intro hc2; cases hc2
  unfold ref EthLib.Consensus.Config.computeMinEpochsForBlockRequests at h
  by_cases hf : EthLib.Base.Fork.glamsterdam ≤ forkToEthLib a.fork
  · simp only [hf, ↓reduceIte] at h
    exact (hmul _ _ _ fun _ => hmul _ _ _ fun _ => hmul _ _ _ fun _ =>
      hadd _ _ _ fun _ => hdiv _ _ _ fun _ => hadd0 _ _) h
  · simp only [hf, ↓reduceIte] at h
    exact hadd0 _ _ h

/-- Caller must:
- `config` points to an 8-byte aligned, non-wrapping `CONFIG_SIZE` (`1928`)-byte `Config` buffer.
- `out` points to an 8-byte aligned, non-wrapping 8-byte `u64` output buffer.
- `config` and `out` are byte-disjoint. -/
def entry (_m : Memory) (a : Args) : Prop :=
  a.config % 8 = 0 ∧ Fits a.config CONFIG_SIZE ∧
  a.out % 8 = 0 ∧ Fits a.out 8 ∧
  Apart a.config CONFIG_SIZE a.out 8

def readable (_m : Memory) (a : Args) (p : Address) : Prop :=
  Within a.config CONFIG_SIZE p

def writable (_m : Memory) (a : Args) (p : Address) : Prop :=
  Within a.out 8 p

def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  match ref m a with
  | .ok outVal => status = Status.OK ∧ HoldsU64 m' a.out outVal.toNat
  | .error .overflow => status = Status.INVALID_OVERFLOW
  | .error .divisionByZero => status = Status.INVALID_OVERFLOW
  | .error _ => False

theorem result_iff_specVal {m : Memory} {a : Args} {status : Nat} {m' : Memory} :
    result m a status m' ↔
      match specVal m a with
      | some v => status = Status.OK ∧ HoldsU64 m' a.out v
      | none => status = Status.INVALID_OVERFLOW := by
  have h := toOption_ref_eq_specVal m a
  have hne := ref_ne_underflow m a
  unfold result
  rw [← h]
  cases href : ref m a with
  | ok ep => simp [toOption]
  | error err =>
    cases err with
    | overflow => simp [toOption]
    | divisionByZero => simp [toOption]
    | underflow u1 u2 => exact absurd href (hne u1 u2)

/-- Documented stack bound per ISA (`docs/reference/networking.md`). -/
def stackBytes : Isa → Nat
  | .x86_64 => 8
  | .arm64 => 0
  | .riscv64 => 0

/-- ISA-independent contract for `lantern_compute_min_epochs_for_block_requests`. -/
def spec : Spec Args where
  name := "lantern_compute_min_epochs_for_block_requests"
  entry := entry
  readable := readable
  writable := writable
  state _ _ _ := False
  resourceFootprint _ _ _ := False
  result := result
  sufficient _ _ := True
  secret _ _ _ := False
  callees := []
  effects _ _ _ effs := effs = []
  stackBound isa _ _ := stackBytes isa

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro m a s m' _ _ hres
  dsimp only [spec] at hres
  rw [result_iff_specVal] at hres
  split at hres
  · rw [hres.1]; decide
  · rw [hres]; decide

end Lantern.Reference.ComputeMinEpochsForBlockRequests
