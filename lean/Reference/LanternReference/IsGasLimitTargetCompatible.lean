import EthLib.Consensus.Gossip.Bid
import EthLib.Base.Proofs.GasLimit
import EthLib.Base.Proofs.Uint64
import LanternReference.Common

/-!
EthLib-backed reference and ISA-independent `Lantern.Contract.Spec` for
`lantern_is_gas_limit_target_compatible` (`docs/reference/networking.md`,
`Role: L1`, `gloas` × `mainnet`/`minimal`, `ARCHITECTURE.md` sections 3, 6, 8).

`lantern_is_gas_limit_target_compatible(parent_gas_limit, gas_limit, target_gas_limit) -> (status, flag)`
checks `maxGasLimitAfter parent_gas_limit` for 64-bit overflow and otherwise sets `flag` to
`1` iff `gas_limit == gasLimitToward parent_gas_limit target_gas_limit` (and `0` otherwise).
-/
namespace Lantern.Reference.IsGasLimitTargetCompatible

open Lantern.Reference
open Lantern.Contract
open Lantern.Models

/-- ABI register arguments for
`lantern_is_gas_limit_target_compatible(parent_gas_limit, gas_limit, target_gas_limit)`. -/
structure Args where
  parentGasLimit : UInt64
  gasLimit : UInt64
  targetGasLimit : UInt64
  deriving DecidableEq, Repr

/-- Register-order argument list for `Lantern.Proofs.<ISA>.Contract`. -/
def argsList (a : Args) : List Nat :=
  [a.parentGasLimit.toNat, a.gasLimit.toNat, a.targetGasLimit.toNat]

/-- EthLib reference definition (`EthLib.Consensus.isGasLimitTargetCompatible`). -/
def ref (a : Args) : Except EthLib.Base.ArithError Bool :=
  EthLib.Consensus.isGasLimitTargetCompatible a.parentGasLimit a.gasLimit a.targetGasLimit

def maxStep (p : Nat) : Nat := p / 1024 - 1

def minGasLimit (p : Nat) : Nat := p - maxStep p

def maxGasLimit (p : Nat) : Nat := p + maxStep p

def expectedFlagNat (p g t : Nat) : Bool :=
  if t < minGasLimit p then g == minGasLimit p
  else if maxGasLimit p < t then g == maxGasLimit p
  else g == t

theorem maxStep_le (p : Nat) : maxStep p ≤ p := by
  unfold maxStep
  omega

theorem expectedFlagNat_eq (p g t : Nat) :
    expectedFlagNat p g t = (g == EthLib.Base.gasLimitToward p t) := by
  unfold expectedFlagNat EthLib.Base.gasLimitToward minGasLimit maxGasLimit maxStep
  dsimp only
  split
  · rfl
  · split <;> rfl

private theorem div_1024_toNat (p : UInt64) : (p / 1024).toNat = p.toNat / 1024 := by
  rw [UInt64.toNat_div]
  rfl

private theorem saturatingSub_step_toNat (p : UInt64) :
    (EthLib.Base.Uint64.saturatingSub (p / 1024) 1).toNat = maxStep p.toNat := by
  rw [EthLib.Base.Uint64.toNat_saturatingSub, div_1024_toNat]
  rfl

theorem maxGasLimitAfter_eq_ok {p : UInt64} (hlt : maxGasLimit p.toNat < 2 ^ 64) :
    ∃ u : UInt64, EthLib.Base.maxGasLimitAfter p = .ok u := by
  unfold EthLib.Base.maxGasLimitAfter
  have hsum : p.toNat + (EthLib.Base.Uint64.saturatingSub (p / 1024) 1).toNat < 2 ^ 64 := by
    rw [saturatingSub_step_toNat]
    exact hlt
  exact ⟨p + EthLib.Base.Uint64.saturatingSub (p / 1024) 1,
    EthLib.Base.Uint64.addChecked_of_lt hsum⟩

theorem maxGasLimitAfter_eq_overflow {p : UInt64} (hov : 2 ^ 64 ≤ maxGasLimit p.toNat) :
    EthLib.Base.maxGasLimitAfter p = .error .overflow := by
  unfold EthLib.Base.maxGasLimitAfter EthLib.Base.Uint64.addChecked
  have hge : ¬ (p.toNat + (EthLib.Base.Uint64.saturatingSub (p / 1024) 1).toNat < 2 ^ 64) := by
    rw [saturatingSub_step_toNat]
    unfold maxGasLimit at hov
    omega
  simp [hge]

theorem ref_eq_ok {a : Args} (hlt : maxGasLimit a.parentGasLimit.toNat < 2 ^ 64) :
    ref a = .ok (expectedFlagNat a.parentGasLimit.toNat a.gasLimit.toNat a.targetGasLimit.toNat) := by
  obtain ⟨u, hu⟩ := maxGasLimitAfter_eq_ok hlt
  unfold ref EthLib.Consensus.isGasLimitTargetCompatible
  rw [hu]
  simp [Bind.bind, Except.bind, pure, Except.pure, expectedFlagNat_eq]

theorem ref_eq_overflow {a : Args} (hov : 2 ^ 64 ≤ maxGasLimit a.parentGasLimit.toNat) :
    ref a = .error .overflow := by
  unfold ref EthLib.Consensus.isGasLimitTargetCompatible
  rw [maxGasLimitAfter_eq_overflow hov]
  rfl

/-- Caller must:
- Pass `parent_gas_limit`, `gas_limit`, and `target_gas_limit` in the first three integer ABI
  argument registers (`rdi, rsi, rdx` on x86-64; `x0, x1, x2` on ARM64; `a0, a1, a2` on RISC-V).
- Satisfy the core ISA ABI (`ARCHITECTURE.md` section 6) with an aligned return address and valid
  caller frame. -/
def entry (_ : Memory) (_ : Args) : Prop := True

def readable (_ : Memory) (_ : Args) (_ : Address) : Prop := False

def writable (_ : Memory) (_ : Args) (_ : Address) : Prop := False

def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  (∀ p, m' p = m p) ∧
  match ref a with
  | .ok _ => status = Status.OK
  | .error .overflow => status = Status.INVALID_OVERFLOW
  | .error _ => False

theorem result_ok {m : Memory} {a : Args} {status : Nat} {m' : Memory}
    (hlt : maxGasLimit a.parentGasLimit.toNat < 2 ^ 64) :
    result m a status m' ↔ (∀ p, m' p = m p) ∧ status = Status.OK := by
  unfold result
  rw [ref_eq_ok hlt]

theorem result_overflow {m : Memory} {a : Args} {status : Nat} {m' : Memory}
    (hov : 2 ^ 64 ≤ maxGasLimit a.parentGasLimit.toNat) :
    result m a status m' ↔ (∀ p, m' p = m p) ∧ status = Status.INVALID_OVERFLOW := by
  unfold result
  rw [ref_eq_overflow hov]

/-- Second return register contract for `(status, flag)` when `status = LANTERN_OK`. -/
def okFlagMatches (p g t outReg : BitVec 64) : Prop :=
  ∀ b : Bool, ref ⟨UInt64.ofBitVec p, UInt64.ofBitVec g, UInt64.ofBitVec t⟩ = .ok b →
    outReg = if b then 1#64 else 0#64

theorem okFlagMatches_of_overflow {p g t outReg : BitVec 64}
    (hov : 2 ^ 64 ≤ maxGasLimit p.toNat) :
    okFlagMatches p g t outReg := by
  intro b hb
  have h1 : (UInt64.ofBitVec p).toNat = p.toNat := rfl
  have hov' : 2 ^ 64 ≤ maxGasLimit (⟨UInt64.ofBitVec p, UInt64.ofBitVec g, UInt64.ofBitVec t⟩ : Args).parentGasLimit.toNat := by
    simpa [h1] using hov
  rw [ref_eq_overflow hov'] at hb
  cases hb

theorem okFlagMatches_of_ok {p g t outReg : BitVec 64}
    (hlt : maxGasLimit p.toNat < 2 ^ 64)
    (hout : outReg = if expectedFlagNat p.toNat g.toNat t.toNat then 1#64 else 0#64) :
    okFlagMatches p g t outReg := by
  intro b hb
  have h1 : (UInt64.ofBitVec p).toNat = p.toNat := rfl
  have h2 : (UInt64.ofBitVec g).toNat = g.toNat := rfl
  have h3 : (UInt64.ofBitVec t).toNat = t.toNat := rfl
  have hlt' : maxGasLimit (⟨UInt64.ofBitVec p, UInt64.ofBitVec g, UInt64.ofBitVec t⟩ : Args).parentGasLimit.toNat < 2 ^ 64 := by
    simpa [h1] using hlt
  rw [ref_eq_ok hlt'] at hb
  have hb' := Except.ok.inj hb
  rw [← hb', hout, h1, h2, h3]

/-- Documented stack bound per ISA (`docs/reference/networking.md`). -/
def stackBound : Isa → Memory → Args → Nat
  | .x86_64, _, _ => 8
  | .arm64, _, _ => 0
  | .riscv64, _, _ => 0

/-- ISA-independent contract for `lantern_is_gas_limit_target_compatible`. -/
def spec : Spec Args where
  name := "lantern_is_gas_limit_target_compatible"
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
  stackBound := stackBound

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro m a s m' _ _ hres
  dsimp only [spec] at hres
  by_cases hlt : maxGasLimit a.parentGasLimit.toNat < 2 ^ 64
  · rw [result_ok hlt] at hres
    rw [hres.2]; decide
  · rw [result_overflow (by omega)] at hres
    rw [hres.2]; decide

end Lantern.Reference.IsGasLimitTargetCompatible
