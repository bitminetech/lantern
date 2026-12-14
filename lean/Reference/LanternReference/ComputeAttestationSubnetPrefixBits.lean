import EthLib.Networking.Gossip.Subnet
import LanternReference.Common

/-!
EthLib-backed reference and ISA-independent `Lantern.Contract.Spec` for
`lantern_compute_attestation_subnet_prefix_bits` (`docs/reference/networking.md`,
`Role: L1`).

Computes `ceillog2(ATTESTATION_SUBNET_COUNT) + ATTESTATION_SUBNET_EXTRA_BITS` using
`EthLib.Networking.Gossip.computeAttestationSubnetPrefixBits`, returning
`LANTERN_INVALID_OVERFLOW` (`4`) when the sum does not fit in a `u64`.
-/
namespace Lantern.Reference.ComputeAttestationSubnetPrefixBits

open Lantern.Reference
open Lantern.Contract
open Lantern.Models

/-- `include/lantern.inc` layout constants for `Config` (`CONFIG_SIZE = 1928`). -/
def CONFIG_SIZE : Nat := 1928
def CONFIG_ATTESTATION_SUBNET_EXTRA_BITS : Nat := 368
def CONFIG_ATTESTATION_SUBNET_COUNT : Nat := 1128
def ATTESTATION_SUBNET_COUNT : Nat := 64
def CEILLOG2_ATTESTATION_SUBNET_COUNT : Nat := 6

/-- ABI arguments of `lantern_compute_attestation_subnet_prefix_bits(config, out)`. -/
structure Args where
  config : Nat
  out : Nat
  deriving DecidableEq, Repr

/-- Extract the argument register list in core ABI order. -/
def argsList (a : Args) : List Nat := [a.config, a.out]

theorem readLE_lt (m : Memory) (a : Nat) : ∀ w, readLE m a w < 256 ^ w
  | 0 => by simp [readLE]
  | w + 1 => by
    have h1 := readLE_lt m (a + 1) w
    have h2 : (byteAt m a).toNat < 256 := (m (addr a)).isLt
    simp only [readLE, Nat.pow_succ]
    omega

theorem u64At_lt (m : Memory) (a : Nat) : u64At m a < 2 ^ 64 := by
  have h := readLE_lt m a 8
  have e : (256 : Nat) ^ 8 = 2 ^ 64 := by decide
  rwa [e] at h

/-- Construct `EthLib.Networking.Gossip.SubnetParameters` from `(cnt, extra)` u64 values. -/
def mkSubnetParams (cnt extra : Nat) : EthLib.Networking.Gossip.SubnetParameters where
  EPOCHS_PER_SUBNET_SUBSCRIPTION := 0
  SUBNETS_PER_NODE := 0
  ATTESTATION_SUBNET_COUNT := UInt64.ofNat cnt
  ATTESTATION_SUBNET_EXTRA_BITS := UInt64.ofNat extra

/-- Construct `EthLib.Networking.Gossip.SubnetParameters` from a `Config` buffer at `cfg`. -/
def subnetParams (m : Memory) (cfg : Nat) : EthLib.Networking.Gossip.SubnetParameters :=
  mkSubnetParams (u64At m (cfg + CONFIG_ATTESTATION_SUBNET_COUNT))
    (u64At m (cfg + CONFIG_ATTESTATION_SUBNET_EXTRA_BITS))

private def checkU64 (bits : Nat) : Except EthLib.Base.ArithError Nat :=
  if bits < 2 ^ 64 then .ok bits else .error .overflow

/-- EthLib reference result checked to fit in `u64`. -/
def refVals (cnt extra : Nat) : Except EthLib.Base.ArithError Nat :=
  ((EthLib.Networking.Gossip.computeAttestationSubnetPrefixBits (ε := Empty)
    (mkSubnetParams cnt extra)).mapError (fun _ => EthLib.Base.ArithError.overflow)).bind checkU64

def ref (m : Memory) (cfg : Nat) : Except EthLib.Base.ArithError Nat :=
  refVals (u64At m (cfg + CONFIG_ATTESTATION_SUBNET_COUNT))
    (u64At m (cfg + CONFIG_ATTESTATION_SUBNET_EXTRA_BITS))

private theorem depthFor_64 :
    EthLib.Serialization.Ssz.depthFor 64 = CEILLOG2_ATTESTATION_SUBNET_COUNT := by
  have hpow : 64 ≤ 2 ^ EthLib.Serialization.Ssz.depthFor 64 :=
    EthLib.Serialization.Ssz.le_two_pow_depthFor 64
  have hle : EthLib.Serialization.Ssz.depthFor 64 ≤ 6 :=
    EthLib.Serialization.Ssz.depthFor_le_of_le_two_pow (leafCount := 64) (depth := 6) (by decide)
  by_cases heq : EthLib.Serialization.Ssz.depthFor 64 = 6
  · exact heq
  · exfalso
    have hlt : EthLib.Serialization.Ssz.depthFor 64 ≤ 5 := by
      change EthLib.Serialization.Ssz.depthFor 64 ≠ 6 at heq
      change EthLib.Serialization.Ssz.depthFor 64 ≤ 6 at hle
      omega
    have hpow2 : 2 ^ EthLib.Serialization.Ssz.depthFor 64 ≤ 2 ^ 5 :=
      Nat.pow_le_pow_right (by decide) hlt
    have h64 : 64 ≤ 2 ^ 5 := Nat.le_trans hpow hpow2
    omega

private theorem compute_eq (cnt extra : Nat)
    (hcnt : cnt = ATTESTATION_SUBNET_COUNT) (hextra : extra < 2 ^ 64) :
    EthLib.Networking.Gossip.computeAttestationSubnetPrefixBits (ε := Empty)
      (mkSubnetParams cnt extra) =
      .ok (CEILLOG2_ATTESTATION_SUBNET_COUNT + extra) := by
  unfold EthLib.Networking.Gossip.computeAttestationSubnetPrefixBits mkSubnetParams
  rw [hcnt]
  have hc0 : ¬((UInt64.ofNat ATTESTATION_SUBNET_COUNT : UInt64) = 0) := by decide
  have hcnat : (UInt64.ofNat ATTESTATION_SUBNET_COUNT).toNat = 64 := by decide
  have henat : (UInt64.ofNat extra).toNat = extra := UInt64.toNat_ofNat_of_lt' hextra
  rw [ite_eq_right hc0]
  change Except.ok (EthLib.Serialization.Ssz.depthFor (UInt64.ofNat ATTESTATION_SUBNET_COUNT).toNat +
      (UInt64.ofNat extra).toNat) = _
  rw [hcnat, henat, depthFor_64]

private theorem checkU64_ok {n : Nat} (hlt : n < 2 ^ 64) : checkU64 n = .ok n := by
  unfold checkU64
  rw [ite_eq_left hlt]

private theorem checkU64_overflow {n : Nat} (hge : 2 ^ 64 ≤ n) :
    checkU64 n = .error .overflow := by
  unfold checkU64
  rw [ite_eq_right (Nat.not_lt.mpr hge)]

theorem refVals_eq_ok (cnt extra : Nat)
    (hcnt : cnt = ATTESTATION_SUBNET_COUNT)
    (hlt : extra + CEILLOG2_ATTESTATION_SUBNET_COUNT < 2 ^ 64) :
    refVals cnt extra = .ok (extra + CEILLOG2_ATTESTATION_SUBNET_COUNT) := by
  have hextra : extra < 2 ^ 64 := by omega
  have hlt' : CEILLOG2_ATTESTATION_SUBNET_COUNT + extra < 2 ^ 64 := by omega
  unfold refVals
  rw [compute_eq cnt extra hcnt hextra]
  change checkU64 (CEILLOG2_ATTESTATION_SUBNET_COUNT + extra) = _
  rw [checkU64_ok hlt']
  congr 1
  omega

theorem refVals_eq_overflow (cnt extra : Nat)
    (hcnt : cnt = ATTESTATION_SUBNET_COUNT) (hextra : extra < 2 ^ 64)
    (hge : 2 ^ 64 ≤ extra + CEILLOG2_ATTESTATION_SUBNET_COUNT) :
    refVals cnt extra = .error .overflow := by
  have hge' : 2 ^ 64 ≤ CEILLOG2_ATTESTATION_SUBNET_COUNT + extra := by omega
  unfold refVals
  rw [compute_eq cnt extra hcnt hextra]
  change checkU64 (CEILLOG2_ATTESTATION_SUBNET_COUNT + extra) = _
  rw [checkU64_overflow hge']

theorem ref_eq_ok (m : Memory) (cfg : Nat)
    (hcnt : u64At m (cfg + CONFIG_ATTESTATION_SUBNET_COUNT) = ATTESTATION_SUBNET_COUNT)
    (hlt : u64At m (cfg + CONFIG_ATTESTATION_SUBNET_EXTRA_BITS) + CEILLOG2_ATTESTATION_SUBNET_COUNT < 2 ^ 64) :
    ref m cfg = .ok (u64At m (cfg + CONFIG_ATTESTATION_SUBNET_EXTRA_BITS) + CEILLOG2_ATTESTATION_SUBNET_COUNT) :=
  refVals_eq_ok _ _ hcnt hlt

theorem ref_eq_overflow (m : Memory) (cfg : Nat)
    (hcnt : u64At m (cfg + CONFIG_ATTESTATION_SUBNET_COUNT) = ATTESTATION_SUBNET_COUNT)
    (hge : 2 ^ 64 ≤ u64At m (cfg + CONFIG_ATTESTATION_SUBNET_EXTRA_BITS) + CEILLOG2_ATTESTATION_SUBNET_COUNT) :
    ref m cfg = .error .overflow :=
  refVals_eq_overflow _ _ hcnt (u64At_lt m (cfg + CONFIG_ATTESTATION_SUBNET_EXTRA_BITS)) hge

/-- Caller must:
- `config` points to an 8-byte aligned, non-wrapping `Config` buffer of `CONFIG_SIZE` (`1928`) bytes,
  with `u64At m (config + 1128) = ATTESTATION_SUBNET_COUNT` (`64`).
- `out` points to an 8-byte aligned, non-wrapping `u64` output buffer, byte-disjoint from `config`. -/
def entry (m : Memory) (a : Args) : Prop :=
  a.config % 8 = 0 ∧ Fits a.config CONFIG_SIZE ∧
  u64At m (a.config + CONFIG_ATTESTATION_SUBNET_COUNT) = ATTESTATION_SUBNET_COUNT ∧
  a.out % 8 = 0 ∧ Fits a.out 8 ∧
  Apart a.config CONFIG_SIZE a.out 8

def readable (_ : Memory) (a : Args) (p : Address) : Prop :=
  Within a.config CONFIG_SIZE p

def writable (_ : Memory) (a : Args) (p : Address) : Prop :=
  Within a.out 8 p

def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  match ref m a.config with
  | .ok bits => status = Status.OK ∧ HoldsU64 m' a.out bits
  | .error .overflow => status = Status.INVALID_OVERFLOW
  | .error _ => False

theorem result_no_overflow {m : Memory} {a : Args} {status : Nat} {m' : Memory}
    (hcnt : u64At m (a.config + CONFIG_ATTESTATION_SUBNET_COUNT) = ATTESTATION_SUBNET_COUNT)
    (hlt : u64At m (a.config + CONFIG_ATTESTATION_SUBNET_EXTRA_BITS) + CEILLOG2_ATTESTATION_SUBNET_COUNT < 2 ^ 64) :
    result m a status m' ↔
      status = Status.OK ∧
      HoldsU64 m' a.out (u64At m (a.config + CONFIG_ATTESTATION_SUBNET_EXTRA_BITS) + CEILLOG2_ATTESTATION_SUBNET_COUNT) := by
  unfold result
  rw [ref_eq_ok m a.config hcnt hlt]

theorem result_overflow {m : Memory} {a : Args} {status : Nat} {m' : Memory}
    (hcnt : u64At m (a.config + CONFIG_ATTESTATION_SUBNET_COUNT) = ATTESTATION_SUBNET_COUNT)
    (hge : 2 ^ 64 ≤ u64At m (a.config + CONFIG_ATTESTATION_SUBNET_EXTRA_BITS) + CEILLOG2_ATTESTATION_SUBNET_COUNT) :
    result m a status m' ↔ status = Status.INVALID_OVERFLOW := by
  unfold result
  rw [ref_eq_overflow m a.config hcnt hge]

/-- Documented stack bound per ISA (`docs/reference/networking.md`). -/
def stackBytes : Isa → Nat
  | .x86_64 => 8
  | .arm64 => 0
  | .riscv64 => 0

/-- ISA-independent contract for `lantern_compute_attestation_subnet_prefix_bits`. -/
def spec : Spec Args where
  name := "lantern_compute_attestation_subnet_prefix_bits"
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

theorem spec_result_eq (m : Memory) (a : Args) (status : Nat) (m' : Memory) :
    spec.result m a status m' = result m a status m' := by
  dsimp only [spec]

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro m a s m' hent _ hres
  dsimp only [spec] at hres
  have hcnt : u64At m (a.config + CONFIG_ATTESTATION_SUBNET_COUNT) = ATTESTATION_SUBNET_COUNT := hent.2.2.1
  by_cases hlt : u64At m (a.config + CONFIG_ATTESTATION_SUBNET_EXTRA_BITS) + CEILLOG2_ATTESTATION_SUBNET_COUNT < 2 ^ 64
  · rw [result_no_overflow hcnt hlt] at hres
    rw [hres.1]; decide
  · rw [result_overflow hcnt (by omega)] at hres
    rw [hres]; decide

end Lantern.Reference.ComputeAttestationSubnetPrefixBits
