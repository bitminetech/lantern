import EthLib.Consensus.Gossip.Topics
import LanternReference.Common

/-!
EthLib-backed reference and ISA-independent `Lantern.Contract.Spec` for
`lantern_compute_subnet_for_data_column_sidecar` (`docs/reference/networking.md`, `Role: L1`,
`ARCHITECTURE.md` sections 3, 6, 8).

In Fulu and Gloas, computes `column_index % DATA_COLUMN_SIDECAR_SUBNET_COUNT` using
`EthLib.Consensus.computeSubnetForDataColumnSidecar`, where `DATA_COLUMN_SIDECAR_SUBNET_COUNT`
is read from `Config` at offset `312` (`CONFIG_DATA_COLUMN_SIDECAR_SUBNET_COUNT`).
Returns `Status.OK` (`0`) and writes the subnet to `out` when `count ≠ 0`,
or returns `Status.INVALID_OVERFLOW` (`4`) without writing `out` when `count = 0`.
-/
namespace Lantern.Reference.ComputeSubnetForDataColumnSidecar

open Lantern.Reference
open Lantern.Contract
open Lantern.Models

/-- Total byte size of `Config` (`CONFIG_SIZE` in `include/lantern.inc`). -/
def configSize : Nat := 1928

/-- Byte offset of `DATA_COLUMN_SIDECAR_SUBNET_COUNT` in `Config` (`CONFIG_DATA_COLUMN_SIDECAR_SUBNET_COUNT`). -/
def dataColumnSidecarSubnetCountOffset : Nat := 312

/-- ABI, preset, and fork arguments for `lantern_compute_subnet_for_data_column_sidecar(column_index, config, out)`. -/
structure Args where
  preset : Preset
  fork : Fork
  columnIndex : Nat
  config : Nat
  out : Nat
  deriving DecidableEq, Repr

/-- ABI pointer arguments in signature order. -/
def argsList (a : Args) : List Nat := [a.columnIndex, a.config, a.out]

theorem readLE_lt (m : Memory) (a : Nat) : ∀ w, readLE m a w < 256 ^ w
  | 0 => by simp [readLE]
  | w + 1 => by
    have h1 := readLE_lt m (a + 1) w
    have h2 : (byteAt m a).toNat < 256 := (byteAt m a).toBitVec.isLt
    simp only [readLE, Nat.pow_succ]
    omega

theorem u64At_lt (m : Memory) (a : Nat) : u64At m a < 2 ^ 64 := by
  have h := readLE_lt m a 8
  have e : (256 : Nat) ^ 8 = 2 ^ 64 := by decide
  rwa [e] at h

/-- Construct an `EthLib.Consensus.Config` carrying `DATA_COLUMN_SIDECAR_SUBNET_COUNT` from memory. -/
def configAt (m : Memory) (a : Nat) : EthLib.Consensus.Config :=
  { EthLib.Consensus.Config.mainnet with
    DATA_COLUMN_SIDECAR_SUBNET_COUNT := UInt64.ofNat (u64At m (a + dataColumnSidecarSubnetCountOffset)) }

/-- Data column sidecar subnet count read from `Config`. -/
def subnetCount (m : Memory) (a : Args) : Nat :=
  u64At m (a.config + dataColumnSidecarSubnetCountOffset)

theorem subnetCount_lt (m : Memory) (a : Args) : subnetCount m a < 2 ^ 64 :=
  u64At_lt m _

/-- EthLib reference result for `lantern_compute_subnet_for_data_column_sidecar`. -/
@[irreducible] def ref (m : Memory) (a : Args) :
    Except (EthLib.Networking.Gossip.SubnetError EthLib.Consensus.ShuffleError) Nat :=
  (EthLib.Consensus.computeSubnetForDataColumnSidecar
    (configAt m a.config) (UInt64.ofNat (u64At m a.columnIndex))).map
    UInt64.toNat

private theorem uint64_ofNat_toNat_eq (n : Nat) (h : n < 2 ^ 64) :
    (UInt64.ofNat n).toNat = n := by
  simp [Nat.mod_eq_of_lt h]

private theorem uint64_eq_zero_iff (n : Nat) (h : n < 2 ^ 64) :
    UInt64.ofNat n = 0 ↔ n = 0 := by
  constructor
  · intro heq
    have := congrArg UInt64.toNat heq
    simpa [uint64_ofNat_toNat_eq n h] using this
  · intro hn; subst hn; rfl

theorem ref_eq_zero (m : Memory) (a : Args) (hz : subnetCount m a = 0) :
    ref m a = .error .zeroSubnetCount := by
  unfold ref EthLib.Consensus.computeSubnetForDataColumnSidecar
  have hcnt : (configAt m a.config).DATA_COLUMN_SIDECAR_SUBNET_COUNT = 0 := by
    simp [configAt]
    change UInt64.ofNat (subnetCount m a) = 0
    rw [hz]; rfl
  rw [hcnt]
  rfl

private theorem computeSubnet_ok_of_ne (c : UInt64) (i : UInt64)
    (cfg : EthLib.Consensus.Config)
    (hc : cfg.DATA_COLUMN_SIDECAR_SUBNET_COUNT = c) (hne : c ≠ 0) :
    EthLib.Consensus.computeSubnetForDataColumnSidecar cfg i = .ok (i % c) := by
  unfold EthLib.Consensus.computeSubnetForDataColumnSidecar
  rw [hc]
  simp only [hne, ↓reduceIte]
  rfl

private theorem uint64_mod_toNat (x y : UInt64) : (x % y).toNat = x.toNat % y.toNat :=
  BitVec.toNat_umod

theorem ref_eq_ok (m : Memory) (a : Args) (hnz : subnetCount m a ≠ 0) :
    ref m a = .ok (u64At m a.columnIndex % subnetCount m a) := by
  have hcnt : (configAt m a.config).DATA_COLUMN_SIDECAR_SUBNET_COUNT =
      UInt64.ofNat (subnetCount m a) := rfl
  have hne : UInt64.ofNat (subnetCount m a) ≠ 0 :=
    mt (uint64_eq_zero_iff _ (subnetCount_lt m a)).mp hnz
  have hcs := computeSubnet_ok_of_ne (UInt64.ofNat (subnetCount m a))
    (UInt64.ofNat (u64At m a.columnIndex)) (configAt m a.config) hcnt hne
  have hval : (UInt64.ofNat (u64At m a.columnIndex) % UInt64.ofNat (subnetCount m a)).toNat =
      u64At m a.columnIndex % subnetCount m a := by
    rw [uint64_mod_toNat, uint64_ofNat_toNat_eq _ (u64At_lt m a.columnIndex),
      uint64_ofNat_toNat_eq _ (subnetCount_lt m a)]
  unfold ref
  rw [hcs]
  change Except.ok (UInt64.ofNat (u64At m a.columnIndex) % UInt64.ofNat (subnetCount m a)).toNat =
    Except.ok (u64At m a.columnIndex % subnetCount m a)
  rw [hval]

def entry (_ : Memory) (a : Args) : Prop :=
  (a.fork = .fulu ∨ a.fork = .gloas) ∧
  a.columnIndex % 8 = 0 ∧ Fits a.columnIndex 8 ∧
  a.config % 8 = 0 ∧ Fits a.config configSize ∧
  a.out % 8 = 0 ∧ Fits a.out 8 ∧
  Apart a.out 8 a.columnIndex 8 ∧
  Apart a.out 8 a.config configSize

def readable (_ : Memory) (a : Args) (p : Address) : Prop :=
  Within a.columnIndex 8 p ∨ Within a.config configSize p

def writable (_ : Memory) (a : Args) (p : Address) : Prop :=
  Within a.out 8 p

def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  match ref m a with
  | .ok outVal => status = Status.OK ∧ HoldsU64 m' a.out outVal
  | .error .zeroSubnetCount => status = Status.INVALID_OVERFLOW
  | .error _ => False

theorem result_zero {m : Memory} {a : Args} {status : Nat} {m' : Memory}
    (hz : subnetCount m a = 0) :
    result m a status m' ↔ status = Status.INVALID_OVERFLOW := by
  unfold result
  rw [ref_eq_zero m a hz]

theorem result_nonzero {m : Memory} {a : Args} {status : Nat} {m' : Memory}
    (hnz : subnetCount m a ≠ 0) :
    result m a status m' ↔ status = Status.OK ∧ HoldsU64 m' a.out (u64At m a.columnIndex % subnetCount m a) := by
  unfold result
  rw [ref_eq_ok m a hnz]

/-- Documented stack bound per ISA (`docs/reference/networking.md`). -/
def stackBytes : Isa → Nat
  | .x86_64 => 8
  | .arm64 => 0
  | .riscv64 => 0

/-- ISA-independent contract for `lantern_compute_subnet_for_data_column_sidecar`. -/
def spec : Spec Args where
  name := "lantern_compute_subnet_for_data_column_sidecar"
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
  by_cases hz : subnetCount m a = 0
  · rw [result_zero hz] at hres
    rw [hres]; decide
  · rw [result_nonzero hz] at hres
    rw [hres.1]; decide

end Lantern.Reference.ComputeSubnetForDataColumnSidecar
