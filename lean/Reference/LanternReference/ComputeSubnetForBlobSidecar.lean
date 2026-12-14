import EthLib.Consensus.Gossip.Topics
import LanternReference.Common

/-!
EthLib-backed reference and ISA-independent `Lantern.Contract.Spec` for
`lantern_compute_subnet_for_blob_sidecar` (`docs/reference/networking.md`, `Role: L1`,
`ARCHITECTURE.md` sections 3, 6, 8).

In Deneb and Electra, computes `blob_index % count` using
`EthLib.Consensus.computeSubnetForBlobSidecar`, where `count` is
`CONFIG_BLOB_SIDECAR_SUBNET_COUNT` (offset `1032`) in Deneb and
`CONFIG_BLOB_SIDECAR_SUBNET_COUNT_ELECTRA` (offset `1040`) in Electra.
Returns `Status.OK` (`0`) and writes the subnet to `out` when `count ≠ 0`,
or returns `Status.INVALID_OVERFLOW` (`4`) without writing `out` when `count = 0`.
-/
namespace Lantern.Reference.ComputeSubnetForBlobSidecar

open Lantern.Reference
open Lantern.Contract
open Lantern.Models

/-- Total byte size of `Config` (`CONFIG_SIZE` in `include/lantern.inc`). -/
def configSize : Nat := 1928

/-- Byte offset of `BLOB_SIDECAR_SUBNET_COUNT` in `Config` (`CONFIG_BLOB_SIDECAR_SUBNET_COUNT`). -/
def blobSidecarSubnetCountOffset : Nat := 1032

/-- Byte offset of `BLOB_SIDECAR_SUBNET_COUNT_ELECTRA` in `Config` (`CONFIG_BLOB_SIDECAR_SUBNET_COUNT_ELECTRA`). -/
def blobSidecarSubnetCountElectraOffset : Nat := 1040

/-- ABI, preset, and fork arguments for `lantern_compute_subnet_for_blob_sidecar(blob_index, config, out)`. -/
structure Args where
  preset : Preset
  fork : Fork
  blobIndex : Nat
  config : Nat
  out : Nat
  deriving DecidableEq, Repr

/-- ABI pointer arguments in signature order. -/
def argsList (a : Args) : List Nat := [a.blobIndex, a.config, a.out]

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

/-- Construct an `EthLib.Consensus.Config` carrying the two blob sidecar subnet counts from memory. -/
def configAt (m : Memory) (a : Nat) : EthLib.Consensus.Config :=
  { EthLib.Consensus.Config.mainnet with
    BLOB_SIDECAR_SUBNET_COUNT := UInt64.ofNat (u64At m (a + blobSidecarSubnetCountOffset))
    BLOB_SIDECAR_SUBNET_COUNT_ELECTRA := UInt64.ofNat (u64At m (a + blobSidecarSubnetCountElectraOffset)) }

/-- Fork-selected `Config` offset for the blob sidecar subnet count. -/
def subnetCountOffset (fk : Fork) : Nat :=
  if fk = .electra then blobSidecarSubnetCountElectraOffset else blobSidecarSubnetCountOffset

/-- Fork-selected blob sidecar subnet count read from `Config`. -/
def subnetCount (m : Memory) (a : Args) : Nat :=
  u64At m (a.config + subnetCountOffset a.fork)

theorem subnetCount_lt (m : Memory) (a : Args) : subnetCount m a < 2 ^ 64 :=
  u64At_lt m _

/-- EthLib reference result for `lantern_compute_subnet_for_blob_sidecar`. -/
def ref (m : Memory) (a : Args) :
    Except (EthLib.Networking.Gossip.SubnetError EthLib.Consensus.ShuffleError) Nat :=
  (EthLib.Consensus.computeSubnetForBlobSidecar
    (configAt m a.config) (forkToEthLib a.fork) (UInt64.ofNat (u64At m a.blobIndex))).map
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

private theorem fork_cond_deneb :
    ¬(EthLib.Base.Fork.dencun < .dencun ∨ .fusaka ≤ EthLib.Base.Fork.dencun) ∧
    ¬(EthLib.Base.Fork.pectra ≤ .dencun) := by decide

private theorem fork_cond_electra :
    ¬(EthLib.Base.Fork.pectra < .dencun ∨ .fusaka ≤ EthLib.Base.Fork.pectra) ∧
    (EthLib.Base.Fork.pectra ≤ .pectra) := by decide

private theorem blobSidecarSubnetCount_eq (m : Memory) (a : Args)
    (hfk : a.fork = .deneb ∨ a.fork = .electra) :
    (configAt m a.config).blobSidecarSubnetCount (forkToEthLib a.fork) =
      UInt64.ofNat (subnetCount m a) := by
  rcases hfk with h | h
  · simp [h, configAt, subnetCount, subnetCountOffset, forkToEthLib,
      EthLib.Consensus.Config.blobSidecarSubnetCount, fork_cond_deneb]
  · simp [h, configAt, subnetCount, subnetCountOffset, forkToEthLib,
      EthLib.Consensus.Config.blobSidecarSubnetCount, fork_cond_electra]

theorem ref_eq_zero (m : Memory) (a : Args)
    (hfk : a.fork = .deneb ∨ a.fork = .electra)
    (hz : subnetCount m a = 0) :
    ref m a = .error .zeroSubnetCount := by
  unfold ref EthLib.Consensus.computeSubnetForBlobSidecar
  have hcnt : (configAt m a.config).blobSidecarSubnetCount (forkToEthLib a.fork) = 0 := by
    rw [blobSidecarSubnetCount_eq m a hfk, hz]; rfl
  rw [hcnt]
  rfl

private theorem computeSubnet_ok_of_ne (c : UInt64) (i : UInt64)
    (cfg : EthLib.Consensus.Config) (fk : EthLib.Base.Fork)
    (hc : cfg.blobSidecarSubnetCount fk = c) (hne : c ≠ 0) :
    EthLib.Consensus.computeSubnetForBlobSidecar cfg fk i = .ok (i % c) := by
  unfold EthLib.Consensus.computeSubnetForBlobSidecar
  rw [hc]
  simp only [hne, ↓reduceIte]
  rfl

private theorem uint64_mod_toNat (x y : UInt64) : (x % y).toNat = x.toNat % y.toNat :=
  BitVec.toNat_umod

theorem ref_eq_ok (m : Memory) (a : Args)
    (hfk : a.fork = .deneb ∨ a.fork = .electra)
    (hnz : subnetCount m a ≠ 0) :
    ref m a = .ok (u64At m a.blobIndex % subnetCount m a) := by
  have hcnt : (configAt m a.config).blobSidecarSubnetCount (forkToEthLib a.fork) =
      UInt64.ofNat (subnetCount m a) := blobSidecarSubnetCount_eq m a hfk
  have hne : UInt64.ofNat (subnetCount m a) ≠ 0 :=
    mt (uint64_eq_zero_iff _ (subnetCount_lt m a)).mp hnz
  have hcs := computeSubnet_ok_of_ne (UInt64.ofNat (subnetCount m a))
    (UInt64.ofNat (u64At m a.blobIndex)) (configAt m a.config) (forkToEthLib a.fork) hcnt hne
  have hval : (UInt64.ofNat (u64At m a.blobIndex) % UInt64.ofNat (subnetCount m a)).toNat =
      u64At m a.blobIndex % subnetCount m a := by
    rw [uint64_mod_toNat, uint64_ofNat_toNat_eq _ (u64At_lt m a.blobIndex),
      uint64_ofNat_toNat_eq _ (subnetCount_lt m a)]
  dsimp only [ref]
  rw [hcs]
  change Except.ok (UInt64.ofNat (u64At m a.blobIndex) % UInt64.ofNat (subnetCount m a)).toNat =
    Except.ok (u64At m a.blobIndex % subnetCount m a)
  rw [hval]

def entry (_ : Memory) (a : Args) : Prop :=
  (a.fork = .deneb ∨ a.fork = .electra) ∧
  a.blobIndex % 8 = 0 ∧ Fits a.blobIndex 8 ∧
  a.config % 8 = 0 ∧ Fits a.config configSize ∧
  a.out % 8 = 0 ∧ Fits a.out 8 ∧
  Apart a.out 8 a.blobIndex 8 ∧
  Apart a.out 8 a.config configSize

def readable (_ : Memory) (a : Args) (p : Address) : Prop :=
  Within a.blobIndex 8 p ∨ Within a.config configSize p

def writable (_ : Memory) (a : Args) (p : Address) : Prop :=
  Within a.out 8 p

def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  match ref m a with
  | .ok outVal => status = Status.OK ∧ HoldsU64 m' a.out outVal
  | .error .zeroSubnetCount => status = Status.INVALID_OVERFLOW
  | .error _ => False

theorem result_zero {m : Memory} {a : Args} {status : Nat} {m' : Memory}
    (hfk : a.fork = .deneb ∨ a.fork = .electra) (hz : subnetCount m a = 0) :
    result m a status m' ↔ status = Status.INVALID_OVERFLOW := by
  unfold result
  rw [ref_eq_zero m a hfk hz]

theorem result_nonzero {m : Memory} {a : Args} {status : Nat} {m' : Memory}
    (hfk : a.fork = .deneb ∨ a.fork = .electra) (hnz : subnetCount m a ≠ 0) :
    result m a status m' ↔ status = Status.OK ∧ HoldsU64 m' a.out (u64At m a.blobIndex % subnetCount m a) := by
  unfold result
  rw [ref_eq_ok m a hfk hnz]

/-- Documented stack bound per ISA (`docs/reference/networking.md`). -/
def stackBytes : Isa → Nat
  | .x86_64 => 8
  | .arm64 => 0
  | .riscv64 => 0

/-- ISA-independent contract for `lantern_compute_subnet_for_blob_sidecar`. -/
def spec : Spec Args where
  name := "lantern_compute_subnet_for_blob_sidecar"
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
  intro m a s m' hent _ hres
  dsimp only [spec] at hres
  have hfk := hent.1
  by_cases hz : subnetCount m a = 0
  · rw [result_zero hfk hz] at hres
    rw [hres]; decide
  · rw [result_nonzero hfk hz] at hres
    rw [hres.1]; decide

end Lantern.Reference.ComputeSubnetForBlobSidecar
