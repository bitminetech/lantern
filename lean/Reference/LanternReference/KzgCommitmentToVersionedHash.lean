import EthLib.Cryptography.Kzg.VersionedHash
import LanternReference.Common
import LanternReference.Sha256Short

/-!
EthLib-backed Lean reference and `Lantern.Contract.Spec` for
`lantern_kzg_commitment_to_versioned_hash` (`docs/reference/block-processing.md`,
Role L1, `deneb..gloas` × `mainnet`/`minimal`, calls `lantern_sha256_short`).

Signature: `lantern_kzg_commitment_to_versioned_hash(kzg_commitment, out) -> status`
- `kzg_commitment`: input pointer to 48-byte `KZGCommitment`
- `out`: 8-byte aligned output pointer to 32-byte `VersionedHash`
-/
namespace Lantern.Reference.KzgCommitmentToVersionedHash

open Lantern.Reference
open Lantern.Contract

/-- ABI arguments of `lantern_kzg_commitment_to_versioned_hash(kzg_commitment, out)`. -/
structure Args where
  kzg_commitment : Nat
  out : Nat
  deriving DecidableEq, Repr

/-- Register-order argument list for `Lantern.Proofs.<ISA>.Contract`. -/
def argsList (a : Args) : List Nat := [a.kzg_commitment, a.out]

/-- Caller must:
- `kzg_commitment` is a non-wrapping 48-byte buffer (`Fits kzg_commitment 48`).
- `out` is an 8-byte aligned, non-wrapping 32-byte buffer (`out % 8 = 0`, `Fits out 32`),
  byte-disjoint from `kzg_commitment` (`Apart kzg_commitment 48 out 32`). -/
def entry (_m : Memory) (a : Args) : Prop :=
  Fits a.kzg_commitment 48 ∧
  a.out % 8 = 0 ∧
  Fits a.out 32 ∧
  Apart a.kzg_commitment 48 a.out 32

/-- Declared readable footprint: the 48-byte `kzg_commitment` input buffer. -/
def readable (_m : Memory) (a : Args) (p : Address) : Prop :=
  Within a.kzg_commitment 48 p

/-- Declared writable footprint: the 32-byte `out` output buffer. -/
def writable (_m : Memory) (a : Args) (p : Address) : Prop :=
  Within a.out 32 p

/-- Read a 48-byte `KZGCommitment` from memory at `a`. -/
def kzgCommitmentAt (m : Memory) (a : Nat) : EthLib.Cryptography.Kzg.KZGCommitment :=
  ⟨Vector.ofFn fun i => byteAt m (a + i.val)⟩

/-- Reference output: `EthLib.Cryptography.Kzg.kzgCommitmentToVersionedHash` bytes. -/
def versionedHashBytes (m : Memory) (a : Args) : ByteArray :=
  ⟨(EthLib.Cryptography.Kzg.kzgCommitmentToVersionedHash
    (kzgCommitmentAt m a.kzg_commitment)).bytes.toArray⟩

theorem versionedHashBytes_size (m : Memory) (a : Args) :
    (versionedHashBytes m a).size = 32 := by
  unfold versionedHashBytes
  change (EthLib.Cryptography.Kzg.kzgCommitmentToVersionedHash
    (kzgCommitmentAt m a.kzg_commitment)).bytes.toArray.size = 32
  exact (EthLib.Cryptography.Kzg.kzgCommitmentToVersionedHash
    (kzgCommitmentAt m a.kzg_commitment)).bytes.size_toArray

private theorem packBytes_kzgCommitmentAt (m : Memory) (a : Nat) :
    EthLib.Base.packBytes (kzgCommitmentAt m a).bytes = bytesAt m a 48 := by
  unfold EthLib.Base.packBytes kzgCommitmentAt bytesAt
  apply congrArg ByteArray.mk
  apply Array.ext
  · simp
  · intro i hi1 hi2
    simp

/-- `entry` implies `Sha256Short.entry` for `(kzg_commitment, 48, out)`. -/
theorem sha256Short_entry (m : Memory) (a : Args) (hent : entry m a) :
    Sha256Short.entry m ⟨a.kzg_commitment, 48, a.out⟩ := by
  rcases hent with ⟨hfitK, hout8, hfitO, hap⟩
  refine ⟨?_, by simp, hfitK, hout8, hfitO, hap⟩
  dsimp only
  unfold Fits at hfitK
  omega

private theorem holdsBytes_set_version_byte (mFinal mSha : Memory) (outAddr : Nat)
    (d : Vector UInt8 32)
    (hsha : HoldsBytes mSha outAddr (ExternalBridge.digestToBytes d))
    (hbyte0 : mFinal (addr outAddr) = 0x01#8)
    (hrest : ∀ i, 1 ≤ i → i < 32 → mFinal (addr (outAddr + i)) = mSha (addr (outAddr + i))) :
    HoldsBytes mFinal outAddr ⟨(d.set 0 EthLib.Cryptography.Kzg.VERSIONED_HASH_VERSION_KZG).toArray⟩ := by
  intro ⟨i, hi⟩
  have hi32 : i < 32 := by
    change i < (d.set 0 EthLib.Cryptography.Kzg.VERSIONED_HASH_VERSION_KZG).toArray.size at hi
    rw [Vector.size_toArray] at hi
    exact hi
  have hget_vh :
      (⟨(d.set 0 EthLib.Cryptography.Kzg.VERSIONED_HASH_VERSION_KZG).toArray⟩ : ByteArray)[i]'hi =
        (d.set 0 EthLib.Cryptography.Kzg.VERSIONED_HASH_VERSION_KZG)[i]'hi32 := rfl
  change byteAt mFinal (outAddr + i) =
    (⟨(d.set 0 EthLib.Cryptography.Kzg.VERSIONED_HASH_VERSION_KZG).toArray⟩ : ByteArray)[i]'hi
  rw [hget_vh]
  cases i with
  | zero =>
    have h0 : (d.set 0 EthLib.Cryptography.Kzg.VERSIONED_HASH_VERSION_KZG)[0]'hi32 =
        EthLib.Cryptography.Kzg.VERSIONED_HASH_VERSION_KZG := by
      simp
    rw [h0]
    unfold byteAt
    rw [Nat.add_zero, hbyte0]
    rfl
  | succ j =>
    have hs : (d.set 0 EthLib.Cryptography.Kzg.VERSIONED_HASH_VERSION_KZG)[j + 1]'hi32 =
        d[j + 1]'hi32 := by
      simp
    rw [hs]
    let idx : Fin (ExternalBridge.digestToBytes d).size :=
      ⟨j + 1, by rw [ExternalBridge.digestToBytes_size]; exact hi32⟩
    have hsha_elem := hsha idx
    have hsha_val : (ExternalBridge.digestToBytes d)[idx] = d[j + 1]'hi32 := rfl
    rw [← hsha_val, ← hsha_elem]
    unfold byteAt
    apply UInt8.eq_of_toBitVec_eq; exact (hrest (j + 1) (by omega) hi32)

/-- Bridge post-`lantern_sha256_short` memory with byte 0 overwritten to `0x01`
to `HoldsBytes mFinal a.out (versionedHashBytes mPre a)`. -/
theorem holdsBytes_versionedHash_of_sha256_patch (mPre mSha mFinal : Memory) (a : Args)
    (hsha : HoldsBytes mSha a.out (Sha256Short.sha256Digest mPre ⟨a.kzg_commitment, 48, a.out⟩))
    (hbyte0 : mFinal (addr a.out) = 0x01#8)
    (hrest : ∀ i, 1 ≤ i → i < 32 → mFinal (addr (a.out + i)) = mSha (addr (a.out + i))) :
    HoldsBytes mFinal a.out (versionedHashBytes mPre a) := by
  unfold versionedHashBytes EthLib.Cryptography.Kzg.kzgCommitmentToVersionedHash
  rw [packBytes_kzgCommitmentAt]
  exact holdsBytes_set_version_byte mFinal mSha a.out
    (EthLib.Cryptography.Hash.Sha256.hash32 (bytesAt mPre a.kzg_commitment 48))
    hsha hbyte0 hrest

/-- Reference behaviour: always returns `LANTERN_OK` (0) and writes the 32-byte
versioned hash of `kzg_commitment` to `out`. -/
def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  status = Status.OK ∧ HoldsBytes m' a.out (versionedHashBytes m a)

/-- ISA-independent contract for `lantern_kzg_commitment_to_versioned_hash`
(`ARCHITECTURE.md` section 8). -/
def spec : Spec Args where
  name := "lantern_kzg_commitment_to_versioned_hash"
  entry := entry
  readable := readable
  writable := writable
  state := fun _ _ _ => False
  resourceFootprint := fun _ _ _ => False
  result := result
  sufficient := fun _ _ => True
  secret := fun _ _ _ => False
  callees := ["lantern_sha256_short", "crypto_sha256"]
  effects := fun _ _ _ effs => effs = []
  stackBound
    | .x86_64, _, _ => 688
    | .arm64, _, _ => 592
    | .riscv64, _, _ => 656

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro _ _ _ _ _ _ h
  rw [h.1]
  decide

end Lantern.Reference.KzgCommitmentToVersionedHash
