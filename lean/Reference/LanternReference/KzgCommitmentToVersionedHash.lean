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

/-- A caller-owned, aligned length slot supplies the fixed commitment length. -/
theorem sha256Short_entry (m : Memory) (a : Args) (length : Nat) (hent : entry m a)
    (hcount : u64At m length = 48) (halign : length % 8 = 0) (hfit : Fits length 8)
    (hapart : Apart length 8 a.out 32) :
    Sha256Short.entry m ⟨a.kzg_commitment, length, a.out⟩ := by
  rcases hent with ⟨hfitK, hout8, hfitO, hap⟩
  unfold Sha256Short.entry Sha256Short.Args.byteCount
  simp only [hcount]
  refine ⟨?_, by decide, hfitK, hout8, hfitO, hap, halign, hfit, hapart⟩
  unfold Fits at hfitK
  omega

/-- Both executions wrote the same little-endian byte count to their length slot. -/
theorem lengthByte_eq {m₁ m₂ : Memory} {length : Nat}
    (h₁ : u64At m₁ length = 48) (h₂ : u64At m₂ length = 48)
    (p : Address) (hp : Within length 8 p) :
    m₁ p = m₂ p := by
  have readByte (m : Memory) (start n j : Nat) (hj : j < n) :
      (readLE m start n / 256 ^ j) % 256 = (byteAt m (start + j)).toNat := by
    induction n generalizing start j with
    | zero => omega
    | succ n ih =>
      rw [readLE]
      cases j with
      | zero =>
        simp [Nat.add_mul_mod_self_left]
      | succ j =>
        rw [Nat.pow_succ, Nat.mul_comm (256 ^ j) 256, ← Nat.div_div_eq_div_mul,
          Nat.add_mul_div_left _ _ (by decide)]
        have hb : (byteAt m start).toNat < 256 := (byteAt m start).toBitVec.isLt
        rw [Nat.div_eq_of_lt hb, Nat.zero_add, ih (start + 1) j (by omega)]
        rw [show start + 1 + j = start + (j + 1) by omega]
  obtain ⟨hlo, hhi⟩ := hp
  let j := p.toNat - length
  have hj : j < 8 := by omega
  have hp' : addr (length+j) = p := by
    have heq : length + j = p.toNat := by omega
    rw [heq]
    apply BitVec.eq_of_toNat_eq
    simp [addr]
  have heq := (readByte m₁ length 8 j hj).symm.trans
    ((congrArg (fun x => (x / 256 ^ j) % 256) (h₁.trans h₂.symm)).trans
      (readByte m₂ length 8 j hj))
  apply BitVec.eq_of_toNat_eq
  simpa only [byteAt, hp', UInt8.toNat_ofBitVec] using heq

/-- The SHA length slot affects only the count; the digest uses the original input bytes. -/
theorem shaDigest_of_payload (mCall m : Memory) (a : Args) (length : Nat)
    (hfit : Fits a.kzg_commitment 48) (hcount : u64At mCall length = 48)
    (hbytes : ∀ p, Within a.kzg_commitment 48 p → mCall p = m p) :
    Sha256Short.sha256Digest mCall ⟨a.kzg_commitment, length, a.out⟩ =
      ExternalBridge.digestToBytes (EthLib.Cryptography.Hash.Sha256.hash32
        (bytesAt m a.kzg_commitment 48)) := by
  unfold Sha256Short.sha256Digest Sha256Short.Args.byteCount
  simp only [hcount]
  congr 2
  unfold bytesAt
  apply congrArg ByteArray.mk
  apply congrArg List.toArray
  apply List.ext_getElem
  · simp
  · intro i hi _
    have hi48 : i < 48 := by simpa using hi
    simp only [List.getElem_map, List.getElem_range, byteAt]
    rw [hbytes _]
    unfold Within Fits at *
    simp [addr, Nat.mod_eq_of_lt (show a.kzg_commitment + i < 2^64 by omega)]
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
    (hsha : HoldsBytes mSha a.out (ExternalBridge.digestToBytes (EthLib.Cryptography.Hash.Sha256.hash32
      (bytesAt mPre a.kzg_commitment 48))))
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
