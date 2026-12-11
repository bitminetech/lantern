import EthLib.Consensus.DepositTree
import EthLib.Cryptography.Hash.Sha256
import LanternReference.Common
import LanternReference.ExternalBridge

/-!
EthLib-backed Lean reference and `Lantern.Contract.Spec` for `lantern_e1_hash2`
(`docs/reference/eth1.md`, Role L0, `common`, calls `crypto_sha256`).

Signature: `lantern_e1_hash2(left, right, out) -> status`
- `left`: 8-byte aligned input pointer to 32 bytes
- `right`: 8-byte aligned input pointer to 32 bytes
- `out`: 8-byte aligned output pointer to 32 bytes
-/
namespace Lantern.Reference.E1Hash2

open Lantern.Reference
open Lantern.Reference.ExternalBridge
open Lantern.Contract

/-- ABI arguments of `lantern_e1_hash2(left, right, out)`. -/
structure Args where
  left : Nat
  right : Nat
  out : Nat
  deriving DecidableEq, Repr

/-- Register-order argument list for `Lantern.Proofs.<ISA>.Contract`. -/
def argsList (a : Args) : List Nat := [a.left, a.right, a.out]

/-- Caller must:
- `left` is an 8-byte aligned, non-wrapping 32-byte input buffer (`left % 8 = 0`, `Fits left 32`).
- `right` is an 8-byte aligned, non-wrapping 32-byte input buffer (`right % 8 = 0`, `Fits right 32`).
- `out` is an 8-byte aligned, non-wrapping 32-byte output buffer (`out % 8 = 0`, `Fits out 32`),
  byte-disjoint from `left` and `right` (`Apart left 32 out 32`, `Apart right 32 out 32`). -/
def entry (_m : Memory) (a : Args) : Prop :=
  a.left % 8 = 0 ∧ Fits a.left 32 ∧
  a.right % 8 = 0 ∧ Fits a.right 32 ∧
  a.out % 8 = 0 ∧ Fits a.out 32 ∧
  Apart a.left 32 a.out 32 ∧
  Apart a.right 32 a.out 32

/-- Declared readable footprint: the 32-byte `left` and 32-byte `right` input buffers. -/
def readable (_m : Memory) (a : Args) (p : Address) : Prop :=
  Within a.left 32 p ∨ Within a.right 32 p

/-- Declared writable footprint: the 32-byte `out` output buffer. -/
def writable (_m : Memory) (a : Args) (p : Address) : Prop :=
  Within a.out 32 p

/-- Read 32 bytes at `a` as an `EthLib.Consensus.Root`. -/
def rootAt (m : Memory) (a : Nat) : EthLib.Consensus.Root :=
  Vector.ofFn fun i => byteAt m (a + i.val)

/-- Reference output: `EthLib.Consensus.DepositMerkleTree.hashPair` of `left` and `right`. -/
def hashPairDigest (m : Memory) (a : Args) : ByteArray :=
  ⟨(EthLib.Consensus.DepositMerkleTree.hashPair (rootAt m a.left) (rootAt m a.right)).toArray⟩

theorem hashPairDigest_size (m : Memory) (a : Args) : (hashPairDigest m a).size = 32 := by
  unfold hashPairDigest
  change (EthLib.Consensus.DepositMerkleTree.hashPair (rootAt m a.left) (rootAt m a.right)).toArray.size = 32
  exact (EthLib.Consensus.DepositMerkleTree.hashPair (rootAt m a.left) (rootAt m a.right)).size_toArray

private theorem rootAt_bytes (m : Memory) (a : Nat) :
    (⟨(rootAt m a).toArray⟩ : ByteArray) = bytesAt m a 32 := by
  unfold rootAt bytesAt
  apply congrArg ByteArray.mk
  apply Array.ext
  · simp
  · intro i hi1 hi2
    simp

theorem hashPairDigest_eq_sha256 (m : Memory) (a : Args) :
    hashPairDigest m a =
      digestToBytes (EthLib.Cryptography.Hash.Sha256.hash32 (bytesAt m a.left 32 ++ bytesAt m a.right 32)) := by
  unfold hashPairDigest digestToBytes EthLib.Consensus.DepositMerkleTree.hashPair
    EthLib.Cryptography.Hash.Sha256.hash32
  dsimp only [Vector.toArray_mk]
  rw [show EthLib.Serialization.Ssz.combine ⟨(rootAt m a.left).toArray⟩ ⟨(rootAt m a.right).toArray⟩ =
    EthLib.Cryptography.Hash.Sha256.hash (⟨(rootAt m a.left).toArray⟩ ++ ⟨(rootAt m a.right).toArray⟩) from rfl]
  rw [rootAt_bytes, rootAt_bytes]

/-- Reference behaviour: always returns `LANTERN_OK` (0) and writes `hashPairDigest m a` to `out`. -/
def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  status = Status.OK ∧ HoldsBytes m' a.out (hashPairDigest m a)

/-- ISA-independent contract for `lantern_e1_hash2` (`ARCHITECTURE.md` section 8). -/
def spec : Spec Args where
  name := "lantern_e1_hash2"
  entry := entry
  readable := readable
  writable := writable
  state := fun _ _ _ => False
  resourceFootprint := fun _ _ _ => False
  result := result
  sufficient := fun _ _ => True
  secret := fun _ _ _ => False
  callees := ["crypto_sha256"]
  effects := fun _ _ _ effs => effs = []
  stackBound
    | .x86_64, _, _ => 624
    | .arm64, _, _ => 528
    | .riscv64, _, _ => 592

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro _ _ _ _ _ _ h
  rw [h.1]
  decide

/-- Bridge the stack-allocated 64-byte `ByteList` at `bufAddr` to `bytesAt m left 32 ++ bytesAt m right 32`. -/
theorem byteListBytes_eq_concat (m mCall : Memory) (bufAddr leftAddr rightAddr : Nat)
    (hoff : listOffset mCall bufAddr = 24)
    (hcnt : listCount mCall bufAddr = 64)
    (hleft : ∀ i, i < 32 → mCall (addr (bufAddr + 24 + i)) = m (addr (leftAddr + i)))
    (hright : ∀ i, i < 32 → mCall (addr (bufAddr + 24 + 32 + i)) = m (addr (rightAddr + i))) :
    byteListBytes mCall bufAddr = bytesAt m leftAddr 32 ++ bytesAt m rightAddr 32 := by
  unfold byteListBytes
  rw [hoff, hcnt]
  apply congrArg ByteArray.mk
  unfold bytesAt
  apply Array.ext
  · simp
  · intro i hi1 hi2
    have hi : i < 64 := by simpa using hi1
    simp only [List.getElem_toArray, List.getElem_map, List.getElem_range]
    change byteAt mCall (bufAddr + 24 + i) =
      (((List.range 32).map (fun j => byteAt m (leftAddr + j))).toArray.toList ++
       ((List.range 32).map (fun j => byteAt m (rightAddr + j))).toArray.toList)[i]'(by simpa using hi2)
    change byteAt mCall (bufAddr + 24 + i) =
      (((List.range 32).map (fun j => byteAt m (leftAddr + j))) ++
       ((List.range 32).map (fun j => byteAt m (rightAddr + j))))[i]'(by simpa using hi2)
    by_cases hlt : i < 32
    · have hszL : i < ((List.range 32).map (fun j => byteAt m (leftAddr + j))).length := by simpa using hlt
      rw [List.getElem_append_left hszL]
      simp only [List.getElem_map, List.getElem_range]
      apply UInt8.eq_of_toBitVec_eq
      exact hleft i hlt
    · have hge : ((List.range 32).map (fun j => byteAt m (leftAddr + j))).length ≤ i := by simp; omega
      rw [List.getElem_append_right hge]
      have hszR : i - 32 < 32 := by omega
      simp only [List.length_map, List.length_range, List.getElem_map, List.getElem_range]
      apply UInt8.eq_of_toBitVec_eq
      have hsub := hright (i - 32) hszR
      rwa [show bufAddr + 24 + 32 + (i - 32) = bufAddr + 24 + i by omega] at hsub

end Lantern.Reference.E1Hash2
