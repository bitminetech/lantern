import EthLib.Cryptography.Hash.Sha256
import LanternReference.Common
import LanternReference.ExternalBridge

namespace Lantern.Reference.Sha256At

open Lantern.Reference
open Lantern.Reference.ExternalBridge
open Lantern.Contract

/-- Four ABI buffer addresses and the public value observed at the length address.
The redundant value is determined by memory in `entry`. -/
structure Args where
  header : Nat
  bytes : Nat
  length : Nat
  out : Nat
  lengthAddr : Nat
  deriving DecidableEq, Repr

/-- Register order: two input buffers, then two output buffers. -/
def argsList (a : Args) : List Nat := [a.bytes, a.lengthAddr, a.header, a.out]

def byteListSize (a : Args) : Nat := (a.bytes - a.header) + a.length

def validSize (a : Args) : Prop :=
  a.length < 2 ^ 61 ∧ byteListSize a < 2 ^ 64

instance (a : Args) : Decidable (validSize a) := by
  unfold validSize
  infer_instance

/-- Fixed arguments always have their full extents. For a representable length and
ByteList size, the caller separately supplies the complete ByteList extent,
including any gap, and the digest buffer is disjoint from that allocation.
A rejected length or size grants no additional readable bytes. -/
def entry (m : Memory) (a : Args) : Prop :=
  a.header % 8 = 0 ∧
  a.bytes % 8 = 0 ∧
  a.header + 24 ≤ a.bytes ∧
  a.bytes < 2 ^ 64 ∧
  a.out % 8 = 0 ∧ Fits a.out 32 ∧
  a.lengthAddr % 8 = 0 ∧ Fits a.lengthAddr 8 ∧
  HoldsU64 m a.lengthAddr a.length ∧
  Apart a.header 24 a.lengthAddr 8 ∧
  Apart a.out 32 a.lengthAddr 8 ∧
  Apart a.header 24 a.out 32 ∧
  (validSize a → Fits a.bytes a.length ∧ Apart a.header (byteListSize a) a.out 32)

/-- The length is always readable. On success the callee borrows the constructed
ByteList, which includes the just-written header and the gap, if any. -/
def readable (_m : Memory) (a : Args) (p : Address) : Prop :=
  Within a.lengthAddr 8 p ∨ (validSize a ∧ Within a.header (byteListSize a) p)

/-- The 24-byte header and 32-byte digest are the only writable arguments. -/
def writable (_m : Memory) (a : Args) (p : Address) : Prop :=
  Within a.header 24 p ∨ Within a.out 32 p

/-- A borrowed length byte stays public even when it aliases a message byte. All
other bytes in the constructed ByteList may hold independent data across runs. -/
def secret (_m : Memory) (a : Args) (p : Address) : Prop :=
  Within a.header (byteListSize a) p ∧ ¬Within a.lengthAddr 8 p

/-- SHA-256 digest through the pinned EthLib reference. -/
def sha256Digest (m : Memory) (a : Args) : ByteArray :=
  digestToBytes (EthLib.Cryptography.Hash.Sha256.hash32 (bytesAt m a.bytes a.length))

theorem sha256Digest_size (m : Memory) (a : Args) : (sha256Digest m a).size = 32 :=
  digestToBytes_size _

def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  if validSize a then
    status = Status.OK ∧
    HoldsU64 m' a.header (byteListSize a) ∧
    HoldsU64 m' (a.header + 8) (a.bytes - a.header) ∧
    HoldsU64 m' (a.header + 16) a.length ∧
    HoldsBytes m' a.out (sha256Digest m a)
  else
    status = Status.INVALID_OVERFLOW ∧
    SameBytes m m' a.header 24 ∧ SameBytes m m' a.out 32

/-- ISA-independent contract for the pointer/status entry. -/
def spec : Spec Args where
  name := "lantern_sha256_at"
  entry := entry
  readable := readable
  writable := writable
  state := fun _ _ _ => False
  resourceFootprint := fun _ _ _ => False
  result := result
  sufficient := fun _ _ => True
  secret := secret
  callees := ["crypto_sha256"]
  effects := fun _ _ _ effs => effs = []
  stackBound
    | .x86_64, _, _ => 528
    | .arm64, _, _ => 432
    | .riscv64, _, _ => 496

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro m a s m' _ _ h
  change result m a s m' at h
  unfold result at h
  split at h <;> rw [h.1] <;> decide

/-- Bridge the `ByteList` at `headerAddr` to `bytesAt m bytesAddr len`. -/
theorem byteListBytes_eq_bytesAt (m mCall : Memory) (headerAddr bytesAddr len : Nat)
    (hle : headerAddr ≤ bytesAddr)
    (hoff : listOffset mCall headerAddr = bytesAddr - headerAddr)
    (hcnt : listCount mCall headerAddr = len)
    (hbytes : ∀ i, i < len → mCall (addr (bytesAddr + i)) = m (addr (bytesAddr + i))) :
    byteListBytes mCall headerAddr = bytesAt m bytesAddr len := by
  unfold byteListBytes
  rw [hoff, hcnt, Nat.add_sub_cancel' hle]
  unfold bytesAt
  apply congrArg ByteArray.mk
  apply congrArg List.toArray
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    have hi : i < len := by simpa using hi1
    simp only [List.getElem_map, List.getElem_range]
    apply UInt8.eq_of_toBitVec_eq
    change mCall (addr (bytesAddr + i)) = m (addr (bytesAddr + i))
    exact hbytes i hi

end Lantern.Reference.Sha256At
