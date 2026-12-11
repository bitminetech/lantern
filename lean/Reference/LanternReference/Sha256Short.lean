import EthLib.Cryptography.Hash.Sha256
import LanternReference.Common
import LanternReference.ExternalBridge

/-!
EthLib-backed Lean reference and `Lantern.Contract.Spec` for `lantern_sha256_short`
(`docs/reference/helpers.md`, Role L0, `phase0..gloas` × `mainnet`/`minimal`, calls `crypto_sha256`).

Signature: `lantern_sha256_short(bytes, n, digest) -> status`
- `bytes`: input pointer to `n` bytes (`n ≤ 96`)
- `n`: byte count (`u64` in register, `0 ≤ n ≤ 96`)
- `digest`: 8-byte aligned output pointer to 32 bytes
-/
namespace Lantern.Reference.Sha256Short

open Lantern.Reference
open Lantern.Reference.ExternalBridge
open Lantern.Contract

/-- ABI arguments of `lantern_sha256_short(bytes, n, digest)`. -/
structure Args where
  bytes : Nat
  n : Nat
  digest : Nat
  deriving DecidableEq, Repr

/-- Register-order argument list for `Lantern.Proofs.<ISA>.Contract`. -/
def argsList (a : Args) : List Nat := [a.bytes, a.n, a.digest]

/-- Caller must:
- `bytes` is a 64-bit address with a non-wrapping `n`-byte buffer (`bytes < 2^64`, `Fits bytes n`).
- `n ≤ 96`.
- `digest` is an 8-byte aligned, non-wrapping 32-byte buffer (`digest % 8 = 0`, `Fits digest 32`),
  byte-disjoint from `bytes` (`Apart bytes n digest 32`). -/
def entry (_m : Memory) (a : Args) : Prop :=
  a.bytes < 2 ^ 64 ∧
  a.n ≤ 96 ∧
  Fits a.bytes a.n ∧
  a.digest % 8 = 0 ∧
  Fits a.digest 32 ∧
  Apart a.bytes a.n a.digest 32

/-- Declared readable footprint: the `n`-byte input buffer `bytes`. -/
def readable (_m : Memory) (a : Args) (p : Address) : Prop :=
  Within a.bytes a.n p

/-- Declared writable footprint: the 32-byte `digest` output buffer. -/
def writable (_m : Memory) (a : Args) (p : Address) : Prop :=
  Within a.digest 32 p

/-- Reference output: SHA-256 digest via `EthLib.Cryptography.Hash.Sha256.hash32`. -/
def sha256Digest (m : Memory) (a : Args) : ByteArray :=
  digestToBytes (EthLib.Cryptography.Hash.Sha256.hash32 (bytesAt m a.bytes a.n))

theorem sha256Digest_size (m : Memory) (a : Args) : (sha256Digest m a).size = 32 :=
  digestToBytes_size _

/-- Reference behaviour: always returns `LANTERN_OK` (0) and writes the 32-byte SHA-256
digest of `[bytes, bytes + n)` to `digest`. -/
def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  status = Status.OK ∧ HoldsBytes m' a.digest (sha256Digest m a)

/-- ISA-independent contract for `lantern_sha256_short` (`ARCHITECTURE.md` section 8). -/
def spec : Spec Args where
  name := "lantern_sha256_short"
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
    | .x86_64, _, _ => 656
    | .arm64, _, _ => 560
    | .riscv64, _, _ => 624

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro _ _ _ _ _ _ h
  rw [h.1]
  decide

/-- Bridge the stack-allocated `ByteList` at `bufAddr` to `bytesAt m bytesAddr n`. -/
theorem byteListBytes_eq_bytesAt (m mCall : Memory) (bufAddr bytesAddr n : Nat)
    (hoff : listOffset mCall bufAddr = 24)
    (hcnt : listCount mCall bufAddr = n)
    (hbytes : ∀ i, i < n → mCall (addr (bufAddr + 24 + i)) = m (addr (bytesAddr + i))) :
    byteListBytes mCall bufAddr = bytesAt m bytesAddr n := by
  unfold byteListBytes
  rw [hoff, hcnt]
  unfold bytesAt
  apply congrArg ByteArray.mk
  apply congrArg List.toArray
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    have hi : i < n := by simpa using hi1
    simp only [List.getElem_map, List.getElem_range]
    apply UInt8.eq_of_toBitVec_eq
    change mCall (addr (bufAddr + 24 + i)) = m (addr (bytesAddr + i))
    exact hbytes i hi

end Lantern.Reference.Sha256Short
