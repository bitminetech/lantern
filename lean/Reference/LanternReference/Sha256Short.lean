import EthLib.Cryptography.Hash.Sha256
import LanternReference.Common
import LanternReference.ExternalBridge

/-!
EthLib-backed Lean reference and `Lantern.Contract.Spec` for `lantern_sha256_short`
(`docs/reference/helpers.md`, Role L0, `phase0..gloas` × `mainnet`/`minimal`, calls `crypto_sha256`).

Signature: `lantern_sha256_short(bytes, n, digest) -> status`
- `bytes`: input pointer to `n` bytes (`n ≤ 96`)
- `n`: pointer to an 8-byte aligned little-endian byte count (`n ≤ 96`)
- `digest`: 8-byte aligned output pointer to 32 bytes
-/
namespace Lantern.Reference.Sha256Short

open Lantern.Reference
open Lantern.Reference.ExternalBridge
open Lantern.Contract

/-- ABI arguments of `lantern_sha256_short(bytes, n, digest)`. -/
structure Args where
  bytes : Nat
  length : Nat
  digest : Nat
  deriving DecidableEq, Repr

/-- Register-order argument list for `Lantern.Proofs.<ISA>.Contract`. -/
def argsList (a : Args) : List Nat := [a.bytes, a.length, a.digest]

/-- Read the public byte count from the function's length input. -/
def Args.byteCount (a : Args) (m : Memory) : Nat := u64At m a.length

/-- The caller supplies the readable length, the readable payload and a separate digest. -/
def entry (m : Memory) (a : Args) : Prop :=
  a.bytes < 2 ^ 64 ∧
  a.byteCount m ≤ 96 ∧
  Fits a.bytes (a.byteCount m) ∧
  a.digest % 8 = 0 ∧
  Fits a.digest 32 ∧
  Apart a.bytes (a.byteCount m) a.digest 32 ∧
  a.length % 8 = 0 ∧
  Fits a.length 8 ∧
  Apart a.length 8 a.digest 32

/-- Declared readable footprint includes the independently accessible length object. -/
def readable (m : Memory) (a : Args) (p : Address) : Prop :=
  Within a.bytes (a.byteCount m) p ∨ Within a.length 8 p

theorem public_byteCount {m₁ m₂ : Memory} {a : Args} (hfit : Fits a.length 8)
    (hpublic : ∀ p, readable m₁ a p → m₁ p = m₂ p) :
    a.byteCount m₁ = a.byteCount m₂ := by
  have hread (count off : Nat) : off + count ≤ 8 →
      readLE m₁ (a.length + off) count = readLE m₂ (a.length + off) count := by
    induction count generalizing off with
    | zero => intro _; rfl
    | succ count ih =>
      intro hcount
      have hlt : a.length + off < 2 ^ 64 := by
        unfold Fits at hfit
        omega
      have hwithin : Within a.length 8 (addr (a.length + off)) := by
        simp [Within, addr, Nat.mod_eq_of_lt hlt]
        omega
      rw [readLE, readLE, show a.length + off + 1 = a.length + (off + 1) by omega,
        ih (off + 1) (by omega)]
      simp [byteAt, hpublic _ (.inr hwithin)]
  simpa [Args.byteCount, u64At] using hread 8 0 (by decide)

/-- Declared writable footprint: the 32-byte `digest` output buffer. -/
def writable (_m : Memory) (a : Args) (p : Address) : Prop :=
  Within a.digest 32 p

/-- Reference output: SHA-256 digest via `EthLib.Cryptography.Hash.Sha256.hash32`. -/
def sha256Digest (m : Memory) (a : Args) : ByteArray :=
  digestToBytes (EthLib.Cryptography.Hash.Sha256.hash32 (bytesAt m a.bytes (a.byteCount m)))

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
