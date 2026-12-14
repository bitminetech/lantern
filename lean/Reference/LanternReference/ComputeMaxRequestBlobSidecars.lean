import EthLib.Consensus.DataAvailability.Blob
import LanternReference.Common

/-!
EthLib-backed reference and ISA-independent `Lantern.Contract.Spec` for
`lantern_compute_max_request_blob_sidecars` (`docs/reference/networking.md`, `Role: L1`).

Computes `MAX_REQUEST_BLOCKS_DENEB * MAX_BLOBS_PER_BLOCK` (`deneb`) or
`MAX_REQUEST_BLOCKS_DENEB * MAX_BLOBS_PER_BLOCK_ELECTRA` (`electra`) using
`EthLib.Consensus.computeMaxRequestBlobSidecars`, returning `LANTERN_INVALID_OVERFLOW` (`4`)
when the product does not fit in a `u64`.
-/
namespace Lantern.Reference.ComputeMaxRequestBlobSidecars

open Lantern.Reference
open Lantern.Contract
open Lantern.Models

/-- `Config` field byte offsets and total size (`include/lantern.inc`). -/
def CONFIG_MAX_BLOBS_PER_BLOCK_ELECTRA : Nat := 208
def CONFIG_MAX_REQUEST_BLOCKS_DENEB : Nat := 320
def CONFIG_MAX_BLOBS_PER_BLOCK : Nat := 920
def CONFIG_SIZE : Nat := 1928

/-- ABI and fork arguments for `lantern_compute_max_request_blob_sidecars(config, out)`. -/
structure Args where
  fork : Fork
  config : Nat
  out : Nat
  deriving DecidableEq, Repr

/-- Pointer arguments in core ABI order (`config`, `out`). -/
def argsList (a : Args) : List Nat := [a.config, a.out]

/-- Byte offset of the fork-selected blob-per-block limit inside `Config`. -/
def limitOffset : Fork → Nat
  | .electra => CONFIG_MAX_BLOBS_PER_BLOCK_ELECTRA
  | _ => CONFIG_MAX_BLOBS_PER_BLOCK

private theorem readLE_lt (m : Memory) (a : Nat) : ∀ w, readLE m a w < 256 ^ w
  | 0 => by simp [readLE]
  | w + 1 => by
    have ih := readLE_lt m (a + 1) w
    have hb : (byteAt m a).toNat < 256 := (byteAt m a).toBitVec.isLt
    simp only [readLE, Nat.pow_succ]
    omega

theorem u64At_lt (m : Memory) (a : Nat) : u64At m a < 2 ^ 64 := by
  have h := readLE_lt m a 8
  have e : (256 : Nat) ^ 8 = 2 ^ 64 := by decide
  rwa [e] at h

/-- `MAX_REQUEST_BLOCKS_DENEB` read from `config` at offset `320`. -/
def maxRequestBlocksDeneb (m : Memory) (a : Args) : Nat :=
  u64At m (a.config + CONFIG_MAX_REQUEST_BLOCKS_DENEB)

/-- `MAX_BLOBS_PER_BLOCK` (`deneb`, offset `920`) or `MAX_BLOBS_PER_BLOCK_ELECTRA` (`electra`, offset `208`). -/
def maxBlobsPerBlock (m : Memory) (a : Args) : Nat :=
  u64At m (a.config + limitOffset a.fork)

/-- Exact mathematical product in `Nat`. -/
def prodNat (m : Memory) (a : Args) : Nat :=
  maxRequestBlocksDeneb m a * maxBlobsPerBlock m a

/-- Construct an `EthLib.Consensus.Config` carrying the memory fields read by this function. -/
def configAt (m : Memory) (a : Nat) : EthLib.Consensus.Config :=
  { EthLib.Consensus.Config.mainnet with
    MAX_REQUEST_BLOCKS_DENEB := UInt64.ofNat (u64At m (a + CONFIG_MAX_REQUEST_BLOCKS_DENEB))
    MAX_BLOBS_PER_BLOCK := UInt64.ofNat (u64At m (a + CONFIG_MAX_BLOBS_PER_BLOCK))
    MAX_BLOBS_PER_BLOCK_ELECTRA := UInt64.ofNat (u64At m (a + CONFIG_MAX_BLOBS_PER_BLOCK_ELECTRA)) }

/-- EthLib reference result with checked `UInt64` overflow reporting. -/
def ref (m : Memory) (a : Args) : Except EthLib.Base.ArithError Nat :=
  if prodNat m a < 2 ^ 64 then
    .ok (EthLib.Consensus.computeMaxRequestBlobSidecars (configAt m a.config) (forkToEthLib a.fork)).toNat
  else
    .error .overflow

private theorem blobSidecarLimit_deneb (m : Memory) (a : Nat) :
    EthLib.Consensus.blobSidecarLimit (configAt m a) (forkToEthLib .deneb) =
      UInt64.ofNat (u64At m (a + CONFIG_MAX_BLOBS_PER_BLOCK)) := by
  have hlt : ¬(EthLib.Base.Fork.pectra ≤ forkToEthLib .deneb) := by decide
  simp [EthLib.Consensus.blobSidecarLimit, hlt, configAt]

private theorem blobSidecarLimit_electra (m : Memory) (a : Nat) :
    EthLib.Consensus.blobSidecarLimit (configAt m a) (forkToEthLib .electra) =
      UInt64.ofNat (u64At m (a + CONFIG_MAX_BLOBS_PER_BLOCK_ELECTRA)) := by
  have hle : EthLib.Base.Fork.pectra ≤ forkToEthLib .electra := by decide
  simp [EthLib.Consensus.blobSidecarLimit, hle, configAt]

theorem ref_eq_ok {m : Memory} {a : Args}
    (hfk : a.fork = .deneb ∨ a.fork = .electra) (hlt : prodNat m a < 2 ^ 64) :
    ref m a = .ok (prodNat m a) := by
  unfold ref
  simp only [hlt, ↓reduceIte, Except.ok.injEq]
  unfold EthLib.Consensus.computeMaxRequestBlobSidecars
  have hreq : (configAt m a.config).MAX_REQUEST_BLOCKS_DENEB =
      UInt64.ofNat (maxRequestBlocksDeneb m a) := rfl
  have hreqNat : (UInt64.ofNat (maxRequestBlocksDeneb m a)).toNat = maxRequestBlocksDeneb m a :=
    UInt64.toNat_ofNat_of_lt' (u64At_lt m _)
  have hlimNat : (UInt64.ofNat (maxBlobsPerBlock m a)).toNat = maxBlobsPerBlock m a :=
    UInt64.toNat_ofNat_of_lt' (u64At_lt m _)
  rcases hfk with hden | hel
  · rw [hden, hreq, blobSidecarLimit_deneb]
    change (UInt64.ofNat (maxRequestBlocksDeneb m a) *
      UInt64.ofNat (u64At m (a.config + CONFIG_MAX_BLOBS_PER_BLOCK))).toNat = _
    have hlim : u64At m (a.config + CONFIG_MAX_BLOBS_PER_BLOCK) = maxBlobsPerBlock m a := by
      simp [maxBlobsPerBlock, hden, limitOffset]
    rw [hlim, UInt64.toNat_mul, hreqNat, hlimNat]
    exact Nat.mod_eq_of_lt hlt
  · rw [hel, hreq, blobSidecarLimit_electra]
    change (UInt64.ofNat (maxRequestBlocksDeneb m a) *
      UInt64.ofNat (u64At m (a.config + CONFIG_MAX_BLOBS_PER_BLOCK_ELECTRA))).toNat = _
    have hlim : u64At m (a.config + CONFIG_MAX_BLOBS_PER_BLOCK_ELECTRA) = maxBlobsPerBlock m a := by
      simp [maxBlobsPerBlock, hel, limitOffset]
    rw [hlim, UInt64.toNat_mul, hreqNat, hlimNat]
    exact Nat.mod_eq_of_lt hlt

theorem ref_eq_overflow {m : Memory} {a : Args} (hge : 2 ^ 64 ≤ prodNat m a) :
    ref m a = .error .overflow := by
  unfold ref
  have hnot : ¬(prodNat m a < 2 ^ 64) := by omega
  simp [hnot]

/-- Caller must:
- `fork` is `.deneb` or `.electra` (where `lantern_compute_max_request_blob_sidecars` is built).
- `config` points to an 8-byte aligned, non-wrapping `CONFIG_SIZE`-byte `Config` buffer.
- `out` points to an 8-byte aligned, non-wrapping 8-byte `u64` output buffer.
- `config` and `out` are byte-disjoint. -/
def entry (_m : Memory) (a : Args) : Prop :=
  (a.fork = .deneb ∨ a.fork = .electra) ∧
  a.config % 8 = 0 ∧ Fits a.config CONFIG_SIZE ∧
  a.out % 8 = 0 ∧ Fits a.out 8 ∧
  Apart a.config CONFIG_SIZE a.out 8

def readable (_m : Memory) (a : Args) (p : Address) : Prop :=
  Within a.config CONFIG_SIZE p

def writable (_m : Memory) (a : Args) (p : Address) : Prop :=
  Within a.out 8 p

def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  match ref m a with
  | .ok outVal => status = Status.OK ∧ HoldsU64 m' a.out outVal
  | .error .overflow => status = Status.INVALID_OVERFLOW
  | .error _ => False

theorem result_no_overflow {m : Memory} {a : Args} {status : Nat} {m' : Memory}
    (hfk : a.fork = .deneb ∨ a.fork = .electra) (hlt : prodNat m a < 2 ^ 64) :
    result m a status m' ↔ status = Status.OK ∧ HoldsU64 m' a.out (prodNat m a) := by
  unfold result
  rw [ref_eq_ok hfk hlt]

theorem result_overflow {m : Memory} {a : Args} {status : Nat} {m' : Memory}
    (hge : 2 ^ 64 ≤ prodNat m a) :
    result m a status m' ↔ status = Status.INVALID_OVERFLOW := by
  unfold result
  rw [ref_eq_overflow hge]

/-- Documented stack bound per ISA (`docs/reference/networking.md`). -/
def stackBytes : Isa → Nat
  | .x86_64 => 8
  | .arm64 => 0
  | .riscv64 => 0

/-- ISA-independent contract for `lantern_compute_max_request_blob_sidecars`. -/
def spec : Spec Args where
  name := "lantern_compute_max_request_blob_sidecars"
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
  by_cases hlt : prodNat m a < 2 ^ 64
  · rw [result_no_overflow hent.1 hlt] at hres
    rw [hres.1]; decide
  · rw [result_overflow (by omega)] at hres
    rw [hres]; decide

end Lantern.Reference.ComputeMaxRequestBlobSidecars
