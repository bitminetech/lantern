import EthLib.Consensus.DepositTree
import LanternReference.Common
import LanternReference.Sha256Short

/-!
EthLib-backed Lean reference and `Lantern.Contract.Spec` for `lantern_merkle_add`
(`docs/reference/genesis.md`, Role L0, `phase0..phase0` × `mainnet`/`minimal`,
calls `lantern_sha256_short`).

Signature: `lantern_merkle_add(tree, leaf) -> status`
- `tree`: 8-byte aligned state buffer (`8 + 32 * MERKLE_DEPTH = 1288` bytes):
  `u64` leaf count at offset `0`, followed by `MERKLE_DEPTH = 40` 32-byte branch nodes.
- `leaf`: 8-byte aligned input buffer of 32 bytes.
-/
namespace Lantern.Reference.MerkleAdd

open Lantern.Reference
open Lantern.Contract
open Lantern.Models

/-- Depth of the shared Merkle frontier (`asm/core/*/genesis.s`: `MERKLE_DEPTH = 40`). -/
def MERKLE_DEPTH : Nat := 40

/-- Byte size of a `MerkleTree` state buffer (`8 + 32 * MERKLE_DEPTH = 1288`). -/
def TREE_BYTES : Nat := 8 + 32 * MERKLE_DEPTH

/-- ABI arguments of `lantern_merkle_add(tree, leaf)`. -/
structure Args where
  tree : Nat
  leaf : Nat
  deriving DecidableEq, Repr

/-- Register-order argument list for `Lantern.Proofs.<ISA>.Contract`. -/
def argsList (a : Args) : List Nat := [a.tree, a.leaf]

/-- Caller must:
- `tree` is an 8-byte aligned, non-wrapping `1288`-byte state buffer (`tree % 8 = 0`, `Fits tree TREE_BYTES`).
- `leaf` is an 8-byte aligned, non-wrapping `32`-byte input buffer (`leaf % 8 = 0`, `Fits leaf 32`).
- `tree` and `leaf` are byte-disjoint (`Apart tree TREE_BYTES leaf 32`). -/
def entry (_m : Memory) (a : Args) : Prop :=
  a.tree % 8 = 0 ∧ Fits a.tree TREE_BYTES ∧
  a.leaf % 8 = 0 ∧ Fits a.leaf 32 ∧
  Apart a.tree TREE_BYTES a.leaf 32

/-- Declared readable footprint: `tree` and `leaf`. -/
def readable (_m : Memory) (a : Args) (p : Address) : Prop :=
  Within a.tree TREE_BYTES p ∨ Within a.leaf 32 p

/-- Declared writable footprint: `tree`. -/
def writable (_m : Memory) (a : Args) (p : Address) : Prop :=
  Within a.tree TREE_BYTES p

/-- EthLib 32-byte Merkle node type. -/
abbrev Root := EthLib.Consensus.Root

/-- Read 32 bytes at `a` as an `EthLib.Consensus.Root`. -/
def rootAt (m : Memory) (a : Nat) : Root :=
  Vector.ofFn fun i => byteAt m (a + i.val)

/-- Memory `[a, a + 32)` holds the 32 bytes of `r`. -/
def HoldsRoot (m : Memory) (a : Nat) (r : Root) : Prop :=
  HoldsBytes m a ⟨r.toArray⟩

/-- Read the 40 branch entries from `tree + 8`. -/
def readBranch (m : Memory) (tree : Nat) : Vector Root MERKLE_DEPTH :=
  Vector.ofFn fun i => rootAt m (tree + 8 + 32 * i.val)

/-- Incremental Merkle frontier update using `EthLib.Consensus.DepositMerkleTree.hashPair`,
structurally recursive on remaining loop budget `rem`. -/
def climbLoop (branch : Vector Root MERKLE_DEPTH) (level : Nat) :
    Nat → Nat → Root → Vector Root MERKLE_DEPTH
  | 0, _, _ => branch
  | rem + 1, size, node =>
    if h : level < MERKLE_DEPTH then
      if size % 2 = 1 then
        branch.set level node h
      else
        climbLoop branch (level + 1) rem (size / 2)
          (EthLib.Consensus.DepositMerkleTree.hashPair branch[level] node)
    else
      branch

/-- Number of `lantern_sha256_short` calls executed by `climbLoop`. -/
def climbCalls (level : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | rem + 1, size =>
    if level < MERKLE_DEPTH then
      if size % 2 = 1 then 0 else 1 + climbCalls (level + 1) rem (size / 2)
    else
      0

/-- Updated `u64` leaf count written to `tree[0..8)`. -/
def expectedSize (m : Memory) (tree : Nat) : Nat :=
  (u64At m tree + 1) % 2 ^ 64

/-- Updated 40-entry branch table written to `tree[8..1288)`. -/
def expectedBranch (m : Memory) (tree leaf : Nat) : Vector Root MERKLE_DEPTH :=
  climbLoop (readBranch m tree) 0 MERKLE_DEPTH (expectedSize m tree) (rootAt m leaf)

/-- Reference behaviour: updates `tree`'s leaf count to `(oldSize + 1) mod 2^64` and its branch
nodes via `climbLoop` (`EthLib.Consensus.DepositMerkleTree.hashPair`) and returns `LANTERN_OK`. -/
def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  status = Status.OK ∧ HoldsU64 m' a.tree (expectedSize m a.tree) ∧
  ∀ i : Fin MERKLE_DEPTH, HoldsRoot m' (a.tree + 8 + 32 * i.val) (expectedBranch m a.tree a.leaf)[i]

/-- Documented stack bound per ISA (`own_frame + Sha256Short.stackBound`). -/
def stackBytes : Isa → Nat
  | .x86_64 => 864
  | .arm64 => 768
  | .riscv64 => 832

/-- ISA-independent contract for `lantern_merkle_add` (`ARCHITECTURE.md` section 8). -/
def spec : Spec Args where
  name := "lantern_merkle_add"
  entry := entry
  readable := readable
  writable := writable
  state := writable
  resourceFootprint := fun _ _ _ => False
  result := result
  sufficient := fun _ _ => True
  secret := fun _ _ _ => False
  callees := ["lantern_sha256_short", "crypto_sha256"]
  effects := fun _ _ _ effs => effs = []
  stackBound isa _ _ := stackBytes isa

/-- The fixed-size arguments have no sizing failure. -/
theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro _ _ _ _ _ _ h
  rw [h.1]
  decide

/-! ## Root / SHA-256 / `climbLoop` Helper Lemmas -/

private theorem rootAt_bytes (m : Memory) (a : Nat) :
    (⟨(rootAt m a).toArray⟩ : ByteArray) = bytesAt m a 32 := by
  unfold rootAt bytesAt
  apply congrArg ByteArray.mk
  apply Array.ext
  · simp
  · intro i hi1 hi2
    simp

theorem rootAt_holdsRoot (m : Memory) (a : Nat) : HoldsRoot m a (rootAt m a) := by
  rw [HoldsRoot, rootAt_bytes]
  intro i
  change byteAt m (a + i.val) = (bytesAt m a 32).data[i.val]'i.isLt
  simp [bytesAt]

theorem holdsRoot_congr {m₁ m₂ : Memory} {a : Nat} {r : Root}
    (hmem : ∀ i < 32, m₁ (addr (a + i)) = m₂ (addr (a + i))) :
    HoldsRoot m₁ a r → HoldsRoot m₂ a r := by
  intro h i
  have hi : i.val < 32 := by
    have hlt := i.isLt
    simpa [ByteArray.size] using hlt
  have hbi := h i
  have hbyte : byteAt m₂ (a + i.val) = byteAt m₁ (a + i.val) := by
    unfold byteAt
    exact congrArg UInt8.ofBitVec (hmem i.val hi).symm
  rwa [hbyte]

theorem holdsRoot_iff_bytesAt (m : Memory) (a : Nat) (r : Root) :
    HoldsRoot m a r ↔ bytesAt m a 32 = ⟨r.toArray⟩ := by
  constructor
  · intro h
    unfold bytesAt
    apply congrArg ByteArray.mk
    apply Array.ext
    · simp
    · intro i hi1 hi2
      have hi : i < 32 := by simpa using hi1
      have hsz : i < (⟨r.toArray⟩ : ByteArray).size := by simpa [ByteArray.size] using hi
      have hget := h ⟨i, hsz⟩
      change byteAt m (a + i) = r.toArray[i]'(by simp [hi]) at hget
      simpa using hget
  · intro h i
    have hi : i.val < 32 := by
      have hlt := i.isLt
      simpa [ByteArray.size] using hlt
    have hget : (bytesAt m a 32)[i.val]'(by rw [bytesAt_size]; exact hi) =
        (⟨r.toArray⟩ : ByteArray)[i] := by
      congr 1
    change byteAt m (a + i.val) = (⟨r.toArray⟩ : ByteArray)[i]
    have hget' : (bytesAt m a 32).data[i.val]'(by change i.val < (bytesAt m a 32).size; rw [bytesAt_size]; exact hi) =
        (⟨r.toArray⟩ : ByteArray)[i] := hget
    simpa [bytesAt] using hget'

theorem hashPair_eq_sha256Digest (m : Memory) (bufAddr lenAddr outAddr : Nat) (left right : Root)
    (hLen : u64At m lenAddr = 64) (hl : HoldsRoot m bufAddr left)
    (hr : HoldsRoot m (bufAddr + 32) right) :
    Sha256Short.sha256Digest m ⟨bufAddr, lenAddr, outAddr⟩ =
      ⟨(EthLib.Consensus.DepositMerkleTree.hashPair left right).toArray⟩ := by
  have hl' : bytesAt m bufAddr 32 = ⟨left.toArray⟩ := (holdsRoot_iff_bytesAt m bufAddr left).mp hl
  have hr' : bytesAt m (bufAddr + 32) 32 = ⟨right.toArray⟩ := (holdsRoot_iff_bytesAt m (bufAddr + 32) right).mp hr
  have hcat : bytesAt m bufAddr 64 = ⟨left.toArray⟩ ++ ⟨right.toArray⟩ := by
    rw [← hl', ← hr']
    unfold bytesAt
    apply congrArg ByteArray.mk
    apply Array.ext
    · simp
    · intro i hi1 hi2
      have hi : i < 64 := by simpa using hi1
      simp only [List.getElem_toArray, List.getElem_map, List.getElem_range]
      by_cases hlt : i < 32
      · have hszL : i < ((List.range 32).map fun j => byteAt m (bufAddr + j)).length := by simpa using hlt
        change byteAt m (bufAddr + i) =
          (((List.range 32).map fun j => byteAt m (bufAddr + j)) ++
           ((List.range 32).map fun j => byteAt m (bufAddr + 32 + j)))[i]'(by simpa using hi2)
        rw [List.getElem_append_left hszL]
        simp
      · have hge : ((List.range 32).map fun j => byteAt m (bufAddr + j)).length ≤ i := by simp; omega
        change byteAt m (bufAddr + i) =
          (((List.range 32).map fun j => byteAt m (bufAddr + j)) ++
           ((List.range 32).map fun j => byteAt m (bufAddr + 32 + j)))[i]'(by simpa using hi2)
        rw [List.getElem_append_right hge]
        simp [show bufAddr + 32 + (i - 32) = bufAddr + i by omega]
  unfold Sha256Short.sha256Digest ExternalBridge.digestToBytes
    EthLib.Consensus.DepositMerkleTree.hashPair EthLib.Serialization.Ssz.combine
    EthLib.Cryptography.Hash.Sha256.hash32
  rw [show (Sha256Short.Args.mk bufAddr lenAddr outAddr).byteCount m = 64 from hLen, hcat]
  rfl

theorem holdsRoot_of_sha256Short (m : Memory) (bufAddr lenAddr outAddr : Nat) (left right : Root)
    (hLen : u64At m lenAddr = 64) (hl : HoldsRoot m bufAddr left)
    (hr : HoldsRoot m (bufAddr + 32) right)
    (m' : Memory) (hout : HoldsBytes m' outAddr (Sha256Short.sha256Digest m ⟨bufAddr, lenAddr, outAddr⟩)) :
    HoldsRoot m' outAddr (EthLib.Consensus.DepositMerkleTree.hashPair left right) := by
  unfold HoldsRoot
  rwa [← hashPair_eq_sha256Digest m bufAddr lenAddr outAddr left right hLen hl hr]

theorem readBranch_get (m : Memory) (tree : Nat) (i : Fin MERKLE_DEPTH) :
    (readBranch m tree)[i] = rootAt m (tree + 8 + 32 * i.val) := by
  simp [readBranch]

@[simp] theorem climbLoop_zero (branch : Vector Root MERKLE_DEPTH) (level size : Nat) (node : Root) :
    climbLoop branch level 0 size node = branch := rfl

theorem climbLoop_step_odd (branch : Vector Root MERKLE_DEPTH) (level rem size : Nat) (node : Root)
    (hl : level < MERKLE_DEPTH) (hodd : size % 2 = 1) :
    climbLoop branch level (rem + 1) size node = branch.set level node hl := by
  simp [climbLoop, hl, hodd]

theorem climbLoop_step_even (branch : Vector Root MERKLE_DEPTH) (level rem size : Nat) (node : Root)
    (hl : level < MERKLE_DEPTH) (heven : size % 2 = 0) :
    climbLoop branch level (rem + 1) size node =
      climbLoop branch (level + 1) rem (size / 2)
        (EthLib.Consensus.DepositMerkleTree.hashPair branch[level] node) := by
  have hne : size % 2 ≠ 1 := by omega
  simp [climbLoop, hl, hne]

theorem climbCalls_le (level rem size : Nat) : climbCalls level rem size ≤ rem := by
  induction rem generalizing level size with
  | zero => simp [climbCalls]
  | succ rem ih =>
    unfold climbCalls
    split
    · split
      · omega
      · have := ih (level + 1) (size / 2); omega
    · omega

end Lantern.Reference.MerkleAdd
