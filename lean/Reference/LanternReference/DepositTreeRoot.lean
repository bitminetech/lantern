import EthLib.Consensus.DepositTree
import LanternReference.Common
import LanternReference.E1Hash2

/-!
EthLib-backed Lean reference and `Lantern.Contract.Spec` for `lantern_deposit_tree_root`
(`docs/reference/eth1.md`, Role L0, `common`, calls `lantern_e1_hash2`).

Signature: `lantern_deposit_tree_root(tree, out) -> status`
- `tree`: 8-byte aligned input pointer to `DepositTree` (`1032` bytes: `u64 count` + `32` `Root`s)
- `out`: 8-byte aligned output pointer to 32-byte `Root`
-/
namespace Lantern.Reference.DepositTreeRoot

open Lantern.Reference
open Lantern.Reference.ExternalBridge
open Lantern.Contract
open EthLib.Consensus
open EthLib.Serialization.Ssz

/-- ABI arguments of `lantern_deposit_tree_root(tree, out)`. -/
structure Args where
  tree : Nat
  out : Nat
  deriving DecidableEq, Repr

/-- Register-order argument list for `Lantern.Proofs.<ISA>.Contract`. -/
def argsList (a : Args) : List Nat := [a.tree, a.out]

/-- Byte size of `DepositTree` (`8 + 32 * DEPOSIT_CONTRACT_TREE_DEPTH = 1032`). -/
def depositTreeBytes : Nat := 8 + 32 * DEPOSIT_CONTRACT_TREE_DEPTH.toNat

theorem depositTreeBytes_eq : depositTreeBytes = 1032 := rfl

/-- Caller must:
- `tree` is an 8-byte aligned, non-wrapping `DepositTree` buffer (`tree % 8 = 0`, `Fits tree 1032`).
- `out` is an 8-byte aligned, non-wrapping 32-byte output buffer (`out % 8 = 0`, `Fits out 32`),
  byte-disjoint from `tree` (`Apart tree 1032 out 32`). -/
def entry (_m : Memory) (a : Args) : Prop :=
  a.tree % 8 = 0 ∧ Fits a.tree 1032 ∧
  a.out % 8 = 0 ∧ Fits a.out 32 ∧
  Apart a.tree 1032 a.out 32

/-- Declared readable footprint: the 1032-byte `DepositTree` input buffer. -/
def readable (_m : Memory) (a : Args) (p : Address) : Prop :=
  Within a.tree 1032 p

/-- Declared writable footprint: the 32-byte `out` output buffer. -/
def writable (_m : Memory) (a : Args) (p : Address) : Prop :=
  Within a.out 32 p

/-- Leaf count stored at offset 0 of `DepositTree`. -/
def countAt (m : Memory) (treeAddr : Nat) : Nat :=
  readLE m treeAddr 8

/-- `i`-th branch root (`0 ≤ i < 32`) stored at `treeAddr + 8 + 32 * i`. -/
def branchAt (m : Memory) (treeAddr i : Nat) : Root :=
  Vector.ofFn fun j => byteAt m (treeAddr + 8 + 32 * i + j.val)

/-- Finalized subtree roots (MSB-first, matching `DepositTreeSnapshot.finalized`) selected by
the low 32 bits of `countAt m treeAddr`. -/
def finalizedRoots (m : Memory) (treeAddr : Nat) : List Root :=
  (((List.range 32).filter fun i => (countAt m treeAddr).testBit i).map (branchAt m treeAddr)).reverse

/-- Decode the sparse tree from the branch roots, starting at the first empty leaf.
A set bit places the stored complete subtree to the left of the active path.
A clear bit places an all-zero subtree to the right. -/
def sparseTree (branch : Nat → Root) (count : Nat) : Nat → DepositMerkleTree
  | 0 => .zero 0
  | h + 1 =>
    if count.testBit h then
      .node (.finalized (2 ^ h) (branch h)) (sparseTree branch count h)
    else
      .node (sparseTree branch count h) (.zero h)

/-- Decode the branch roots through the 32 levels of the deposit tree. The
full u64 count is preserved for EthLib's count mix-in. -/
def ethLibTree (m : Memory) (treeAddr : Nat) : DepositTree :=
  let count := countAt m treeAddr
  ⟨sparseTree (branchAt m treeAddr) count DEPOSIT_CONTRACT_TREE_DEPTH.toNat, count, none⟩

/-- The deposit root computed by pinned EthLib for the ABI tree at `treeAddr`.
The result theorem proves that the fallback is unreachable for any u64 count. -/
def depositTreeRoot (m : Memory) (treeAddr : Nat) : Root :=
  match (ethLibTree m treeAddr).getRoot with
  | .ok out => out
  | .error _ => DepositMerkleTree.zeroNode 0

/-- 32-byte `ByteArray` view of `depositTreeRoot`. -/
def depositTreeRootBytes (m : Memory) (a : Args) : ByteArray :=
  ⟨(depositTreeRoot m a.tree).toArray⟩

theorem depositTreeRootBytes_size (m : Memory) (a : Args) :
    (depositTreeRootBytes m a).size = 32 := by
  unfold depositTreeRootBytes
  change (depositTreeRoot m a.tree).toArray.size = 32
  exact (depositTreeRoot m a.tree).size_toArray

/-- Reference behaviour: always returns `LANTERN_OK` (`0`) and writes `depositTreeRootBytes m a` to `out`. -/
def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  status = Status.OK ∧ HoldsBytes m' a.out (depositTreeRootBytes m a)

/-- ISA-independent contract for `lantern_deposit_tree_root` (`ARCHITECTURE.md` section 8). -/
def spec : Spec Args where
  name := "lantern_deposit_tree_root"
  entry := entry
  readable := readable
  writable := writable
  state := fun _ _ _ => False
  resourceFootprint := fun _ _ _ => False
  result := result
  sufficient := fun _ _ => True
  secret := fun _ _ _ => False
  callees := ["lantern_e1_hash2", "crypto_sha256"]
  effects := fun _ _ _ effs => effs = []
  stackBound
    | .x86_64, _, _ => 816
    | .arm64, _, _ => 720
    | .riscv64, _, _ => 784

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro _ _ _ _ _ _ h
  rw [h.1]
  decide

/-! ## EthLib Equivalence & Imperative Loop Lemmas -/

/-- `ByteArray`-level pair hash matching `E1Hash2.hashPairDigest`. -/
def hashPairBytes (l r : ByteArray) : ByteArray :=
  digestToBytes (EthLib.Cryptography.Hash.Sha256.hash32 (l ++ r))

theorem hashPairBytes_size (l r : ByteArray) : (hashPairBytes l r).size = 32 := by
  unfold hashPairBytes digestToBytes
  exact (EthLib.Cryptography.Hash.Sha256.hash32 (l ++ r)).size_toArray

private theorem hashPair_bytes (l r : Root) :
    (⟨(DepositMerkleTree.hashPair l r).toArray⟩ : ByteArray) =
      hashPairBytes ⟨l.toArray⟩ ⟨r.toArray⟩ := by
  unfold DepositMerkleTree.hashPair hashPairBytes digestToBytes EthLib.Cryptography.Hash.Sha256.hash32
  dsimp only [Vector.toArray_mk]
  rw [show EthLib.Serialization.Ssz.combine ⟨l.toArray⟩ ⟨r.toArray⟩ =
    EthLib.Cryptography.Hash.Sha256.hash (⟨l.toArray⟩ ++ ⟨r.toArray⟩) from rfl]

private theorem root_ext_bytes {r1 r2 : Root}
    (h : (⟨r1.toArray⟩ : ByteArray) = ⟨r2.toArray⟩) : r1 = r2 := by
  have ha : r1.toArray = r2.toArray := congrArg ByteArray.data h
  exact Vector.ext fun i hi => by
    have hq := congrArg (fun a : Array UInt8 => a[i]?) ha
    simpa [hi] using hq

/-- Structural invariant of `zeroRootM` recording table entries up to `maxZeroDepth`. -/
private def zeroRecord (left right : Bytes) : StateM (Array Bytes) Bytes :=
  modifyGet fun table => let parent := combine left right; (parent, table.push parent)

private theorem array_getElem?_push_lt {α : Type} (a : Array α) (x : α) (k : Nat) (hk : k < a.size) :
    (a.push x)[k]? = a[k]? := by
  rw [Array.getElem?_push_lt hk, Array.getElem?_eq_getElem hk]

private theorem zeroRootM_run_spec (n : Nat) :
    ∀ acc : Array Bytes, acc.size ≥ 1 →
      (∀ k, k < acc.size → acc[k]! = zeroRoot combine zeroChunk k) →
      let res := (zeroRootM zeroRecord zeroChunk n).run acc
      res.1 = zeroRoot combine zeroChunk n ∧
      res.2.size = acc.size + n ∧
      (∀ k, k < acc.size → res.2[k]? = acc[k]?) ∧
      (∀ j, j < n → res.2[acc.size + j]? = some (zeroRoot combine zeroChunk (j + 1))) := by
  induction n with
  | zero =>
    intro acc _ _
    exact ⟨rfl, rfl, fun _ _ => rfl, fun _ hj => by omega⟩
  | succ m ih =>
    intro acc hsz hacc
    have hrec : (zeroRootM zeroRecord zeroChunk (m + 1)).run acc =
        let below := (zeroRootM zeroRecord zeroChunk m).run acc
        let parent := combine below.1 below.1
        (parent, below.2.push parent) := rfl
    rw [hrec]
    obtain ⟨h1, h2, h3, h4⟩ := ih acc hsz hacc
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hsucc : zeroRoot combine zeroChunk (m + 1) =
          combine (zeroRoot combine zeroChunk m) (zeroRoot combine zeroChunk m) := rfl
      dsimp only
      rw [hsucc, h1]
    · simp [h2, Nat.add_assoc]
    · intro k hk
      rw [array_getElem?_push_lt _ _ k (by omega)]
      exact h3 k hk
    · intro j hj
      by_cases hjm : j < m
      · rw [array_getElem?_push_lt _ _ (acc.size + j) (by omega)]
        exact h4 j hjm
      · have hjeq : j = m := by omega
        rw [hjeq]
        have hidx : acc.size + m = ((zeroRootM zeroRecord zeroChunk m).run acc).2.size := by omega
        rw [hidx, Array.getElem?_push_size, h1]
        rfl

private theorem zeroRoots_eq_zeroRoot (d : Nat) (hd : d ≤ maxZeroDepth) :
    zeroSubtree d = zeroRoot combine zeroChunk d := by
  have h0 : ∀ k, k < (#[zeroChunk] : Array Bytes).size →
      (#[zeroChunk] : Array Bytes)[k]! = zeroRoot combine zeroChunk k := by
    intro k hk
    simp at hk
    subst hk
    rfl
  obtain ⟨_, hsz, h3, h4⟩ := zeroRootM_run_spec maxZeroDepth #[zeroChunk] (by simp) h0
  unfold zeroSubtree zeroRoots
  change (match ((zeroRootM zeroRecord zeroChunk maxZeroDepth).run #[zeroChunk]).2[d]? with
    | some root => root
    | none => zeroRoot combine zeroChunk d) = zeroRoot combine zeroChunk d
  cases d with
  | zero =>
    have hlt : 0 < (#[zeroChunk] : Array Bytes).size := by simp
    have hq := h3 0 hlt
    simp at hq
    rw [hq]
    rfl
  | succ j =>
    have hj : j < maxZeroDepth := by omega
    have hq := h4 j hj
    simp only [Array.size_singleton] at hq
    rw [show 1 + j = j + 1 by omega] at hq
    rw [hq]

private theorem zeroRoot_size (d : Nat) : (zeroRoot combine zeroChunk d).size = 32 := by
  cases d with
  | zero => decide
  | succ k =>
    change (combine (zeroRoot combine zeroChunk k) (zeroRoot combine zeroChunk k)).size = 32
    rw [show combine (zeroRoot combine zeroChunk k) (zeroRoot combine zeroChunk k) =
      EthLib.Cryptography.Hash.Sha256.hash
        (zeroRoot combine zeroChunk k ++ zeroRoot combine zeroChunk k) from rfl]
    exact (EthLib.Cryptography.Hash.Sha256.hash32 _).size_toArray

private theorem byteArray_getElem?_lt (b : ByteArray) (i : Nat) (hi : i < b.size) :
    b[i]? = some (b.data[i]'hi) := by
  change b.data[i]? = some (b.data[i]'hi)
  exact Array.getElem?_eq_getElem hi

private theorem vector_ofFn_getD_bytes (b : ByteArray) (hsz : b.size = 32) :
    (⟨(Vector.ofFn fun i : Fin 32 => b[i.val]?.getD 0).toArray⟩ : ByteArray) = b := by
  apply congrArg ByteArray.mk
  apply Array.ext
  · simp [hsz]
  · intro i hi1 hi2
    have hi : i < 32 := by simpa using hi1
    have hbi : i < b.size := by omega
    have hq := byteArray_getElem?_lt b i hbi
    simp only [Vector.getElem_toArray, Vector.getElem_ofFn, hq, Option.getD_some]

private theorem zeroNode_bytes_eq (k : Nat) (hk : k ≤ 64) :
    (⟨(DepositMerkleTree.zeroNode k).toArray⟩ : ByteArray) = zeroRoot combine zeroChunk k := by
  unfold DepositMerkleTree.zeroNode
  rw [zeroRoots_eq_zeroRoot k hk]
  exact vector_ofFn_getD_bytes _ (zeroRoot_size k)

theorem zeroNode_zero_bytes :
    (⟨(DepositMerkleTree.zeroNode 0).toArray⟩ : ByteArray) = ⟨Array.replicate 32 0⟩ := by
  rw [zeroNode_bytes_eq 0 (by decide)]
  rfl

theorem zeroNode_succ (h : Nat) (hh : h < 64) :
    DepositMerkleTree.zeroNode (h + 1) =
      DepositMerkleTree.hashPair (DepositMerkleTree.zeroNode h) (DepositMerkleTree.zeroNode h) := by
  apply root_ext_bytes
  rw [hashPair_bytes, zeroNode_bytes_eq (h + 1) (by omega), zeroNode_bytes_eq h (by omega)]
  unfold hashPairBytes digestToBytes EthLib.Cryptography.Hash.Sha256.hash32
  change zeroRoot combine zeroChunk (h + 1) =
    EthLib.Cryptography.Hash.Sha256.hash (zeroRoot combine zeroChunk h ++ zeroRoot combine zeroChunk h)
  rfl

/-- 32-byte little-endian count word matching `DepositMerkleTree.countWord` for `c < 2^64`. -/
def u64WordBytes (c : Nat) : ByteArray :=
  u64Bytes c ++ ⟨Array.replicate 24 0⟩

theorem u64WordBytes_size (c : Nat) : (u64WordBytes c).size = 32 := by
  unfold u64WordBytes u64Bytes
  rw [ByteArray.size_append]
  change (Array.ofFn (n := 8) fun i => UInt8.ofNat (c / 256 ^ i.val)).size +
    (Array.replicate 24 (0 : UInt8)).size = 32
  rw [Array.size_ofFn, Array.size_replicate]

private theorem uintBytes_32_size (c : Nat) : (uintBytes 32 c).size = 32 := by
  change (EthLib.Base.ByteOrder.toLE 32 c).toArray.size = 32
  exact Vector.size_toArray _

private theorem uintBytes_32_getElem (c i : Nat) (hi : i < 32) :
    (uintBytes 32 c).data[i]'(by change i < (uintBytes 32 c).size; rw [uintBytes_32_size]; exact hi) =
      UInt8.ofNat (c / 256 ^ i) := by
  have h1 : (Vector.ofFn fun j : Fin 32 => UInt8.ofNat (c >>> (8 * j.val))).toArray[i]'(by rw [Vector.size_toArray]; exact hi) =
      UInt8.ofNat (c >>> (8 * i)) := by
    rw [Vector.getElem_toArray, Vector.getElem_ofFn]
  have h2 : (uintBytes 32 c).data[i]'(by change i < (uintBytes 32 c).size; rw [uintBytes_32_size]; exact hi) =
      (Vector.ofFn fun j : Fin 32 => UInt8.ofNat (c >>> (8 * j.val))).toArray[i]'(by rw [Vector.size_toArray]; exact hi) := rfl
  rw [h2, h1, Nat.shiftRight_eq_div_pow, show 2 ^ (8 * i) = (2 ^ 8) ^ i from Nat.pow_mul 2 8 i]

private theorem u64WordBytes_getElem (c i : Nat) (hc : c < 2 ^ 64) (hi : i < 32) :
    (u64WordBytes c)[i]'(by rw [u64WordBytes_size]; exact hi) = UInt8.ofNat (c / 256 ^ i) := by
  have h8sz : (u64Bytes c).size = 8 := by
    unfold u64Bytes
    change (Array.ofFn (n := 8) fun j => UInt8.ofNat (c / 256 ^ j.val)).size = 8
    exact Array.size_ofFn
  have h24sz : (⟨Array.replicate 24 0⟩ : ByteArray).size = 24 := by
    change (Array.replicate 24 (0 : UInt8)).size = 24
    exact Array.size_replicate
  have hlt : i < (u64Bytes c ++ ⟨Array.replicate 24 0⟩).size := by
    rw [ByteArray.size_append, h8sz, h24sz]; exact hi
  have heq : (u64WordBytes c)[i]'(by rw [u64WordBytes_size]; exact hi) =
      (u64Bytes c ++ ⟨Array.replicate 24 0⟩)[i]'hlt := rfl
  rw [heq]
  by_cases hi8 : i < 8
  · rw [ByteArray.getElem_append_left (by omega)]
    change (Array.ofFn (n := 8) fun j => UInt8.ofNat (c / 256 ^ j.val))[i]'(by rw [Array.size_ofFn]; exact hi8) = _
    rw [Array.getElem_ofFn]
  · rw [ByteArray.getElem_append_right (by omega)]
    have hsub : i - 8 < 24 := by omega
    have hpow : 2 ^ (8 * i) ≥ 2 ^ 64 := Nat.pow_le_pow_right (by omega) (by omega)
    have h256 : 256 ^ i = 2 ^ (8 * i) := by
      rw [show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_mul]
    have hdiv : c / 256 ^ i = 0 := Nat.div_eq_of_lt (by omega)
    rw [hdiv]
    change (Array.replicate 24 (0 : UInt8))[i - 8]'(by rw [Array.size_replicate]; exact hsub) = UInt8.ofNat 0
    rw [Array.getElem_replicate]
    rfl

theorem countWord_u64 (c : Nat) (hc : c < 2 ^ 64) :
    ∃ w : Root, DepositMerkleTree.countWord c = .ok w ∧ (⟨w.toArray⟩ : ByteArray) = u64WordBytes c := by
  have hlt : c < 2 ^ bitsPerChunk := by
    have : (2 : Nat) ^ 64 ≤ 2 ^ bitsPerChunk := Nat.pow_le_pow_right (by omega) (by decide)
    omega
  have hnot : ¬(2 ^ bitsPerChunk ≤ c) := by omega
  have hlen : lengthWord c = .ok (uintBytes bytesPerChunk c) := by
    unfold lengthWord
    rw [ite_eq_right hnot]
    rfl
  have hsz : (uintBytes bytesPerChunk c).size = 32 := uintBytes_32_size c
  refine ⟨⟨(uintBytes bytesPerChunk c).data, hsz⟩, ?_, ?_⟩
  · unfold DepositMerkleTree.countWord
    rw [hlen]
    simp [hsz]
  · apply congrArg ByteArray.mk
    apply Array.ext
    · change (uintBytes bytesPerChunk c).size = (u64WordBytes c).size
      rw [hsz, u64WordBytes_size]
    · intro i hi1 hi2
      have hi : i < 32 := by
        change i < (uintBytes bytesPerChunk c).size at hi1
        rw [hsz] at hi1
        exact hi1
      change (uintBytes 32 c).data[i]'(by change i < (uintBytes 32 c).size; rw [uintBytes_32_size]; exact hi) =
        (u64WordBytes c)[i]'(by rw [u64WordBytes_size]; exact hi)
      rw [uintBytes_32_getElem c i hi, u64WordBytes_getElem c i hc hi]

/-- Iterative 32-round Merkle climb state matching `lantern_deposit_tree_root`. -/
def loopStep (m : Memory) (treeAddr h : Nat) (state : ByteArray × ByteArray × Nat) :
    ByteArray × ByteArray × Nat :=
  let (node, zeroHash, size) := state
  let node' :=
    if size % 2 = 1 then hashPairBytes (bytesAt m (treeAddr + 8 + 32 * h) 32) node
    else hashPairBytes node zeroHash
  let zero' := hashPairBytes zeroHash zeroHash
  (node', zero', size / 2)

def loopRun (m : Memory) (treeAddr : Nat) : Nat → ByteArray × ByteArray × Nat
  | 0 => (⟨Array.replicate 32 0⟩, ⟨Array.replicate 32 0⟩, countAt m treeAddr)
  | h + 1 => loopStep m treeAddr h (loopRun m treeAddr h)

theorem loopRun_sizes (m : Memory) (treeAddr : Nat) :
    ∀ h, (loopRun m treeAddr h).1.size = 32 ∧ (loopRun m treeAddr h).2.1.size = 32 := by
  intro h
  induction h with
  | zero => simp [loopRun, ByteArray.size]
  | succ h _ =>
    unfold loopRun loopStep
    dsimp only
    refine ⟨?_, hashPairBytes_size _ _⟩
    by_cases hodd : (loopRun m treeAddr h).2.2 % 2 = 1
    · rw [ite_eq_left hodd]; exact hashPairBytes_size _ _
    · rw [ite_eq_right hodd]; exact hashPairBytes_size _ _

private theorem readLE_lt_pow (m : Memory) (a : Nat) : ∀ w, readLE m a w < 256 ^ w
  | 0 => by simp [readLE]
  | w + 1 => by
    unfold readLE
    have hb : (byteAt m a).toNat < 256 := by
      change (byteAt m a).toBitVec.toNat < 256
      exact (byteAt m a).toBitVec.isLt
    have hr := readLE_lt_pow m (a + 1) w
    rw [Nat.pow_succ']
    omega

private theorem finalizedRoots_sublist_filter (m : Memory) (treeAddr : Nat) :
    (finalizedRoots m treeAddr).reverse =
      ((List.range 32).filter fun i => (countAt m treeAddr).testBit i).map (branchAt m treeAddr) := by
  unfold finalizedRoots
  simp

private theorem finalizedSiblings_spec (count : Nat) (branch : Nat → Root) :
    ∀ (k level : Nat), level + k = 32 →
      let pending := (((List.range 32).drop level).filter fun i => count.testBit i).map branch
      DepositTreeSnapshot.finalizedSiblings pending count level k =
        .ok (((List.range 32).drop level).map fun i =>
          if count.testBit i then branch i else DepositMerkleTree.zeroNode i) := by
  intro k
  induction k with
  | zero =>
    intro level hsum
    have hlv : level = 32 := by omega
    subst hlv
    simp [DepositTreeSnapshot.finalizedSiblings, List.drop_of_length_le]
  | succ k ih =>
    intro level hsum
    have hlt : level < 32 := by omega
    have hlen : level < (List.range 32).length := by simp [hlt]
    have hdrop : (List.range 32).drop level = level :: (List.range 32).drop (level + 1) := by
      have h := List.drop_eq_getElem_cons hlen
      simpa [hlt] using h
    have ih' := ih (level + 1) (by omega)
    dsimp only at ih' ⊢
    rw [hdrop]
    unfold DepositTreeSnapshot.finalizedSiblings
    by_cases hbit : count.testBit level = true
    · simp only [hbit, ↓reduceIte, List.filter_cons, List.map_cons, Functor.map, Except.map]
      rw [ih']
    · have hbitf : count.testBit level = false := Bool.eq_false_iff.mpr hbit
      simp only [hbitf, Bool.false_eq_true, ↓reduceIte, List.filter_cons, List.map_cons,
        Functor.map, Except.map]
      rw [ih']

private theorem testBit_shiftRight_zero (c h : Nat) :
    c.testBit h = decide ((c >>> h) % 2 = 1) := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two]
  have hlt : (c / 2 ^ h) % 2 < 2 := Nat.mod_lt _ (by omega)
  match hm : (c / 2 ^ h) % 2 with
  | 0 => rfl
  | 1 => rfl
  | _ + 2 => omega

private theorem branchAt_bytes (m : Memory) (treeAddr i : Nat) :
    (⟨(branchAt m treeAddr i).toArray⟩ : ByteArray) = bytesAt m (treeAddr + 8 + 32 * i) 32 := by
  unfold branchAt bytesAt
  apply congrArg ByteArray.mk
  apply Array.ext
  · simp
  · intro j hj1 hj2
    simp

private theorem list_take_succ {α : Type} (l : List α) (h : Nat) (hh : h < l.length) :
    l.take (h + 1) = l.take h ++ [l[h]] := by
  induction l generalizing h with
  | nil => simp at hh
  | cons hd tl ih =>
    cases h with
    | zero => simp
    | succ k =>
      simp only [List.length_cons] at hh
      simp only [List.take_succ_cons, List.getElem_cons_succ, List.cons_append]
      congr 1
      exact ih k (by omega)

private theorem climb_append (p : EthLib.Cryptography.Merkle.Position) (cur : Root) (l1 l2 : List Root) :
    (EthLib.Cryptography.Merkle.climb (m := Id) (fun _ => DepositMerkleTree.hashPair) p cur (l1 ++ l2)).run =
    (EthLib.Cryptography.Merkle.climb (m := Id) (fun _ => DepositMerkleTree.hashPair)
      ⟨p.level + l1.length, p.index / 2 ^ l1.length⟩
      ((EthLib.Cryptography.Merkle.climb (m := Id) (fun _ => DepositMerkleTree.hashPair) p cur l1).run)
      l2).run := by
  induction l1 generalizing p cur with
  | nil => simp [EthLib.Cryptography.Merkle.climb, pure, Id.run]
  | cons x xs ih =>
    simp only [List.cons_append, EthLib.Cryptography.Merkle.climb, List.length_cons]
    change (EthLib.Cryptography.Merkle.climb (m := Id) (fun _ => DepositMerkleTree.hashPair) p.parent _ (xs ++ l2)).run = _
    rw [ih p.parent _]
    simp [EthLib.Cryptography.Merkle.Position.parent, Nat.add_assoc, Nat.add_comm 1 xs.length,
      Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]
    rfl

private theorem climbFinalized_of_sibs {pending : List Root} {size : Nat} {root0 : Root} {level levels : Nat}
    {sibs : List Root}
    (hsibs : DepositTreeSnapshot.finalizedSiblings pending size level levels = .ok sibs) :
    DepositTreeSnapshot.climbFinalized pending size root0 level levels =
      .ok ((EthLib.Cryptography.Merkle.climb (m := Id) (fun _ => DepositMerkleTree.hashPair)
        ⟨level, size >>> level⟩ root0 sibs).run) := by
  unfold DepositTreeSnapshot.climbFinalized
  change (DepositTreeSnapshot.finalizedSiblings pending size level levels >>= fun siblings =>
    Pure.pure ((EthLib.Cryptography.Merkle.climb (m := Id) (fun _ => DepositMerkleTree.hashPair)
      ⟨level, size >>> level⟩ root0 siblings).run)) = _
  rw [hsibs]
  rfl

private theorem sparseTree_root_eq_climb (branch : Nat → Root) (count h : Nat) :
    (sparseTree branch count h).root =
      (EthLib.Cryptography.Merkle.climb (m := Id) (fun _ => DepositMerkleTree.hashPair)
        ⟨0, count⟩ (DepositMerkleTree.zeroNode 0)
        ((List.range h).map fun i => if count.testBit i then branch i
          else DepositMerkleTree.zeroNode i)).run := by
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [List.range_succ, List.map_append, climb_append]
    simp only [List.map_cons, List.map_nil, List.length_map, List.length_range, Nat.zero_add]
    rw [← ih]
    rw [sparseTree]
    rw [testBit_shiftRight_zero count h]
    have hshift : count / 2 ^ h = count >>> h := (Nat.shiftRight_eq_div_pow _ _).symm
    rw [hshift]
    by_cases hodd : (count >>> h) % 2 = 1
    · simp [hodd, DepositMerkleTree.root, EthLib.Cryptography.Merkle.climb,
        EthLib.Cryptography.Merkle.ordered, EthLib.Cryptography.Merkle.Position.isLeft,
        pure, Id.run]
      rfl
    · have heven : (count >>> h) % 2 = 0 := by omega
      simp [heven, DepositMerkleTree.root, EthLib.Cryptography.Merkle.climb,
        EthLib.Cryptography.Merkle.ordered, EthLib.Cryptography.Merkle.Position.isLeft,
        pure, Id.run]
      rfl

private theorem ethLibTree_root_eq_climbFinalized (m : Memory) (treeAddr : Nat) :
    DepositTreeSnapshot.climbFinalized (finalizedRoots m treeAddr).reverse
      (countAt m treeAddr) (DepositMerkleTree.zeroNode 0) 0 32 =
        .ok (ethLibTree m treeAddr).tree.root := by
  have hsibs := finalizedSiblings_spec (countAt m treeAddr) (branchAt m treeAddr) 32 0 rfl
  dsimp only at hsibs
  rw [List.drop_zero, ← finalizedRoots_sublist_filter] at hsibs
  rw [climbFinalized_of_sibs hsibs]
  change Except.ok _ = Except.ok (sparseTree (branchAt m treeAddr) (countAt m treeAddr) 32).root
  rw [sparseTree_root_eq_climb, Nat.shiftRight_zero]

private theorem ethLibTree_getRoot_eval (m : Memory) (treeAddr : Nat)
    {rootNode outNode : Root}
    (hc : DepositTreeSnapshot.climbFinalized (finalizedRoots m treeAddr).reverse
      (countAt m treeAddr) (DepositMerkleTree.zeroNode 0) 0 32 = .ok rootNode)
    (hm : DepositMerkleTree.mixInCount rootNode (countAt m treeAddr) = .ok outNode) :
    (ethLibTree m treeAddr).getRoot = .ok outNode := by
  have hroot := Except.ok.inj ((ethLibTree_root_eq_climbFinalized m treeAddr).symm.trans hc)
  unfold DepositTree.getRoot
  change DepositMerkleTree.mixInCount (ethLibTree m treeAddr).tree.root (countAt m treeAddr) = _
  rw [hroot, hm]

private theorem depositTreeRoot_eval (m : Memory) (treeAddr : Nat)
    {rootNode outNode : Root}
    (hc : DepositTreeSnapshot.climbFinalized (finalizedRoots m treeAddr).reverse
      (countAt m treeAddr) (DepositMerkleTree.zeroNode 0) 0 32 = .ok rootNode)
    (hm : DepositMerkleTree.mixInCount rootNode (countAt m treeAddr) = .ok outNode) :
    depositTreeRoot m treeAddr = outNode := by
  unfold depositTreeRoot
  rw [ethLibTree_getRoot_eval m treeAddr hc hm]

private theorem mixInCount_of_word {rootNode : Root} {count : Nat} {cw : Root}
    (hcw : DepositMerkleTree.countWord count = .ok cw) :
    DepositMerkleTree.mixInCount rootNode count = .ok (DepositMerkleTree.hashPair rootNode cw) := by
  unfold DepositMerkleTree.mixInCount
  change (DepositMerkleTree.countWord count >>= fun w =>
    Pure.pure (DepositMerkleTree.hashPair rootNode w)) = _
  rw [hcw]
  rfl

/-- EthLib's count word accepts every u64 input, including counts outside the
deposit contract's capacity. Consequently the reference always yields a root. -/
theorem ethLibTree_getRoot (m : Memory) (treeAddr : Nat) :
    (ethLibTree m treeAddr).getRoot = .ok (depositTreeRoot m treeAddr) := by
  have hc : countAt m treeAddr < 2 ^ 64 := readLE_lt_pow m treeAddr 8
  obtain ⟨cw, hcw, _⟩ := countWord_u64 _ hc
  have hroot : (ethLibTree m treeAddr).getRoot =
      .ok (DepositMerkleTree.hashPair (ethLibTree m treeAddr).tree.root cw) :=
    ethLibTree_getRoot_eval m treeAddr (ethLibTree_root_eq_climbFinalized m treeAddr)
      (mixInCount_of_word hcw)
  unfold depositTreeRoot
  rw [hroot]

theorem depositTreeRoot_eq_loop (m : Memory) (a : Args) (_hent : entry m a) :
    depositTreeRootBytes m a =
      hashPairBytes (loopRun m a.tree 32).1 (u64WordBytes (countAt m a.tree)) := by
  have hcount_lt : countAt m a.tree < 2 ^ 64 := by
    unfold countAt
    exact readLE_lt_pow m a.tree 8
  let count := countAt m a.tree
  let pending := (finalizedRoots m a.tree).reverse
  have hpend : pending = (((List.range 32).drop 0).filter fun i => count.testBit i).map (branchAt m a.tree) := by
    simpa [pending, count] using finalizedRoots_sublist_filter m a.tree
  have hsibs := finalizedSiblings_spec count (branchAt m a.tree) 32 0 rfl
  dsimp only at hsibs
  rw [← hpend] at hsibs
  let sibs : List Root :=
    (List.range 32).map fun i => if count.testBit i then branchAt m a.tree i else DepositMerkleTree.zeroNode i
  have hclimb := climbFinalized_of_sibs (root0 := DepositMerkleTree.zeroNode 0) hsibs
  have hloop_inv : ∀ h, h ≤ 32 →
      let st := loopRun m a.tree h
      st.2.1 = ⟨(DepositMerkleTree.zeroNode h).toArray⟩ ∧
      st.2.2 = count >>> h ∧
      st.1 = ⟨((EthLib.Cryptography.Merkle.climb (m := Id) (fun _ => DepositMerkleTree.hashPair)
        ⟨0, count >>> 0⟩ (DepositMerkleTree.zeroNode 0) (sibs.take h)).run).toArray⟩ := by
    intro h hh
    induction h with
    | zero =>
      refine ⟨zeroNode_zero_bytes.symm, rfl, ?_⟩
      change (⟨Array.replicate 32 0⟩ : ByteArray) = ⟨(DepositMerkleTree.zeroNode 0).toArray⟩
      exact zeroNode_zero_bytes.symm
    | succ h ih =>
      obtain ⟨hz, hsz, hnode⟩ := ih (by omega)
      have hlt32 : h < 32 := by omega
      have hlen_sibs : sibs.length = 32 := by simp [sibs]
      have htake : sibs.take (h + 1) = sibs.take h ++ [sibs[h]'(by omega)] :=
        list_take_succ sibs h (by omega)
      have htake_len : (sibs.take h).length = h := by
        rw [List.length_take, hlen_sibs]; omega
      have hdiv_shift : (count >>> 0) / 2 ^ h = count >>> h := by
        simp [Nat.shiftRight_eq_div_pow]
      have hpos : (⟨0 + (sibs.take h).length, (count >>> 0) / 2 ^ (sibs.take h).length⟩ :
          EthLib.Cryptography.Merkle.Position) = ⟨h, count >>> h⟩ := by
        rw [htake_len, Nat.zero_add, hdiv_shift]
      have hsib_h : sibs[h]'(by omega) =
          if count.testBit h then branchAt m a.tree h else DepositMerkleTree.zeroNode h := by
        simp [sibs]
      have hzero_succ : (loopRun m a.tree (h + 1)).2.1 =
          ⟨(DepositMerkleTree.zeroNode (h + 1)).toArray⟩ := by
        change hashPairBytes (loopRun m a.tree h).2.1 (loopRun m a.tree h).2.1 = _
        rw [hz, DepositTreeRoot.zeroNode_succ h (by omega), hashPair_bytes]
      have hsz_succ : (loopRun m a.tree (h + 1)).2.2 = count >>> (h + 1) := by
        change (loopRun m a.tree h).2.2 / 2 = count >>> (h + 1)
        rw [hsz, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
          Nat.div_div_eq_div_mul, ← Nat.pow_succ]
      refine ⟨hzero_succ, hsz_succ, ?_⟩
      rw [htake, climb_append, hpos]
      change (loopStep m a.tree h (loopRun m a.tree h)).1 =
        ⟨(EthLib.Cryptography.Merkle.climb (m := Id) (fun _ => DepositMerkleTree.hashPair)
          ⟨h, count >>> h⟩ _ [sibs[h]'(by omega)]).run.toArray⟩
      rw [hsib_h]
      unfold loopStep
      dsimp only
      rw [hsz, hz, testBit_shiftRight_zero count h]
      by_cases hodd : (count >>> h) % 2 = 1
      · simp only [hodd, ↓reduceIte, decide_true]
        have hleft : EthLib.Cryptography.Merkle.Position.isLeft ⟨h, count >>> h⟩ = false := by
          simp [EthLib.Cryptography.Merkle.Position.isLeft, hodd]
        change hashPairBytes (bytesAt m (a.tree + 8 + 32 * h) 32) (loopRun m a.tree h).1 =
          ⟨(DepositMerkleTree.hashPair
            (EthLib.Cryptography.Merkle.ordered ⟨h, count >>> h⟩ _ (branchAt m a.tree h)).1
            (EthLib.Cryptography.Merkle.ordered ⟨h, count >>> h⟩ _ (branchAt m a.tree h)).2).toArray⟩
        simp only [EthLib.Cryptography.Merkle.ordered, hleft, Bool.false_eq_true, ↓reduceIte]
        rw [hashPair_bytes, branchAt_bytes, hnode]
      · have hev : (count >>> h) % 2 = 0 := by omega
        simp only [hodd, ↓reduceIte, decide_false, Bool.false_eq_true]
        have hleft : EthLib.Cryptography.Merkle.Position.isLeft ⟨h, count >>> h⟩ = true := by
          simp [EthLib.Cryptography.Merkle.Position.isLeft, hev]
        change hashPairBytes (loopRun m a.tree h).1 ⟨(DepositMerkleTree.zeroNode h).toArray⟩ =
          ⟨(DepositMerkleTree.hashPair
            (EthLib.Cryptography.Merkle.ordered ⟨h, count >>> h⟩ _ (DepositMerkleTree.zeroNode h)).1
            (EthLib.Cryptography.Merkle.ordered ⟨h, count >>> h⟩ _ (DepositMerkleTree.zeroNode h)).2).toArray⟩
        simp only [EthLib.Cryptography.Merkle.ordered, hleft, ↓reduceIte]
        rw [hashPair_bytes, hnode]
  obtain ⟨_, _, h32⟩ := hloop_inv 32 (Nat.le_refl 32)
  have htake32 : sibs.take 32 = sibs := List.take_of_length_le (by simp [sibs])
  rw [htake32] at h32
  obtain ⟨cw, hcw_ok, hcw_bytes⟩ := countWord_u64 count hcount_lt
  let rootNode := (EthLib.Cryptography.Merkle.climb (m := Id) (fun _ => DepositMerkleTree.hashPair)
    ⟨0, count >>> 0⟩ (DepositMerkleTree.zeroNode 0) sibs).run
  have hmix : DepositMerkleTree.mixInCount rootNode count =
      .ok (DepositMerkleTree.hashPair rootNode cw) := mixInCount_of_word hcw_ok
  have hroot := depositTreeRoot_eval m a.tree hclimb hmix
  unfold depositTreeRootBytes
  rw [hroot, hashPair_bytes, ← h32, hcw_bytes]

private theorem calculateRootOf_eval (finalized : List Root) (count : Nat)
    {rootNode outNode : Root}
    (hnot : ¬(2 ^ 32 ≤ count))
    (hc : DepositTreeSnapshot.climbFinalized finalized.reverse count (DepositMerkleTree.zeroNode 0) 0 32 = .ok rootNode)
    (hm : DepositMerkleTree.mixInCount rootNode count = .ok outNode) :
    DepositTreeSnapshot.calculateRootOf finalized count = .ok outNode := by
  unfold DepositTreeSnapshot.calculateRootOf
  have hdepth : DEPOSIT_CONTRACT_TREE_DEPTH.toNat = 32 := rfl
  dsimp only
  rw [hdepth, ite_eq_right hnot]
  change (DepositTreeSnapshot.climbFinalized finalized.reverse count (DepositMerkleTree.zeroNode 0) 0 32 >>=
    fun root => DepositMerkleTree.mixInCount root count) = .ok outNode
  rw [hc]
  exact hm

theorem depositTreeRoot_eq_calculateRootOf (m : Memory) (treeAddr : Nat)
    (hlt : countAt m treeAddr < 2 ^ 32) :
    DepositTreeSnapshot.calculateRootOf (finalizedRoots m treeAddr) (countAt m treeAddr) =
      .ok (depositTreeRoot m treeAddr) := by
  have hsibs := finalizedSiblings_spec (countAt m treeAddr) (branchAt m treeAddr) 32 0 rfl
  dsimp only at hsibs
  have hpend : (finalizedRoots m treeAddr).reverse =
      (((List.range 32).drop 0).filter fun i => (countAt m treeAddr).testBit i).map (branchAt m treeAddr) := by
    simpa using finalizedRoots_sublist_filter m treeAddr
  rw [← hpend] at hsibs
  have hclimb := climbFinalized_of_sibs (root0 := DepositMerkleTree.zeroNode 0) hsibs
  obtain ⟨cw, hcw_ok, _⟩ := countWord_u64 (countAt m treeAddr) (by omega)
  let rootNode := (EthLib.Cryptography.Merkle.climb (m := Id) (fun _ => DepositMerkleTree.hashPair)
    ⟨0, countAt m treeAddr >>> 0⟩ (DepositMerkleTree.zeroNode 0)
    ((List.range 32).map fun i =>
      if (countAt m treeAddr).testBit i then branchAt m treeAddr i
      else DepositMerkleTree.zeroNode i)).run
  have hmix : DepositMerkleTree.mixInCount rootNode (countAt m treeAddr) =
      .ok (DepositMerkleTree.hashPair rootNode cw) := mixInCount_of_word hcw_ok
  have hroot := depositTreeRoot_eval m treeAddr hclimb hmix
  rw [hroot]
  exact calculateRootOf_eval (finalizedRoots m treeAddr) (countAt m treeAddr) (by omega) hclimb hmix

end Lantern.Reference.DepositTreeRoot
