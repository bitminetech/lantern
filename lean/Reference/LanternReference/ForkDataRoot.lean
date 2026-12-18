import EthLib.Consensus.Signing
import EthLib.Consensus.DepositTree
import LanternReference.SrHash

namespace Lantern.Reference.ForkDataRoot

open Lantern.Contract
open EthLib.Consensus EthLib.Serialization.Ssz
set_option maxRecDepth 8000
set_option maxHeartbeats 300000
def pad (v : Version) : Root := ⟨v.toArray ++ Array.replicate 28 0, by simp⟩
theorem packed {n : Nat} (v : Vector UInt8 n) (lo : 0 < n) (hi : n ≤ 32) :
    packBytes ⟨v.toArray⟩ = #[⟨v.toArray ++ Array.replicate (32-n) 0⟩] := by
  have arith : (n + 31) / 32 = 1 := by omega
  unfold packBytes
  apply Array.ext
  · simp [ByteArray.size, bytesPerChunk, arith]
  intro i _ hj
  have h : i = 0 := by simp at hj; omega
  subst i
  rw [Array.getElem_ofFn]
  simp only [bytesPerChunk, Nat.zero_mul, Nat.zero_add]
  have whole : (ByteArray.mk v.toArray).extract 0 32 = ⟨v.toArray⟩ := by
    apply ByteArray.ext
    rw [ByteArray.data_extract]
    simp [hi]
  rw [whole]
  apply ByteArray.ext
  rw [ByteArray.data_append]
  simp only [ByteArray.size, Vector.size_toArray]
  rfl

theorem leaf {n : Nat} (v : Vector UInt8 n) (out : Root)
    (hp : packBytes ⟨v.toArray⟩ = #[⟨out.toArray⟩]) :
    hashTreeRootAtM sha256Hasher 1 (.byteVector n) (.bytes ⟨v.toArray⟩) =
      pure (f := ExceptT Err Id) ⟨out.toArray⟩ := by
  rw [hashTreeRootAtM, merkleLayout]
  simp only [ByteArray.size, Vector.size_toArray, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hp]
  have one (b : ByteArray) : merkleizeBoundedUncheckedM sha256Hasher #[b] (some 1) =
      pure (f := ExceptT Err Id) b := by
    rw [merkleizeBoundedUncheckedM]
    rw [depthFor]
    rfl
  change ((merkleizeBoundedUncheckedM sha256Hasher #[⟨out.toArray⟩] (some 1)) >>= fun x => pure x) = _
  rw [one]
  rfl
theorem rootLeaf (r : Root) : hashTreeRootAtM sha256Hasher 1 (.byteVector 32) (.bytes ⟨r.toArray⟩) =
    pure (f := ExceptT Err Id) ⟨r.toArray⟩ := by
  apply leaf r r
  simpa using packed r (by decide) (by decide)
theorem summaryPair (l r : Root) :
    summaryRoot (.container ["current_version", "genesis_validators_root"]) [⟨l.toArray⟩, ⟨r.toArray⟩] =
    .ok (combine ⟨l.toArray⟩ ⟨r.toArray⟩) := by
  change (hashTreeRootAtM sha256Hasher 2 (.container ["current_version", "genesis_validators_root"]
      [.byteVector 32, .byteVector 32]) (.seq [.bytes ⟨l.toArray⟩, .bytes ⟨r.toArray⟩])).run = _
  rw [hashTreeRootAtM]
  let blk := fun (x : Root) => some (Desc.byteVector 32, Value.bytes ⟨x.toArray⟩)
  let lay := MerkleLayout.nesting [blk l, blk r] (some 2)
  have chunks : layoutChunksWithM (hashTreeRootAtM sha256Hasher 1) lay =
      pure (f := ExceptT Err Id) #[⟨l.toArray⟩, ⟨r.toArray⟩] := by
    unfold layoutChunksWithM
    simp [lay, MerkleLayout.nesting, Leaves.count, blk, List.mapM_cons, rootLeaf]
  change (do
    let chunks ← layoutChunksWithM (hashTreeRootAtM sha256Hasher 1) lay
    merkleizeBoundedUncheckedM sha256Hasher chunks (some 2) >>= fun x => pure x : ExceptT Err Id ByteArray).run = _
  rw [chunks]
  change (merkleizeBoundedUncheckedM sha256Hasher #[⟨l.toArray⟩,⟨r.toArray⟩] (some 2)).run = _
  rw [merkleizeBoundedUncheckedM, depthFor]
  simp only [show ¬2 ≤ 1 by decide, ↓reduceIte, show (2+1)/2 = 1 by rfl]
  rw [depthFor]
  rfl

private theorem thenOk {α β : Type} {x : Except Err α} {a : α} (f : α → Except Err β)
    (h : x = .ok a) : (x >>= f) = f a := by rw [h]; rfl

/-- ETHLIB's complete ForkData container is the parent of these two chunks. -/
theorem forkRoot (v : Version) (r : Root) :
    computeForkDataRoot v r = .ok (DepositMerkleTree.hashPair (pad v) r) := by
  have hv : SszType.root v = .ok ⟨(pad v).toArray⟩ := by
    exact congrArg ExceptT.run (leaf v (pad v) (packed v (by decide) (by decide)))
  have hr : SszType.root r = .ok ⟨r.toArray⟩ := by
    exact congrArg ExceptT.run (rootLeaf r)
  have fields : SszFields.roots (v,r) = .ok [ByteArray.mk (pad v).toArray, ByteArray.mk r.toArray] := by
    change (do
      let x ← SszType.root v
      let y ← (do pure [← SszType.root r])
      pure (x :: y) : Except Err (List ByteArray)) = _
    rw [hv,hr]
    rfl
  change (do
    let b ← (SszFields.roots (v,r) >>= summaryRoot (.container ["current_version", "genesis_validators_root"]))
    toChunk b : Except Err Root) = _
  have chunk (x : Root) : toChunk ⟨x.toArray⟩ = .ok x := by
    simp [toChunk, EthLib.Base.exactBytes, EthLib.Base.exactArray, EthLib.Base.exactArray?, bytesPerChunk]
  have mid : (SszFields.roots (v,r) >>= summaryRoot (.container ["current_version", "genesis_validators_root"])) =
      .ok (combine ⟨(pad v).toArray⟩ ⟨r.toArray⟩) := by
    exact (thenOk (summaryRoot (.container ["current_version", "genesis_validators_root"])) fields).trans
      (summaryPair (pad v) r)
  have finish (l t : Root) : toChunk (combine ⟨l.toArray⟩ ⟨t.toArray⟩) =
      .ok (DepositMerkleTree.hashPair l t) := chunk (DepositMerkleTree.hashPair l t)
  exact (thenOk toChunk mid).trans (finish (pad v) r)

structure Args where
  version : Nat
  genesis : Nat
  work : Nat
  out : Nat
  capacity : Nat
  deriving Repr, DecidableEq

def argsList (a : Args) := [a.version, a.genesis, a.work, a.out]
def required : Nat := 1048576

/-- The scratch size word is included in the accessible extent. -/
structure Entry (m : Memory) (a : Args) : Prop where
  versionFit : Fits a.version 4
  genesisFit : Fits a.genesis 32
  workFit : Fits a.work a.capacity
  outFit : Fits a.out 32
  versionAlign : a.version % 4 = 0
  genesisAlign : a.genesis % 4 = 0
  workAlign : a.work % 8 = 0
  outAlign : a.out % 8 = 0
  workVersion : Apart a.work a.capacity a.version 4
  workGenesis : Apart a.work a.capacity a.genesis 32
  workOut : Apart a.work a.capacity a.out 32
  outVersion : Apart a.out 32 a.version 4
  outGenesis : Apart a.out 32 a.genesis 32
  header : 8 ≤ a.capacity
  count : u64At m a.work = a.capacity

def Readable (a : Args) (p : Address) :=
  Within a.version 4 p ∨ Within a.genesis 32 p ∨ Within a.work a.capacity p

def Writable (a : Args) (p : Address) :=
  (Within a.work a.capacity p ∧ a.work+8 ≤ p.toNat) ∨ Within a.out 32 p

def versionAt (m : Memory) (a : Args) : Version :=
  Vector.ofFn fun i => byteAt m (a.version + i.val)

def genesisAt (m : Memory) (a : Args) : Root := E1Hash2.rootAt m a.genesis

def result (m : Memory) (a : Args) (status : Nat) (after : Memory) : Prop :=
  if required ≤ a.capacity then
    status = Status.OK ∧ ∃ root, computeForkDataRoot (versionAt m a) (genesisAt m a) = .ok root ∧
      HoldsBytes after a.out ⟨root.toArray⟩
  else status = Status.BUFFER_TOO_SMALL ∧ after = m

def spec : Spec Args where
  name := "lantern_compute_fork_data_root"
  entry := Entry
  readable _ := Readable
  writable _ := Writable
  state _ _ _ := False
  result := result
  sufficient _ a := required ≤ a.capacity
  secret _ a p := ¬Within a.work 8 p
  callees := ["lantern_sr_hash", "crypto_sha256"]
  stackBound isa _ _ := match isa with
    | .x86_64 => 528
    | .arm64 => 432
    | .riscv64 => 496

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro m a s f _ h hs
  change result m a s f at hs
  change required ≤ a.capacity at h
  rw [result, ite_eq_left h] at hs
  rw [hs.1]
  decide

def pair (a : Args) : SrHash.Args :=
  ⟨a.work+8, a.work+32, 64, a.out, a.work+96⟩

/-- Contents established by the preparation instructions on each ISA. -/
structure Staged (m n : Memory) (a : Args) : Prop where
  version : ∀ i, i < 4 → byteAt n (a.work+32+i) = byteAt m (a.version+i)
  zero : ∀ i, 4 ≤ i → i < 32 → byteAt n (a.work+32+i) = 0
  genesis : ∀ i, i < 32 → byteAt n (a.work+64+i) = byteAt m (a.genesis+i)
  count : u64At n (a.work+96) = 64
  outside : ∀ p, ¬Within (a.work+32) 72 p → n p = m p

variable {m n : Memory} {a : Args}

theorem tailEntry (h : Entry m a) (space : required ≤ a.capacity) (st : Staged m n a) :
    SrHash.entry n (pair a) := by
  have fit := h.workFit
  have sep := h.workOut
  have oa := h.outAlign
  have fa := h.outFit
  have wa := h.workAlign
  have cnt := st.count
  unfold required at space
  unfold Fits at fit fa
  unfold Apart at sep
  simp only [SrHash.entry, Sha256At.entry, pair, Fits, Apart, HoldsU64, Sha256At.validSize,
    Sha256At.byteListSize]
  rw [cnt]
  simp only [and_true, true_and]
  repeat' apply And.intro
  all_goals intros; omega

private theorem paddedByte (v : Version) (i : Nat) (hi : i < 32) :
    (pad v)[i] = if h : i < 4 then v[i] else 0 := by
  simp only [pad, Vector.getElem_mk]
  split
  · rw [Array.getElem_append_left (by simp; omega)]
    rfl
  · rw [Array.getElem_append_right (by simp; omega)]
    simp only [Array.getElem_replicate]

theorem stagedVersion (st : Staged m n a) :
    E1Hash2.rootAt n (a.work+32) = pad (versionAt m a) := by
  apply Vector.ext
  intro i hi
  rw [paddedByte _ _ hi]
  simp only [E1Hash2.rootAt, versionAt, Vector.getElem_ofFn]
  split
  · exact st.version i (by assumption)
  · exact st.zero i (by omega) hi

theorem stagedGenesis (st : Staged m n a) :
    E1Hash2.rootAt n (a.work+32+32) = genesisAt m a := by
  apply Vector.ext
  intro i hi
  simpa [E1Hash2.rootAt, genesisAt, Nat.add_assoc] using st.genesis i hi

theorem tailResult {s : Nat} {after : Memory} (space : required ≤ a.capacity)
    (st : Staged m n a) (ok : SrHash.result n (pair a) s after) : result m a s after := by
  rw [result, ite_eq_left space]
  refine ⟨ok.1, _, forkRoot _ _, ?_⟩
  have digest := ok.2.2.2.2
  unfold SrHash.digest E1Hash2.hashPairDigest at digest
  dsimp only [pair] at digest
  rwa [stagedVersion st, stagedGenesis st] at digest

end Lantern.Reference.ForkDataRoot
