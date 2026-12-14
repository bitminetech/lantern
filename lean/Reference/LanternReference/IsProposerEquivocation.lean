import LanternReference.Common
import EthLib.Consensus.ForkChoice.ProposerHead

/-!
EthLib-backed reference and ISA-independent `Lantern.Contract.Spec` for
`lantern_is_proposer_equivocation` (`docs/reference/fork-choice.md`,
`EthLib.Consensus.Store.isProposerEquivocation`).

Role: L1. Leaf function (`<fork>.o`, phase0..gloas × 2 presets).
Arguments: `(store, node)` where `store` points to a well-formed `Store` buffer
and `node` is the `BlockNode` index in `store.blocks`.
Returns `1` in the integer return register (`rax`/`x0`/`a0`) when more than one
`BlockNode` in `store.blocks` has the same `proposer_index` and `slot` as
`store.blocks[node]`, and `0` otherwise.
-/
namespace Lantern.Reference.IsProposerEquivocation

open Lantern.Reference
open Lantern.Contract
open Lantern.Models

/-- `Store` and `BlockNode` byte offsets and sizes (`include/lantern.inc`, `include/{mainnet,minimal}/preset.inc`). -/
def STORE_BLOCKS_OFFSET : Nat := 264
def STORE_BLOCKS_COUNT : Nat := 272
def CONFIG_SIZE : Nat := 1928
def STORE_FIXED : Nat := 296 + CONFIG_SIZE

def BLOCK_NODE_ROOT : Nat := 0
def BLOCK_NODE_SLOT : Nat := 64
def BLOCK_NODE_PROPOSER_INDEX : Nat := 72

def blockNodeSize : Preset → Nat
  | .mainnet => 576
  | .minimal => 328

/-- ABI and preset arguments of `lantern_is_proposer_equivocation(store, node) -> flag`. -/
structure Args where
  preset : Preset
  store : Nat
  node : Nat
  deriving DecidableEq, Repr

/-- Register arguments in core ABI order (`store`, `node`). -/
def argsList (a : Args) : List Nat := [a.store, a.node]

/-- Map `Lantern.Models.Preset` to `EthLib.Consensus.Preset`. -/
def toEthLibPreset : Preset → EthLib.Consensus.Preset
  | .mainnet => EthLib.Consensus.Preset.mainnet
  | .minimal => EthLib.Consensus.Preset.minimal

theorem readLE_lt (m : Memory) (a : Nat) : ∀ w, readLE m a w < 256 ^ w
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

/-- Byte offset of the `blocks` part within `store` (`Store_blocks + 0`). -/
def blocksPartOffset (m : Memory) (a : Args) : Nat :=
  u64At m (a.store + STORE_BLOCKS_OFFSET)

/-- Number of `BlockNode` entries in `store.blocks` (`Store_blocks + 8`). -/
def blocksCount (m : Memory) (a : Args) : Nat :=
  u64At m (a.store + STORE_BLOCKS_COUNT)

/-- Base address of the `blocks` array in `store`. -/
def blocksBase (m : Memory) (a : Args) : Nat :=
  a.store + blocksPartOffset m a

/-- Base address of `store.blocks[i]`. -/
def blockNodeAddr (p : Preset) (m : Memory) (a : Args) (i : Nat) : Nat :=
  blocksBase m a + i * blockNodeSize p

/-- `BlockNode.root` (32 bytes) at `store.blocks[i]`. -/
def nodeRoot (p : Preset) (m : Memory) (a : Args) (i : Nat) : EthLib.Consensus.Root :=
  Vector.ofFn fun j : Fin 32 => byteAt m (blockNodeAddr p m a i + BLOCK_NODE_ROOT + j.val)

/-- `BlockNode.slot` (`u64`) at `store.blocks[i]`. -/
def nodeSlot (p : Preset) (m : Memory) (a : Args) (i : Nat) : Nat :=
  u64At m (blockNodeAddr p m a i + BLOCK_NODE_SLOT)

/-- `BlockNode.proposer_index` (`u64`) at `store.blocks[i]`. -/
def nodeProposerIndex (p : Preset) (m : Memory) (a : Args) (i : Nat) : Nat :=
  u64At m (blockNodeAddr p m a i + BLOCK_NODE_PROPOSER_INDEX)

theorem blocksCount_lt (m : Memory) (a : Args) : blocksCount m a < 2 ^ 64 := u64At_lt m _
theorem nodeSlot_lt (p : Preset) (m : Memory) (a : Args) (i : Nat) : nodeSlot p m a i < 2 ^ 64 := u64At_lt m _
theorem nodeProposerIndex_lt (p : Preset) (m : Memory) (a : Args) (i : Nat) :
    nodeProposerIndex p m a i < 2 ^ 64 := u64At_lt m _

/-- Recursive count of matching `BlockNode` entries in `store.blocks[start .. start + count)`. -/
def countMatchingNodes (m : Memory) (a : Args) (targetProposer targetSlot start count : Nat) : Nat :=
  match count with
  | 0 => 0
  | k + 1 =>
    (if nodeProposerIndex a.preset m a start = targetProposer ∧
        nodeSlot a.preset m a start = targetSlot then 1 else 0) +
    countMatchingNodes m a targetProposer targetSlot (start + 1) k

/-- Expected boolean return value (`1 < countMatchingNodes ...`). -/
def expectedBool (m : Memory) (a : Args) : Bool :=
  decide (1 < countMatchingNodes m a
    (nodeProposerIndex a.preset m a a.node)
    (nodeSlot a.preset m a a.node)
    0 (blocksCount m a))

theorem countMatchingNodes_le (m : Memory) (a : Args) (tp ts : Nat) :
    ∀ count start, countMatchingNodes m a tp ts start count ≤ count
  | 0, _ => Nat.le_refl 0
  | k + 1, start => by
    have ih := countMatchingNodes_le m a tp ts k (start + 1)
    unfold countMatchingNodes
    split <;> omega

theorem countMatchingNodes_pos_of_mem (m : Memory) (a : Args) (tp ts : Nat) :
    ∀ count start j, j < count →
      nodeProposerIndex a.preset m a (start + j) = tp →
      nodeSlot a.preset m a (start + j) = ts →
      1 ≤ countMatchingNodes m a tp ts start count
  | 0, _, j, hj, _, _ => by omega
  | k + 1, start, 0, _, hp, hs => by
    unfold countMatchingNodes
    simp only [Nat.add_zero] at hp hs
    simp [hp, hs]
  | k + 1, start, j + 1, hj, hp, hs => by
    have ih := countMatchingNodes_pos_of_mem m a tp ts k (start + 1) j (by omega)
      (by simpa [Nat.add_assoc, Nat.add_comm 1] using hp)
      (by simpa [Nat.add_assoc, Nat.add_comm 1] using hs)
    unfold countMatchingNodes
    omega

theorem countMatchingNodes_two_of_ne (m : Memory) (a : Args) (tp ts : Nat) :
    ∀ count start i j, i < count → j < count → i ≠ j →
      nodeProposerIndex a.preset m a (start + i) = tp →
      nodeSlot a.preset m a (start + i) = ts →
      nodeProposerIndex a.preset m a (start + j) = tp →
      nodeSlot a.preset m a (start + j) = ts →
      2 ≤ countMatchingNodes m a tp ts start count
  | 0, _, i, _, hi, _, _, _, _, _, _ => by omega
  | k + 1, start, 0, 0, _, _, hne, _, _, _, _ => absurd rfl hne
  | k + 1, start, 0, j + 1, _, hj, _, hpi, hsi, hpj, hsj => by
    have h1 := countMatchingNodes_pos_of_mem m a tp ts k (start + 1) j (by omega)
      (by simpa [Nat.add_assoc, Nat.add_comm 1] using hpj)
      (by simpa [Nat.add_assoc, Nat.add_comm 1] using hsj)
    unfold countMatchingNodes
    simp only [Nat.add_zero] at hpi hsi
    simp only [hpi, hsi, and_self, ↓reduceIte]
    omega
  | k + 1, start, i + 1, 0, hi, _, _, hpi, hsi, hpj, hsj => by
    have h1 := countMatchingNodes_pos_of_mem m a tp ts k (start + 1) i (by omega)
      (by simpa [Nat.add_assoc, Nat.add_comm 1] using hpi)
      (by simpa [Nat.add_assoc, Nat.add_comm 1] using hsi)
    unfold countMatchingNodes
    simp only [Nat.add_zero] at hpj hsj
    simp only [hpj, hsj, and_self, ↓reduceIte]
    omega
  | k + 1, start, i + 1, j + 1, hi, hj, hne, hpi, hsi, hpj, hsj => by
    have ih := countMatchingNodes_two_of_ne m a tp ts k (start + 1) i j (by omega) (by omega)
      (by omega)
      (by simpa [Nat.add_assoc, Nat.add_comm 1] using hpi)
      (by simpa [Nat.add_assoc, Nat.add_comm 1] using hsi)
      (by simpa [Nat.add_assoc, Nat.add_comm 1] using hpj)
      (by simpa [Nat.add_assoc, Nat.add_comm 1] using hsj)
    unfold countMatchingNodes
    omega

theorem countMatchingNodes_split_lt (m : Memory) (a : Args) (tp ts : Nat) :
    ∀ count start,
      2 ≤ countMatchingNodes m a tp ts start count →
      ∃ i < count, ∃ j < count, i ≠ j ∧
        nodeProposerIndex a.preset m a (start + i) = tp ∧
        nodeSlot a.preset m a (start + i) = ts ∧
        nodeProposerIndex a.preset m a (start + j) = tp ∧
        nodeSlot a.preset m a (start + j) = ts
  | 0, _, h => by simp [countMatchingNodes] at h
  | k + 1, start, h => by
    unfold countMatchingNodes at h
    by_cases hm : nodeProposerIndex a.preset m a start = tp ∧ nodeSlot a.preset m a start = ts
    · simp only [hm.1, hm.2, and_self, ↓reduceIte] at h
      have h1 : 1 ≤ countMatchingNodes m a tp ts (start + 1) k := by omega
      have hge1 : ∀ c s, 1 ≤ countMatchingNodes m a tp ts s c →
          ∃ u < c, nodeProposerIndex a.preset m a (s + u) = tp ∧
            nodeSlot a.preset m a (s + u) = ts := by
        intro c
        induction c with
        | zero => intro s hs; simp [countMatchingNodes] at hs
        | succ c' ihc =>
          intro s hs
          unfold countMatchingNodes at hs
          split at hs
          · rename_i hcur
            exact ⟨0, by omega, by simpa using hcur.1, by simpa using hcur.2⟩
          · obtain ⟨u, hu, hpu, hsu⟩ := ihc (s + 1) (by omega)
            exact ⟨u + 1, by omega, by simpa [Nat.add_assoc, Nat.add_comm 1] using hpu,
              by simpa [Nat.add_assoc, Nat.add_comm 1] using hsu⟩
      obtain ⟨j, hj, hpj, hsj⟩ := hge1 k (start + 1) h1
      exact ⟨0, by omega, j + 1, by omega, by omega,
        by simpa using hm.1, by simpa using hm.2,
        by simpa [Nat.add_assoc, Nat.add_comm 1] using hpj,
        by simpa [Nat.add_assoc, Nat.add_comm 1] using hsj⟩
    · simp only [hm, ↓reduceIte, Nat.zero_add] at h
      obtain ⟨i, hi, j, hj, hne, hpi, hsi, hpj, hsj⟩ := countMatchingNodes_split_lt m a tp ts k (start + 1) h
      exact ⟨i + 1, by omega, j + 1, by omega, by omega,
        by simpa [Nat.add_assoc, Nat.add_comm 1] using hpi,
        by simpa [Nat.add_assoc, Nat.add_comm 1] using hsi,
        by simpa [Nat.add_assoc, Nat.add_comm 1] using hpj,
        by simpa [Nat.add_assoc, Nat.add_comm 1] using hsj⟩

theorem one_lt_countMatchingNodes_iff (m : Memory) (a : Args)
    (hnode : a.node < blocksCount m a) :
    1 < countMatchingNodes m a
        (nodeProposerIndex a.preset m a a.node)
        (nodeSlot a.preset m a a.node)
        0 (blocksCount m a) ↔
      ∃ j < blocksCount m a, j ≠ a.node ∧
        nodeProposerIndex a.preset m a j = nodeProposerIndex a.preset m a a.node ∧
        nodeSlot a.preset m a j = nodeSlot a.preset m a a.node := by
  constructor
  · intro hgt
    obtain ⟨i, hi, j, hj, hne, hpi, hsi, hpj, hsj⟩ :=
      countMatchingNodes_split_lt m a
        (nodeProposerIndex a.preset m a a.node)
        (nodeSlot a.preset m a a.node)
        (blocksCount m a) 0 hgt
    simp only [Nat.zero_add] at hpi hsi hpj hsj
    by_cases hia : i = a.node
    · exact ⟨j, hj, by omega, hpj, hsj⟩
    · exact ⟨i, hi, hia, hpi, hsi⟩
  · rintro ⟨j, hj, hne, hpj, hsj⟩
    have h2 := countMatchingNodes_two_of_ne m a
      (nodeProposerIndex a.preset m a a.node) (nodeSlot a.preset m a a.node)
      (blocksCount m a) 0 a.node j hnode hj hne.symm
      (by rw [Nat.zero_add]) (by rw [Nat.zero_add])
      (by rw [Nat.zero_add]; exact hpj) (by rw [Nat.zero_add]; exact hsj)
    omega

/-- Caller must:
- `store` is an 8-byte aligned, non-wrapping `Store` buffer covering `STORE_FIXED` (`2224`) bytes.
- `blocksPartOffset` (`store + 264`) is 8-byte aligned and `≥ STORE_FIXED`, with `store.blocks`
  fitting in 64-bit address space (`Fits (blocksBase m a) (blocksCount m a * blockNodeSize a.preset)`).
- `node` is a valid index into `store.blocks` (`< blocksCount m a`).
- `BlockNode` roots in `store.blocks` are pairwise distinct. -/
def entry (m : Memory) (a : Args) : Prop :=
  a.store % 8 = 0 ∧ Fits a.store STORE_FIXED ∧
  blocksPartOffset m a % 8 = 0 ∧ STORE_FIXED ≤ blocksPartOffset m a ∧
  Fits (blocksBase m a) (blocksCount m a * blockNodeSize a.preset) ∧
  a.node < blocksCount m a ∧
  (∀ i j, i < blocksCount m a → j < blocksCount m a → i ≠ j →
    nodeRoot a.preset m a i ≠ nodeRoot a.preset m a j)

/-- Declared readable footprint: the `Store` fixed prefix and `store.blocks` array. -/
def readable (m : Memory) (a : Args) (p : Address) : Prop :=
  Within a.store STORE_FIXED p ∨
  Within (blocksBase m a) (blocksCount m a * blockNodeSize a.preset) p

/-- Declared writable footprint: none (`lantern_is_proposer_equivocation` is read-only). -/
def writable (_ : Memory) (_ : Args) (_ : Address) : Prop := False

/-- Reference behaviour: memory is unchanged and return register holds `1` iff `expectedBool m a`. -/
def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  (∀ p, m' p = m p) ∧
  status = if expectedBool m a then 1 else 0

/-- Documented stack bound per ISA (`docs/reference/fork-choice.md`). -/
def stackBytes : Isa → Nat
  | .x86_64 => 8
  | .arm64 => 0
  | .riscv64 => 0

/-- Function contract for `lantern_is_proposer_equivocation` (`ARCHITECTURE.md` section 8). -/
def spec : Spec Args where
  name := "lantern_is_proposer_equivocation"
  entry := entry
  readable := readable
  writable := writable
  state _ _ _ := False
  resourceFootprint _ _ _ := False
  result := result
  sufficient _ _ := False
  secret _ _ _ := False
  callees := []
  effects _ _ _ effs := effs = []
  stackBound isa _ _ := stackBytes isa

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro _ _ _ _ _ hs _
  cases hs

/-! ### Equivalence with `EthLib.Consensus.Store.isProposerEquivocation` -/

/-- `es.blocks` represents the `blocksCount m a` `BlockNode` entries in `store.blocks` from memory. -/
def StoreMatches (p : Preset) (m : Memory) (a : Args) {fk : EthLib.Base.Fork}
    (es : EthLib.Consensus.Store (toEthLibPreset p) fk) : Prop :=
  (∀ i, i < blocksCount m a →
    ∃ blk, es.blocks[nodeRoot p m a i]? = some blk ∧
      blk.proposerIndex = UInt64.ofNat (nodeProposerIndex p m a i) ∧
      blk.slot = UInt64.ofNat (nodeSlot p m a i)) ∧
  (∀ r blk, es.blocks[r]? = some blk →
    ∃ i < blocksCount m a, r = nodeRoot p m a i)

/-- For any `EthLib.Consensus.Store` matching memory `m`,
`EthLib.Consensus.Store.isProposerEquivocation` agrees identically with `expectedBool m a`. -/
theorem isProposerEquivocation_eq_expectedBool
    {m : Memory} {a : Args} {fk : EthLib.Base.Fork}
    {es : EthLib.Consensus.Store (toEthLibPreset a.preset) fk}
    (hent : entry m a)
    (hmatch : StoreMatches a.preset m a es) :
    es.isProposerEquivocation (nodeRoot a.preset m a a.node) =
      .ok (expectedBool m a) := by
  rcases hent with ⟨_, _, _, _, _, hnode_lt, huniq⟩
  obtain ⟨blk0, hget0, hp0, hs0⟩ := hmatch.1 a.node hnode_lt
  unfold EthLib.Consensus.Store.isProposerEquivocation EthLib.Consensus.Store.block
  rw [hget0]
  dsimp only [bind, Except.bind, pure, Except.pure]
  apply congrArg Except.ok
  rw [Bool.eq_iff_iff]
  simp only [expectedBool, decide_eq_true_eq, one_lt_countMatchingNodes_iff m a hnode_lt]
  have hpair : (es.blocks.toList.filter fun (_, other) =>
      other.proposerIndex = blk0.proposerIndex ∧ other.slot = blk0.slot).Pairwise
      (fun x y => ¬compare x.1 y.1 = Ordering.eq) :=
    Std.TreeMap.distinct_keys_toList.filter _
  constructor
  · intro hgt
    have hother : ∃ x ∈ (es.blocks.toList.filter fun (_, other) =>
        other.proposerIndex = blk0.proposerIndex ∧ other.slot = blk0.slot),
        x ≠ (nodeRoot a.preset m a a.node, blk0) := by
      cases hl : es.blocks.toList.filter fun (_, other) =>
          other.proposerIndex = blk0.proposerIndex ∧ other.slot = blk0.slot with
      | nil =>
        have hlen := hgt
        change 1 < (List.filter (fun x : EthLib.Consensus.Root × _ =>
          match x with | (_, other) => decide (other.proposerIndex = blk0.proposerIndex ∧ other.slot = blk0.slot))
          es.blocks.toList).length at hlen
        rw [hl] at hlen; simp at hlen
      | cons x xs =>
        cases xs with
        | nil =>
          have hlen : 1 < [x].length := by rw [← hl]; exact hgt
          simp at hlen
        | cons y ys =>
          rw [hl] at hpair
          have hnc : ¬compare x.1 y.1 = Ordering.eq := (List.pairwise_cons.mp hpair).1 y (by simp)
          have hxy : x ≠ y := fun h => hnc (by rw [h]; exact Std.ReflCmp.compare_self)
          by_cases hx0 : x = (nodeRoot a.preset m a a.node, blk0)
          · exact ⟨y, by simp, fun hy => hxy (hx0.trans hy.symm)⟩
          · exact ⟨x, by simp, hx0⟩
    obtain ⟨⟨r, blkr⟩, hmemr, hner⟩ := hother
    rw [List.mem_filter] at hmemr
    have hgetr : es.blocks[r]? = some blkr := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp hmemr.1
    obtain ⟨j, hj, rfl⟩ := hmatch.2 r blkr hgetr
    obtain ⟨blkj, hgetj, hpj, hsj⟩ := hmatch.1 j hj
    rw [hgetr] at hgetj
    cases hgetj
    have hjne : j ≠ a.node := by
      intro heq; subst heq
      rw [hgetr] at hget0; cases hget0
      exact hner rfl
    have hpred := of_decide_eq_true hmemr.2
    have hp_eq : nodeProposerIndex a.preset m a j = nodeProposerIndex a.preset m a a.node := by
      have h1 : UInt64.ofNat (nodeProposerIndex a.preset m a j) =
          UInt64.ofNat (nodeProposerIndex a.preset m a a.node) := by
        rw [← hpj, ← hp0]; exact hpred.1
      have h2 := congrArg UInt64.toNat h1
      rwa [UInt64.toNat_ofNat_of_lt' (nodeProposerIndex_lt _ _ _ _),
        UInt64.toNat_ofNat_of_lt' (nodeProposerIndex_lt _ _ _ _)] at h2
    have hs_eq : nodeSlot a.preset m a j = nodeSlot a.preset m a a.node := by
      have h1 : UInt64.ofNat (nodeSlot a.preset m a j) =
          UInt64.ofNat (nodeSlot a.preset m a a.node) := by
        rw [← hsj, ← hs0]; exact hpred.2
      have h2 := congrArg UInt64.toNat h1
      rwa [UInt64.toNat_ofNat_of_lt' (nodeSlot_lt _ _ _ _),
        UInt64.toNat_ofNat_of_lt' (nodeSlot_lt _ _ _ _)] at h2
    exact ⟨j, hj, hjne, hp_eq, hs_eq⟩
  · rintro ⟨j, hj, hjne, hp_eq, hs_eq⟩
    obtain ⟨blkj, hgetj, hpj, hsj⟩ := hmatch.1 j hj
    have hmem0 : (nodeRoot a.preset m a a.node, blk0) ∈
        (es.blocks.toList.filter fun (_, other) =>
          other.proposerIndex = blk0.proposerIndex ∧ other.slot = blk0.slot) := by
      rw [List.mem_filter]
      exact ⟨Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr hget0, decide_eq_true ⟨rfl, rfl⟩⟩
    have hmemj : (nodeRoot a.preset m a j, blkj) ∈
        (es.blocks.toList.filter fun (_, other) =>
          other.proposerIndex = blk0.proposerIndex ∧ other.slot = blk0.slot) := by
      rw [List.mem_filter]
      refine ⟨Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr hgetj, decide_eq_true ⟨?_, ?_⟩⟩
      · rw [hpj, hp0, hp_eq]
      · rw [hsj, hs0, hs_eq]
    have hne_pair : (nodeRoot a.preset m a a.node, blk0) ≠ (nodeRoot a.preset m a j, blkj) := by
      intro heq
      have hr_eq := congrArg Prod.fst heq
      exact huniq a.node j hnode_lt hj hjne.symm hr_eq
    cases hl : es.blocks.toList.filter fun (_, other) =>
        other.proposerIndex = blk0.proposerIndex ∧ other.slot = blk0.slot with
    | nil => rw [hl] at hmem0; cases hmem0
    | cons x xs =>
      cases xs with
      | nil =>
        rw [hl] at hmem0 hmemj
        simp only [List.mem_singleton] at hmem0 hmemj
        exact absurd (hmem0.trans hmemj.symm) hne_pair
      | cons _ _ => simp

end Lantern.Reference.IsProposerEquivocation
