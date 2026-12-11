import LanternReference.Common
import EthLib.Consensus.ForkChoice.Handlers

/-!
EthLib-backed reference and ISA-independent `Lantern.Contract.Spec` for
`lantern_is_valid_dependent_root` (`docs/reference/fork-choice.md`,
`EthLib.Consensus.Store.isValidDependentRoot`).

Role: L1. Leaf function (`<fork>.o`, fulu..gloas × 2 presets).
Arguments: `(store, node, dependent_slot, head)` where `store` points to a
well-formed `Store` buffer, `node` is the `BlockNode` index of the root,
`dependent_slot` is a `u64`, and `head` is the `BlockNode` index of
`get_head(store)`.
Returns `1` in the integer return register (`rax`/`x0`/`a0`) when `node = head`
or some `BlockNode` in `store.blocks` has `parent = node` and `slot > dependent_slot`,
and `0` otherwise.
-/
namespace Lantern.Reference.IsValidDependentRoot

open Lantern.Reference
open Lantern.Contract
open Lantern.Models

/-- `Store` and `BlockNode` byte offsets and sizes (`include/lantern.inc`, `include/{mainnet,minimal}/preset.inc`). -/
def STORE_BLOCKS_OFFSET : Nat := 264
def STORE_BLOCKS_COUNT : Nat := 272
def CONFIG_SIZE : Nat := 1928
def STORE_FIXED : Nat := 296 + CONFIG_SIZE

def BLOCK_NODE_ROOT : Nat := 0
def BLOCK_NODE_PARENT_ROOT : Nat := 32
def BLOCK_NODE_SLOT : Nat := 64
def BLOCK_NODE_PARENT : Nat := 80

def blockNodeSize : Preset → Nat
  | .mainnet => 576
  | .minimal => 328

/-- ABI and preset arguments of `lantern_is_valid_dependent_root(store, node, dependent_slot, head) -> flag`. -/
structure Args where
  preset : Preset
  store : Nat
  node : Nat
  dependent_slot : Nat
  head : Nat
  deriving DecidableEq, Repr

/-- Register arguments in core ABI order (`store`, `node`, `dependent_slot`, `head`). -/
def argsList (a : Args) : List Nat := [a.store, a.node, a.dependent_slot, a.head]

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

/-- `BlockNode.parent_root` (32 bytes) at `store.blocks[i]`. -/
def nodeParentRoot (p : Preset) (m : Memory) (a : Args) (i : Nat) : EthLib.Consensus.Root :=
  Vector.ofFn fun j : Fin 32 => byteAt m (blockNodeAddr p m a i + BLOCK_NODE_PARENT_ROOT + j.val)

/-- `BlockNode.slot` (`u64`) at `store.blocks[i]`. -/
def nodeSlot (p : Preset) (m : Memory) (a : Args) (i : Nat) : Nat :=
  u64At m (blockNodeAddr p m a i + BLOCK_NODE_SLOT)

/-- `BlockNode.parent` (`u64`) at `store.blocks[i]`. -/
def nodeParent (p : Preset) (m : Memory) (a : Args) (i : Nat) : Nat :=
  u64At m (blockNodeAddr p m a i + BLOCK_NODE_PARENT)

theorem blocksCount_lt (m : Memory) (a : Args) : blocksCount m a < 2 ^ 64 := u64At_lt m _
theorem nodeSlot_lt (p : Preset) (m : Memory) (a : Args) (i : Nat) : nodeSlot p m a i < 2 ^ 64 := u64At_lt m _
theorem nodeParent_lt (p : Preset) (m : Memory) (a : Args) (i : Nat) : nodeParent p m a i < 2 ^ 64 := u64At_lt m _

/-- Recursive scan of `count` consecutive `BlockNode` entries starting at index `start`. -/
def hasChildAfter (m : Memory) (a : Args) (start count : Nat) : Bool :=
  match count with
  | 0 => false
  | k + 1 =>
    (decide (nodeParent a.preset m a start = a.node) &&
     decide (a.dependent_slot < nodeSlot a.preset m a start)) ||
    hasChildAfter m a (start + 1) k

/-- Expected boolean return value (`node = head ∨ ∃ child of node with slot > dependent_slot`). -/
def expectedBool (m : Memory) (a : Args) : Bool :=
  decide (a.node = a.head) || hasChildAfter m a 0 (blocksCount m a)

theorem hasChildAfter_eq_any (m : Memory) (a : Args) :
    ∀ count start,
      hasChildAfter m a start count =
        (List.range count).any fun j =>
          decide (nodeParent a.preset m a (start + j) = a.node) &&
          decide (a.dependent_slot < nodeSlot a.preset m a (start + j))
  | 0, start => by simp [hasChildAfter]
  | k + 1, start => by
    rw [hasChildAfter, List.range_succ_eq_map, List.any_cons, List.any_map]
    simp only [Nat.add_zero, Function.comp_def]
    rw [hasChildAfter_eq_any m a k (start + 1)]
    simp only [Nat.add_assoc, Nat.add_comm 1]

theorem hasChildAfter_true_iff (m : Memory) (a : Args) (start count : Nat) :
    hasChildAfter m a start count = true ↔
      ∃ j < count,
        nodeParent a.preset m a (start + j) = a.node ∧
        a.dependent_slot < nodeSlot a.preset m a (start + j) := by
  rw [hasChildAfter_eq_any, List.any_eq_true]
  simp only [List.mem_range, Bool.and_eq_true, decide_eq_true_eq]

/-- Caller must:
- `store` is an 8-byte aligned, non-wrapping `Store` buffer covering `STORE_FIXED` (`2224`) bytes.
- `store.blocks` `PartRef` points to an 8-byte aligned, non-wrapping array of `BlockNode`s at or
  after `STORE_FIXED`.
- `node` and `head` are valid indices into `store.blocks` (`< blocksCount m a`), and
  `dependent_slot < 2^64`.
- `BlockNode` roots in `store.blocks` are pairwise distinct, and `BlockNode.parent = node` agrees
  with `BlockNode.parent_root = store.blocks[node].root`. -/
def entry (m : Memory) (a : Args) : Prop :=
  a.store % 8 = 0 ∧ Fits a.store STORE_FIXED ∧
  blocksPartOffset m a % 8 = 0 ∧ STORE_FIXED ≤ blocksPartOffset m a ∧
  Fits (blocksBase m a) (blocksCount m a * blockNodeSize a.preset) ∧
  a.node < blocksCount m a ∧
  a.head < blocksCount m a ∧
  a.dependent_slot < 2 ^ 64 ∧
  (∀ i j, i < blocksCount m a → j < blocksCount m a → i ≠ j →
    nodeRoot a.preset m a i ≠ nodeRoot a.preset m a j) ∧
  (∀ i, i < blocksCount m a →
    (nodeParent a.preset m a i = a.node ↔ nodeParentRoot a.preset m a i = nodeRoot a.preset m a a.node))

/-- Declared readable footprint: the `Store` fixed prefix and `store.blocks` array. -/
def readable (m : Memory) (a : Args) (p : Address) : Prop :=
  Within a.store STORE_FIXED p ∨
  Within (blocksBase m a) (blocksCount m a * blockNodeSize a.preset) p

/-- Declared writable footprint: none (`lantern_is_valid_dependent_root` is read-only). -/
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

/-- Function contract for `lantern_is_valid_dependent_root` (`ARCHITECTURE.md` section 8). -/
def spec : Spec Args where
  name := "lantern_is_valid_dependent_root"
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

/-! ### Equivalence with `EthLib.Consensus.Store.isValidDependentRoot` -/

/-- `es.blocks` represents the `blocksCount m a` `BlockNode` entries in `store.blocks` from memory. -/
def StoreMatches (p : Preset) (m : Memory) (a : Args) {fk : EthLib.Base.Fork}
    (es : EthLib.Consensus.Store (toEthLibPreset p) fk) : Prop :=
  (∀ i, i < blocksCount m a →
    ∃ blk, es.blocks[nodeRoot p m a i]? = some blk ∧
      blk.parentRoot = nodeParentRoot p m a i ∧
      blk.slot = UInt64.ofNat (nodeSlot p m a i)) ∧
  (∀ r blk, es.blocks[r]? = some blk →
    ∃ i < blocksCount m a, r = nodeRoot p m a i)

/-- For any `EthLib.Consensus.Store` matching memory `m` whose `getHead` returns `nodeRoot a.head`,
`EthLib.Consensus.Store.isValidDependentRoot` agrees identically with `expectedBool m a`. -/
theorem isValidDependentRoot_eq_expectedBool
    {m : Memory} {a : Args} {fk : EthLib.Base.Fork}
    {es : EthLib.Consensus.Store (toEthLibPreset a.preset) fk}
    {cfg : EthLib.Consensus.Config}
    {hd : EthLib.Consensus.ForkChoiceNode}
    (hent : entry m a)
    (hmatch : StoreMatches a.preset m a es)
    (hhead : es.getHead cfg = .ok hd)
    (hroot : hd.root = nodeRoot a.preset m a a.head) :
    es.isValidDependentRoot cfg (nodeRoot a.preset m a a.node) (UInt64.ofNat a.dependent_slot) =
      .ok (expectedBool m a) := by
  rcases hent with ⟨_, _, _, _, _, hnode_lt, hhead_lt, hdep_lt, huniq, hpar⟩
  unfold EthLib.Consensus.Store.isValidDependentRoot
  rw [hhead]
  dsimp only [bind, Except.bind, pure, Except.pure]
  rw [hroot]
  by_cases hnh : a.node = a.head
  · simp [expectedBool, hnh]
  · have hroot_ne : nodeRoot a.preset m a a.node ≠ nodeRoot a.preset m a a.head :=
      huniq a.node a.head hnode_lt hhead_lt hnh
    simp only [hroot_ne, ↓reduceIte, expectedBool, hnh, decide_false, Bool.false_or]
    apply congrArg Except.ok
    rw [Bool.eq_iff_iff, List.any_eq_true, hasChildAfter_true_iff]
    constructor
    · rintro ⟨⟨r, blk⟩, hmem, hdec⟩
      simp only [decide_eq_true_eq] at hdec
      rcases hdec with ⟨hpr, hsl⟩
      have hget : es.blocks[r]? = some blk := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp hmem
      obtain ⟨i, hi, rfl⟩ := hmatch.2 r blk hget
      obtain ⟨blk', hget', hpr', hsl'⟩ := hmatch.1 i hi
      rw [hget] at hget'
      cases hget'
      have hpr_eq : nodeParentRoot a.preset m a i = nodeRoot a.preset m a a.node := by
        rw [← hpr']; exact hpr
      have hpar_i : nodeParent a.preset m a i = a.node := (hpar i hi).mpr hpr_eq
      have hsl_lt : a.dependent_slot < nodeSlot a.preset m a i := by
        rw [hsl'] at hsl
        have hlt_nat : (UInt64.ofNat a.dependent_slot).toNat < (UInt64.ofNat (nodeSlot a.preset m a i)).toNat :=
          UInt64.lt_iff_toNat_lt.mp hsl
        rw [UInt64.toNat_ofNat_of_lt' hdep_lt, UInt64.toNat_ofNat_of_lt' (nodeSlot_lt _ _ _ _)] at hlt_nat
        exact hlt_nat
      exact ⟨i, hi, by simpa using hpar_i, by simpa using hsl_lt⟩
    · rintro ⟨i, hi, hpar_i, hsl_lt⟩
      simp only [Nat.zero_add] at hpar_i hsl_lt
      obtain ⟨blk, hget, hpr', hsl'⟩ := hmatch.1 i hi
      have hmem : (nodeRoot a.preset m a i, blk) ∈ es.blocks.toList :=
        Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr hget
      refine ⟨(nodeRoot a.preset m a i, blk), hmem, ?_⟩
      simp only [decide_eq_true_eq]
      refine ⟨?_, ?_⟩
      · rw [hpr']; exact (hpar i hi).mp hpar_i
      · rw [hsl', UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat_of_lt' hdep_lt,
          UInt64.toNat_ofNat_of_lt' (nodeSlot_lt _ _ _ _)]
        exact hsl_lt

end Lantern.Reference.IsValidDependentRoot
