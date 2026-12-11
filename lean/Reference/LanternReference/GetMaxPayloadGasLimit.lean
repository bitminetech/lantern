import LanternReference.Common
import EthLib.Consensus.Gossip.Payload

/-!
EthLib-backed reference and ISA-independent `Lantern.Contract.Spec` for
`lantern_get_max_payload_gas_limit` (`docs/reference/networking.md`,
`EthLib.Consensus.Store.getMaxPayloadGasLimit`).

Role: L1. Leaf function (`gloas.o`, gloas × 2 presets).
Arguments: `(store, node)` where `store` points to a well-formed `Store` buffer
and `node` is the `BlockNode` index in `store.blocks`.
Returns `(status, limit)` in the two ABI return registers (`rax`/`rdx`, `x0`/`x1`, `a0`/`a1`).
-/
namespace Lantern.Reference.GetMaxPayloadGasLimit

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
def BLOCK_NODE_PARENT_PAYLOAD : Nat := 256
def BLOCK_NODE_PAYLOAD_VERIFIED : Nat := 272
def BLOCK_NODE_GAS_LIMIT : Nat := 280

def NODE_NONE : Nat := 2 ^ 64 - 1
def PAYLOAD_STATUS_FULL : Nat := 1

def blockNodeSize : Preset → Nat
  | .mainnet => 576
  | .minimal => 328

/-- ABI and preset arguments of `lantern_get_max_payload_gas_limit(store, node) -> (status, limit)`. -/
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

/-- `BlockNode.parent` (`u64`) at `store.blocks[i]`. -/
def nodeParent (p : Preset) (m : Memory) (a : Args) (i : Nat) : Nat :=
  u64At m (blockNodeAddr p m a i + BLOCK_NODE_PARENT)

/-- `BlockNode.parent_payload` (`u64`) at `store.blocks[i]`. -/
def nodeParentPayload (p : Preset) (m : Memory) (a : Args) (i : Nat) : Nat :=
  u64At m (blockNodeAddr p m a i + BLOCK_NODE_PARENT_PAYLOAD)

/-- `BlockNode.payload_verified` (`u64`) at `store.blocks[i]`. -/
def nodePayloadVerified (p : Preset) (m : Memory) (a : Args) (i : Nat) : Nat :=
  u64At m (blockNodeAddr p m a i + BLOCK_NODE_PAYLOAD_VERIFIED)

/-- `BlockNode.gas_limit` (`u64`) at `store.blocks[i]`. -/
def nodeGasLimit (p : Preset) (m : Memory) (a : Args) (i : Nat) : Nat :=
  u64At m (blockNodeAddr p m a i + BLOCK_NODE_GAS_LIMIT)

theorem blocksPartOffset_lt (m : Memory) (a : Args) : blocksPartOffset m a < 2 ^ 64 := u64At_lt m _
theorem blocksCount_lt (m : Memory) (a : Args) : blocksCount m a < 2 ^ 64 := u64At_lt m _
theorem nodeParent_lt (p : Preset) (m : Memory) (a : Args) (i : Nat) : nodeParent p m a i < 2 ^ 64 := u64At_lt m _
theorem nodeParentPayload_lt (p : Preset) (m : Memory) (a : Args) (i : Nat) : nodeParentPayload p m a i < 2 ^ 64 := u64At_lt m _
theorem nodePayloadVerified_lt (p : Preset) (m : Memory) (a : Args) (i : Nat) : nodePayloadVerified p m a i < 2 ^ 64 := u64At_lt m _
theorem nodeGasLimit_lt (p : Preset) (m : Memory) (a : Args) (i : Nat) : nodeGasLimit p m a i < 2 ^ 64 := u64At_lt m _

/-- `saturating_sub(x, 1)` over `Nat`. -/
def saturatingSub1 (x : Nat) : Nat :=
  if x = 0 then 0 else x - 1

/-- Checked `p + saturating_sub(p // 1024, 1)`. -/
def maxGasLimitAfterNat (p : Nat) : Except Nat Nat :=
  let limit := p + saturatingSub1 (p / 1024)
  if limit < 2 ^ 64 then .ok limit else .error Status.INVALID_OVERFLOW

/-- Fuel-indexed ancestor walk from `cur` to the closest full ancestor or `NODE_NONE`. -/
def walkGasLimit (m : Memory) (a : Args) (bidGasLimit : Nat) : Nat → Nat → Except Nat Nat
  | 0, _ => .ok bidGasLimit
  | fuel + 1, cur =>
    let par := nodeParent a.preset m a cur
    if par = NODE_NONE then
      .ok bidGasLimit
    else if nodeParentPayload a.preset m a cur = PAYLOAD_STATUS_FULL then
      if nodePayloadVerified a.preset m a par = 0 then
        .error Status.INVALID_PARENT_PAYLOAD
      else
        maxGasLimitAfterNat (nodeGasLimit a.preset m a par)
    else
      walkGasLimit m a bidGasLimit fuel par

/-- Expected `(status / limit)` result for `lantern_get_max_payload_gas_limit`. -/
def expectedResult (m : Memory) (a : Args) : Except Nat Nat :=
  walkGasLimit m a (nodeGasLimit a.preset m a a.node) (a.node + 1) a.node

/-- Expected status code returned in `rax` / `x0` / `a0`. -/
def expectedStatus (m : Memory) (a : Args) : Nat :=
  match expectedResult m a with
  | .ok _ => Status.OK
  | .error code => code

/-- Caller must:
- `store` is an 8-byte aligned, non-wrapping `Store` buffer covering `STORE_FIXED` (`2224`) bytes.
- `blocksPartOffset` (`store + 264`) is 8-byte aligned and `≥ STORE_FIXED`, with `store.blocks`
  fitting in 64-bit address space (`Fits (blocksBase m a) (blocksCount m a * blockNodeSize a.preset)`).
- `node` is a valid index into `store.blocks` (`< blocksCount m a`).
- Every node with a parent (`parent ≠ NODE_NONE`) has `parent < i`. -/
def entry (m : Memory) (a : Args) : Prop :=
  a.store % 8 = 0 ∧ Fits a.store STORE_FIXED ∧
  blocksPartOffset m a % 8 = 0 ∧ STORE_FIXED ≤ blocksPartOffset m a ∧
  Fits (blocksBase m a) (blocksCount m a * blockNodeSize a.preset) ∧
  a.node < blocksCount m a ∧
  (∀ i, i < blocksCount m a → nodeParent a.preset m a i ≠ NODE_NONE →
    nodeParent a.preset m a i < i)

/-- Declared readable footprint: the `Store` fixed prefix and `store.blocks` array. -/
def readable (m : Memory) (a : Args) (p : Address) : Prop :=
  Within a.store STORE_FIXED p ∨
  Within (blocksBase m a) (blocksCount m a * blockNodeSize a.preset) p

/-- Declared writable footprint: none (`lantern_get_max_payload_gas_limit` is read-only). -/
def writable (_ : Memory) (_ : Args) (_ : Address) : Prop := False

/-- Reference behaviour: memory is unchanged and status matches `expectedStatus m a`. -/
def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  (∀ p, m' p = m p) ∧
  status = expectedStatus m a

/-- Documented stack bound per ISA (`docs/reference/networking.md`). -/
def stackBytes : Isa → Nat
  | .x86_64 => 8
  | .arm64 => 0
  | .riscv64 => 0

/-- ISA-independent contract for `lantern_get_max_payload_gas_limit` (`docs/reference/networking.md`, Role L1). -/
def spec : Spec Args where
  name := "lantern_get_max_payload_gas_limit"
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

theorem walkGasLimit_fuel_ge {m : Memory} {a : Args} {bid : Nat} (hent : entry m a) :
    ∀ cur, cur < blocksCount m a → ∀ fuel, cur < fuel →
      walkGasLimit m a bid fuel cur = walkGasLimit m a bid (cur + 1) cur := by
  intro cur
  induction cur using Nat.strongRecOn with
  | ind cur ih =>
    intro hcur fuel hfuel
    cases fuel with
    | zero => omega
    | succ k =>
      unfold walkGasLimit
      by_cases hpar_none : nodeParent a.preset m a cur = NODE_NONE
      · simp [hpar_none]
      · by_cases hpp : nodeParentPayload a.preset m a cur = PAYLOAD_STATUS_FULL
        · simp [hpar_none, hpp]
        · simp only [hpar_none, hpp, ↓reduceIte]
          have hpar_lt : nodeParent a.preset m a cur < cur := hent.2.2.2.2.2.2 cur hcur hpar_none
          have hpar_cnt : nodeParent a.preset m a cur < blocksCount m a := Nat.lt_trans hpar_lt hcur
          rw [ih _ hpar_lt hpar_cnt k (by omega)]
          exact (ih _ hpar_lt hpar_cnt cur hpar_lt).symm

/-! ### Congruence Helpers for `PublicTrace` -/

theorem readLE_congr {m₁ m₂ : Memory} {base n : Nat}
    (h : ∀ i, i < n → m₁ (addr (base + i)) = m₂ (addr (base + i))) :
    readLE m₁ base n = readLE m₂ base n := by
  induction n generalizing base with
  | zero => rfl
  | succ k ih =>
    unfold readLE
    have h0 : byteAt m₁ base = byteAt m₂ base := by
      unfold byteAt
      congr 1
      simpa using h 0 (by omega)
    have hrest : readLE m₁ (base + 1) k = readLE m₂ (base + 1) k :=
      ih (fun i hi => by simpa [Nat.add_assoc, Nat.add_comm 1] using h (i + 1) (by omega))
    rw [h0, hrest]

theorem u64At_congr {m₁ m₂ : Memory} {a : Nat}
    (h : ∀ i, i < 8 → m₁ (addr (a + i)) = m₂ (addr (a + i))) :
    u64At m₁ a = u64At m₂ a :=
  readLE_congr h

private theorem within_addr_add {base n off len : Nat} (hfit : Fits base n) (hle : off + len ≤ n)
    {i : Nat} (hi : i < len) :
    Within base n (addr (base + off + i)) := by
  unfold Fits at hfit
  unfold Within addr
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

theorem blocksPartOffset_congr {m₁ m₂ : Memory} {a : Args}
    (hent : entry m₁ a)
    (h : ∀ p, readable m₁ a p → m₁ p = m₂ p) :
    blocksPartOffset m₂ a = blocksPartOffset m₁ a := by
  unfold blocksPartOffset
  apply u64At_congr
  intro i hi
  exact (h (addr (a.store + STORE_BLOCKS_OFFSET + i))
    (Or.inl (within_addr_add hent.2.1 (by unfold STORE_BLOCKS_OFFSET STORE_FIXED CONFIG_SIZE; omega) hi))).symm

theorem blocksCount_congr {m₁ m₂ : Memory} {a : Args}
    (hent : entry m₁ a)
    (h : ∀ p, readable m₁ a p → m₁ p = m₂ p) :
    blocksCount m₂ a = blocksCount m₁ a := by
  unfold blocksCount
  apply u64At_congr
  intro i hi
  exact (h (addr (a.store + STORE_BLOCKS_COUNT + i))
    (Or.inl (within_addr_add hent.2.1 (by unfold STORE_BLOCKS_COUNT STORE_FIXED CONFIG_SIZE; omega) hi))).symm

theorem blocksBase_congr {m₁ m₂ : Memory} {a : Args}
    (hent : entry m₁ a)
    (h : ∀ p, readable m₁ a p → m₁ p = m₂ p) :
    blocksBase m₂ a = blocksBase m₁ a := by
  unfold blocksBase
  rw [blocksPartOffset_congr hent h]

private theorem nodeField_congr {m₁ m₂ : Memory} {a : Args}
    (hent : entry m₁ a)
    (h : ∀ p, readable m₁ a p → m₁ p = m₂ p)
    {idx off : Nat} (hidx : idx < blocksCount m₁ a) (hoff : off + 8 ≤ blockNodeSize a.preset) :
    u64At m₂ (blockNodeAddr a.preset m₂ a idx + off) =
      u64At m₁ (blockNodeAddr a.preset m₁ a idx + off) := by
  have hbase : blocksBase m₂ a = blocksBase m₁ a := blocksBase_congr hent h
  unfold blockNodeAddr
  rw [hbase]
  apply u64At_congr
  intro j hj
  have hle : idx * blockNodeSize a.preset + off + 8 ≤ blocksCount m₁ a * blockNodeSize a.preset := by
    have h1 : (idx + 1) * blockNodeSize a.preset ≤ blocksCount m₁ a * blockNodeSize a.preset :=
      Nat.mul_le_mul_right _ hidx
    rw [Nat.add_mul, Nat.one_mul] at h1
    omega
  have hwithin : Within (blocksBase m₁ a) (blocksCount m₁ a * blockNodeSize a.preset)
      (addr (blocksBase m₁ a + (idx * blockNodeSize a.preset + off) + j)) :=
    within_addr_add hent.2.2.2.2.1 hle hj
  rw [show blocksBase m₁ a + idx * blockNodeSize a.preset + off + j =
      blocksBase m₁ a + (idx * blockNodeSize a.preset + off) + j by omega]
  exact (h _ (Or.inr hwithin)).symm

theorem nodeParent_congr {m₁ m₂ : Memory} {a : Args}
    (hent : entry m₁ a) (h : ∀ p, readable m₁ a p → m₁ p = m₂ p)
    {idx : Nat} (hidx : idx < blocksCount m₁ a) :
    nodeParent a.preset m₂ a idx = nodeParent a.preset m₁ a idx :=
  nodeField_congr hent h hidx (by cases hp : a.preset <;> unfold BLOCK_NODE_PARENT blockNodeSize <;> decide)

theorem nodeParentPayload_congr {m₁ m₂ : Memory} {a : Args}
    (hent : entry m₁ a) (h : ∀ p, readable m₁ a p → m₁ p = m₂ p)
    {idx : Nat} (hidx : idx < blocksCount m₁ a) :
    nodeParentPayload a.preset m₂ a idx = nodeParentPayload a.preset m₁ a idx :=
  nodeField_congr hent h hidx (by cases hp : a.preset <;> unfold BLOCK_NODE_PARENT_PAYLOAD blockNodeSize <;> decide)

theorem nodePayloadVerified_congr {m₁ m₂ : Memory} {a : Args}
    (hent : entry m₁ a) (h : ∀ p, readable m₁ a p → m₁ p = m₂ p)
    {idx : Nat} (hidx : idx < blocksCount m₁ a) :
    nodePayloadVerified a.preset m₂ a idx = nodePayloadVerified a.preset m₁ a idx :=
  nodeField_congr hent h hidx (by cases hp : a.preset <;> unfold BLOCK_NODE_PAYLOAD_VERIFIED blockNodeSize <;> decide)

theorem nodeGasLimit_congr {m₁ m₂ : Memory} {a : Args}
    (hent : entry m₁ a) (h : ∀ p, readable m₁ a p → m₁ p = m₂ p)
    {idx : Nat} (hidx : idx < blocksCount m₁ a) :
    nodeGasLimit a.preset m₂ a idx = nodeGasLimit a.preset m₁ a idx :=
  nodeField_congr hent h hidx (by cases hp : a.preset <;> unfold BLOCK_NODE_GAS_LIMIT blockNodeSize <;> decide)

/-! ### Equivalence with `EthLib.Consensus.Store.getMaxPayloadGasLimit` -/

/-- `es.blocks` represents the `blocksCount m a` `BlockNode` entries in `store.blocks` from memory. -/
def StoreMatches (p : Preset) (m : Memory) (a : Args) {fk : EthLib.Base.Fork}
    (gloas : .glamsterdam ≤ fk)
    (es : EthLib.Consensus.Store (toEthLibPreset p) fk) : Prop :=
  ∀ i, i < blocksCount m a →
    ∃ blk, es.blocks[nodeRoot p m a i]? = some blk ∧
      (blk.body.signedExecutionPayloadBid gloas).message.gasLimit.toNat = nodeGasLimit p m a i ∧
      (nodeParent p m a i = NODE_NONE → es.blocks[blk.parentRoot]? = none) ∧
      (nodeParent p m a i ≠ NODE_NONE →
        ∃ parBlk,
          es.blocks[blk.parentRoot]? = some parBlk ∧
          es.blocks[nodeRoot p m a (nodeParent p m a i)]? = some parBlk ∧
          parBlk.slot < blk.slot ∧
          (EthLib.Consensus.Store.parentPayloadStatus blk parBlk = EthLib.Consensus.PayloadStatus.full ↔
            nodeParentPayload p m a i = PAYLOAD_STATUS_FULL) ∧
          (nodeParentPayload p m a i = PAYLOAD_STATUS_FULL →
            (nodePayloadVerified p m a (nodeParent p m a i) = 0 →
              (es.payloads gloas)[blk.parentRoot]? = none) ∧
            (nodePayloadVerified p m a (nodeParent p m a i) ≠ 0 →
              ∃ env, (es.payloads gloas)[blk.parentRoot]? = some env ∧
                env.payload.gasLimit.toNat = nodeGasLimit p m a (nodeParent p m a i))))

theorem maxGasLimitAfter_eq_maxGasLimitAfterNat (p : UInt64) :
    match (EthLib.Base.maxGasLimitAfter p).mapError EthLib.Consensus.ForkChoiceError.arith,
          maxGasLimitAfterNat p.toNat with
    | .ok limit, .ok exp => limit.toNat = exp
    | .error (.payloadNotVerified _), .error s => s = Status.INVALID_PARENT_PAYLOAD
    | .error (.arith .overflow), .error s => s = Status.INVALID_OVERFLOW
    | _, _ => False := by
  unfold EthLib.Base.maxGasLimitAfter EthLib.Base.Uint64.addChecked
    EthLib.Base.Uint64.saturatingSub maxGasLimitAfterNat saturatingSub1 Except.mapError
  have hp : p.toNat < 2 ^ 64 := p.toBitVec.isLt
  have h1024 : ((p / 1024 : UInt64)).toNat = p.toNat / 1024 := by
    rw [UInt64.toNat_div]; rfl
  have hsub : (if (1 : UInt64) < p / 1024 then p / 1024 - 1 else 0).toNat =
      if p.toNat / 1024 = 0 then 0 else p.toNat / 1024 - 1 := by
    by_cases hlt : (1 : UInt64) < p / 1024
    · have hgt : 1 < p.toNat / 1024 := by
        have hlt' : (1 : UInt64).toNat < (p / 1024).toNat := UInt64.lt_iff_toNat_lt.mp hlt
        rwa [h1024] at hlt'
      have hne : p.toNat / 1024 ≠ 0 := by omega
      simp only [hlt, ↓reduceIte, hne]
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt hlt), h1024]
      rfl
    · have hle : p.toNat / 1024 ≤ 1 := by
        have hlt' : ¬((1 : UInt64).toNat < (p / 1024).toNat) := fun h =>
          hlt (UInt64.lt_iff_toNat_lt.mpr h)
        rw [h1024] at hlt'
        exact Nat.le_of_not_lt hlt'
      rcases (by omega : p.toNat / 1024 = 0 ∨ p.toNat / 1024 = 1) with hz | hone
      · simp [hlt, hz]
      · simp [hlt, hone]
  rw [hsub]
  by_cases hfit : p.toNat + (if p.toNat / 1024 = 0 then 0 else p.toNat / 1024 - 1) < 2 ^ 64
  · simp only [hfit, ↓reduceIte]
    rw [UInt64.toNat_add, hsub, Nat.mod_eq_of_lt hfit]
  · simp only [hfit, ↓reduceIte]

private theorem walk_eq_walkGasLimit
    {m : Memory} {a : Args} {fk : EthLib.Base.Fork} {gloas : .glamsterdam ≤ fk}
    {es : EthLib.Consensus.Store (toEthLibPreset a.preset) fk}
    (hent : entry m a) (hmatch : StoreMatches a.preset m a gloas es)
    {blk0 : EthLib.Consensus.BeaconBlock (toEthLibPreset a.preset) fk}
    (hblk0 : es.blocks[nodeRoot a.preset m a a.node]? = some blk0) :
    ∀ cur, cur < blocksCount m a →
      ∀ blki, es.blocks[nodeRoot a.preset m a cur]? = some blki →
      match EthLib.Consensus.Store.getMaxPayloadGasLimit.walk es gloas blk0 blki,
            walkGasLimit m a (nodeGasLimit a.preset m a a.node) (cur + 1) cur with
      | .ok limit, .ok exp => limit.toNat = exp
      | .error (.payloadNotVerified _), .error s => s = Status.INVALID_PARENT_PAYLOAD
      | .error (.arith .overflow), .error s => s = Status.INVALID_OVERFLOW
      | _, _ => False := by
  intro cur
  induction cur using Nat.strongRecOn with
  | ind cur ih =>
    intro hcur blki hblki
    obtain ⟨blk, hget, _, hnone, hsome⟩ := hmatch cur hcur
    rw [hblki] at hget
    cases hget
    rw [EthLib.Consensus.Store.getMaxPayloadGasLimit.walk.eq_1]
    unfold walkGasLimit
    by_cases hpar_none : nodeParent a.preset m a cur = NODE_NONE
    · simp only [hpar_none, ↓reduceIte, hnone hpar_none]
      dsimp only [pure, Except.pure]
      obtain ⟨blk0', hget0', hgl0, _, _⟩ := hmatch a.node hent.2.2.2.2.2.1
      rw [hblk0] at hget0'
      cases hget0'
      exact hgl0
    · obtain ⟨parBlk, hpar_root, hpar_node, hslot, hfull_iff, hfull_ver⟩ := hsome hpar_none
      have hpar_lt : nodeParent a.preset m a cur < cur := hent.2.2.2.2.2.2 cur hcur hpar_none
      have hpar_cnt : nodeParent a.preset m a cur < blocksCount m a := Nat.lt_trans hpar_lt hcur
      simp only [hpar_none, ↓reduceIte, hpar_root]
      by_cases hpp : nodeParentPayload a.preset m a cur = PAYLOAD_STATUS_FULL
      · have hfull : EthLib.Consensus.Store.parentPayloadStatus blki parBlk =
            EthLib.Consensus.PayloadStatus.full := hfull_iff.mpr hpp
        simp only [hpp, hfull, ↓reduceIte]
        obtain ⟨hver0, hver1⟩ := hfull_ver hpp
        by_cases hv : nodePayloadVerified a.preset m a (nodeParent a.preset m a cur) = 0
        · simp only [hv, ↓reduceIte, hver0 hv]
          rfl
        · obtain ⟨env, henv, henv_gl⟩ := hver1 hv
          simp only [hv, ↓reduceIte, henv]
          have hm := maxGasLimitAfter_eq_maxGasLimitAfterNat env.payload.gasLimit
          rwa [henv_gl] at hm
      · have hnfull : EthLib.Consensus.Store.parentPayloadStatus blki parBlk ≠
            EthLib.Consensus.PayloadStatus.full :=
          fun h => hpp (hfull_iff.mp h)
        simp only [hpp, hnfull, ↓reduceIte, hslot]
        rw [walkGasLimit_fuel_ge hent _ hpar_cnt cur hpar_lt]
        exact ih (nodeParent a.preset m a cur) hpar_lt hpar_cnt parBlk hpar_node

/-- For any `EthLib.Consensus.Store` matching memory `m`,
`EthLib.Consensus.Store.getMaxPayloadGasLimit` agrees identically with `expectedResult m a`. -/
theorem getMaxPayloadGasLimit_eq_expectedResult
    {m : Memory} {a : Args} {fk : EthLib.Base.Fork} {gloas : .glamsterdam ≤ fk}
    {es : EthLib.Consensus.Store (toEthLibPreset a.preset) fk}
    (hent : entry m a)
    (hmatch : StoreMatches a.preset m a gloas es)
    {blk0 : EthLib.Consensus.BeaconBlock (toEthLibPreset a.preset) fk}
    (hblk0 : es.blocks[nodeRoot a.preset m a a.node]? = some blk0) :
    match es.getMaxPayloadGasLimit gloas blk0, expectedResult m a with
    | .ok limit, .ok exp => limit.toNat = exp
    | .error (.payloadNotVerified _), .error s => s = Status.INVALID_PARENT_PAYLOAD
    | .error (.arith .overflow), .error s => s = Status.INVALID_OVERFLOW
    | _, _ => False := by
  unfold EthLib.Consensus.Store.getMaxPayloadGasLimit expectedResult
  exact walk_eq_walkGasLimit hent hmatch hblk0 a.node hent.2.2.2.2.2.1 blk0 hblk0

end Lantern.Reference.GetMaxPayloadGasLimit
