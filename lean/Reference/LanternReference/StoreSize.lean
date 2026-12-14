import EthLib.Base.Uint64
import EthLib.Consensus.Preset
import LanternReference.Common

/-! Lantern's fork-choice StoreRoom layout. Counts are capacities, not
registry lengths. The per-node vote area depends on the pinned EthLib
payload timeliness committee size. No protocol-validity bound on either
u64 input is necessary to detect an unrepresentable allocation. -/

namespace Lantern.Reference.StoreSize

open Lantern.Models Lantern.Contract

set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

structure Args where
  preset : Preset
  room : Nat
  size : Nat
  deriving DecidableEq, Repr

def argsList (a : Args) : List Nat := [a.room, a.size]

abbrev fixedBytes : Nat := 296 + (408 + 16 * 32 + 496 + 16 * 32)
abbrev validatorStride : Nat := 32

def parameters : Preset → EthLib.Consensus.Preset
  | .mainnet => .mainnet
  | .minimal => .minimal

def nodeStride (p : Preset) : Nat := 320 + (parameters p).PTC_SIZE.toNat / 2

@[simp] theorem stride_mainnet : nodeStride .mainnet = 576 := by decide
@[simp] theorem stride_minimal : nodeStride .minimal = 328 := by decide

theorem stride_lt (p : Preset) : nodeStride p < 2 ^ 64 := by cases p <;> decide

def exactSize (p : Preset) (nodes validators : Nat) : Nat :=
  validators * validatorStride + nodes * nodeStride p + fixedBytes

def checkedSize (p : Preset) (nodes validators : UInt64) :
    Except EthLib.Base.ArithError UInt64 := do
  let validatorBytes ← EthLib.Base.Uint64.mulChecked validators (UInt64.ofNat validatorStride)
  let nodeBytes ← EthLib.Base.Uint64.mulChecked nodes (UInt64.ofNat (nodeStride p))
  let parts ← EthLib.Base.Uint64.addChecked validatorBytes nodeBytes
  EthLib.Base.Uint64.addChecked parts (UInt64.ofNat fixedBytes)

private theorem checkedMul (a b : UInt64) :
    EthLib.Base.Uint64.mulChecked a b =
      if a.toNat * b.toNat < 2 ^ 64 then
        .ok (UInt64.ofNat (a.toNat * b.toNat)) else .error .overflow := by
  unfold EthLib.Base.Uint64.mulChecked
  split <;> rfl

private theorem checkedAdd (a b : UInt64) :
    EthLib.Base.Uint64.addChecked a b =
      if a.toNat + b.toNat < 2 ^ 64 then
        .ok (UInt64.ofNat (a.toNat + b.toNat)) else .error .overflow := by
  unfold EthLib.Base.Uint64.addChecked
  split <;> rfl

theorem checkedSize_eq (p : Preset) (nodes validators : UInt64) :
    checkedSize p nodes validators =
      if exactSize p nodes.toNat validators.toNat < 2 ^ 64 then
        .ok (UInt64.ofNat (exactSize p nodes.toNat validators.toNat))
      else .error .overflow := by
  simp only [checkedSize, checkedMul, UInt64.toNat_ofNat',
    Nat.mod_eq_of_lt (stride_lt p), Nat.mod_eq_of_lt (by decide : validatorStride < 2 ^ 64)]
  unfold exactSize
  by_cases hv : validators.toNat * validatorStride < 2 ^ 64
  · rw [ite_eq_left hv]
    simp only [Bind.bind, Except.bind]
    by_cases hn : nodes.toNat * nodeStride p < 2 ^ 64
    · rw [ite_eq_left hn]
      simp only [Except.bind, checkedAdd, UInt64.toNat_ofNat',
        Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt hn]
      by_cases ht : validators.toNat * validatorStride + nodes.toNat * nodeStride p < 2 ^ 64
      · rw [ite_eq_left ht]
        simp only [Except.bind, checkedAdd, UInt64.toNat_ofNat',
          Nat.mod_eq_of_lt ht, Nat.mod_eq_of_lt (by decide : fixedBytes < 2 ^ 64)]
      · rw [ite_eq_right ht, ite_eq_right (by omega)]
    · rw [ite_eq_right hn, ite_eq_right (by omega)]
  · rw [ite_eq_right hv, ite_eq_right (by omega : ¬validators.toNat * validatorStride + nodes.toNat * nodeStride p + fixedBytes < 2 ^ 64)]
    rfl

def entry (_m : Memory) (a : Args) : Prop :=
  a.room % 8 = 0 ∧ Fits a.room 16 ∧
  a.size % 8 = 0 ∧ Fits a.size 8 ∧ Apart a.room 16 a.size 8

def readable (_m : Memory) (a : Args) (p : Address) : Prop := Within a.room 16 p
def writable (_m : Memory) (a : Args) (p : Address) : Prop := Within a.size 8 p

def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  match checkedSize a.preset (UInt64.ofNat (u64At m a.room)) (UInt64.ofNat (u64At m (a.room + 8))) with
  | .ok size => status = Status.OK ∧ HoldsU64 m' a.size size.toNat
  | .error _ => status = Status.INVALID_OVERFLOW ∧ SameBytes m m' a.size 8

def spec : Spec Args where
  name := "lantern_store_size"
  entry := entry
  readable := readable
  writable := writable
  state := fun _ _ _ => False
  resourceFootprint := fun _ _ _ => False
  result := result
  sufficient := fun _ _ => True
  secret := fun _ _ _ => False
  callees := []
  effects := fun _ _ _ actions => actions = []
  stackBound
    | .x86_64, _, _ => 8
    | _, _, _ => 0

theorem readLE_lt (m : Memory) (a k : Nat) : readLE m a k < 256 ^ k := by
  induction k generalizing a with
  | zero => simp [readLE]
  | succ k ih =>
    rw [readLE, Nat.pow_succ]
    have hbyte : (byteAt m a).toNat < 256 := (byteAt m a).toBitVec.isLt
    have hrest := ih (a + 1)
    omega

theorem u64At_lt (m : Memory) (a : Nat) : u64At m a < 2 ^ 64 :=
  readLE_lt m a 8

def accepts (p : Preset) (nodes validators : Nat) : Prop :=
  exactSize p nodes validators < 2 ^ 64

instance (p : Preset) (n v : Nat) : Decidable (accepts p n v) := inferInstanceAs
  (Decidable (exactSize p n v < 2 ^ 64))

theorem result_iff (m : Memory) (a : Args) (status : Nat) (m' : Memory) :
    result m a status m' ↔
      if accepts a.preset (u64At m a.room) (u64At m (a.room + 8)) then
        status = Status.OK ∧ HoldsU64 m' a.size (exactSize a.preset (u64At m a.room) (u64At m (a.room + 8)))
      else status = Status.INVALID_OVERFLOW ∧ SameBytes m m' a.size 8 := by
  unfold result
  rw [checkedSize_eq, UInt64.toNat_ofNat', UInt64.toNat_ofNat',
    Nat.mod_eq_of_lt (u64At_lt m a.room), Nat.mod_eq_of_lt (u64At_lt m (a.room + 8))]
  unfold accepts
  by_cases h : exactSize a.preset (u64At m a.room) (u64At m (a.room + 8)) < 2 ^ 64
  · simp only [h, ite_true, UInt64.toNat_ofNat', Nat.mod_eq_of_lt h]
  · simp only [h, ite_false]

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro m a status m' _ _ h
  dsimp only [spec] at h
  rw [result_iff] at h
  split at h <;> rw [h.1] <;> decide

theorem alignedSize (p : Preset) (nodes validators : Nat) :
    exactSize p nodes validators % 8 = 0 := by
  cases p <;> simp only [exactSize, stride_mainnet, stride_minimal, validatorStride,
    show fixedBytes = 2224 from rfl] <;> omega

theorem positiveSize (p : Preset) (nodes validators : Nat) :
    fixedBytes ≤ exactSize p nodes validators := Nat.le_add_left _ _

theorem retryCountsFit (p : Preset) (n v : Nat) (h : accepts p n v) :
    2 * n < 2 ^ 64 ∧ 2 * v < 2 ^ 64 := by
  cases p <;> simp only [accepts, exactSize, stride_mainnet, stride_minimal,
    validatorStride] at h <;> omega

theorem inRoom {a : Args} {j : Nat} (hFit : Fits a.room 16) (hj : j < 16) :
    Within a.room 16 (addr (a.room + j)) := by
  unfold Fits at hFit
  unfold Within
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

end Lantern.Reference.StoreSize
