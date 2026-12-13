import EthLib.Base.Uint64
import EthLib.Consensus.Preset
import LanternReference.Common

/-!
Size a PubkeyCache using the layout in block-processing.md and the
BlsKeyCache layout from the pinned asm-crypto dependency. EthLib supplies
preset constants and checked UInt64 arithmetic.
-/

namespace Lantern.Reference.PubkeyCacheSize
set_option maxHeartbeats 2000000

open Lantern.Models Lantern.Contract

/-- Both fields are pointers. Preset and fork identify the linked copy. -/
structure Args where
  preset : Preset
  fork : Fork
  validators : Nat
  size : Nat
  deriving DecidableEq, Repr

def argsList (a : Args) : List Nat := [a.validators, a.size]

def ethPreset : Preset → EthLib.Consensus.Preset
  | .mainnet => .mainnet
  | .minimal => .minimal

def validatorRegistryLimit (p : Preset) : Nat :=
  (ethPreset p).VALIDATOR_REGISTRY_LIMIT.toNat

def syncCommitteeSize (p : Preset) : Nat :=
  (ethPreset p).SYNC_COMMITTEE_SIZE.toNat

abbrev fixedFields : Nat := 4 * 8
abbrev signatureTable : Nat := 32 * 1024 * 1024
abbrev entryBytes : Nat := 8 + 48 + 96

/-- Align the valid flag and one u64 per sync committee member to 64 bytes. -/
def syncIndices (p : Preset) : Nat := (8 * (1 + syncCommitteeSize p) + 63) / 64 * 64

def fixedBytes (p : Preset) : Nat := fixedFields + signatureTable + syncIndices p

def exactSize (p : Preset) (n : Nat) : Nat := fixedBytes p + entryBytes * n

def maxValidators (p : Preset) : Nat := (2 ^ 64 - 1 - fixedBytes p) / entryBytes

theorem prefix_mainnet : fixedBytes .mainnet = 33558624 := by decide
theorem prefix_minimal : fixedBytes .minimal = 33554784 := by decide

theorem maxValidators_mainnet : maxValidators .mainnet = 121360158379447322 := by decide
theorem maxValidators_minimal : maxValidators .minimal = 121360158379447347 := by decide

theorem exactSize_lt_iff (p : Preset) (n : Nat) :
    exactSize p n < 2 ^ 64 ↔ n ≤ maxValidators p := by
  cases p
  · rw [maxValidators_mainnet, exactSize, prefix_mainnet]
    change 33558624 + 152 * n < 2 ^ 64 ↔ n ≤ 121360158379447322
    omega
  · rw [maxValidators_minimal, exactSize, prefix_minimal]
    change 33554784 + 152 * n < 2 ^ 64 ↔ n ≤ 121360158379447347
    omega

theorem exactSize_aligned (p : Preset) (n : Nat) : exactSize p n % 8 = 0 := by
  cases p <;> simp only [exactSize, prefix_mainnet, prefix_minimal] <;>
    change (_ + 152 * n) % 8 = 0 <;> omega

theorem protocolCapacity (p : Preset) (n : Nat) (h : n ≤ validatorRegistryLimit p) :
    exactSize p n < 2 ^ 64 := by
  apply (exactSize_lt_iff p n).2
  apply Nat.le_trans h
  cases p <;> decide

/-- The count estimate used by the application fits in a u64 for any u64 file extent. -/
theorem appCountFits (n : Nat) (h : n < 2 ^ 64) : n / 121 + 65536 < 2 ^ 64 := by
  omega

def checkedSize (p : Preset) (n : UInt64) : Except EthLib.Base.ArithError UInt64 := do
  let entries ← EthLib.Base.Uint64.mulChecked n (UInt64.ofNat entryBytes)
  EthLib.Base.Uint64.addChecked (UInt64.ofNat (fixedBytes p)) entries

theorem checkedSize_eq (p : Preset) (n : UInt64) :
    checkedSize p n = if exactSize p n.toNat < 2 ^ 64 then
      .ok (UInt64.ofNat (exactSize p n.toNat)) else .error .overflow := by
  have hp : (UInt64.ofNat (fixedBytes p)).toNat = fixedBytes p := by cases p <;> decide
  have hm : (UInt64.ofNat entryBytes).toNat = 152 := by decide
  unfold checkedSize EthLib.Base.Uint64.mulChecked
  rw [hm]
  by_cases h : n.toNat * 152 < 2 ^ 64
  · rw [ite_eq_left h]
    change EthLib.Base.Uint64.addChecked _ _ = _
    have hv : (n * UInt64.ofNat entryBytes).toNat = n.toNat * 152 := by
      rw [UInt64.toNat_mul, hm, Nat.mod_eq_of_lt h]
    unfold EthLib.Base.Uint64.addChecked
    rw [hp, hv]
    have he : exactSize p n.toNat = fixedBytes p + n.toNat * 152 := by
      simp only [exactSize]
      change fixedBytes p + 152 * n.toNat = _
      rw [Nat.mul_comm]
    rw [he]
    split
    · apply congrArg Except.ok
      apply UInt64.toNat_inj.mp
      simp only [UInt64.toNat_add, hp, hv, UInt64.toNat_ofNat']
    · rfl
  · rw [ite_eq_right h]
    have hsize : ¬ exactSize p n.toNat < 2 ^ 64 := by
      change ¬ fixedBytes p + 152 * n.toNat < 2 ^ 64
      omega
    rw [ite_eq_right hsize]
    rfl

def entry (_m : Memory) (a : Args) : Prop :=
  a.validators % 8 = 0 ∧ Fits a.validators 8 ∧
  a.size % 8 = 0 ∧ Fits a.size 8 ∧ Apart a.validators 8 a.size 8

def readable (_m : Memory) (a : Args) (p : Address) : Prop := Within a.validators 8 p

def writable (_m : Memory) (a : Args) (p : Address) : Prop := Within a.size 8 p

def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  match checkedSize a.preset (UInt64.ofNat (u64At m a.validators)) with
  | .ok size => status = Status.OK ∧ HoldsU64 m' a.size size.toNat
  | .error _ => status = Status.INVALID_OVERFLOW ∧
      ∀ p, Within a.size 8 p → m' p = m p

theorem readLE_lt (m : Memory) (a k : Nat) : readLE m a k < 256 ^ k := by
  induction k generalizing a with
  | zero => simp [readLE]
  | succ k ih =>
    rw [readLE, Nat.pow_succ]
    have hbyte : (byteAt m a).toNat < 256 := (byteAt m a).toBitVec.isLt
    have hrest := ih (a + 1)
    omega

theorem u64At_lt (m : Memory) (a : Nat) : u64At m a < 2 ^ 64 := by
  exact readLE_lt m a 8

theorem checkedAt_eq (m : Memory) (a : Args) :
    checkedSize a.preset (UInt64.ofNat (u64At m a.validators)) =
      if exactSize a.preset (u64At m a.validators) < 2 ^ 64 then
        .ok (UInt64.ofNat (exactSize a.preset (u64At m a.validators))) else .error .overflow := by
  rw [checkedSize_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (u64At_lt m a.validators)]

theorem result_iff (m : Memory) (a : Args) (status : Nat) (m' : Memory) :
    result m a status m' ↔
      if u64At m a.validators ≤ maxValidators a.preset then
        status = Status.OK ∧ HoldsU64 m' a.size (exactSize a.preset (u64At m a.validators))
      else status = Status.INVALID_OVERFLOW ∧ ∀ p, Within a.size 8 p → m' p = m p := by
  unfold result
  rw [checkedAt_eq]
  by_cases h : u64At m a.validators ≤ maxValidators a.preset
  · have ht := (exactSize_lt_iff _ _).2 h
    rw [ite_eq_left h, ite_eq_left ht]
    simp only [UInt64.toNat_ofNat', Nat.mod_eq_of_lt ht]
  · rw [ite_eq_right h, ite_eq_right (fun ht => h ((exactSize_lt_iff _ _).1 ht))]

def spec : Spec Args where
  name := "lantern_pubkey_cache_size"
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
  stackBound _ _ _ := 32

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro m a status m' _ _ h
  change result m a status m' at h
  rw [result_iff] at h
  split at h <;> rw [h.1] <;> decide

end Lantern.Reference.PubkeyCacheSize
