import EthLib.Base.Uint64
import EthLib.Consensus.Preset
import LanternReference.Common

/-! Checked byte size for the private CommitteeCache layout in
docs/reference/block-processing.md. EthLib supplies the consensus constants and checked
u64 conversion. Cache headers, entries and key sum layouts are Lantern implementation data. -/
namespace Lantern.Reference.CommitteeCacheSize

open Lantern.Reference Lantern.Contract Lantern.Models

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

/-- Consensus registry capacity. The sizing ABI separately accepts every u64 value. -/
def registryLimit (p : Preset) : Nat := (ethPreset p).VALIDATOR_REGISTRY_LIMIT.toNat

def cacheHeader : Nat := 24
def cacheEntries : Nat := 4
def entryFixed : Nat := 128
def indexListHeader : Nat := 24
def validatorIndexBytes : Nat := 8
def keySumBytes : Nat := 152

def keySumBlock (p : Preset) : Nat :=
  (ethPreset p).SLOTS_PER_EPOCH.toNat * (ethPreset p).MAX_COMMITTEES_PER_SLOT.toNat * keySumBytes

def byteSize (p : Preset) (n : Nat) : Nat :=
  cacheHeader + cacheEntries * (entryFixed + (indexListHeader + validatorIndexBytes * n) + keySumBlock p)

def baseBytes (p : Preset) : Nat := byteSize p 0

def maxValidators (p : Preset) : Nat := (2 ^ 64 - 1 - baseBytes p) / 32

def checkedSize (p : Preset) (n : Nat) : Except EthLib.Base.ArithError UInt64 :=
  EthLib.Base.Uint64.ofNatChecked (byteSize p n)

theorem baseBytes_eq (p : Preset) :
    baseBytes p = (match p with | .mainnet => 1245816 | .minimal => 20088) := by
  cases p <;> decide

theorem byteSize_eq (p : Preset) (n : Nat) : byteSize p n = 32 * n + baseBytes p := by
  simp only [byteSize, cacheHeader, cacheEntries, entryFixed, indexListHeader, validatorIndexBytes]
  change 24 + 4 * (128 + (24 + 8 * n) + keySumBlock p) =
    32 * n + (24 + 4 * (128 + (24 + 8 * 0) + keySumBlock p))
  omega

theorem registryLimit_eq (p : Preset) : registryLimit p = 2 ^ 40 := by
  cases p <;> decide

theorem fits_iff (p : Preset) (n : Nat) : byteSize p n < 2 ^ 64 ↔ n ≤ maxValidators p := by
  rw [byteSize_eq]
  unfold maxValidators
  cases p <;> simp only [baseBytes_eq] <;> omega

theorem registry_fits (p : Preset) {n : Nat} (h : n ≤ registryLimit p) : byteSize p n < 2 ^ 64 := by
  rw [registryLimit_eq] at h
  rw [byteSize_eq]
  cases p <;> simp only [baseBytes_eq] <;> omega

theorem checkedSize_ok (p : Preset) (n : Nat) (h : byteSize p n < 2 ^ 64) :
    checkedSize p n = .ok (UInt64.ofNat (byteSize p n)) := by
  simp [checkedSize, EthLib.Base.Uint64.ofNatChecked, EthLib.Base.Uint64.ofNat?, h]
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  change byteSize p n = (UInt64.ofNat (byteSize p n)).toNat
  rw [UInt64.toNat_ofNat_of_lt' h]

theorem checkedSize_overflow (p : Preset) (n : Nat) (h : ¬byteSize p n < 2 ^ 64) :
    checkedSize p n = .error .overflow := by
  simp [checkedSize, EthLib.Base.Uint64.ofNatChecked, EthLib.Base.Uint64.ofNat?, h]

def entry (_ : Memory) (a : Args) : Prop :=
  a.validators % 8 = 0 ∧ Fits a.validators 8 ∧
  a.size % 8 = 0 ∧ Fits a.size 8 ∧ Apart a.size 8 a.validators 8

def readable (_ : Memory) (a : Args) (p : Address) : Prop := Within a.validators 8 p
def writable (_ : Memory) (a : Args) (p : Address) : Prop := Within a.size 8 p

def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  match checkedSize a.preset (u64At m a.validators) with
  | .ok n => status = Status.OK ∧ HoldsU64 m' a.size n.toNat
  | .error _ => status = Status.INVALID_OVERFLOW ∧ SameBytes m m' a.size 8

def spec : Spec Args where
  name := "lantern_committee_cache_size"
  entry := entry
  readable := readable
  writable := writable
  state := fun _ _ _ => False
  result := result
  sufficient := fun _ _ => True
  secret := fun _ a p => ¬Within a.validators 8 p
  callees := []
  stackBound := fun _ _ _ => 32

theorem result_ok {m m' : Memory} {a : Args} {s : Nat}
    (h : byteSize a.preset (u64At m a.validators) < 2 ^ 64) :
    result m a s m' ↔ s = Status.OK ∧ HoldsU64 m' a.size (byteSize a.preset (u64At m a.validators)) := by
  unfold result
  rw [checkedSize_ok _ _ h]
  change (_ ∧ HoldsU64 m' a.size (UInt64.ofNat (byteSize a.preset (u64At m a.validators))).toNat) ↔ _
  rw [UInt64.toNat_ofNat_of_lt' h]

theorem result_overflow {m m' : Memory} {a : Args} {s : Nat}
    (h : ¬byteSize a.preset (u64At m a.validators) < 2 ^ 64) :
    result m a s m' ↔ s = Status.INVALID_OVERFLOW ∧ SameBytes m m' a.size 8 := by
  unfold result
  rw [checkedSize_overflow _ _ h]

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro m a s m' _ _ h
  change result m a s m' at h
  by_cases hfit : byteSize a.preset (u64At m a.validators) < 2 ^ 64
  · rw [((result_ok hfit).mp h).1]
    decide
  · rw [((result_overflow hfit).mp h).1]
    decide

end Lantern.Reference.CommitteeCacheSize
