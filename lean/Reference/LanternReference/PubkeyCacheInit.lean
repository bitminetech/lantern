import EthLib.Consensus.Containers.Misc
import LanternReference.PubkeyCacheSize

/-! The cache constructor for the pinned local PubkeyCache layout.
The sizer supplies the audited ETHLIB preset and checked u64 arithmetic. -/
namespace Lantern.Reference.PubkeyCacheInit

set_option maxHeartbeats 4000000

open Lantern.Models Lantern.Reference Lantern.Contract
open _root_.Lantern.Reference.PubkeyCacheSize (exactSize maxValidators fixedBytes entryBytes signatureTable fixedFields)

structure Args where
  preset : Preset
  fork : Fork
  validators : Nat
  cache : Nat
  /-- Independently established accessible extent, not a machine argument. -/
  extent : Nat
  deriving DecidableEq, Repr

def argsList (a : Args) : List Nat := [a.validators, a.cache]

structure Entry (m : Memory) (a : Args) : Prop where
  validatorsAlign : a.validators % 8 = 0
  validatorsFit : Fits a.validators 8
  cacheAlign : a.cache % 8 = 0
  cacheFit : Fits a.cache a.extent
  headerFit : 8 ≤ a.extent
  separate : Apart a.validators 8 a.cache a.extent
  extentWord : u64At m a.cache = a.extent

def readable (_ : Memory) (a : Args) (p : Address) : Prop :=
  Within a.validators 8 p ∨ Within a.cache 8 p

def writable (_ : Memory) (a : Args) (p : Address) : Prop :=
  Within a.cache a.extent p

def validatorStride : Nat :=
  roundUp8 ((EthLib.Serialization.Ssz.SszType.desc
    (α := EthLib.Consensus.Validator)).fixedSize.getD 0)

theorem validatorStride_eq : validatorStride = 128 := by decide

abbrev sigUsed : Nat := fixedFields
abbrev sigRoom : Nat := fixedFields + 8
abbrev sigRoomBytes : Nat := signatureTable - 16
abbrev syncValid : Nat := fixedFields + signatureTable

def entryStatus (p : Preset) (index : Nat) : Nat := fixedBytes p + entryBytes * index

abbrev WordWrite := Nat × Nat

/-- Relative, aligned u64 stores in the order of the fixed metadata fields. -/
def fixedWrites (p : Preset) (n : Nat) : List WordWrite :=
  [(8, validatorStride), (16, fixedBytes p), (24, n),
   (sigUsed, 0), (sigRoom, sigRoomBytes), (syncValid, 0)]

def entryWrites (p : Preset) (n : Nat) : List WordWrite :=
  (List.range n).map fun index => (entryStatus p index, 0)

theorem entryWrites_succ (p : Preset) (n : Nat) :
    entryWrites p (n + 1) = entryWrites p n ++ [(entryStatus p n, 0)] := by
  simp [entryWrites, List.range_succ]

def storeWord (m : Memory) (a v : Nat) : Memory := fun p =>
  if Within a 8 p then BitVec.ofNat 8 (v / 256 ^ (p.toNat - a)) else m p

def applyWrites (m : Memory) (base : Nat) (writes : List WordWrite) : Memory :=
  writes.foldl (fun bytes (offset, word) => storeWord bytes (base + offset) word) m

theorem untouched (m : Memory) (base : Nat) (writes : List WordWrite) (p : Address)
    (h : ∀ w ∈ writes, ¬Within (base + w.1) 8 p) :
    applyWrites m base writes p = m p := by
  induction writes generalizing m with
  | nil => rfl
  | cons w ws ih =>
    change applyWrites (storeWord m (base + w.1) w.2) base ws p = _
    rw [ih _ (fun x hx => h x (List.mem_cons_of_mem w hx))]
    simp only [storeWord, ite_eq_right (h w List.mem_cons_self)]

theorem wordWithin {p : Preset} {n base extent : Nat}
    (hsize : exactSize p n ≤ extent)
    {w : WordWrite} (hw : w ∈ fixedWrites p n ++ entryWrites p n) :
    w.1 % 8 = 0 ∧ 8 ≤ w.1 ∧ w.1 + 8 ≤ extent ∧
      ∀ q, Within (base + w.1) 8 q → Within base extent q := by
  have hword : w.1 % 8 = 0 ∧ 8 ≤ w.1 ∧ w.1 + 8 ≤ exactSize p n := by
    rcases List.mem_append.mp hw with h | h
    · have hbase : 33554472 ≤ fixedBytes p := by cases p <;> decide
      have ht : fixedBytes p ≤ exactSize p n := Nat.le_add_right _ _
      simp only [fixedWrites, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        have field (offset : Nat) (align : offset % 8 = 0) (min : 8 ≤ offset)
            (max : offset + 8 ≤ 33554472) :
            offset % 8 = 0 ∧ 8 ≤ offset ∧ offset + 8 ≤ exactSize p n :=
          ⟨align, min, Nat.le_trans max (Nat.le_trans hbase ht)⟩
        first
          | exact field 8 (by decide) (by decide) (by decide)
          | exact field 16 (by decide) (by decide) (by decide)
          | exact field 24 (by decide) (by decide) (by decide)
          | exact field sigUsed (by decide) (by decide) (by decide)
          | exact field sigRoom (by decide) (by decide) (by decide)
          | exact field syncValid (by decide) (by decide) (by decide)
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
      have hil := List.mem_range.mp hi
      have hbase : 8 ≤ fixedBytes p := by cases p <;> decide
      have ha : fixedBytes p % 8 = 0 := by cases p <;> decide
      change (fixedBytes p + 152 * i) % 8 = 0 ∧ 8 ≤ fixedBytes p + 152 * i ∧
        fixedBytes p + 152 * i + 8 ≤ fixedBytes p + 152 * n
      omega
  refine ⟨hword.1, hword.2.1, Nat.le_trans hword.2.2 hsize, ?_⟩
  intro q hq
  unfold Within at *
  omega

def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  let n := u64At m a.validators
  match PubkeyCacheSize.checkedSize a.preset (UInt64.ofNat n) with
  | .error _ => status = Status.INVALID_OVERFLOW ∧ m' = m
  | .ok size =>
    if size.toNat ≤ a.extent then
      status = Status.OK ∧ m' = applyWrites m a.cache (fixedWrites a.preset n ++ entryWrites a.preset n)
    else
      status = Status.BUFFER_TOO_SMALL ∧ m' = m

def statusFor (p : Preset) (n extent : Nat) : Nat :=
  if maxValidators p < n then Status.INVALID_OVERFLOW
  else if extent < exactSize p n then Status.BUFFER_TOO_SMALL
  else Status.OK

def outputs (m : Memory) (a : Args) : Memory :=
  let n := u64At m a.validators
  if statusFor a.preset n a.extent = Status.OK then
    applyWrites m a.cache (fixedWrites a.preset n ++ entryWrites a.preset n)
  else m

theorem result_iff (m : Memory) (a : Args) (status : Nat) (m' : Memory) :
    result m a status m' ↔ status = statusFor a.preset (u64At m a.validators) a.extent ∧
      m' = outputs m a := by
  let sizeArgs : PubkeyCacheSize.Args := ⟨a.preset, a.fork, a.validators, a.cache⟩
  have hc := PubkeyCacheSize.checkedAt_eq m sizeArgs
  change PubkeyCacheSize.checkedSize a.preset (UInt64.ofNat (u64At m a.validators)) =
    (if exactSize a.preset (u64At m a.validators) < 2 ^ 64 then
      .ok (UInt64.ofNat (exactSize a.preset (u64At m a.validators))) else .error .overflow) at hc
  by_cases h : maxValidators a.preset < u64At m a.validators
  · have hn : ¬exactSize a.preset (u64At m a.validators) < 2 ^ 64 :=
      fun ht => Nat.not_lt_of_ge ((PubkeyCacheSize.exactSize_lt_iff _ _).1 ht) h
    simp [result, statusFor, outputs, hc, h, hn, Status.INVALID_OVERFLOW, Status.OK]
  · have hp := (PubkeyCacheSize.exactSize_lt_iff a.preset _).2 (Nat.le_of_not_gt h)
    by_cases hs : a.extent < exactSize a.preset (u64At m a.validators)
    · have hn := Nat.not_le_of_gt hs
      simp [result, statusFor, outputs, hc, h, hp, hs, hn,
        UInt64.toNat_ofNat_of_lt' hp, Status.BUFFER_TOO_SMALL, Status.OK]
    · have hs' := Nat.le_of_not_gt hs
      simp [result, statusFor, outputs, hc, h, hp, hs, hs',
        UInt64.toNat_ofNat_of_lt' hp]

def spec : Spec Args where
  name := "lantern_pubkey_cache_init"
  entry := Entry
  readable := readable
  writable := writable
  state := fun _ _ _ => False
  result := result
  sufficient := fun m a => exactSize a.preset (u64At m a.validators) ≤ a.extent
  secret := fun m a p => ¬readable m a p
  callees := []
  stackBound := fun isa _ _ => if isa = .x86_64 then 8 else 0

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro m a status m' _ hs h
  change exactSize a.preset (u64At m a.validators) ≤ a.extent at hs
  have ht := ((result_iff _ _ _ _).1 h).1
  rw [ht]
  simp only [statusFor, ite_eq_right (Nat.not_lt_of_ge hs)]
  split <;> decide

theorem outputUnchanged (m : Memory) (a : Args) (p : Address)
    (h : ¬writable m a p) : outputs m a p = m p := by
  unfold outputs
  split
  · rename_i hs
    have hb : exactSize a.preset (u64At m a.validators) ≤ a.extent := by
      unfold statusFor at hs
      split at hs
      · simp [Status.INVALID_OVERFLOW, Status.OK] at hs
      · split at hs
        · simp [Status.BUFFER_TOO_SMALL, Status.OK] at hs
        · omega
    apply untouched
    intro w hw hp
    exact h ((wordWithin hb hw).2.2.2 p hp)
  · rfl

/-- The sizer's successful result bounds the initializer using the same count.
The app supplies this exact result as the accessible extent after obtaining
exclusive aligned storage, and writes it into the cache's first word. -/
theorem exactCallerSucceeds {m m' : Memory} {a : Args} {status : Nat}
    (n : Nat) (sameCount : u64At m a.validators = n)
    (size : a.extent = exactSize a.preset n) (fit : a.extent < 2 ^ 64)
    (init : result m a status m') : status = Status.OK := by
  have h := ((result_iff _ _ _ _).1 init).1
  have countFit : n ≤ maxValidators a.preset :=
    (PubkeyCacheSize.exactSize_lt_iff _ _).1 (by simpa only [size] using fit)
  rw [h, sameCount]
  simp [statusFor, Nat.not_lt_of_ge countFit, size]

/-- Observable output bytes are determined by the public request. The unchanged
reserved bytes are excluded from the cache's logical value. -/
theorem keepsExtent (m : Memory) (a : Args) {q : Address}
    (hq : Within a.cache 8 q) : outputs m a q = m q := by
  unfold outputs
  split
  · rename_i h
    have hs : exactSize a.preset (u64At m a.validators) ≤ a.extent := by
      unfold statusFor at h
      split at h
      · simp [Status.INVALID_OVERFLOW, Status.OK] at h
      · split at h
        · simp [Status.BUFFER_TOO_SMALL, Status.OK] at h
        · omega
    apply untouched
    intro w hw hwrite
    have hm := (wordWithin hs hw (base := a.cache)).2.1
    unfold Within at *
    omega
  · rfl

theorem successCapacity (m : Memory) (a : Args) (status : Nat) (m' : Memory)
    (h : result m a status m') (ok : status = Status.OK) :
    exactSize a.preset (u64At m a.validators) ≤ a.extent := by
  have hs := ((result_iff _ _ _ _).1 h).1
  rw [ok, statusFor] at hs
  split at hs
  · simp [Status.INVALID_OVERFLOW, Status.OK] at hs
  · split at hs
    · simp [Status.BUFFER_TOO_SMALL, Status.OK] at hs
    · omega

/-- Compose the application's unchanged count and exact mapping with the
checked sizer result. Publication cannot observe a nonzero initializer status
after an actual map has satisfied its alignment, separation and extent promise. -/
theorem callerSizerBridge (before sized init final : Memory) (a : Args)
    (sizeSlot : Nat) (status : Nat)
    (sizedOK : PubkeyCacheSize.result before ⟨a.preset, a.fork, a.validators, sizeSlot⟩ Status.OK sized)
    (countSame : u64At init a.validators = u64At before a.validators)
    (exactMapping : a.extent = u64At sized sizeSlot)
    (initResult : result init a status final) : status = Status.OK := by
  rw [PubkeyCacheSize.result_iff] at sizedOK
  split at sizedOK
  · have h := sizedOK.2
    exact exactCallerSucceeds _ countSame (exactMapping.trans h.2)
      (exactMapping.symm ▸ PubkeyCacheSize.u64At_lt sized sizeSlot) initResult
  · simp [Status.OK, Status.INVALID_OVERFLOW] at sizedOK

end Lantern.Reference.PubkeyCacheInit
