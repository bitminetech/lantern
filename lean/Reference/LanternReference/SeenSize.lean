import EthLib.Base.Proofs.ByteOrder
import EthLib.Base.Uint64
import EthLib.Consensus.Gossip.Seen
import Init.Data.Nat.Power2
import LanternReference.Common

/-! Sizing the Lantern storage layout for the pinned EthLib consensus Seen. -/

namespace Lantern.Reference.SeenSize

open Lantern.Models Lantern.Contract
open EthLib.Base

set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

structure Args where
  preset : Preset
  room : Nat
  size : Nat
  deriving DecidableEq, Repr

def argsList (a : Args) : List Nat := [a.room, a.size]

abbrev fixedBytes : Nat := 112
abbrev keysLimit : Nat := 2 ^ 31
abbrev indexStride : Nat := 4
abbrev keyStride : Nat := 32
abbrev bitsStride : Nat := 320
abbrev blockStride : Nat := 48
abbrev rootStride : Nat := 128

/-- Capacity of the hash index in slots, including one slot for an empty room. -/
def indexSlots (keys : Nat) : Nat := (2 * keys).nextPowerOfTwo

def indexBytes (keys : Nat) : Nat := roundUp8 (indexSlots keys * indexStride)

structure Room where
  keys : UInt64
  bits : UInt64
  blocks : UInt64
  headerBytes : UInt64
  roots : UInt64

def ethRead (m : Memory) (p : Nat) (width : Nat) : Nat :=
  ByteOrder.ofLE (Vector.ofFn (n := width) fun i => byteAt m (p + i.val))

theorem ethRead_eq (m : Memory) (p width : Nat) : ethRead m p width = readLE m p width := by
  induction width generalizing p with
  | zero => rfl
  | succ k ih =>
    unfold ethRead
    rw [ByteOrder.ofLE_ofFn_succ]
    simp only [Fin.val_zero, Nat.add_zero, Fin.val_succ, readLE]
    rw [← ih]
    apply congrArg (fun rest => (byteAt m p).toNat + 256 * rest)
    unfold ethRead
    apply congrArg ByteOrder.ofLE
    congr 1
    funext i
    rw [Nat.add_right_comm, Nat.add_assoc]

def decodeRoom (m : Memory) (p : Nat) : Room :=
  ⟨UInt64.ofNat (ethRead m p 8), UInt64.ofNat (ethRead m (p + 8) 8),
    UInt64.ofNat (ethRead m (p + 16) 8), UInt64.ofNat (ethRead m (p + 24) 8),
    UInt64.ofNat (ethRead m (p + 32) 8)⟩

theorem u64At_lt (m : Memory) (p : Nat) : u64At m p < 2 ^ 64 := by
  change readLE m p 8 < 256 ^ 8
  rw [← ethRead_eq]
  exact ByteOrder.ofLE_lt _

def exactSize (keys bits blocks headers roots : Nat) : Nat :=
  fixedBytes + indexBytes keys + keys * keyStride + bits * bitsStride +
    blocks * blockStride + headers + roots * rootStride

def accepts (keys bits blocks headers roots : Nat) : Prop :=
  keys < keysLimit ∧ exactSize keys bits blocks headers roots < 2 ^ 64

instance (k b c h r : Nat) : Decidable (accepts k b c h r) :=
  inferInstanceAs (Decidable (k < keysLimit ∧ exactSize k b c h r < 2 ^ 64))

private def checkedTerms (pairs : List (UInt64 × UInt64)) (acc : UInt64) :
    Except ArithError UInt64 :=
  match pairs with
  | [] => .ok acc
  | (count, stride) :: tail => do
    let bytes ← Uint64.mulChecked count stride
    let next ← Uint64.addChecked acc bytes
    checkedTerms tail next

def checkedSize (r : Room) : Except ArithError UInt64 := do
  if keysLimit ≤ r.keys.toNat then .error .overflow else do
    let first ← Uint64.ofNatChecked (fixedBytes + indexBytes r.keys.toNat)
    checkedTerms
      [(r.keys, 32), (r.bits, 320), (r.blocks, 48), (r.headerBytes, 1), (r.roots, 128)] first

private def sumTerms (pairs : List (UInt64 × UInt64)) (acc : Nat) : Nat :=
  match pairs with
  | [] => acc
  | (count, stride) :: tail => sumTerms tail (acc + count.toNat * stride.toNat)

private theorem sumTerms_ge (pairs : List (UInt64 × UInt64)) (acc : Nat) :
    acc ≤ sumTerms pairs acc := by
  induction pairs generalizing acc with
  | nil => exact Nat.le_refl _
  | cons p ps ih =>
    rcases p with ⟨c, s⟩
    exact Nat.le_trans (Nat.le_add_right acc (c.toNat * s.toNat)) (ih _)

private theorem checkedTerms_eq (pairs : List (UInt64 × UInt64)) (acc : UInt64) :
    checkedTerms pairs acc =
      if sumTerms pairs acc.toNat < 2 ^ 64 then
        .ok (UInt64.ofNat (sumTerms pairs acc.toNat)) else .error .overflow := by
  induction pairs generalizing acc with
  | nil =>
    have h : acc.toNat < 2 ^ 64 := acc.toBitVec.isLt
    simp [checkedTerms, sumTerms, h]
  | cons p ps ih =>
    rcases p with ⟨c, s⟩
    simp only [checkedTerms, sumTerms, Uint64.mulChecked]
    by_cases hp : c.toNat * s.toNat < 2 ^ 64
    · simp only [hp, ite_true, Bind.bind, Except.bind, Uint64.addChecked,
        UInt64.toNat_mul, Nat.mod_eq_of_lt hp]
      by_cases hs : acc.toNat + c.toNat * s.toNat < 2 ^ 64
      · simp only [hs, ite_true]
        have hsum : (acc + c * s).toNat = acc.toNat + c.toNat * s.toNat := by
          rw [UInt64.toNat_add, UInt64.toNat_mul, Nat.mod_eq_of_lt hp, Nat.mod_eq_of_lt hs]
        have hrec := ih (acc + c * s)
        by_cases hb : sumTerms ps (acc.toNat + c.toNat * s.toNat) < 2 ^ 64
        · simpa [hb] using (show checkedTerms ps (acc + c * s) = _ from
            (by simpa only [hsum, hb, ite_true] using hrec))
        · simpa [hb] using (show checkedTerms ps (acc + c * s) = _ from
            (by simpa only [hsum, hb, ite_false] using hrec))
      · have := sumTerms_ge ps (acc.toNat + c.toNat * s.toNat)
        have h : ¬sumTerms ps (acc.toNat + c.toNat * s.toNat) < 2 ^ 64 := by omega
        simp [hs, h]
    · have := sumTerms_ge ps (acc.toNat + c.toNat * s.toNat)
      have h : ¬sumTerms ps (acc.toNat + c.toNat * s.toNat) < 2 ^ 64 := by omega
      simp [hp, h, Bind.bind, Except.bind]

theorem checkedSize_eq (r : Room) :
    checkedSize r = if accepts r.keys.toNat r.bits.toNat r.blocks.toNat
        r.headerBytes.toNat r.roots.toNat then
      .ok (UInt64.ofNat (exactSize r.keys.toNat r.bits.toNat r.blocks.toNat
        r.headerBytes.toNat r.roots.toNat)) else .error .overflow := by
  unfold checkedSize accepts
  by_cases hk : r.keys.toNat < keysLimit
  · simp only [Nat.not_le.mpr hk, ite_false, hk, true_and, pure, Except.pure]
    let n := fixedBytes + indexBytes r.keys.toNat
    change (Uint64.ofNatChecked n >>= _) = _
    have hi : indexSlots r.keys.toNat ≤ 2 ^ 32 :=
      Nat.nextPowerOfTwo_le (by change r.keys.toNat < 2147483648 at hk; omega) (by decide)
    have hn : n < 2 ^ 64 := by
      change 112 + (indexSlots r.keys.toNat * 4 + 7) / 8 * 8 < 2 ^ 64
      omega
    simp only [Uint64.ofNatChecked, Uint64.ofNat?, hn, dite_true, Bind.bind, Except.bind]
    rw [checkedTerms_eq, UInt64.toNat_ofNatLT]
    simp [sumTerms, exactSize, n, keyStride, bitsStride, blockStride, rootStride]
  · have hn := Nat.le_of_not_gt hk
    simp [hn, hk]

def entry (_m : Memory) (a : Args) : Prop :=
  a.room % 8 = 0 ∧ Fits a.room 40 ∧
  a.size % 8 = 0 ∧ Fits a.size 8 ∧ Apart a.room 40 a.size 8

def readable (_m : Memory) (a : Args) (p : Address) : Prop := Within a.room 40 p

def writable (_m : Memory) (a : Args) (p : Address) : Prop := Within a.size 8 p

def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  match checkedSize (decodeRoom m a.room) with
  | .ok size => status = Status.OK ∧ HoldsU64 m' a.size size.toNat
  | .error _ => status = Status.INVALID_OVERFLOW ∧ SameBytes m m' a.size 8

def spec : Spec Args where
  name := "lantern_seen_size"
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

theorem result_iff (m : Memory) (a : Args) (status : Nat) (m' : Memory) :
    result m a status m' ↔
      if accepts (u64At m a.room) (u64At m (a.room + 8)) (u64At m (a.room + 16))
        (u64At m (a.room + 24)) (u64At m (a.room + 32)) then
        status = Status.OK ∧ HoldsU64 m' a.size
          (exactSize (u64At m a.room) (u64At m (a.room + 8)) (u64At m (a.room + 16))
            (u64At m (a.room + 24)) (u64At m (a.room + 32)))
      else status = Status.INVALID_OVERFLOW ∧ SameBytes m m' a.size 8 := by
  unfold result
  rw [checkedSize_eq]
  have hdecode (p : Nat) : (UInt64.ofNat (ethRead m p 8)).toNat = u64At m p := by
    rw [ethRead_eq, UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt (u64At_lt m p)
  simp only [decodeRoom, hdecode]
  by_cases h : accepts (u64At m a.room) (u64At m (a.room + 8)) (u64At m (a.room + 16))
    (u64At m (a.room + 24)) (u64At m (a.room + 32))
  · simp only [h, ite_true, UInt64.toNat_ofNat', Nat.mod_eq_of_lt h.2]
  · simp only [h, ite_false]

set_option linter.constructorNameAsVariable false in
theorem capacity : spec.CapacityRulesOutTooSmall := by
  unfold Spec.CapacityRulesOutTooSmall
  intro m a status m' _ _ h
  simp only [spec, result] at h
  generalize checkedSize (decodeRoom m a.room) = r at h
  cases r with
  | ok v =>
    have hs : status = 0 := h.1
    exact Nat.ne_of_lt (by rw [hs]; decide)
  | error e =>
    have hs : status = 4 := h.1
    exact Nat.ne_of_gt (by rw [hs]; decide)

theorem inRoom {a : Args} {j : Nat} (hFit : Fits a.room 40) (hj : j < 40) :
    Within a.room 40 (addr (a.room + j)) := by
  unfold Fits at hFit
  unfold Within
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

/-- Every part starts at a whole word. The final part carries a byte count. -/
theorem alignedParts (keys bits blocks roots : Nat) :
    let keysStart := fixedBytes + indexBytes keys
    let bitsStart := keysStart + keys * keyStride
    let blocksStart := bitsStart + bits * bitsStride
    let rootsStart := blocksStart + blocks * blockStride
    let headersStart := rootsStart + roots * rootStride
    keysStart % 8 = 0 ∧ bitsStart % 8 = 0 ∧ blocksStart % 8 = 0 ∧
      rootsStart % 8 = 0 ∧ headersStart % 8 = 0 := by
  simp only [fixedBytes, indexBytes, roundUp8, indexStride, keyStride, bitsStride, blockStride, rootStride]
  omega

end Lantern.Reference.SeenSize
