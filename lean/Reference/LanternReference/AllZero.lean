import EthLib.Base.Hash32
import EthLib.Cryptography.Bls.Compress
import LanternReference.Common

/-!
Reference and contract for the Bellatrix `lantern_all_zero` helper.
The unsigned result status is always zero. The boolean flag is an independent u64 output.
-/
namespace Lantern.Reference.AllZero

open Lantern.Reference
open Lantern.Contract
open Lantern.Models

structure Args where
  bytes : Nat
  length : Nat
  out : Nat
  deriving DecidableEq, Repr

def argsList (a : Args) : List Nat := [a.bytes, a.length, a.out]

def count (m : Memory) (a : Args) : Nat := u64At m a.length

/-- The pinned predicate also handles the empty byte array. -/
def allZero (bs : ByteArray) : Bool :=
  EthLib.Cryptography.Bls.tailAllZero bs 0

theorem allZero_iff (bs : ByteArray) :
    allZero bs = true ↔ ∀ i : Fin bs.size, bs[i.val] = 0 := by
  simp [allZero, EthLib.Cryptography.Bls.tailAllZero, Nat.all_eq_finRange_all,
    List.all_eq_true, List.mem_finRange]

theorem allZero_packBytes_zeroHash :
    allZero (EthLib.Base.packBytes EthLib.Base.ZERO_HASH) = true := by
  rw [allZero_iff]
  intro i
  simp [EthLib.Base.packBytes, EthLib.Base.ZERO_HASH, ByteArray.getElem_eq_getElem_data]

theorem allZero_bytes32_iff (v : EthLib.Base.Bytes32) :
    allZero (EthLib.Base.packBytes v) = true ↔ v = EthLib.Base.ZERO_HASH := by
  rw [allZero_iff]
  constructor
  · intro h
    ext i hi
    have hlt : i < (EthLib.Base.packBytes v).size := by
      simpa [EthLib.Base.packBytes, ByteArray.size] using hi
    have hfin := h ⟨i, hlt⟩
    change (EthLib.Base.packBytes v)[i] = 0 at hfin
    simp only [EthLib.Base.packBytes, ByteArray.getElem_eq_getElem_data, Vector.getElem_toArray] at hfin
    simpa [EthLib.Base.ZERO_HASH] using hfin
  · rintro rfl i
    simp [EthLib.Base.packBytes, EthLib.Base.ZERO_HASH, ByteArray.getElem_eq_getElem_data]

def allZeroBytes (m : Memory) (a : Args) : Bool :=
  allZero (bytesAt m a.bytes (count m a))

theorem allZeroBytes_iff (m : Memory) (a : Args) :
    allZeroBytes m a = true ↔ ∀ i, i < count m a → m (addr (a.bytes + i)) = 0#8 := by
  unfold allZeroBytes
  rw [allZero_iff]
  constructor
  · intro h i hi
    have hlt : i < (bytesAt m a.bytes (count m a)).size := by rwa [bytesAt_size]
    have hb := h ⟨i, hlt⟩
    simp only [bytesAt, ByteArray.getElem_eq_getElem_data, List.getElem_toArray,
      List.getElem_map, List.getElem_range, byteAt] at hb
    exact congrArg UInt8.toBitVec hb
  · intro h i
    have hi : i.val < count m a := by simpa [bytesAt_size] using i.isLt
    simp only [bytesAt, ByteArray.getElem_eq_getElem_data, List.getElem_toArray,
      List.getElem_map, List.getElem_range, byteAt]
    exact UInt8.eq_of_toBitVec_eq (h i.val hi)

/-- OR-reduction of the already visited bytes, in ascending address order. -/
def accumulated (m : Memory) (p : Nat) : Nat → BitVec 8
  | 0 => 0
  | k + 1 => accumulated m p k ||| m (addr (p + k))

theorem accumulated_eq_zero_iff (m : Memory) (p k : Nat) :
    accumulated m p k = 0#8 ↔ ∀ i, i < k → m (addr (p + i)) = 0#8 := by
  induction k with
  | zero => simp [accumulated]
  | succ k ih =>
    rw [accumulated, BitVec.or_eq_zero_iff, ih]
    constructor
    · rintro ⟨hp, hlast⟩ i hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hb | rfl
      · exact hp i hb
      · exact hlast
    · intro h
      exact ⟨fun i hi => h i (by omega), h k (by omega)⟩

theorem accumulated_ref (m : Memory) (a : Args) :
    accumulated m a.bytes (count m a) = 0#8 ↔ allZeroBytes m a = true := by
  rw [accumulated_eq_zero_iff, allZeroBytes_iff]

structure Entry (m : Memory) (a : Args) : Prop where
  bytesValid : a.bytes < 2 ^ 64
  bytesAligned : a.bytes % 8 = 0
  lenAligned : a.length % 8 = 0
  outAligned : a.out % 8 = 0
  bytesFits : Fits a.bytes (count m a)
  lenFits : Fits a.length 8
  outFits : Fits a.out 8
  outApartBytes : count m a = 0 ∨ Apart a.out 8 a.bytes (count m a)
  outApartLen : Apart a.out 8 a.length 8

def readable (m : Memory) (a : Args) (p : Address) : Prop :=
  Within a.length 8 p ∨ Within a.bytes (count m a) p

def writable (_m : Memory) (a : Args) (p : Address) : Prop :=
  Within a.out 8 p

def flag (m : Memory) (a : Args) : Nat :=
  if allZeroBytes m a then 1 else 0

def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  status = Status.OK ∧ HoldsU64 m' a.out (flag m a) ∧
    ∀ p, ¬ writable m a p → m' p = m p

def stackBound (isa : Isa) (_ : Memory) (_ : Args) : Nat :=
  match isa with
  | .x86_64 => 8
  | .arm64 => 0
  | .riscv64 => 0

/-- Length word bytes are public even in the portion shared by the two read-only inputs. -/
def secret (_m : Memory) (a : Args) (p : Address) : Prop :=
  ¬ Within a.length 8 p

def spec : Spec Args where
  name := "lantern_all_zero"
  entry := Entry
  readable := readable
  writable := writable
  state := fun _ _ _ => False
  resourceFootprint := fun _ _ _ => False
  result := result
  sufficient := fun _ _ => True
  secret := secret
  callees := []
  effects := fun _ _ _ effs => effs = []
  stackBound := stackBound

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro _ _ _ _ _ _ hr
  rw [hr.1]
  decide

theorem Entry.outputDisjoint {m : Memory} {a : Args} (he : Entry m a) (p : Address) :
    writable m a p → ¬readable m a p := by
  intro hw hr
  unfold writable Within at hw
  rcases hr with hr | hr
  · unfold Within at hr
    rcases he.outApartLen with h | h <;> omega
  · unfold Within at hr
    rcases he.outApartBytes with h | h
    · omega
    · rcases h with h | h <;> omega

theorem readLE_agree (m₁ m₂ : Memory) (base n : Nat)
    (h : ∀ i, i < n → m₁ (addr (base + i)) = m₂ (addr (base + i))) :
    readLE m₁ base n = readLE m₂ base n := by
  induction n generalizing base with
  | zero => rfl
  | succ n ih =>
    unfold readLE byteAt
    rw [show m₁ (addr base) = m₂ (addr base) by simpa using h 0 (by omega)]
    congr 2
    apply ih
    intro i hi
    simpa [Nat.add_assoc, Nat.add_comm 1 i] using h (i + 1) (by omega)

theorem count_public (m₁ m₂ : Memory) (a : Args) (he : Entry m₁ a)
    (agree : ∀ p, readable m₁ a p → ¬secret m₁ a p → m₁ p = m₂ p) :
    count m₁ a = count m₂ a := by
  apply readLE_agree
  intro i hi
  have hf : a.length + i < 2 ^ 64 := by have := he.lenFits; unfold Fits at this; omega
  have hw : Within a.length 8 (addr (a.length + i)) := by
    unfold Within
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hf]
    omega
  exact agree _ (.inl hw) (fun hs => hs hw)

end Lantern.Reference.AllZero
