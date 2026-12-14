import LanternReference.AllZero

/-!
Reference and contract for the L0 `lantern_zero` helper.
The first pointer supplies the extent of the second. Status is zero on every valid call.
-/
namespace Lantern.Reference.Zero

open Lantern.Reference Lantern.Contract Lantern.Models

structure Args where
  length : Nat
  dst : Nat
  deriving DecidableEq, Repr

def argsList (a : Args) : List Nat := [a.length, a.dst]

def count (m : Memory) (a : Args) : Nat := u64At m a.length

private theorem readLE_lt (m : Memory) (a k : Nat) : readLE m a k < 256 ^ k := by
  induction k generalizing a with
  | zero => simp [readLE]
  | succ k ih =>
    rw [readLE, Nat.pow_succ]
    have hb : (byteAt m a).toNat < 256 := (byteAt m a).toBitVec.isLt
    have ht := ih (a + 1)
    omega

theorem count_lt (m : Memory) (a : Args) : count m a < 2 ^ 64 :=
  readLE_lt m a.length 8

structure Entry (m : Memory) (a : Args) : Prop where
  lengthAligned : a.length % 8 = 0
  lengthFits : Fits a.length 8
  dstValid : a.dst < 2 ^ 64
  dstAligned : a.dst % 8 = 0
  dstFits : Fits a.dst (count m a)
  disjoint : count m a = 0 ∨ Apart a.dst (count m a) a.length 8

def readable (_m : Memory) (a : Args) (p : Address) : Prop :=
  Within a.length 8 p

def writable (m : Memory) (a : Args) (p : Address) : Prop :=
  Within a.dst (count m a) p

/-- Pointwise formulation for proving the pinned zero predicate on the exact output extent. -/
def ZeroBytes (m : Memory) (dst n : Nat) : Prop :=
  ∀ i < n, m (addr (dst + i)) = 0#8

def expected (m : Memory) (a : Args) (m' : Memory) : Prop :=
  EthLib.Cryptography.Bls.tailAllZero (bytesAt m' a.dst (count m a)) 0 = true

theorem expected_iff (m : Memory) (a : Args) (m' : Memory) :
    expected m a m' ↔ ZeroBytes m' a.dst (count m a) := by
  change AllZero.allZero (bytesAt m' a.dst (count m a)) = true ↔ _
  rw [AllZero.allZero_iff]
  constructor
  · intro h i hi
    have hlt : i < (bytesAt m' a.dst (count m a)).size := by rwa [bytesAt_size]
    have hb := h ⟨i, hlt⟩
    simp only [bytesAt, ByteArray.getElem_eq_getElem_data, List.getElem_toArray,
      List.getElem_map, List.getElem_range, byteAt] at hb
    exact congrArg UInt8.toBitVec hb
  · intro h i
    have hi : i.val < count m a := by simpa [bytesAt_size] using i.isLt
    simp only [bytesAt, ByteArray.getElem_eq_getElem_data, List.getElem_toArray,
      List.getElem_map, List.getElem_range, byteAt]
    exact UInt8.eq_of_toBitVec_eq (h i.val hi)


theorem expected_bytes32 (m : Memory) (a : Args) (m' : Memory) (word : EthLib.Base.Bytes32)
    (image : bytesAt m' a.dst (count m a) = EthLib.Base.packBytes word) :
    expected m a m' ↔ word = EthLib.Base.ZERO_HASH := by
  change AllZero.allZero (bytesAt m' a.dst (count m a)) = true ↔ _
  rw [image]
  exact AllZero.allZero_bytes32_iff word

def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  status = Status.OK ∧ expected m a m' ∧
    ∀ p, ¬writable m a p → m' p = m p

def stackBound (isa : Isa) (_m : Memory) (_a : Args) : Nat :=
  match isa with
  | .x86_64 => 8
  | .arm64 | .riscv64 => 0

def secret (m : Memory) (a : Args) (p : Address) : Prop :=
  ¬readable m a p

def spec : Spec Args where
  name := "lantern_zero"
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
  unfold readable Within at hr
  rcases he.disjoint with h | h
  · omega
  · rcases h with h | h <;> omega

theorem count_public (m₁ m₂ : Memory) (a : Args) (he : Entry m₁ a)
    (agree : ∀ p, readable m₁ a p → ¬secret m₁ a p → m₁ p = m₂ p) :
    count m₁ a = count m₂ a := by
  apply AllZero.readLE_agree
  intro i hi
  have hf : a.length + i < 2 ^ 64 := by have := he.lengthFits; unfold Fits at this; omega
  have hr : readable m₁ a (addr (a.length + i)) := by
    unfold readable Within
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hf]
    omega
  exact agree _ hr (fun hs => hs hr)

end Lantern.Reference.Zero
