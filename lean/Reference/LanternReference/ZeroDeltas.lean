import EthLib.Consensus.Transition.EpochRewards
import LanternReference.Common
import LanternReference.Zero

/-!
The portable IndexList representation of the pinned ETHLIB EpochRewards
zero initializer. The extent is an entry witness supplied by the caller's
allocation or enclosing value. Only the two aligned pointers are passed in
registers. No capacity condition is part of entry.
-/
namespace Lantern.Reference.ZeroDeltas

open Lantern.Reference Lantern.Contract Lantern.Models

structure Args where
  countPtr : Nat
  list : Nat
  extent : Nat
  deriving DecidableEq, Repr

def argsList (a : Args) : List Nat := [a.countPtr, a.list]

def count (m : Memory) (a : Args) : Nat := u64At m a.countPtr

def validatorLimit : Nat :=
  EthLib.Consensus.Preset.mainnet.VALIDATOR_REGISTRY_LIMIT.toNat

theorem validatorLimit_mainnet : validatorLimit = 2 ^ 40 := by decide

theorem validatorLimit_minimal :
    EthLib.Consensus.Preset.minimal.VALIDATOR_REGISTRY_LIMIT.toNat = validatorLimit := by decide

def required (m : Memory) (a : Args) : Nat := 24 + 8 * count m a

def invalidIndex : Nat := 70

structure Entry (m : Memory) (a : Args) : Prop where
  countAligned : a.countPtr % 8 = 0
  countFits : Fits a.countPtr 8
  listAligned : a.list % 8 = 0
  listFits : Fits a.list a.extent
  headerFits : 8 ≤ a.extent
  accurate : listSize m a.list = a.extent
  apart : Apart a.list a.extent a.countPtr 8

def readable (_m : Memory) (a : Args) (p : Address) : Prop :=
  Within a.countPtr 8 p ∨ Within a.list 8 p

def writable (_m : Memory) (a : Args) (p : Address) : Prop :=
  Within a.list a.extent p

def sufficient (m : Memory) (a : Args) : Prop :=
  required m a ≤ a.extent

def expectedStatus (m : Memory) (a : Args) : Nat :=
  if validatorLimit < count m a then invalidIndex
  else if a.extent < required m a then Status.BUFFER_TOO_SMALL else Status.OK

def initialized (m : Memory) (a : Args) (p : Address) : Prop :=
  Within (a.list + 8) (16 + 8 * count m a) p

/-- The term supplied to the pinned ETHLIB epoch rewards fold. -/
def expectedDeltas (n : Nat) : Array EthLib.Consensus.Gwei :=
  Array.replicate n 0

def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  status = expectedStatus m a ∧
  if status = Status.OK then
    listOffset m' a.list = 24 ∧
    listCount m' a.list = count m a ∧
    Zero.ZeroBytes m' (a.list + 24) (8 * count m a) ∧
    (∀ p, writable m a p → ¬initialized m a p → m' p = m p)
  else ∀ p, writable m a p → m' p = m p

def spec : Spec Args where
  name := "lantern_zero_deltas"
  entry := Entry
  readable := readable
  writable := writable
  state := fun _ _ _ => False
  resourceFootprint := fun _ _ _ => False
  result := result
  sufficient := sufficient
  secret := fun m a p => ¬readable m a p
  callees := ["lantern_zero"]
  effects := fun _ _ _ effs => effs = []
  stackBound
    | .x86_64, _, _ => 24
    | .arm64, _, _ => 32
    | .riscv64, _, _ => 16

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro m a status m' _ hs hr
  change required m a ≤ a.extent at hs
  change result m a status m' at hr
  rw [hr.1]
  simp [expectedStatus, Nat.not_lt.mpr hs]
  split <;> decide

theorem required_fits {m : Memory} {a : Args} (h : count m a ≤ validatorLimit) :
    required m a < 2 ^ 64 := by
  rw [validatorLimit_mainnet] at h
  unfold required
  omega

theorem initialized_subset {m : Memory} {a : Args} {p : Address}
    (hcap : sufficient m a) (hp : initialized m a p) :
    writable m a p := by
  unfold sufficient required at hcap
  unfold initialized Within at hp
  unfold writable Within
  omega

theorem count_public (m₁ m₂ : Memory) (a : Args) (he : Entry m₁ a)
    (agree : ∀ p, readable m₁ a p → ¬(¬readable m₁ a p) → m₁ p = m₂ p) :
    count m₁ a = count m₂ a := by
  apply AllZero.readLE_agree
  intro i hi
  have hf : a.countPtr + i < 2 ^ 64 := by have := he.countFits; unfold Fits at this; omega
  have hr : readable m₁ a (addr (a.countPtr + i)) := by
    left
    unfold Within
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hf]
    omega
  exact agree _ hr (fun hs => hs hr)

private theorem readLE_zero_of_all_zero (m' : Memory) (base : Nat) :
    ∀ w, (∀ i < w, m' (addr (base + i)) = 0#8) → readLE m' base w = 0
  | 0, _ => rfl
  | w + 1, hz => by
    have h0 : m' (addr base) = 0#8 := by simpa using hz 0 (Nat.zero_lt_succ w)
    have hbyte : (byteAt m' base).toNat = 0 := by
      change (⟨m' (addr base)⟩ : UInt8).toNat = 0
      rw [h0]
      rfl
    have hrest : readLE m' (base + 1) w = 0 :=
      readLE_zero_of_all_zero m' (base + 1) w fun i hi => by
        simpa [Nat.add_assoc, Nat.add_comm 1 i] using hz (1 + i) (by omega)
    unfold readLE
    rw [hbyte, hrest]

set_option maxHeartbeats 2000000 in
/-- Connect `result` to `expectedDeltas (count m a)` (`EthLib.Consensus.Transition.EpochRewards`
`Array.replicate n 0` of `Gwei`). -/
theorem result_holds_expectedDeltas {m : Memory} {a : Args} {status : Nat} {m' : Memory}
    (hres : result m a status m') (hstatus : status = Status.OK) :
    listOffset m' a.list = 24 ∧
    listCount m' a.list = (expectedDeltas (count m a)).size ∧
    ∀ i : Fin (expectedDeltas (count m a)).size,
      HoldsU64 m' (a.list + 24 + 8 * i.val) (expectedDeltas (count m a))[i].toNat := by
  rcases hres with ⟨_, hres⟩
  subst status
  simp only [ite_true] at hres
  rcases hres with ⟨hoff, hcnt, hzero, _⟩
  refine ⟨hoff, by simpa [expectedDeltas, Array.size_replicate] using hcnt, fun i => ?_⟩
  have hi : i.val < (count m a) := by simpa [expectedDeltas, Array.size_replicate] using i.isLt
  have hval : (expectedDeltas (count m a))[i].toNat = 0 := by
    change ((Array.replicate (count m a) (0 : EthLib.Consensus.Gwei))[i.val]'(by simpa [Array.size_replicate] using hi)).toNat = 0
    rw [Array.getElem_replicate]
    rfl
  rw [hval]
  refine ⟨by decide, ?_⟩
  change readLE m' (a.list + 24 + 8 * i.val) 8 = 0
  apply readLE_zero_of_all_zero
  intro j hj
  have hidx : 8 * i.val + j < 8 * (count m a) := by omega
  simpa [Nat.add_assoc] using hzero (8 * i.val + j) hidx

end Lantern.Reference.ZeroDeltas
