import LanternReference.GetIndexForNewBuilder
import LanternReference.StateCopySize
import LanternReference.UpgradeHeader

namespace Lantern.Reference.AddBuilderToRegistry

open Lantern.Contract Lantern.Models
open EthLib.Consensus (Builder BeaconState getIndexForNewBuilder addBuilderToRegistry
  computeEpochAtSlot getCurrentEpoch isReusableBuilder FAR_FUTURE_EPOCH)
open GetIndexForNewBuilder (buildersOffset slotsPerEpoch log2SlotsPerEpoch toEthLibPreset findRem
  builderBalance builderWithdrawableEpoch currentEpoch newBuilderIndex u64At_lt)

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000

structure Args where
  preset : Preset
  state : Nat
  key : Nat
  version : Nat
  recipient : Nat
  amount : Nat
  slot : Nat
  extent : Nat
  offset : Nat
  endOffset : Nat
  count : Nat
  deriving Repr

def argsList (a : Args) := [a.state,a.key,a.version,a.recipient,a.amount,a.slot]
def Args.scan (a : Args) : GetIndexForNewBuilder.Args := ⟨a.preset,a.state,0⟩
def field (a : Args) := a.state + buildersOffset a.preset
def lastField (p : Preset) := buildersOffset p + 24 +
  (toEthLibPreset p).SLOTS_PER_HISTORICAL_ROOT.toNat / 8 + 2 * slotsPerEpoch p * 56
def pos (a : Args) (i : Nat) := a.state + a.offset + 96*i
def index (m : Memory) (a : Args) := newBuilderIndex m a.scan
def next (m : Memory) (a : Args) := if index m a < a.count then a.count else a.count + 1
def enough (m : Memory) (a : Args) := a.offset + 96 * next m a ≤ a.endOffset
instance (m : Memory) (a : Args) : Decidable (enough m a) := by unfold enough;infer_instance
def Writable (a : Args) := Within a.state a.extent
def Input (a : Args) (p : Address) := Within a.key 48 p ∨ Within a.version 1 p ∨
  Within a.recipient 20 p ∨ Within a.amount 8 p ∨ Within a.slot 8 p
def Readable (a : Args) (p : Address) := Writable a p ∨ Input a p

structure Entry (m : Memory) (a : Args) : Prop where
  stateFit : Fits a.state a.extent
  keyFit : Fits a.key 48
  versionFit : Fits a.version 1
  recipientFit : Fits a.recipient 20
  amountFit : Fits a.amount 8
  slotFit : Fits a.slot 8
  stateAligned : a.state % 8 = 0
  keyAligned : a.key % 8 = 0
  amountAligned : a.amount % 8 = 0
  slotAligned : a.slot % 8 = 0
  disjoint : ∀ q, Input a q → ¬Writable a q
  size : u64At m a.state = a.extent
  fixed : StateCopySize.fixed a.preset .gloas ≤ a.offset
  aligned : a.offset % 8 = 0
  start : u64At m (field a) = a.offset
  length : u64At m (field a+8) = a.count
  stop : u64At m (a.state+lastField a.preset) = a.endOffset
  valid : a.offset + 96*a.count ≤ a.endOffset
  bound : a.endOffset ≤ a.extent

variable {m : Memory} {a : Args}
theorem Entry.lengthEq (h : Entry m a) : GetIndexForNewBuilder.buildersCount m a.scan = a.count := by
  unfold GetIndexForNewBuilder.buildersCount GetIndexForNewBuilder.buildersCountOffset
  rw [← Nat.add_assoc]
  exact h.length

theorem Entry.indexEq (h : Entry m a) : index m a = findRem m a.scan 0 a.count := by
  rw [index,GetIndexForNewBuilder.newBuilderIndex_eq_findRem,h.lengthEq]

theorem Entry.le (h : Entry m a) : index m a ≤ a.count :=
  Nat.le_trans (GetIndexForNewBuilder.newBuilderIndex_le m a.scan) (Nat.le_of_eq h.lengthEq)

abbrev Pre (a : Args) := BeaconState (toEthLibPreset a.preset) .glamsterdam
def registry {a : Args} (s : Pre a) := (s.builders (by decide)).data

def make (m : Memory) (a : Args) : Builder where
  pubkey := ⟨Vector.ofFn fun i => byteAt m (a.key + i.val)⟩
  version := byteAt m a.version
  executionAddress := Vector.ofFn fun i => byteAt m (a.recipient + i.val)
  balance := UInt64.ofNat (u64At m a.amount)
  depositEpoch := computeEpochAtSlot (toEthLibPreset a.preset) (UInt64.ofNat (u64At m a.slot))
  withdrawableEpoch := FAR_FUTURE_EPOCH

/-- Match the fields inspected by ETHLIB. All other fields of the input
state and the existing builders are arbitrary. -/
structure Represents (m : Memory) (a : Args) (s : Pre a) : Prop where
  slot : s.slot.toNat = u64At m (a.state+48)
  length : (registry (a:=a) s).size = a.count
  withdrawal : ∀ i (hi : i < (registry (a:=a) s).size),
    ((registry (a:=a) s)[i]'hi).withdrawableEpoch.toNat = builderWithdrawableEpoch m a.scan i
  balance : ∀ i (hi : i < (registry (a:=a) s).size),
    ((registry (a:=a) s)[i]'hi).balance.toNat = builderBalance m a.scan i

theorem choose (he : Entry m a) (s : Pre a) (rep : Represents m a s) :
    getIndexForNewBuilder s (by decide) = index m a := by
  have curr : (getCurrentEpoch s).toNat = currentEpoch m a.scan := by
    unfold getCurrentEpoch computeEpochAtSlot
    rw [UInt64.toNat_div,rep.slot]
    rfl
  have loop (rem i : Nat) (eq : i+rem = a.count) :
      (Array.findIdx?.loop (isReusableBuilder (getCurrentEpoch s)) (registry (a:=a) s) i).getD a.count =
      findRem m a.scan i rem := by
    induction rem generalizing i with
    | zero =>
      have done : ¬i < (registry (a:=a) s).size := by rw [rep.length];omega
      rw [Array.findIdx?.loop,dite_eq_right done]
      simp only [Option.getD,findRem]
      omega
    | succ k ih =>
      have inside : i < (registry (a:=a) s).size := by rw [rep.length];omega
      rw [Array.findIdx?.loop,dite_eq_left inside,findRem]
      have test : isReusableBuilder (getCurrentEpoch s) ((registry (a:=a) s)[i]'inside) = true ↔
          builderWithdrawableEpoch m a.scan i ≤ currentEpoch m a.scan ∧ builderBalance m a.scan i = 0 := by
        simp only [isReusableBuilder,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,
          UInt64.le_iff_toNat_le,rep.withdrawal,curr]
        rw [← rep.balance i inside]
        exact and_congr_right fun _ => ⟨fun h => h ▸ rfl,fun h =>
          UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)⟩
      by_cases h : builderWithdrawableEpoch m a.scan i ≤ currentEpoch m a.scan ∧ builderBalance m a.scan i = 0
      · rw [ite_eq_left (test.mpr h),ite_eq_left h];rfl
      · rw [ite_eq_right (mt test.mp h),ite_eq_right h]
        exact ih (i+1) (by omega)
  rw [he.indexEq]
  unfold getIndexForNewBuilder Array.findIdx?
  change (Array.findIdx?.loop _ (registry (a:=a) s) 0).getD (registry (a:=a) s).size = _
  rw [rep.length]
  exact loop a.count 0 (by omega)

def changed (m : Memory) (a : Args) (s : Pre a) : Pre a :=
  let new := make m a
  if hi : index m a < (registry (a:=a) s).size then s.putBuilder (by decide) (index m a) hi new
  else { s with builders := fun _ => ⟨(registry (a:=a) s).push new⟩ }

theorem upgrade (he : Entry m a) (s : Pre a) (rep : Represents m a s) :
    addBuilderToRegistry s (by decide) (make m a).pubkey (make m a).version
      (make m a).executionAddress (make m a).balance (UInt64.ofNat (u64At m a.slot)) =
        .ok (changed m a s) := by
  have small : index m a < 2^64 := GetIndexForNewBuilder.newBuilderIndex_lt m a.scan
  unfold addBuilderToRegistry
  simp only [choose he s rep,EthLib.Base.Uint64.ofNatChecked,EthLib.Base.Uint64.ofNat?,
    dite_eq_left small,EthLib.Consensus.liftAccessor,EthLib.Consensus.liftArith,
    bind, Except.bind, Except.mapError]
  unfold changed registry
  dsimp only
  split <;> rfl

theorem length (s : Pre a) (rep : Represents m a s) :
    (registry (a:=a) (changed m a s)).size = next m a := by
  unfold changed next
  dsimp only
  split
  · next hi =>
      rw [ite_eq_left (show index m a < a.count by rwa [rep.length] at hi)]
      change ((registry (a:=a) s).set (index m a) (make m a) hi).size = _
      rw [Array.size_set,rep.length]
  · next hi =>
      rw [ite_eq_right (show ¬ index m a < a.count by rwa [rep.length] at hi)]
      change ((registry (a:=a) s).push (make m a)).size = _
      rw [Array.size_push,rep.length]

theorem epoch (m : Memory) (a : Args) :
    (make m a).depositEpoch.toNat = u64At m a.slot >>> log2SlotsPerEpoch a.preset := by
  unfold make computeEpochAtSlot
  rw [UInt64.toNat_div,UInt64.toNat_ofNat_of_lt' (u64At_lt m _), Nat.shiftRight_eq_div_pow,
    ← GetIndexForNewBuilder.slotsPerEpoch_eq_pow]
  rfl

theorem balance (m : Memory) (a : Args) :
    (make m a).balance.toNat = u64At m a.amount :=
  UInt64.toNat_ofNat_of_lt' (u64At_lt m _)

/-- The 96-byte Builder layout is six key words, a version byte, the
address, three zero padding bytes, and three numeric words. -/
structure Stored (b : Memory) (p : Nat) (m : Memory) (a : Args) : Prop where
  key : ∀ i, i < 6 → HoldsU64 b (p+i*8) (u64At m (a.key+i*8))
  version : byteAt b (p+48) = (make m a).version
  recipient : ∀ i : Fin 20, byteAt b (p+49+i.val) = (make m a).executionAddress[i]
  padding : ∀ i, i < 3 → byteAt b (p+69+i) = 0
  balance : HoldsU64 b (p+72) (make m a).balance.toNat
  deposit : HoldsU64 b (p+80) (make m a).depositEpoch.toNat
  withdrawal : HoldsU64 b (p+88) (make m a).withdrawableEpoch.toNat

def Mutated (a : Args) (i : Nat) (q : Address) :=
  Within (pos a i) 96 q ∨ (i = a.count ∧ Within (field a + 8) 8 q)

structure Success (m : Memory) (a : Args) (b : Memory) : Prop where
  length : HoldsU64 b (field a+8) (next m a)
  builder : Stored b (pos a (index m a)) m a
  outside : ∀ q, ¬Mutated a (index m a) q → b q = m q
  agrees : ∀ s : Pre a, Represents m a s →
    addBuilderToRegistry s (by decide) (make m a).pubkey (make m a).version
      (make m a).executionAddress (make m a).balance (UInt64.ofNat (u64At m a.slot)) =
        .ok (changed m a s) ∧ (registry (a:=a) (changed m a s)).size = next m a

def result (m : Memory) (a : Args) (status : Nat) (b : Memory) :=
  if enough m a then status = Status.OK ∧ Success m a b
  else status = Status.BUFFER_TOO_SMALL ∧ b = m

def spec : Spec Args where
  name := "lantern_add_builder_to_registry"
  entry := Entry
  readable := fun _ a => Readable a
  writable := fun _ a => Writable a
  state := fun _ a => Writable a
  resourceFootprint := fun _ _ _ => False
  result := result
  sufficient := enough
  secret := fun _ _ _ => False
  callees := []
  effects := fun _ _ _ es => es = []
  stackBound
    | .x86_64, _, _ => 8
    | _, _, _ => 0

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro m a st b _ hs res
  change enough m a at hs
  change result m a st b at res
  rw [result,ite_eq_left hs] at res
  rw [res.1];decide

abbrev ControlTrace (machine : Machine Args)
    (executed : machine.Env → machine.Final → List Address → Prop) : Prop :=
  ∀ (e₁ e₂ : machine.Env) (m₁ m₂ : Memory) (a : Args) (f₁ f₂ : machine.Final)
    (pcs₁ pcs₂ : List Address), Entry m₁ a → Entry m₂ a →
    machine.admissible e₁ m₁ a → machine.admissible e₂ m₂ a → machine.samePublic e₁ e₂ →
    (∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) →
    executed e₁ f₁ pcs₁ → executed e₂ f₂ pcs₂ → pcs₁ = pcs₂

end Lantern.Reference.AddBuilderToRegistry
