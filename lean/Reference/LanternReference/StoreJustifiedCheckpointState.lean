import LanternReference.GetTotalActiveBalance
import LanternReference.SeenSize

namespace Lantern.Reference.StoreJustifiedCheckpointState
open Lantern.Models Lantern.Contract
open EthLib.Consensus (Validator Slot Epoch isActiveValidator computeEpochAtSlot sumMarked)
open GetTotalActiveBalance (validatorsOffset beaconStateFixedBytes toEthLibPreset)

structure Args where
  preset : Preset
  fork : Fork
  store : Nat
  state : Nat
  storeBytes : Nat
  stateBytes : Nat
  offset : Nat
  registry : Nat
  count : Nat
  size : Nat
  slot : Slot
  validator : Nat → Validator
  flags : Nat → UInt64
  checkpoint : Nat → UInt64

def argsList (a : Args) := [a.store, a.state]
def field (a : Args) := a.state + validatorsOffset a.preset
def row (a : Args) (i : Nat) := a.store + a.offset + 32*i
def record (a : Args) (i : Nat) := a.state + a.registry + 128*i

def Readable (a : Args) (p : Address) :=
  Within a.store a.storeBytes p ∨ Within a.state a.stateBytes p

def Writable (a : Args) (p : Address) :=
  Within (a.store+216) 48 p ∨ ∃ i, i < a.count ∧ Within (row a i+16) 16 p

/-- The state owner supplies the two extents independently of the encoded
PartRefs. Project only the fields consumed by this routine. In particular
neither pending balances nor bytes in free storage determine the result. -/
structure Entry (m : Memory) (a : Args) : Prop where
  storeFits : Fits a.store a.storeBytes
  stateFits : Fits a.state a.stateBytes
  storeAlign : a.store % 8 = 0
  stateAlign : a.state % 8 = 0
  apart : Apart a.store a.storeBytes a.state a.stateBytes
  storeSize : u64At m a.store = a.storeBytes
  stateSize : u64At m a.state = a.stateBytes
  entriesStart : 2224 ≤ a.offset
  entriesAlign : a.offset % 8 = 0
  entriesEnd : a.offset + 32*a.count ≤ a.storeBytes
  registryStart : beaconStateFixedBytes a.preset a.fork ≤ a.registry
  registryAlign : a.registry % 8 = 0
  registryEnd : a.registry + 128*a.size ≤ a.stateBytes
  entries : u64At m (a.store+280) = a.offset
  count : u64At m (a.store+288) = a.count
  validators : u64At m (field a) = a.registry
  length : u64At m (field a+8) = a.size
  slot : u64At m (a.state+48) = a.slot.toNat
  checkpoint : ∀ i, i < 5 → u64At m (a.store+24+8*i) = (a.checkpoint i).toNat
  flags : ∀ i, i < a.count → u64At m (row a i+24) = (a.flags i).toNat
  balance : ∀ i, i < a.size → u64At m (record a i+80) = (a.validator i).effectiveBalance.toNat
  slashed : ∀ i, i < a.size → (byteAt m (record a i+88)).toNat = (a.validator i).slashed.toNat
  activation : ∀ i, i < a.size → u64At m (record a i+104) = (a.validator i).activationEpoch.toNat
  exiting : ∀ i, i < a.size → u64At m (record a i+112) = (a.validator i).exitEpoch.toNat

def epoch (a : Args) : Epoch := computeEpochAtSlot (toEthLibPreset a.preset) a.slot
def counted (e : Epoch) (v : Validator) : Bool := isActiveValidator v e && !v.slashed
def live (a : Args) (i : Nat) := counted (epoch a) (a.validator i)
def weight (a : Args) (i : Nat) :=
  if live a i then (a.validator i).effectiveBalance.toNat else 0

def prefixSum (a : Args) : Nat → Nat
  | 0 => 0
  | n+1 => prefixSum a n + weight a n

def registryList (a : Args) (n : Nat) := (List.range n).map a.validator

/-- ETHLIB's marked-validator sum, with the justified checkpoint's active
unslashed set and no duplicate indices. -/
theorem sum_eq (a : Args) (n : Nat) :
    prefixSum a n = sumMarked (registryList a n).toArray
      ((registryList a n).map (counted (epoch a))).toArray := by
  unfold sumMarked
  rw [← Array.foldl_toList,Array.toList_zip]
  induction n with
  | zero => rfl
  | succ n ih =>
    have grow : registryList a (n+1) = registryList a n ++ [a.validator n] := by
      simp [registryList,List.range_succ]
    rw [prefixSum,ih,grow,List.map_append,List.zip_append (by simp),List.foldl_append]
    cases hv : counted (epoch a) (a.validator n) <;> simp [weight,live,hv]

def total (a : Args) := max (toEthLibPreset a.preset).EFFECTIVE_BALANCE_INCREMENT.toNat
    (prefixSum a a.size)
def status (a : Args) :=
  if a.count < a.size then Status.BUFFER_TOO_SMALL
  else if 2^64 ≤ prefixSum a a.size then Status.INVALID_OVERFLOW else Status.OK

def newBalance (a : Args) (i : Nat) :=
  if i < a.size then (a.validator i).effectiveBalance.toNat else 0

def newFlags (a : Args) (i : Nat) :=
  let keep := (a.flags i).toNat &&& 26
  if i < a.size then (keep ||| 4) ||| (live a i).toNat else keep

def Published (a : Args) (m : Memory) : Prop :=
  u64At m (a.store+256) = total a ∧
  (∀ j, j < 5 → u64At m (a.store+216+8*j) = (a.checkpoint j).toNat) ∧
  (∀ i, i < a.count → u64At m (row a i+16) = newBalance a i ∧
    u64At m (row a i+24) = newFlags a i)

def result (_ : Memory) (a : Args) (v : Nat) (b : Memory) :=
  v = status a ∧ (v = Status.OK → Published a b)

def budget (a : Args) := 128 + 32*a.size + 48*a.count

def spec : Spec Args where
  name := "lantern_store_justified_checkpoint_state"
  entry := Entry
  readable := fun _ => Readable
  writable := fun _ => Writable
  state := fun _ a => Within a.store a.storeBytes
  resourceFootprint := fun _ _ _ => False
  result := result
  sufficient := fun _ a => a.size ≤ a.count
  secret := fun _ _ _ => False
  callees := []
  effects := fun _ _ _ es => es = []
  stackBound
    | .x86_64, _, _ => 96
    | _, _, _ => 0

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro m a v b _ h ok
  have eq : v = status a := ok.1
  have cap : a.size ≤ a.count := h
  rw [eq,status,ite_eq_right (Nat.not_lt.mpr cap)]
  split <;> decide

abbrev ControlTrace (machine : Machine Args)
    (executed : machine.Env → machine.Final → List Address → Prop) : Prop :=
  ∀ (e₁ e₂ : machine.Env) (m₁ m₂ : Memory) (a : Args) (f₁ f₂ : machine.Final)
    (pcs₁ pcs₂ : List Address), Entry m₁ a → Entry m₂ a →
    machine.admissible e₁ m₁ a → machine.admissible e₂ m₂ a → machine.samePublic e₁ e₂ →
    (∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) →
    executed e₁ f₁ pcs₁ → executed e₂ f₂ pcs₂ → pcs₁ = pcs₂

end Lantern.Reference.StoreJustifiedCheckpointState
