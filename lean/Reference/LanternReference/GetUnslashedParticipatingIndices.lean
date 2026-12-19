import LanternReference.GetIndexForNewBuilder
import LanternReference.HasFlag

namespace Lantern.Reference.GetUnslashedParticipatingIndices

open Lantern.Models Lantern.Contract
open EthLib.Consensus (Validator BeaconState AccessorError getUnslashedParticipatingIndices
  getCurrentEpoch getPreviousEpoch isActiveValidator getValidator getActiveValidatorIndicesChecked
  liftArith hasFlag)
open GetIndexForNewBuilder (toEthLibPreset u64At_lt slotsPerEpoch)

set_option maxRecDepth 24000
set_option maxHeartbeats 1200000

inductive Era where
  | altair | bellatrix | capella | deneb | electra | fulu | gloas
  deriving Repr, DecidableEq

def fork : Era → EthLib.Base.Fork
  | .altair => .altair
  | .bellatrix => .bellatrix
  | .capella => .shapella
  | .deneb => .dencun
  | .electra => .pectra
  | .fulu => .fusaka
  | .gloas => .glamsterdam

theorem supported (k : Era) : .altair ≤ fork k := by cases k <;> decide

structure Args where
  era : Era
  preset : Preset
  state : Nat
  bitPtr : Nat
  epochPtr : Nat
  scratch : Nat
  out : Nat
  offset : Nat
  validators : Nat
  prev : Nat
  cur : Nat
  slot : Nat
  bit : Nat
  epoch : Nat
  capacity : Nat
  room : Nat
  deriving Repr

def argsList (a : Args) := [a.state,a.bitPtr,a.epochPtr,a.scratch,a.out]
def validatorsOffset (p : Preset) := if p = .mainnet then 0x80128 else 0x1128
def flagsOffset (p : Preset) := if p = .mainnet then 0x290148 else 0x1b48
def field (a : Args) := a.state + validatorsOffset a.preset
def flagsField (a : Args) := a.state + flagsOffset a.preset
def base (a : Args) := a.state + a.offset
def source (a : Args) (i : Nat) := base a + i*128
def dest (a : Args) (i : Nat) := a.out + i*8
def extent (a : Args) := a.validators*8+24
def need (a : Args) := extent a + 1048576
def current (a : Args) := a.slot / slotsPerEpoch a.preset
def selected (a : Args) := if a.epoch = current a then a.cur else a.prev
def atFlag (a : Args) (i : Nat) := a.state + selected a + i
def recent (a : Args) := a.epoch = current a - 1 ∨ a.epoch = current a
instance (a : Args) : Decidable (recent a) := by unfold recent;infer_instance

def Readable (a : Args) (q : Address) :=
  Within (a.state+48) 8 q ∨ Within (field a) 16 q ∨ Within (base a) (128*a.validators) q ∨
  Within a.bitPtr 8 q ∨ Within a.epochPtr 8 q ∨ Within a.scratch 8 q ∨
  Within (flagsField a) 24 q ∨ Within (a.state+a.prev) a.validators q ∨
  Within (a.state+a.cur) a.validators q ∨ Within a.out 8 q

def Writable (a : Args) := Within (a.out+8) (a.room-8)

structure Entry (m : Memory) (a : Args) : Prop where
  stateFit : Fits a.state (flagsOffset a.preset+24)
  stateAligned : a.state%8 = 0
  bitFit : Fits a.bitPtr 8
  bitAligned : a.bitPtr%8 = 0
  epochFit : Fits a.epochPtr 8
  epochAligned : a.epochPtr%8 = 0
  capacityFit : Fits a.scratch a.capacity
  headerFits : 8 ≤ a.capacity
  scratchFit : Fits a.scratch 8
  scratchAligned : a.scratch%8 = 0
  outFit : Fits a.out a.room
  outAligned : a.out%8 = 0
  header : 8 ≤ a.room
  off : u64At m (field a) = a.offset
  length : u64At m (field a+8) = a.validators
  prevRef : u64At m (flagsField a) = a.prev
  curRef : u64At m (flagsField a+16) = a.cur
  prevFit : Fits (a.state+a.prev) a.validators
  curFit : Fits (a.state+a.cur) a.validators
  clock : u64At m (a.state+48) = a.slot
  request : u64At m a.epochPtr = a.epoch
  flag : u64At m a.bitPtr = a.bit
  bitLt : a.bit < 8
  size : u64At m a.scratch = a.capacity
  outSize : u64At m a.out = a.room
  rows : Fits (base a) (128*a.validators)
  aligned : a.offset%8 = 0
  separate : ∀ q, Readable a q → ¬ Writable a q

variable {m : Memory} {a : Args}

theorem Entry.validatorsLt (he : Entry m a) : a.validators < 2^64 := he.length ▸ u64At_lt m _
theorem Entry.epochLt (he : Entry m a) : a.epoch < 2^64 := he.request ▸ u64At_lt m _
theorem Entry.slotLt (he : Entry m a) : a.slot < 2^64 := he.clock ▸ u64At_lt m _
theorem Entry.capacityLt (he : Entry m a) : a.capacity < 2^64 := he.size ▸ u64At_lt m _
theorem Entry.roomLt (he : Entry m a) : a.room < 2^64 := he.outSize ▸ u64At_lt m _

def activation (m : Memory) (a : Args) (i : Nat) := u64At m (source a i+104)
def exitAt (m : Memory) (a : Args) (i : Nat) := u64At m (source a i+112)
def slashed (m : Memory) (a : Args) (i : Nat) := u8At m (source a i+88)
def flags (m : Memory) (a : Args) (i : Nat) := u8At m (atFlag a i)
def active (m : Memory) (a : Args) (i : Nat) : Bool :=
  activation m a i ≤ a.epoch && a.epoch < exitAt m a i
def eligible (m : Memory) (a : Args) (i : Nat) : Bool :=
  decide (((flags m a i >>> a.bit) &&& 1) = 1) && decide (slashed m a i = 0)

def indices (m : Memory) (a : Args) (i n : Nat) :=
  (((List.range' i n).filter (active m a)).filter (eligible m a)).map UInt64.ofNat

abbrev Pre (a : Args) := BeaconState (toEthLibPreset a.preset) (fork a.era)

structure Matches (m : Memory) (a : Args) (s : Pre a) : Prop where
  slot : s.slot.toNat = a.slot
  size : s.validators.data.size = a.validators
  rows : ∀ i (h : i < s.validators.data.size),
    let b := s.validators.data[i]'h
    b.activationEpoch.toNat = activation m a i ∧
    b.exitEpoch.toNat = exitAt m a i ∧ b.slashed = decide (slashed m a i ≠ 0)
  previousFlags : ∀ i, i < a.validators →
    (s.previousEpochParticipation (supported a.era)).data[i]? = some (byteAt m (a.state+a.prev+i))
  currentFlags : ∀ i, i < a.validators →
    (s.currentEpochParticipation (supported a.era)).data[i]? = some (byteAt m (a.state+a.cur+i))

variable {s : Pre a}

theorem nowEq (hs : Matches m a s) : (getCurrentEpoch s).toNat = current a := by
  unfold getCurrentEpoch EthLib.Consensus.computeEpochAtSlot current slotsPerEpoch
  rw [UInt64.toNat_div,hs.slot]

theorem lastEq (hs : Matches m a s) : (getPreviousEpoch s).toNat = current a - 1 := by
  unfold getPreviousEpoch EthLib.Base.Uint64.saturatingSub
  rw [← nowEq hs]
  split
  · rename_i h
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt h)]
    rfl
  · rename_i h
    rw [UInt64.lt_iff_toNat_lt] at h
    change ¬ 1 < _ at h
    change 0 = _
    omega

private def positions (e : UInt64) (i : Nat) (xs : List Validator) :=
  (xs.zipIdx i).filterMap fun (v,j) => if isActiveValidator v e then some j else none

theorem positionsEq (he : Entry m a) (hs : Matches m a s)
    (i : Nat) (xs : List Validator) (tail : s.validators.data.toList.drop i = xs) :
    positions (UInt64.ofNat a.epoch) i xs = (List.range' i xs.length).filter (active m a) := by
  induction xs generalizing i with
  | nil => simp [positions]
  | cons x xs ih =>
    have hx : s.validators.data[i]? = some x := by
      have eq := congrArg (fun ys : List Validator => ys[0]?) tail
      simpa only [List.getElem?_drop,Nat.add_zero,Array.getElem?_toList,List.getElem?_cons_zero] using eq
    obtain ⟨hi,rfl⟩ := Array.getElem?_eq_some_iff.mp hx
    have row := hs.rows i hi
    have eq : isActiveValidator s.validators.data[i] (UInt64.ofNat a.epoch) = active m a i := by
      simp only [isActiveValidator,active,UInt64.le_iff_toNat_le,UInt64.lt_iff_toNat_lt,
        UInt64.toNat_ofNat_of_lt' he.epochLt,row.1,row.2.1]
    have rest := ih (i+1) (by rw [← List.drop_drop,tail];rfl)
    unfold positions at *
    rw [List.zipIdx_cons,List.filterMap_cons,List.length_cons,List.range'_succ,List.filter_cons]
    simp only [eq,rest]
    cases active m a i <;> rfl

private theorem convertIndices (xs : List Nat) (small : ∀ i ∈ xs, i < 2^64) :
    xs.mapM EthLib.Base.Uint64.ofNatChecked = .ok (xs.map UInt64.ofNat) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.mapM_cons,ih (fun i hi => small i (by simp [hi]))]
    have lt := small x (by simp)
    unfold EthLib.Base.Uint64.ofNatChecked EthLib.Base.Uint64.ofNat?
    rw [dite_eq_left lt]
    have cv : UInt64.ofNatLT x lt = UInt64.ofNat x := by
      rw [← UInt64.toNat_inj,UInt64.toNat_ofNat_of_lt' lt]
      rfl
    rw [cv]
    rfl

private def participation (a : Args) (s : Pre a) :=
  if UInt64.ofNat a.epoch = getCurrentEpoch s then (s.currentEpochParticipation (supported a.era)).data
  else (s.previousEpochParticipation (supported a.era)).data

private def checked (a : Args) (s : Pre a) (i : UInt64) : Except AccessorError (UInt64 × Bool) := do
  let some f := (participation a s)[i.toNat]? | throw (.indexOutOfRange i)
  return (i,hasFlag f (UInt64.ofNat a.bit) && !(← getValidator s i).slashed)

private theorem checkIndex (he : Entry m a) (hs : Matches m a s) {i : Nat} (hi : i < a.validators) :
    checked a s (UInt64.ofNat i) = .ok (UInt64.ofNat i,eligible m a i) := by
  have small := Nat.lt_trans hi he.validatorsLt
  have vi : i < s.validators.data.size := by rw [hs.size];exact hi
  have flagsEq : (participation a s)[i]? = some (byteAt m (atFlag a i)) := by
    unfold participation atFlag selected
    simp only [← UInt64.toNat_inj,UInt64.toNat_ofNat_of_lt' he.epochLt,nowEq hs]
    split
    · exact hs.currentFlags i hi
    · exact hs.previousFlags i hi
  have bitEq : hasFlag (byteAt m (atFlag a i)) (UInt64.ofNat a.bit) =
      decide (((flags m a i >>> a.bit) &&& 1) = 1) := by
    have h := HasFlag.hasFlagBool_eq m ⟨atFlag a i,a.bitPtr,a.out⟩ (he.flag.symm ▸ he.bitLt)
    unfold HasFlag.hasFlagBool HasFlag.flagIndexAt HasFlag.flagsAt at h
    simp only [he.flag] at h
    exact h
  have row := hs.rows i vi
  unfold checked getValidator
  rw [UInt64.toNat_ofNat_of_lt' small,flagsEq,Array.getElem?_eq_getElem vi]
  simp [pure,bind,Except.bind,Except.pure,bitEq,row.2.2,eligible]

private theorem checkAll (he : Entry m a) (hs : Matches m a s) (xs : List Nat)
    (small : ∀ i ∈ xs, i < a.validators) :
    (xs.map UInt64.ofNat).mapM (checked a s) =
      .ok (xs.map fun i => (UInt64.ofNat i,eligible m a i)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,List.mapM_cons,checkIndex he hs (small x (by simp)),
      ih (fun i hi => small i (by simp [hi]))]
    rfl


private theorem keepIndices (m : Memory) (a : Args) (xs : List Nat) :
    ((xs.map fun i => (UInt64.ofNat i,eligible m a i)).filter (·.2)).map (·.1) =
      (xs.filter (eligible m a)).map UInt64.ofNat := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    rw [List.map_cons,List.filter_cons,List.filter_cons]
    cases eligible m a i <;> simp [ih]

def expected (m : Memory) (a : Args) : Except AccessorError (List UInt64) :=
  if recent a then .ok (indices m a 0 a.validators)
  else .error (.epochNotRecent (UInt64.ofNat a.epoch) (UInt64.ofNat (current a-1)) (UInt64.ofNat (current a)))

theorem agreement (he : Entry m a) (hs : Matches m a s) :
    getUnslashedParticipatingIndices s (supported a.era) (UInt64.ofNat a.bit) (UInt64.ofNat a.epoch) =
      expected m a := by
  have prev : UInt64.ofNat (current a-1) = getPreviousEpoch s := by
    rw [← lastEq hs,UInt64.ofNat_toNat]
  have now : UInt64.ofNat (current a) = getCurrentEpoch s := by
    rw [← nowEq hs,UInt64.ofNat_toNat]
  have valid : UInt64.ofNat a.epoch = getPreviousEpoch s ∨ UInt64.ofNat a.epoch = getCurrentEpoch s ↔
      recent a := by
    simp only [recent,← UInt64.toNat_inj,UInt64.toNat_ofNat_of_lt' he.epochLt,nowEq hs,lastEq hs]
  unfold getUnslashedParticipatingIndices expected
  dsimp only
  by_cases ok : recent a
  · rw [ite_eq_left (valid.mpr ok),ite_eq_left ok]
    let xs := (List.range' 0 a.validators).filter (active m a)
    have small : ∀ i ∈ xs, i < a.validators := by
      intro i hi
      have h := List.mem_range'.mp (List.mem_filter.mp hi).1
      omega
    have eq : getActiveValidatorIndicesChecked s (UInt64.ofNat a.epoch) = .ok (xs.map UInt64.ofNat) := by
      have pos := positionsEq he hs 0 s.validators.data.toList rfl
      rw [Array.length_toList,hs.size] at pos
      change liftArith ((positions (UInt64.ofNat a.epoch) 0 s.validators.data.toList).mapM
          EthLib.Base.Uint64.ofNatChecked) = _
      rw [pos,convertIndices xs (fun i hi => Nat.lt_trans (small i hi) he.validatorsLt)]
      rfl
    rw [eq]
    change (do
      let read ← (xs.map UInt64.ofNat).mapM (checked a s)
      pure ((read.filter (·.2)).map (·.1)) : Except AccessorError (List UInt64)) = _
    rw [checkAll he hs xs small]
    exact congrArg Except.ok (keepIndices m a xs)
  · rw [ite_eq_right (mt valid.mp ok),ite_eq_right ok,prev,now]
    rfl

structure Published (m : Memory) (a : Args) (b : Memory) (xs : List UInt64) : Prop where
  off : HoldsU64 b (a.out+8) 24
  count : HoldsU64 b (a.out+16) xs.length
  rows : ∀ i (hi : i < xs.length), HoldsU64 b (dest a i+24) xs[i].toNat
  untouched : ∀ q, ¬ Within (a.out+8) (16+xs.length*8) q → b q = m q

def enough (a : Args) := extent a ≤ a.room ∧ need a ≤ a.capacity
instance (a : Args) : Decidable (enough a) := by unfold enough;infer_instance

structure Result (m : Memory) (a : Args) (st : Nat) (b : Memory) : Prop where
  outcome : if enough a then
    if recent a then st = Status.OK ∧ Published m a b (indices m a 0 a.validators)
    else st = Status.INVALID_PARTICIPATION_EPOCH ∧ b = m
    else st = Status.BUFFER_TOO_SMALL ∧ b = m
  ethlib : ∀ s : Pre a, Matches m a s →
    getUnslashedParticipatingIndices s (supported a.era) (UInt64.ofNat a.bit) (UInt64.ofNat a.epoch) =
      expected m a

def spec : Spec Args where
  name := "lantern_get_unslashed_participating_indices"
  entry := Entry
  readable := fun _ a => Readable a
  writable := fun _ a => Writable a
  state := fun _ _ _ => False
  resourceFootprint := fun _ _ _ => False
  result := Result
  sufficient := fun _ a => enough a
  secret := fun _ _ _ => False
  callees := []
  effects := fun _ _ _ es => es = []
  stackBound
    | .x86_64, _, _ => 8
    | _, _, _ => 0

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro m a st b _ en res
  change Result m a st b at res
  have h := res.outcome
  rw [ite_eq_left (show enough a from en)] at h
  split at h <;> rw [h.1] <;> decide

abbrev ControlTrace (machine : Machine Args)
    (executed : machine.Env → machine.Final → List Address → Prop) : Prop :=
  ∀ (e₁ e₂ : machine.Env) (m₁ m₂ : Memory) (a : Args) (f₁ f₂ : machine.Final)
    (pcs₁ pcs₂ : List Address), Entry m₁ a → Entry m₂ a →
    machine.admissible e₁ m₁ a → machine.admissible e₂ m₂ a → machine.samePublic e₁ e₂ →
    (∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) →
    executed e₁ f₁ pcs₁ → executed e₂ f₂ pcs₂ → pcs₁ = pcs₂


end Lantern.Reference.GetUnslashedParticipatingIndices
