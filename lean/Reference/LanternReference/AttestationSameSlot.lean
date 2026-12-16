import LanternReference.GetBlockRootAtSlot
import LanternReference.ConsensusEquality
import EthLib.Consensus.Participation

namespace Lantern.Reference.AttestationSameSlot

open Lantern.Models Lantern.Contract
open EthLib.Consensus (AttestationData AccessorError getBlockRootAtSlot isAttestationSameSlot)
export GetBlockRootAtSlot (beaconStateMinBytes beaconStateSlotOffset beaconStateBlockRootsOffset
  slotsPerHistoricalRoot slotsPerHistoricalRoot_eq toEthLibPreset stateAt u64At_lt)
export ConsensusEquality (root)

set_option maxHeartbeats 900000
set_option maxRecDepth 10000

structure Args where
  preset : Preset
  state : Nat
  vote : Nat
  out : Nat
  deriving DecidableEq, Repr

def argsList (a : Args) := [a.state,a.vote,a.out]

def Readable (a : Args) (q : Address) :=
  Within a.state (beaconStateMinBytes a.preset) q ∨ Within a.vote 128 q

def Writable (a : Args) (q : Address) := Within a.out 8 q

structure Entry (_m : Memory) (a : Args) : Prop where
  stateFits : Fits a.state (beaconStateMinBytes a.preset)
  stateAligned : a.state % 8 = 0
  voteFits : Fits a.vote 128
  voteAligned : a.vote % 8 = 0
  outFits : Fits a.out 8
  outAligned : a.out % 8 = 0
  apartState : Apart a.out 8 a.state (beaconStateMinBytes a.preset)
  apartVote : Apart a.out 8 a.vote 128

def slot (m : Memory) (a : Args) := u64At m a.vote
def current (m : Memory) (a : Args) := u64At m (a.state+48)
def period (a : Args) := slotsPerHistoricalRoot a.preset
def offset (a : Args) (i : Nat) := 32 * (i % period a)
def row (a : Args) (i : Nat) := a.state + offset a i
def head (m : Memory) (a : Args) := root m (a.vote+16)
def block (m : Memory) (a : Args) (i : Nat) := root m (row a i+184)

def dataAt (m : Memory) (a : Args) : AttestationData where
  slot := UInt64.ofNat (slot m a)
  index := UInt64.ofNat (u64At m (a.vote+8))
  beaconBlockRoot := head m a
  source := ⟨UInt64.ofNat (u64At m (a.vote+48)), root m (a.vote+56)⟩
  target := ⟨UInt64.ofNat (u64At m (a.vote+88)), root m (a.vote+96)⟩

def answer (m : Memory) (a : Args) :=
  if head m a = block m a (slot m a) then
    if head m a = block m a (slot m a-1) then 0 else 1
  else 0

def ref (m : Memory) (a : Args) : Nat × Option Nat :=
  if slot m a = 0 then (Status.OK,some 1)
  else if current m a ≤ slot m a then (Status.INVALID_BLOCK_ROOT_SLOT,none)
  else if ¬ slot m a + period a < 2^64 then (Status.INVALID_OVERFLOW,none)
  else if slot m a + period a ≤ current m a then (Status.INVALID_BLOCK_ROOT_SLOT,none)
  else (Status.OK,some (answer m a))

/-- Only the state slot and the circular history are observed. This relation
    allows arbitrary Gloas state fields and arbitrary unused attestation data. -/
def Represents (m : Memory) (a : Args) {f : EthLib.Base.Fork}
    (st : EthLib.Consensus.BeaconState (toEthLibPreset a.preset) f) (d : AttestationData) : Prop :=
  st.slot.toNat = current m a ∧
  st.blockRoots.elements = (stateAt a.preset m a.state).blockRoots.elements ∧
  d.slot.toNat = slot m a ∧ d.beaconBlockRoot = head m a

def Agrees (m : Memory) (a : Args) {f : EthLib.Base.Fork}
    (st : EthLib.Consensus.BeaconState (toEthLibPreset a.preset) f) (d : AttestationData) : Prop :=
  match isAttestationSameSlot st d with
  | .ok yes => ref m a = (Status.OK, some (if yes then 1 else 0))
  | .error (.slotOutOfRange _ _) => ref m a = (Status.INVALID_BLOCK_ROOT_SLOT,none)
  | .error (.arith .overflow) => ref m a = (Status.INVALID_OVERFLOW,none)
  | .error _ => False

def result (m : Memory) (a : Args) (status : Nat) (f : Memory) :=
  status = (ref m a).1 ∧
    (∀ v, (ref m a).2 = some v → v ≤ 1 ∧ HoldsU64 f a.out v) ∧
    (status ≠ 0 → ∀ x, Writable a x → f x = m x) ∧
    ∀ fork (st : EthLib.Consensus.BeaconState (toEthLibPreset a.preset) fork) d,
      Represents m a st d → Agrees m a st d

def spec : Spec Args where
  name := "lantern_is_attestation_same_slot"
  entry := Entry
  readable := fun _ a => Readable a
  writable := fun _ a => Writable a
  state := fun _ _ _ => False
  resourceFootprint := fun _ _ _ => False
  result := result
  sufficient := fun _ _ => True
  secret := fun _ _ _ => False
  callees := []
  effects := fun _ _ _ es => es = []
  stackBound
    | .x86_64, _, _ => 8
    | _, _, _ => 0

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro m a s f _ _ h
  have hs : s = (ref m a).1 := h.1
  rw [hs]
  unfold ref
  repeat' first | split | decide
  all_goals change Status.OK ≠ Status.BUFFER_TOO_SMALL;decide

theorem represented (m : Memory) (a : Args) :
    Represents m a (stateAt a.preset m a.state) (dataAt m a) :=
  ⟨UInt64.toNat_ofNat_of_lt' (u64At_lt ..),rfl,UInt64.toNat_ofNat_of_lt' (u64At_lt ..),rfl⟩

variable {m : Memory} {a : Args} {fork : EthLib.Base.Fork}
  {st : EthLib.Consensus.BeaconState (toEthLibPreset a.preset) fork} {d : AttestationData}

theorem lookup (h : Represents m a st d) (i : UInt64) :
    getBlockRootAtSlot st i =
      if current m a ≤ i.toNat then .error (.slotOutOfRange i st.slot)
      else if ¬ i.toNat + period a < 2^64 then .error (.arith .overflow)
      else if i.toNat + period a < current m a then .error (.slotOutOfRange i st.slot)
      else .ok (block m a i.toNat) := by
  have nonzero : (toEthLibPreset a.preset).SLOTS_PER_HISTORICAL_ROOT ≠ 0 := by cases a.preset <;> decide
  have size : (toEthLibPreset a.preset).SLOTS_PER_HISTORICAL_ROOT.toNat = period a := slotsPerHistoricalRoot_eq _
  have test : i < st.slot ↔ ¬ current m a ≤ i.toNat := by rw [UInt64.lt_iff_toNat_lt,h.1,Nat.not_le]
  unfold getBlockRootAtSlot EthLib.Consensus.liftArith EthLib.Base.Uint64.addChecked
  by_cases old : current m a ≤ i.toNat
  · simp only [test,old,not_true_eq_false,ite_false,ite_true,bind,Except.bind];rfl
  by_cases fits : i.toNat + period a < 2^64
  case neg => simp only [test,old,fits,size,not_false_eq_true,ite_false,ite_true,bind,Except.bind,Except.mapError]
  have next : st.slot ≤ i + (toEthLibPreset a.preset).SLOTS_PER_HISTORICAL_ROOT ↔
      ¬ i.toNat + period a < current m a := by
    rw [UInt64.le_iff_toNat_le,h.1,UInt64.toNat_add,size,Nat.mod_eq_of_lt fits,Nat.not_lt]
  simp only [test,old,fits,size,not_false_eq_true,not_true_eq_false,ite_false,ite_true,bind,Except.bind,Except.mapError,next]
  by_cases late : i.toNat + period a < current m a
  · simp [late];rfl
  simp only [late,not_false_eq_true,ite_false,ite_true,EthLib.Consensus.readCircular,h.2.1]
  rw [dite_eq_right nonzero]
  have eq : a.state + beaconStateBlockRootsOffset + 32 * (i.toNat % period a) = row a i.toNat + 184 := by
    unfold row offset beaconStateBlockRootsOffset;omega
  simp only [stateAt,EthLib.Serialization.Ssz.RootedVector.ofVector,Vector.getElem_ofFn,UInt64.toNat_mod,size,eq]
  rfl

open EthLib.Consensus (Root)

private def encoded : Except AccessorError Bool → Option (Nat × Option Nat)
  | .ok yes => some (Status.OK,some (if yes then 1 else 0))
  | .error (.slotOutOfRange _ _) => some (Status.INVALID_BLOCK_ROOT_SLOT,none)
  | .error (.arith .overflow) => some (Status.INVALID_OVERFLOW,none)
  | _ => none

private def checkedRoot (s n i : Nat) (x y : UInt64) (b : Root) : Except AccessorError Root :=
  if s ≤ i then .error (.slotOutOfRange x y)
  else if ¬ i+n < 2^64 then .error (.arith .overflow)
  else if i+n < s then .error (.slotOutOfRange x y)
  else .ok b

private def pair (v : Root) (x y : Except AccessorError Root) : Except AccessorError Bool := do
  let a ← x
  let b ← y
  return v == a && v != b

private theorem checkedPair (s n i : Nat) (x y z : UInt64) (v b c : Root) (hi : i ≠ 0) :
    encoded (pair v (checkedRoot s n i x y b) (checkedRoot s n (i-1) z y c)) =
    some (if s ≤ i then (Status.INVALID_BLOCK_ROOT_SLOT,none)
      else if ¬ i+n < 2^64 then (Status.INVALID_OVERFLOW,none)
      else if i+n ≤ s then (Status.INVALID_BLOCK_ROOT_SLOT,none)
      else (Status.OK,some (if v = b then if v = c then 0 else 1 else 0))) := by
  unfold checkedRoot
  by_cases old : s ≤ i
  · simp only [ite_eq_left old];rfl
  simp only [ite_eq_right old]
  by_cases bad : ¬ i+n < 2^64
  · simp only [ite_eq_left bad];rfl
  simp only [ite_eq_right bad]
  by_cases late : i+n < s
  · simp only [ite_eq_left late,ite_eq_left (Nat.le_of_lt late)];rfl
  have p : ¬ s ≤ i-1 := by omega
  have q : ¬ ¬ i-1+n < 2^64 := by omega
  have t : i-1+n < s ↔ i+n ≤ s := by omega
  simp only [ite_eq_right late,ite_eq_right p,ite_eq_right q,t]
  split
  · rfl
  change encoded (.ok (v == b && v != c)) = _
  by_cases l : v = b <;> by_cases r : v = c <;> simp [encoded,l,r,bne,beq_iff_eq]

theorem asEncoded (h : Represents m a st d) :
    encoded (isAttestationSameSlot st d) = some (ref m a) := by
  have hz : d.slot = 0 ↔ slot m a = 0 := by rw [← UInt64.toNat_inj,h.2.2.1];rfl
  unfold isAttestationSameSlot ref
  by_cases z : slot m a = 0
  · rw [ite_eq_left (hz.mpr z),ite_eq_left z];rfl
  have predEq : (d.slot - 1).toNat = slot m a - 1 := by
    rw [UInt64.toNat_sub,h.2.2.1,show (1 : UInt64).toNat = 1 from rfl]
    have : slot m a < 2^64 := u64At_lt ..
    omega
  rw [ite_eq_right (mt hz.mp z),ite_eq_right z]
  have eq (i : UInt64) : getBlockRootAtSlot st i = checkedRoot (current m a) (period a) i.toNat i st.slot (block m a i.toNat) :=
    lookup h i
  change encoded (pair d.beaconBlockRoot (getBlockRootAtSlot st d.slot) (getBlockRootAtSlot st (d.slot-1))) = _
  rw [eq,eq,predEq,h.2.2.1,h.2.2.2]
  exact checkedPair _ _ _ _ _ _ _ _ _ z

theorem agrees (h : Represents m a st d) : Agrees m a st d := by
  have eq := asEncoded h
  unfold Agrees
  cases u : isAttestationSameSlot st d with
  | ok => rw [u] at eq;exact (Option.some.inj eq).symm
  | error err =>
    rw [u] at eq
    cases err with
    | arith e =>
      cases e <;> simp only [encoded,Option.some.injEq,reduceCtorEq] at eq
      all_goals first | exact False.elim eq | exact eq.symm
    | slotOutOfRange => exact (Option.some.inj eq).symm
    | _ => simp only [encoded,reduceCtorEq] at eq

abbrev ControlTrace (machine : Machine Args)
    (executed : machine.Env → machine.Final → List Address → Prop) : Prop :=
  ∀ (e₁ e₂ : machine.Env) (m₁ m₂ : Memory) (a : Args) (f₁ f₂ : machine.Final)
    (pcs₁ pcs₂ : List Address), Entry m₁ a → Entry m₂ a →
    machine.admissible e₁ m₁ a → machine.admissible e₂ m₂ a → machine.samePublic e₁ e₂ →
    (∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) →
    executed e₁ f₁ pcs₁ → executed e₂ f₂ pcs₂ → pcs₁ = pcs₂

end Lantern.Reference.AttestationSameSlot
