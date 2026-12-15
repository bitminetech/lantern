import LanternReference.NodeWindow
import LanternReference.GetTotalBalance
import LanternReference.HasCompoundingWithdrawalCredential
import EthLib.Consensus.HonestProposer

namespace Lantern.Reference.NodeCustody

open Lantern.Models Lantern.Contract EthLib.Base
open EthLib.Consensus (Config ValidatorIndex ProposerError BeaconState)

abbrev validatorsOffset := GetTotalBalance.validatorsOffset
abbrev word := NodeWindow.word
abbrev input := NodeWindow.input
abbrev input_nat := NodeWindow.input_nat

structure Args where
  preset : Preset
  state : Nat
  node : Nat
  epoch : Nat
  out : Nat
  stateBytes : Nat
  nodeBytes : Nat
  validators : Nat
  size : Nat
  proposers : Nat
  count : Nat
  deriving DecidableEq, Repr

def argsList (a : Args) := [a.state,a.node,a.epoch,a.out]

def Readable (a : Args) (p : Address) :=
  Within a.state a.stateBytes p ∨ Within a.node a.nodeBytes p ∨ Within a.epoch 8 p

structure Entry (m : Memory) (a : Args) : Prop where
  stateAligned : a.state % 8 = 0
  stateFit : Fits a.state a.stateBytes
  nodeAligned : a.node % 8 = 0
  nodeFit : Fits a.node a.nodeBytes
  epochAligned : a.epoch % 8 = 0
  epochFit : Fits a.epoch 8
  outAligned : a.out % 8 = 0
  outFits : Fits a.out 8
  apartState : Apart a.out 8 a.state a.stateBytes
  apartNode : Apart a.out 8 a.node a.nodeBytes
  apartEpoch : Apart a.out 8 a.epoch 8
  vOffset : u64At m (a.state+validatorsOffset a.preset) = a.validators
  vSize : u64At m (a.state+(validatorsOffset a.preset+8)) = a.size
  pOffset : u64At m (a.node+4240) = a.proposers
  pCount : u64At m (a.node+4248) = a.count
  vAlign : a.validators % 8 = 0
  pAlign : a.proposers % 8 = 0
  vHeader : validatorsOffset a.preset+16 ≤ a.validators
  pHeader : 4256 ≤ a.proposers
  vRoom : a.validators+a.size*128 ≤ a.stateBytes
  pRoom : a.proposers+a.count*136 ≤ a.nodeBytes

def proposer (a : Args) (i : Nat) := a.node+a.proposers+i*136
def row (a : Args) (j : Nat) := a.state+a.validators+j*128
def index (m : Memory) (a : Args) (i : Nat) := u64At m (proposer a i+0)
def active (m : Memory) (a : Args) (i : Nat) := u64At m a.epoch < u64At m (proposer a i+8)
instance (m : Memory) (a : Args) (i : Nat) : Decidable (active m a i) := by unfold active;infer_instance
def balance (m : Memory) (a : Args) (j : Nat) := u64At m (row a j+80)
def groups (m : Memory) (a : Args) := u64At m (a.node+1024)
def least (m : Memory) (a : Args) := u64At m (a.node+1104)
def divisor (m : Memory) (a : Args) := u64At m (a.node+1112)

def config (m : Memory) (a : Args) : Config :=
  { Config.mainnet with
    NUMBER_OF_CUSTODY_GROUPS := input m (a.node+1024)
    VALIDATOR_CUSTODY_REQUIREMENT := input m (a.node+1104)
    BALANCE_PER_ADDITIONAL_CUSTODY_GROUP := input m (a.node+1112) }

def indices (m : Memory) (a : Args) (i n : Nat) : List ValidatorIndex :=
  ((List.range' i n).filter (fun k => decide (active m a k))).map (fun k => input m (proposer a k+0))

def lookup (m : Memory) (a : Args) (j : ValidatorIndex) : Option EthLib.Consensus.Validator :=
  if j.toNat < a.size then some (HasCompoundingWithdrawalCredential.validatorAt m (row a j.toNat)) else none

def add (m : Memory) (a : Args) (total : UInt64) (j : ValidatorIndex) :
    Except ProposerError UInt64 :=
  match lookup m a j with
  | none => pure total
  | some v => (Uint64.addChecked total v.effectiveBalance).mapError .arith

def requirement (c : Config) (total : Except ProposerError UInt64) : Except ProposerError UInt64 := do
  let b ← total
  let n ← (Uint64.divChecked b c.BALANCE_PER_ADDITIONAL_CUSTODY_GROUP).mapError .arith
  return min (max n c.VALIDATOR_CUSTODY_REQUIREMENT) c.NUMBER_OF_CUSTODY_GROUPS

def ref (m : Memory) (a : Args) : Except ProposerError UInt64 :=
  let xs := indices m a 0 a.count
  if xs = [] then .ok 0 else requirement (config m a) (xs.foldlM (add m a) 0)

/-- Lantern does not request custody when there are no live proposers. Otherwise
the checked sum, division and clamping are exactly the pinned ETHLIB operation. -/
theorem agrees {fork} (m : Memory) (a : Args)
    (state : BeaconState (GetTotalBalance.toEthLibPreset a.preset) fork)
    (registry : ∀ j : ValidatorIndex, state.validators.data[j.toNat]? = lookup m a j)
    (live : indices m a 0 a.count ≠ []) :
    ref m a = EthLib.Consensus.getValidatorsCustodyRequirement (config m a) state (indices m a 0 a.count) := by
  rw [ref,ite_eq_right live]
  unfold EthLib.Consensus.getValidatorsCustodyRequirement EthLib.Consensus.totalEffectiveBalance
  simp only [registry]
  rfl


inductive Answer where
  | ok (value : Nat)
  | overflow
  | invalid
  deriving DecidableEq, Repr

def Answer.status : Answer → Nat
  | .ok _ => 0
  | .overflow => 4
  | .invalid => 60

def decode : Except ProposerError UInt64 → Answer
  | .ok n => .ok n.toNat
  | .error (.arith .divisionByZero) => .invalid
  | .error _ => .overflow

def clamp (m : Memory) (a : Args) (b : Nat) :=
  min (max (b / divisor m a) (least m a)) (groups m a)

def finish (m : Memory) (a : Args) (b : Nat) (live : Bool) : Answer :=
  if live then
    if divisor m a = 0 then .invalid else .ok (clamp m a b)
  else .ok 0

def scan (m : Memory) (a : Args) (i n b : Nat) (live : Bool) : Answer :=
  let xs := indices m a i n
  if live = false ∧ xs = [] then .ok 0
  else decode (requirement (config m a) (xs.foldlM (add m a) (UInt64.ofNat b)))

theorem ref_eq (m : Memory) (a : Args) : decode (ref m a) = scan m a 0 a.count 0 false := by
  simp only [scan,ref,true_and]
  split <;> rfl

private theorem checked (c : Config) (b : UInt64) :
    decode (requirement c (.ok b)) =
      if c.BALANCE_PER_ADDITIONAL_CUSTODY_GROUP = 0 then .invalid
      else .ok (min (max (b / c.BALANCE_PER_ADDITIONAL_CUSTODY_GROUP)
        c.VALIDATOR_CUSTODY_REQUIREMENT) c.NUMBER_OF_CUSTODY_GROUPS).toNat := by
  unfold requirement Uint64.divChecked
  by_cases z : c.BALANCE_PER_ADDITIONAL_CUSTODY_GROUP = 0
  · simp only [ite_eq_left z];rfl
  · simp only [ite_eq_right z];rfl

theorem finish_eq (m : Memory) (a : Args) (b : Nat) (bound : b < 2^64) :
    decode (requirement (config m a) (.ok (UInt64.ofNat b))) = finish m a b true := by
  have norm : (UInt64.ofNat b).toNat = b := UInt64.toNat_ofNat_of_lt' bound
  have dz : input m (a.node+1112) = 0 ↔ divisor m a = 0 := by
    rw [← UInt64.toNat_inj,input_nat];rfl
  have mn (x y : UInt64) : (min x y).toNat = min x.toNat y.toNat := by
    simp only [UInt64.min_def,Nat.min_def,UInt64.le_iff_toNat_le];split <;> rfl
  have mx (x y : UInt64) : (max x y).toNat = max x.toNat y.toNat := by
    simp only [UInt64.max_def,Nat.max_def,UInt64.le_iff_toNat_le];split <;> rfl
  rw [checked]
  simp only [config,dz,finish,ite_true,clamp,groups,least,divisor,mn,mx,UInt64.toNat_div,norm,input_nat] <;> rfl

theorem empty (m : Memory) (a : Args) (i b : Nat) (live : Bool) (bound : b < 2^64) :
    scan m a i 0 b live = finish m a b live := by
  cases live
  · rfl
  · rw [scan,ite_eq_right (by simp)]
    unfold indices
    simp only [List.range'_zero,List.filter_nil,List.map_nil,List.foldlM_nil]
    exact finish_eq m a b bound

theorem more (m : Memory) (a : Args) (i n b : Nat) (live : Bool) (bound : b < 2^64) :
    scan m a i (n+1) b live =
      if active m a i then
        if index m a i < a.size then
          if b + balance m a (index m a i) < 2^64 then
            scan m a (i+1) n (b+balance m a (index m a i)) true
          else .overflow
        else scan m a (i+1) n b true
      else scan m a (i+1) n b live := by
  have eq : indices m a i (n+1) =
      if active m a i then input m (proposer a i+0) :: indices m a (i+1) n
      else indices m a (i+1) n := by
    simp only [indices,List.range'_succ,List.filter_cons,decide_eq_true_eq]
    split <;> rfl
  rw [scan,eq]
  by_cases act : active m a i
  case neg => rw [ite_eq_right act,ite_eq_right act];rfl
  rw [ite_eq_left act,ite_eq_left act]
  have idx : (input m (proposer a i+0)).toNat = index m a i := input_nat _ _
  simp only [List.cons_ne_nil,and_false,ite_false,List.foldlM_cons,add,lookup,idx]
  by_cases inside : index m a i < a.size
  · rw [ite_eq_left inside,ite_eq_left inside]
    have h : balance m a (index m a i) < 2^64 := SeenSize.u64At_lt _ _
    have norm : (UInt64.ofNat b).toNat = b := UInt64.toNat_ofNat_of_lt' bound
    have val : (HasCompoundingWithdrawalCredential.validatorAt m (row a (index m a i))).effectiveBalance =
        UInt64.ofNat (balance m a (index m a i)) := rfl
    simp only [val,Uint64.addChecked,norm,UInt64.toNat_ofNat_of_lt' h]
    by_cases valid : b + balance m a (index m a i) < 2^64
    · simp only [ite_eq_left valid,scan,Bool.true_eq_false,false_and,ite_false,UInt64.ofNat_add];rfl
    · simp only [ite_eq_right valid];rfl
  · simp only [ite_eq_right inside,scan,Bool.true_eq_false,false_and,ite_false];rfl

theorem clampBound (m : Memory) (a : Args) (b : Nat) : clamp m a b < 2^64 :=
  Nat.lt_of_le_of_lt (Nat.min_le_right ..) (SeenSize.u64At_lt ..)

theorem countBound {m : Memory} {a : Args} (he : Entry m a) : a.count < 2^64 :=
  he.pCount ▸ SeenSize.u64At_lt _ _


def outcome (ans : Answer) (m : Memory) (a : Args) (status : Nat) (f : Memory) : Prop :=
  status = ans.status ∧ match ans with
    | .ok v => HoldsU64 f a.out v
    | _ => ∀ p, f p = m p

def result (m : Memory) (a : Args) := outcome (decode (ref m a)) m a

structure Write (m : Memory) (p v : Nat) (f : Memory) : Prop where
  holds : HoldsU64 f p v
  frame : ∀ q, ¬Within p 8 q → f q = m q

def Writable (a : Args) (p : Address) := Within a.out 8 p

def Post (m : Memory) (a : Args) (status : Nat) (f : Memory) :=
  result m a status f ∧ ∀ q, ¬Writable a q → f q = m q

def spec : Spec Args where
  name := "lantern_node_custody"
  entry := Entry
  readable := fun _ a x => Readable a x
  writable := fun _ a x => Within a.out 8 x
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
  intro m a status m' _ _ h
  change outcome (decode (ref m a)) m a status m' at h
  have hz := h.1
  rw [hz]
  cases decode (ref m a) <;> simp [Answer.status,Status.BUFFER_TOO_SMALL]

abbrev ControlTrace (machine : Machine Args)
    (executed : machine.Env → machine.Final → List Address → Prop) : Prop :=
  ∀ (e₁ e₂ : machine.Env) (m₁ m₂ : Memory) (a : Args) (f₁ f₂ : machine.Final)
    (pcs₁ pcs₂ : List Address), Entry m₁ a → Entry m₂ a →
    machine.admissible e₁ m₁ a → machine.admissible e₂ m₂ a → machine.samePublic e₁ e₂ →
    (∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) →
    executed e₁ f₁ pcs₁ → executed e₂ f₂ pcs₂ → pcs₁ = pcs₂

end Lantern.Reference.NodeCustody
