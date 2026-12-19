import EthLib.Consensus.Transition.BuilderPayments
import LanternReference.BuilderPaymentQuorum

namespace Lantern.Reference.ProcessBuilderPendingPayments

open Lantern.Contract Lantern.Models
open EthLib.Consensus (BuilderPendingPayment BuilderPendingWithdrawal processBuilderPendingPayments)

structure Args where
  preset : Preset
  state : Nat
  config : Nat
  scratch : Nat
  out : Nat
  extent : Nat
  capacity : Nat
  offset : Nat
  validators : Nat
  start : Nat
  count : Nat
  stop : Nat
  slot : UInt64
  activation : Nat → UInt64
  exitEpoch : Nat → UInt64
  effective : Nat → UInt64
  words : Nat → UInt64

def argsList (a : Args) := [a.state,a.config,a.scratch,a.out]
def balance (a : Args) : GetTotalActiveBalance.Args :=
  ⟨a.preset,a.state,a.scratch,a.out,.gloas,a.extent,a.capacity⟩

def slots (a : Args) := BuilderPaymentQuorum.slots a.preset
def payOffset : Preset → Nat
  | .mainnet => 0x29c910
  | .minimal => 0x2998
def field (a : Args) := a.state + GetTotalActiveBalance.validatorsOffset a.preset
def record (a : Args) (i : Nat) := a.state + a.offset + 128*i
def pay (a : Args) (i : Nat) := a.state + payOffset a.preset + 8*i
def header (a : Args) := pay a (14*slots a)
def entryAt (a : Args) (i : Nat) := a.state + a.start + 40*i
def used (a : Args) := a.start + 40*a.count
def room (a : Args) := a.stop - used a
def need (a : Args) := 32+8*a.validators
def sufficient (a : Args) := 40*slots a ≤ room a ∧ need a ≤ a.capacity
instance (a : Args) : Decidable (sufficient a) := by unfold sufficient;infer_instance
def current (a : Args) := a.slot.toNat / slots a
def active (a : Args) (i : Nat) := (a.activation i).toNat ≤ current a ∧ current a < (a.exitEpoch i).toNat
instance (a : Args) (i : Nat) : Decidable (active a i) := by unfold active;infer_instance
def term (a : Args) (i : Nat) := if active a i then (a.effective i).toNat else 0
def sum (a : Args) : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, i => term a i + sum a n (i+1)
def total (a : Args) := sum a a.validators 0
def quorum (a : Args) := BuilderPaymentQuorum.quorum a.preset (max 1000000000 (total a))
def weight (a : Args) (i : Nat) := (a.words (7*i)).toNat
def accepted (a : Args) (i : Nat) := decide (quorum a ≤ weight a i)
def indices (a : Args) (n : Nat) := (List.range n).filter (accepted a)

def Readable (a : Args) (q : Address) := Within a.state a.extent q ∨ Within a.scratch 8 q
def Writable (a : Args) (q : Address) :=
  Within a.out 8 q ∨ Within (pay a 0) (112*slots a) q ∨
  Within (header a+8) 8 q ∨ Within (entryAt a a.count) (room a) q

structure Entry (m : Memory) (a : Args) : Prop where
  stateFit : Fits a.state a.extent
  configFit : Fits a.config 1928
  scratchFit : Fits a.scratch a.capacity
  outFit : Fits a.out 8
  stateAligned : a.state%8 = 0
  configAligned : a.config%8 = 0
  scratchAligned : a.scratch%8 = 0
  outAligned : a.out%8 = 0
  workConfig : Apart a.scratch a.capacity a.config 1928
  workOut : Apart a.scratch a.capacity a.out 8
  stateOut : Apart a.state a.extent a.out 8
  stateConfig : Apart a.state a.extent a.config 1928
  outConfig : Apart a.out 8 a.config 1928
  stateScratch : Apart a.state a.extent a.scratch a.capacity
  extent : u64At m a.state = a.extent
  capacity : u64At m a.scratch = a.capacity
  scratchHeader : 8 ≤ a.capacity
  fixed : GetTotalActiveBalance.beaconStateFixedBytes a.preset .gloas ≤ a.offset
  aligned : a.offset%8 = 0
  alignedQueue : a.start%8 = 0
  alignedStop : a.stop%8 = 0
  rows : a.offset+128*a.validators ≤ a.start
  live : used a ≤ a.stop
  fits : a.stop ≤ a.extent
  offset : u64At m (field a) = a.offset
  countValidators : u64At m (field a+8) = a.validators
  start : u64At m (header a) = a.start
  count : u64At m (header a+8) = a.count
  stop : u64At m (header a+16) = a.stop
  slot : u64At m (a.state+48) = a.slot.toNat
  activation : ∀ i, i < a.validators → u64At m (record a i+104) = (a.activation i).toNat
  exitEpoch : ∀ i, i < a.validators → u64At m (record a i+112) = (a.exitEpoch i).toNat
  effective : ∀ i, i < a.validators → u64At m (record a i+80) = (a.effective i).toNat
  words : ∀ j, j < 14*slots a → u64At m (pay a j) = (a.words j).toNat

/-- Decode the 20 address bytes from three little-endian words, ignoring padding. -/
def decode (w : Nat → UInt64) : BuilderPendingWithdrawal :=
  ⟨Vector.ofFn (fun i => ((w (i.val/8)).toNat >>> (8*(i.val%8))).toUInt8),w 3,w 4⟩

def payment (a : Args) (i : Nat) : BuilderPendingPayment :=
  ⟨a.words (7*i),decode (fun j => a.words (7*i+1+j)),a.words (7*i+6)⟩
def old (m : Memory) (a : Args) :=
  Array.ofFn fun i : Fin a.count =>
    decode (fun j => UInt64.ofNat (u64At m (entryAt a i.val+8*j)))
abbrev Pre (a : Args) :=
  EthLib.Consensus.BeaconState (GetTotalActiveBalance.toEthLibPreset a.preset) .glamsterdam
def initial (m : Memory) (a : Args) : Pre a :=
  { GetTotalActiveBalance.stateAt a.preset m a.state with
    builderPendingPayments := fun _ => .ofVector (Vector.ofFn fun i => payment a i.val)
    builderPendingWithdrawals := fun _ => ⟨old m a⟩ }
def ref (m : Memory) (a : Args) := processBuilderPendingPayments (initial m a) (by decide)

def shifted (a : Args) (i : Nat) :=
  if i < 7*slots a then a.words (7*slots a+i) else 0

def Released (a : Args) (n : Nat) (b : Memory) :=
  ∀ j i, (indices a n)[j]? = some i → ∀ t, t < 5 →
    u64At b (entryAt a (a.count+j)+8*t) = (a.words (7*i+1+t)).toNat

def Agreement (m : Memory) (a : Args) :=
  ∃ s, ref m a = .ok s ∧
    (s.builderPendingWithdrawals (by decide)).data =
      old m a ++ ((indices a (slots a)).map fun i => (payment a i).withdrawal).toArray ∧
    ∀ i : Fin (2*(GetTotalActiveBalance.toEthLibPreset a.preset).SLOTS_PER_EPOCH.toNat),
      (s.builderPendingPayments (by decide)).elements[i] =
        if i.val < slots a then payment a (i.val+slots a) else BuilderPendingPayment.empty

def Result (m : Memory) (a : Args) (st : Nat) (b : Memory) :=
  if sufficient a then
    st = 0 ∧ if 2^64 ≤ total a then
      HoldsU64 b a.out 4 ∧ ref m a = .error (.balanceOverflow (total a)) ∧
      ∀ p, Within a.state a.extent p → b p = m p
    else
      HoldsU64 b a.out 0 ∧ HoldsU64 b (header a+8) (a.count+(indices a (slots a)).length) ∧
      Released a (slots a) b ∧ (∀ i, i < 14*slots a → u64At b (pay a i) = (shifted a i).toNat) ∧
      Agreement m a
  else st = 1 ∧ b = m

def spec : Spec Args where
  name := "lantern_process_builder_pending_payments"
  entry := Entry
  readable := fun _ a => Readable a
  writable := fun _ a => Writable a
  state := fun _ a => Within a.state a.extent
  resourceFootprint := fun _ _ _ => False
  result := Result
  sufficient := fun _ a => sufficient a
  secret := fun _ _ _ => False
  callees := []
  effects := fun _ _ _ es => es = []
  stackBound
    | .x86_64, _, _ => 8
    | _, _, _ => 0

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro m a st b _ h res
  change sufficient a at h
  change Result m a st b at res
  rw [Result,ite_eq_left h] at res
  rw [res.1]
  decide

end Lantern.Reference.ProcessBuilderPendingPayments
