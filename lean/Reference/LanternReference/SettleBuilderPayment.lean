import LanternReference.EpochReset
import LanternReference.AppendPendingDeposit
import EthLib.Consensus.Builders

namespace Lantern.Reference.SettleBuilderPayment

open Lantern.Models Lantern.Contract
export GetCurrentEpoch (u64At_lt)
export EpochReset (Write)
export AppendPendingDeposit (eqBytes readCongr)

structure Args where
  state : Nat
  index : Nat
  preset : Preset
  extent : Nat
  start : Nat
  count : Nat
  stop : Nat
  pos : Nat
  amount : Nat
  deriving DecidableEq, Repr

def argsList (a : Args) := [a.state,a.index]
def limit (p : Preset) := 2 * (NodePending.toEthLibPreset p).SLOTS_PER_EPOCH.toNat
def payments : Preset → Nat
  | .mainnet => 0x29c910
  | .minimal => 0x2998
def queue (p : Preset) := payments p + limit p * 56
def base (a : Args) := a.state + payments a.preset
def payment (a : Args) := base a + a.pos * 56
def src (a : Args) := payment a + 8
def header (a : Args) := a.state + queue a.preset
def offset (a : Args) := a.start + a.count * 40
def dst (a : Args) := a.state + offset a
def room (a : Args) := a.stop - offset a
def invalidIndex : Nat := 70

/-- A canonical state supplies both list references, the physical limit and
the selected amount when there is a selected payment. The payment index
itself may be out of range. -/
structure Entry (m : Memory) (a : Args) : Prop where
  stateFit : Fits a.state a.extent
  indexFit : Fits a.index 8
  stateAligned : a.state % 8 = 0
  indexAligned : a.index % 8 = 0
  separate : Apart a.state a.extent a.index 8
  fixed : NodePending.fixedBytes a.preset .gloas ≤ a.start
  startAligned : a.start % 8 = 0
  stopAligned : a.stop % 8 = 0
  live : offset a ≤ a.stop
  fits : a.stop ≤ a.extent
  sizeEq : u64At m a.state = a.extent
  indexEq : u64At m a.index = a.pos
  startEq : u64At m (header a) = a.start
  countEq : u64At m (header a+8) = a.count
  stopEq : u64At m (header a+16) = a.stop
  amountEq : a.pos < limit a.preset → u64At m (payment a+32) = a.amount

def sufficient (a : Args) := a.pos < limit a.preset → a.amount ≠ 0 → 40 ≤ room a
instance (a : Args) : Decidable (sufficient a) := by unfold sufficient;infer_instance

def Readable (a : Args) (q : Address) := Within a.state a.extent q ∨ Within a.index 8 q
def Writable (a : Args) (q : Address) :=
  a.pos < limit a.preset ∧ sufficient a ∧
    (Within (payment a) 56 q ∨ (a.amount ≠ 0 ∧ (Within (header a+8) 8 q ∨ Within (dst a) 40 q)))

def Settled (m f : Memory) (a : Args) :=
  (∀ i, i < 7 → u64At f (payment a + 8*i) = 0) ∧
  (a.amount ≠ 0 → HoldsU64 f (header a+8) (a.count+1) ∧
    ∀ i, i < 5 → u64At f (dst a + 8*i) = u64At m (src a + 8*i))

open EthLib.Consensus (BuilderPendingPayment BuilderPendingWithdrawal settleBuilderPayment)

abbrev StateAt (a : Args) := EthLib.Consensus.BeaconState (NodePending.toEthLibPreset a.preset) .glamsterdam

def withdrawal (b : Memory) (p : Nat) : BuilderPendingWithdrawal :=
  ⟨Vector.ofFn fun i => byteAt b (p+i.val),UInt64.ofNat (u64At b (p+24)),UInt64.ofNat (u64At b (p+32))⟩

def selected (b : Memory) (a : Args) : BuilderPendingPayment :=
  ⟨UInt64.ofNat (u64At b (payment a)),withdrawal b (src a),UInt64.ofNat (u64At b (payment a+48))⟩

/-- Interpret the changed payment and queue suffix against the pinned ETHLIB
transition. The frame preserves the rest of both collections byte for byte. -/
def Matches (m f : Memory) (a : Args) : Prop :=
  ∀ (s : StateAt a) (v : a.pos < limit a.preset),
    (s.builderPendingPayments (by decide))[a.pos]'v = selected m a →
    (s.builderPendingWithdrawals (by decide)).data.size = a.count →
    ∃ t, settleBuilderPayment s (by decide) (UInt64.ofNat a.pos) = .ok t ∧
      (t.builderPendingPayments (by decide)).elements =
        (s.builderPendingPayments (by decide)).elements.set a.pos (selected f a) v ∧
      (t.builderPendingWithdrawals (by decide)).data =
        (if a.amount = 0 then (s.builderPendingWithdrawals (by decide)).data else
          (s.builderPendingWithdrawals (by decide)).data.push (withdrawal f (dst a))) ∧
      HoldsU64 f (header a+8) (t.builderPendingWithdrawals (by decide)).data.size

def Rejected (a : Args) : Prop :=
  ∀ s : StateAt a, settleBuilderPayment s (by decide) (UInt64.ofNat a.pos) =
    .error (.paymentIndexOutOfRange (UInt64.ofNat a.pos))

def result (m : Memory) (a : Args) (status : Nat) (f : Memory) :=
  if a.pos < limit a.preset then
    if sufficient a then status = Status.OK ∧ Settled m f a ∧ Matches m f a
    else status = Status.BUFFER_TOO_SMALL
  else status = invalidIndex ∧ Rejected a

def Post (m : Memory) (a : Args) (status : Nat) (f : Memory) :=
  result m a status f ∧ ∀ q, ¬Writable a q → f q = m q

def spec : Spec Args where
  name := "lantern_settle_builder_payment"
  entry := Entry
  readable := fun _ => Readable
  writable := fun _ => Writable
  state := fun _ a => Within a.state a.extent
  resourceFootprint := fun _ _ _ => False
  result := result
  sufficient := fun _ => sufficient
  secret := fun _ _ _ => False
  callees := []
  effects := fun _ _ _ es => es = []
  stackBound
    | .x86_64, _, _ => 8
    | _, _, _ => 0

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro m a st f _ ok res
  change result m a st f at res
  change sufficient a at ok
  unfold result at res
  by_cases good : a.pos < limit a.preset
  · rw [ite_eq_left good,ite_eq_left ok] at res
    rw [res.1];decide
  · rw [ite_eq_right good] at res;rw [res.1];decide

abbrev ControlTrace (machine : Machine Args)
    (executed : machine.Env → machine.Final → List Address → Prop) : Prop :=
  ∀ (e₁ e₂ : machine.Env) (m₁ m₂ : Memory) (a : Args) (f₁ f₂ : machine.Final)
    (pcs₁ pcs₂ : List Address), Entry m₁ a → Entry m₂ a →
    machine.admissible e₁ m₁ a → machine.admissible e₂ m₂ a → machine.samePublic e₁ e₂ →
    (∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) →
    executed e₁ f₁ pcs₁ → executed e₂ f₂ pcs₂ → pcs₁ = pcs₂

end Lantern.Reference.SettleBuilderPayment
