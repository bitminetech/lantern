import LanternReference.AppendPendingDeposit
import LanternReference.EpochReset
import LanternReference.AllZero
import EthLib.Consensus.Transition.Operations

namespace Lantern.Reference.ProcessDepositRequest

open Lantern.Models Lantern.Contract
open EthLib.Consensus (DepositRequest PendingDeposit processDepositRequest)
export EpochReset (Write)
export GetCurrentEpoch (u64At_lt)

set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

structure Args extends AppendPendingDeposit.Args where
  config : Nat
  scratch : Nat
  out : Nat
  configBytes : Nat
  scratchBytes : Nat
  deriving DecidableEq, Repr

def argsList (a : Args) := [a.state,a.deposit,a.config,a.scratch,a.out]

inductive Shape where
  | mainnetE | mainnetF | mainnetG | minimalE | minimalF | minimalG
  deriving DecidableEq, Repr

def shape (a : Args) : Shape :=
  match a.preset,a.fork with
  | .mainnet,.electra => .mainnetE
  | .mainnet,.gloas => .mainnetG
  | .mainnet,_ => .mainnetF
  | .minimal,.electra => .minimalE
  | .minimal,.gloas => .minimalG
  | .minimal,_ => .minimalF

def Shape.first : Shape → Bool
  | .mainnetE | .minimalE => true
  | _ => false

def Shape.bits : Shape → Nat
  | .mainnetG | .minimalG => 63
  | _ => 27

def head : Shape → Nat
  | .mainnetG => 0x29c2c8
  | .mainnetE | .mainnetF => 0x29c2b8
  | .minimalG => 0x28c8
  | .minimalE | .minimalF => 0x28b8

def base (a : Args) := a.state + head (shape a)
def prevCount (a : Args) := base a + 8
def indexPtr (a : Args) := a.state + (head (shape a) - 48)
def destOff (a : Args) := a.start + a.count * 192
def prev (a : Args) := a.state + destOff a
def room (a : Args) := a.next - destOff a
def slot (m : Memory) (a : Args) := u64At m (a.state+48)
def prior (m : Memory) (a : Args) := u64At m (indexPtr a)
def index (m : Memory) (a : Args) := u64At m (a.deposit+184)
def update (m : Memory) (a : Args) := (shape a).first = true ∧ prior m a = 2^64-1
instance (m : Memory) (a : Args) : Decidable (update m a) := by unfold update;infer_instance

structure Entry (m : Memory) (a : Args) : Prop where
  input : AppendPendingDeposit.Entry m a.toArgs
  outFits : Fits a.out 8
  outAligned : a.out % 8 = 0
  apart : Apart a.out 8 a.state a.extent
  outDeposit : Apart a.out 8 a.deposit 192
  configFit : Fits a.config a.configBytes
  configAligned : a.config % 8 = 0
  scratchFit : Fits a.scratch a.scratchBytes
  scratchAligned : a.scratch % 8 = 0
  apartConfig : Apart a.out 8 a.config a.configBytes
  apartScratch : Apart a.out 8 a.scratch a.scratchBytes
  stateConfig : Apart a.state a.extent a.config a.configBytes
  stateScratch : Apart a.state a.extent a.scratch a.scratchBytes
  scratchConfig : Apart a.scratch a.scratchBytes a.config a.configBytes
  scratchDeposit : Apart a.scratch a.scratchBytes a.deposit 192
  scratchSize : 8 ≤ a.scratchBytes
  scratchHeader : u64At m a.scratch = a.scratchBytes

def sufficient (a : Args) : Prop := AppendPendingDeposit.sufficient a.toArgs
instance (a : Args) : Decidable (sufficient a) := by unfold sufficient;infer_instance

def request (m : Memory) (a : Args) : DepositRequest :=
  ⟨⟨Vector.ofFn fun i => byteAt m (a.deposit+i.val)⟩,
   Vector.ofFn fun i => byteAt m (a.deposit+48+i.val),
   UInt64.ofNat (u64At m (a.deposit+80)),
   Vector.ofFn fun i => byteAt m (a.deposit+88+i.val),
   UInt64.ofNat (index m a)⟩

def pending (b : Memory) (p : Nat) : PendingDeposit :=
  ⟨⟨Vector.ofFn fun i => byteAt b (p+i.val)⟩,
   Vector.ofFn fun i => byteAt b (p+48+i.val),
   UInt64.ofNat (u64At b (p+80)),
   Vector.ofFn fun i => byteAt b (p+88+i.val),
   UInt64.ofNat (u64At b (p+184))⟩

abbrev StateAt (a : Args) := AppendPendingDeposit.State a.toArgs

def ref (m : Memory) (a : Args) (s : StateAt a) (era : .pectra ≤ forkToEthLib a.fork) :=
  processDepositRequest s era (request m a)

def Matches (m : Memory) (a : Args) (b : Memory) : Prop :=
  ∀ (s : StateAt a) (era : .pectra ≤ forkToEthLib a.fork) (before : forkToEthLib a.fork < .hegota),
    (s.pendingDeposits era).data.size = a.count →
    s.slot = UInt64.ofNat (slot m a) →
    s.depositRequestsStartIndex ⟨era,before⟩ = UInt64.ofNat (prior m a) →
    ∃ t, ref m a s era = .ok t ∧
      (t.pendingDeposits era).data = (s.pendingDeposits era).data.push (pending b (prev a)) ∧
      HoldsU64 b (prevCount a) (t.pendingDeposits era).data.size ∧
      HoldsU64 b (indexPtr a) (t.depositRequestsStartIndex ⟨era,before⟩).toNat

def Readable (a : Args) (q : Address) := Within a.state a.extent q ∨ Within a.deposit 192 q
def Writable (a : Args) (q : Address) := Within a.out 8 q ∨ Within a.state a.extent q

def changed (m : Memory) (a : Args) (q : Address) :=
  Within a.out 8 q ∨ Within (prevCount a) 8 q ∨ Within (prev a) 192 q ∨
    (update m a ∧ Within (indexPtr a) 8 q)

def result (m : Memory) (a : Args) (status : Nat) (f : Memory) : Prop :=
  if sufficient a then
    status = 0 ∧ HoldsU64 f a.out 0 ∧ Matches m a f ∧ ∀ q, ¬changed m a q → f q = m q
  else status = 1 ∧ f = m

def Post (m : Memory) (a : Args) (status : Nat) (f : Memory) :=
  result m a status f ∧ ∀ q, ¬Writable a q → f q = m q

def spec : Spec Args where
  name := "lantern_process_deposit_request"
  entry := Entry
  readable := fun _ a => Readable a
  writable := fun _ a => Writable a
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
  intro m a status f _ hs h
  change result m a status f at h
  change sufficient a at hs
  rw [result,ite_eq_left hs] at h
  rw [h.1]
  decide

abbrev ControlTrace (machine : Machine Args)
    (executed : machine.Env → machine.Final → List Address → Prop) : Prop :=
  ∀ (e₁ e₂ : machine.Env) (m₁ m₂ : Memory) (a : Args) (f₁ f₂ : machine.Final)
    (pcs₁ pcs₂ : List Address), Entry m₁ a → Entry m₂ a →
    machine.admissible e₁ m₁ a → machine.admissible e₂ m₂ a → machine.samePublic e₁ e₂ →
    (∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) →
    executed e₁ f₁ pcs₁ → executed e₂ f₂ pcs₂ → pcs₁ = pcs₂

end Lantern.Reference.ProcessDepositRequest
