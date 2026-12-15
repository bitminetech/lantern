import LanternReference.RlpHeader
import EthLib.Consensus.ReqResp.Messages

namespace Lantern.Reference.NodeProtocol

open Lantern.Contract Lantern.Models
open EthLib.Consensus

abbrev Args := RlpHeader.Args
abbrev argsList := RlpHeader.argsList
def key (m : Memory) (a : Args) := u64At m a.view

structure Entry (_m : Memory) (a : Args) : Prop where
  viewAligned : a.view % 8 = 0
  outAligned : a.out % 8 = 0
  viewFits : Fits a.view 8
  outFits : Fits a.out 16
  apart : Apart a.view 8 a.out 16

def readable (_ : Memory) (a : Args) (p : Address) := Within a.view 8 p
def writable (_ : Memory) (a : Args) (p : Address) := Within a.out 16 p

/-- Lantern method numbers in the node's protocol table. -/
def method : ReqRespProtocol → Nat
  | .status => 1
  | .goodbye => 2
  | .beaconBlocksByRange => 3
  | .beaconBlocksByRoot => 4
  | .ping => 5
  | .metadata => 6
  | .blobSidecarsByRange => 7
  | .blobSidecarsByRoot => 8
  | .dataColumnSidecarsByRange => 9
  | .dataColumnSidecarsByRoot => 10
  | .beaconBlocksByHead => 11
  | .lightClientBootstrap => 12
  | .lightClientUpdatesByRange => 13
  | .lightClientFinalityUpdate => 14
  | .lightClientOptimisticUpdate => 15
  | .executionPayloadEnvelopesByRange => 16
  | .executionPayloadEnvelopesByRoot => 17
  | .inclusionListsByIndices => 18

/-- ETHLIB supplies the protocols and supported versions. Sort by the node's method order
and, within a method, by increasing version. -/
def methods : List ReqRespProtocol :=
  [.status, .goodbye, .beaconBlocksByRange,
    .beaconBlocksByRoot, .ping, .metadata,
    .blobSidecarsByRange, .blobSidecarsByRoot, .dataColumnSidecarsByRange,
    .dataColumnSidecarsByRoot, .beaconBlocksByHead, .lightClientBootstrap,
    .lightClientUpdatesByRange, .lightClientFinalityUpdate, .lightClientOptimisticUpdate,
    .executionPayloadEnvelopesByRange, .executionPayloadEnvelopesByRoot]

def protocols : List (Nat × Nat) :=
  methods.flatMap fun p => (p.versions .glamsterdam).map fun v => (method p,v)

theorem coverage (p : ReqRespProtocol) :
    p ∈ methods ↔ (p.versions .glamsterdam).isEmpty = false := by
  cases p <;> decide

def lookup (i : Nat) := protocols[i]?.getD (0,0)
def ref (m : Memory) (a : Args) := lookup (key m a)
def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  status = Status.OK ∧ HoldsU64 m' a.out (ref m a).1 ∧ HoldsU64 m' (a.out+8) (ref m a).2

def stackBytes : Isa → Nat
  | .x86_64 => 8
  | .arm64 | .riscv64 => 0

def spec : Spec Args where
  name := "lantern_node_protocol"
  entry := Entry
  readable := readable
  writable := writable
  state _ _ _ := False
  resourceFootprint _ _ _ := False
  result := result
  sufficient _ _ := True
  secret _ _ _ := False
  callees := []
  effects _ _ _ effs := effs = []
  stackBound isa _ _ := stackBytes isa

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro m a status m' _ _ hr
  change result m a status m' at hr
  rw [hr.1]
  decide

variable {m : Memory} {a : Args}

theorem readHeader {d j : Nat} (he : Entry m a) (hd : d+8 ≤ 8) (hj : j < 8) :
    readable m a (addr (a.view+d) + addr j) := RlpHeader.inside he.viewFits hd hj

set_option maxHeartbeats 1000000 in
theorem count : protocols.length = 22 := by decide

theorem absent {i : Nat} (hi : 22 ≤ i) : lookup i = (0,0) := by
  unfold lookup
  rw [List.getElem?_eq_none (by rw [count];exact hi)]
  rfl

abbrev ControlTrace (machine : Machine Args)
    (executed : machine.Env → machine.Final → List Address → Prop) : Prop :=
  ∀ (e₁ e₂ : machine.Env) (m₁ m₂ : Memory) (a : Args) (f₁ f₂ : machine.Final)
    (pcs₁ pcs₂ : List Address), Entry m₁ a → Entry m₂ a →
    machine.admissible e₁ m₁ a → machine.admissible e₂ m₂ a → machine.samePublic e₁ e₂ →
    (∀ p, readable m₁ a p → m₁ p = m₂ p) →
    executed e₁ f₁ pcs₁ → executed e₂ f₂ pcs₂ → pcs₁ = pcs₂

end Lantern.Reference.NodeProtocol
