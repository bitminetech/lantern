import EthLib.Consensus.ReqResp.Messages
import LanternReference.NodeRequestLimit
import LanternReference.SaturatingSub

namespace Lantern.Reference.NodeForkLimit

open Lantern.Models Lantern.Contract

inductive Kind where
  | blocks
  | blobs
  deriving DecidableEq

def viewBytes : Kind → Nat
  | .blocks => 16
  | .blobs => 32

structure Args where
  preset : Preset
  view : Nat
  out : Nat
  deriving DecidableEq, Repr

def argsList (a : Args) := [a.view, a.out]

structure Entry (k : Kind) (m : Memory) (a : Args) : Prop where
  viewAligned : a.view % 8 = 0
  viewFit : Fits a.view (viewBytes k)
  outAligned : a.out % 8 = 0
  outFits : Fits a.out 8
  outView : Apart a.out 8 a.view (viewBytes k)
  header : 88 ≤ u64At m a.view
  aligned : u64At m a.view % 8 = 0
  fork : u64At m (a.view + 8) < 8

def fork : Nat → Fork
  | 0 => .phase0
  | 1 => .altair
  | 2 => .bellatrix
  | 3 => .capella
  | 4 => .deneb
  | 5 => .electra
  | 6 => .fulu
  | _ => .gloas

theorem fork_number (f : Fork) : fork f.number = f := by cases f <;> rfl

abbrev readWord := SeenRootRoom.readWord
abbrev config := NodeRequestLimit.config

def blobConfig (p : Preset) (d e : UInt64) : EthLib.Consensus.Config :=
  { config p with MAX_BLOBS_PER_BLOCK := d, MAX_BLOBS_PER_BLOCK_ELECTRA := e }

/-- Preserve the exact product on custom configurations where UInt64 would wrap.
The stream capacity is below 2^61, so both saturation and the exact product cap it identically. -/
def protocol (k : Kind) (p : Preset) (f : Fork) (d e : UInt64) : Nat :=
  let ef := forkToEthLib f
  match k with
  | .blocks => ((config p).maxRequestBlocks ef).toNat
  | .blobs =>
    let cfg := blobConfig p d e
    let exact := cfg.MAX_REQUEST_BLOCKS_DENEB.toNat * (EthLib.Consensus.blobSidecarLimit cfg ef).toNat
    if exact < 2^64 then (EthLib.Consensus.computeMaxRequestBlobSidecars cfg ef).toNat else exact

theorem blocks_bound (p : Preset) (f : Fork) (d e : UInt64) :
    protocol .blocks p f d e = if f.number < 4 then 1024 else 128 := by
  cases p <;> cases f <;> rfl

theorem blobs_bound (p : Preset) (f : Fork) (d e : UInt64) :
    protocol .blobs p f d e = 128 * (if f.number < 5 then d.toNat else e.toNat) := by
  have limit : (blobConfig p d e).MAX_REQUEST_BLOCKS_DENEB.toNat = 128 := by cases p <;> rfl
  have per : (EthLib.Consensus.blobSidecarLimit (blobConfig p d e) (forkToEthLib f)).toNat =
      if f.number < 5 then d.toNat else e.toNat := by cases f <;> rfl
  simp only [protocol, EthLib.Consensus.computeMaxRequestBlobSidecars, UInt64.toNat_mul, limit, per]
  split <;> split <;> first | exact Nat.mod_eq_of_lt (by assumption) | rfl

def slots (stride : Nat) := (stride - 88) / 8

def reference (k : Kind) (p : Preset) (stride : UInt64) (f : Fork) (d e : UInt64) : Nat :=
  min (slots stride.toNat) (protocol k p f d e)

def ref (k : Kind) (m : Memory) (a : Args) : Nat :=
  reference k a.preset (readWord m a.view) (fork (u64At m (a.view + 8)))
    (match k with | .blocks => 0 | .blobs => readWord m (a.view + 16))
    (match k with | .blocks => 0 | .blobs => readWord m (a.view + 24))

def cutoff : Kind → Nat
  | .blocks => 4
  | .blobs => 5

def early (k : Kind) (m : Memory) (a : Args) : Nat :=
  match k with | .blocks => 1024 | .blobs => u64At m (a.view + 16)

def late (k : Kind) (m : Memory) (a : Args) : Nat :=
  match k with | .blocks => 128 | .blobs => u64At m (a.view + 24)

def scale : Kind → Nat
  | .blocks => 1
  | .blobs => 128

def selected (k : Kind) (m : Memory) (a : Args) : Nat :=
  if u64At m (a.view + 8) < cutoff k then early k m a else late k m a

def room (k : Kind) (m : Memory) (a : Args) :=
  min (slots (u64At m a.view)) (scale k * selected k m a)

theorem num {n : Nat} (h : n < 8) : (fork n).number = n := by
  have hn : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by omega
  rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

variable (k : Kind)

theorem ref_eq {m : Memory} {a : Args} (h : Entry k m a) : ref k m a = room k m a := by
  cases k <;> simp only [ref, reference, blocks_bound, blobs_bound, num h.fork, room,
    selected, early, late, cutoff, scale, Nat.one_mul, readWord, SeenRootRoom.readWord_nat] <;> rfl

theorem roomLimit (m : Memory) (a : Args) : room k m a < 2^64 := by
  have := SeenSize.u64At_lt m a.view
  unfold room slots
  omega

theorem room_maximal {m : Memory} {a : Args} (h : Entry k m a) (n : Nat) :
    n ≤ ref k m a ↔ n ≤ scale k * selected k m a ∧ 88 + 8 * n ≤ u64At m a.view := by
  rw [ref_eq k h, room, slots]
  have := h.header
  omega

def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  status = Status.OK ∧ HoldsU64 m' a.out (ref k m a)

theorem result_iff {m : Memory} {a : Args} {status : Nat} {m' : Memory} (h : Entry k m a) :
    result k m a status m' ↔ status = Status.OK ∧ HoldsU64 m' a.out (room k m a) := by
  rw [result, ref_eq k h]

def spec : Spec Args where
  name := match k with
    | .blocks => "lantern_node_max_blocks"
    | .blobs => "lantern_node_max_blobs"
  entry := Entry k
  readable := fun _ a x => Within a.view (viewBytes k) x
  writable := fun _ a x => Within a.out 8 x
  state := fun _ _ _ => False
  resourceFootprint := fun _ _ _ => False
  result := result k
  sufficient := fun _ _ => True
  secret := fun _ _ _ => False
  callees := []
  effects := fun _ _ _ es => es = []
  stackBound
    | .x86_64, _, _ => 8
    | _, _, _ => 0

theorem capacity : (spec k).CapacityRulesOutTooSmall := by
  intro m a status m' _ _ h
  have hz : status = Status.OK := h.1
  rw [hz]
  decide

abbrev ControlTrace (machine : Machine Args)
    (executed : machine.Env → machine.Final → List Address → Prop) : Prop :=
  ∀ (e₁ e₂ : machine.Env) (m₁ m₂ : Memory) (a : Args) (f₁ f₂ : machine.Final)
    (pcs₁ pcs₂ : List Address), Entry k m₁ a → Entry k m₂ a →
    machine.admissible e₁ m₁ a → machine.admissible e₂ m₂ a → machine.samePublic e₁ e₂ →
    (∀ p, (spec k).readable m₁ a p → ¬(spec k).secret m₁ a p → m₁ p = m₂ p) →
    executed e₁ f₁ pcs₁ → executed e₂ f₂ pcs₂ → pcs₁ = pcs₂

end Lantern.Reference.NodeForkLimit
