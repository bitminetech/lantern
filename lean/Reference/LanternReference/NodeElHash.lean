import EthLib.Consensus.ForkChoice.FastConfirmation
import LanternReference.NodePayloadParent

namespace Lantern.Reference.NodeElHash

open Lantern.Models Lantern.Contract
open EthLib.Consensus (BeaconBlock Store)
open EthLib.Base (Hash32)

structure Args where
  preset : Preset
  node : Nat
  query : Nat
  out : Nat
  fork : Nat
  full : Nat
  deriving DecidableEq, Repr

def argsList (a : Args) := [a.node,a.query,a.out]

def extent (_a : Args) := 32
def parent (a : Args) := a.fork = 7 ∧ a.full = 0
instance (a : Args) : Decidable (parent a) := by unfold parent; infer_instance

def src (a : Args) := a.node + (if parent a then 224 else 176)
abbrev field (i : Nat) := i

structure Entry (m : Memory) (a : Args) : Prop where
  nodeFit : Fits a.node 256
  nodeAligned : a.node % 8 = 0
  queryFit : Fits a.query 16
  queryAligned : a.query % 8 = 0
  outFits : Fits a.out 32
  outAligned : a.out % 8 = 0
  apart : Apart a.out 32 a.node 256
  queryApart : Apart a.out 32 a.query 16
  forkEq : u64At m a.query = a.fork
  fullEq : u64At m (a.query+8) = a.full

def hashAt (m : Memory) (base : Nat) : Hash32 := Vector.ofFn fun i => byteAt m (base+i.val)

/-- The cached bid and payload views share the same block-hash slot. -/
def ref (m : Memory) (a : Args) : Hash32 :=
  if AppFork.number .glamsterdam = some (u64At m a.query) ∧ u64At m (a.query+8) = 0 then
    hashAt m (a.node+224)
  else hashAt m (a.node+176)

theorem selected {m : Memory} {a : Args} (he : Entry m a) : ref m a = hashAt m (src a) := by
  simp only [ref,he.forkEq,he.fullEq,AppFork.number,Option.some.injEq,src,parent,eq_comm (a := 7)]
  split <;> rfl

/-- The cached selection for a safe or finalized root agrees with the pinned
    fork-choice store whenever its two hash fields have the documented meaning. -/
theorem executionBlockHashAt {p : EthLib.Consensus.Preset} {f : EthLib.Base.Fork}
    (store : Store p f) (block : BeaconBlock p f) (root : EthLib.Consensus.Root)
    (bellatrix : .bellatrix ≤ f) (known : store.block root = .ok block)
    (m : Memory) (a : Args) (he : Entry m a) (safe : a.full = 0)
    (era : a.fork = 7 ↔ .glamsterdam ≤ f)
    (payload : ∀ h : f < .glamsterdam, hashAt m (a.node+176) =
      (block.body.executionPayload ⟨bellatrix,h⟩).blockHash)
    (bid : ∀ h : .glamsterdam ≤ f, hashAt m (a.node+224) =
      (block.body.signedExecutionPayloadBid h).message.parentBlockHash) :
    store.executionBlockHashAt root bellatrix = .ok (ref m a) := by
  rw [selected he]
  by_cases h : .glamsterdam ≤ f
  · simp [Store.executionBlockHashAt,known,h,src,parent,era.mpr h,safe,bid h];rfl
  · simp [Store.executionBlockHashAt,known,h,src,parent,mt era.mp h,payload (Nat.lt_of_not_le h)];rfl

theorem fullPayload {p : EthLib.Consensus.Preset} {f : EthLib.Base.Fork}
    (block : BeaconBlock p f) (h : .glamsterdam ≤ f)
    (m : Memory) (a : Args) (he : Entry m a) (full : a.full = 1)
    (bid : hashAt m (a.node+176) = (block.body.signedExecutionPayloadBid h).message.blockHash) :
    ref m a = (block.body.signedExecutionPayloadBid h).message.blockHash := by
  rw [selected he]
  simpa [src,parent,full] using bid

theorem choose {m : Memory} {a : Args} (he : Entry m a) :
    ((addr a.fork - 7#64) ||| addr a.full) = 0#64 ↔ parent a := by
  have x := GetMaxPayloadGasLimit.u64At_lt m a.query
  have y := GetMaxPayloadGasLimit.u64At_lt m (a.query+8)
  rw [he.forkEq] at x
  rw [he.fullEq] at y
  rw [BitVec.or_eq_zero_iff]
  rw [show addr a.fork - 7#64 = 0#64 ↔ addr a.fork = 7#64 by bv_omega,
    ← BitVec.toNat_inj,← BitVec.toNat_inj (x := addr a.full),
    BitVec.toNat_ofNat,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt x,Nat.mod_eq_of_lt y]
  rfl

def Writable (a : Args) (q : Address) := Within a.out (extent a) q
def Readable (a : Args) (q : Address) := Within a.node 256 q ∨ Within a.query 16 q

def result (m : Memory) (a : Args) (status : Nat) (f : Memory) :=
  status = Status.OK ∧ ∀ j : Fin 32, byteAt f (a.out+j.val) = (ref m a)[j.val]

def Post (m : Memory) (a : Args) (status : Nat) (f : Memory) :=
  result m a status f ∧ ∀ q, ¬Writable a q → f q = m q

structure Copied (m : Memory) (a : Args) (f : Memory) (n : Nat) : Prop where
  frame : ∀ q, ¬Writable a q → f q = m q
  bytes : ∀ i < n, f (addr (a.out+i)) = m (addr (src a+field i))

theorem start (m : Memory) (a : Args) : Copied m a m 0 :=
  ⟨fun _ _ => rfl,fun _ h => (Nat.not_lt_zero _ h).elim⟩

theorem disjoint {m : Memory} {a : Args} (he : Entry m a) {q : Address}
    (hs : Within a.node 256 q) : ¬Writable a q := by
  have := he.apart
  unfold Apart at this
  unfold Within at hs
  unfold Writable extent Within
  omega



theorem sourceWithin {a : Args} {q : Address} (h : Within (src a) 32 q) : Within a.node 256 q := by
  unfold Within src at *
  split at h <;> omega

theorem srcFit {m : Memory} {a : Args} (he : Entry m a) : Fits (src a) 32 := by
  have := he.nodeFit
  unfold Fits src at *
  split <;> omega

theorem equalWord {m f : Memory} {a : Args} {n i : Nat} (he : Entry m a)
    (h : Copied m a f n) (le : i+8 ≤ 32) :
    u64At f (src a+field i) = u64At m (src a+field i) := by
  apply GetMaxPayloadGasLimit.u64At_congr
  intro j hj
  apply h.frame
  apply disjoint he
  apply sourceWithin
  have := srcFit he
  simp only [Within,addr,BitVec.toNat_ofNat,field]
  unfold Fits at *
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem wordBounds {m : Memory} {a : Args} (he : Entry m a) {i : Nat} (le : i+8 ≤ 32)
    (al : i % 8 = 0) : Fits (src a+field i) 8 ∧ (src a+field i) % 8 = 0 ∧
      Fits (a.out+i) 8 ∧ (a.out+i) % 8 = 0 := by
  have := he.nodeFit
  have := he.nodeAligned
  have := he.outFits
  have := he.outAligned
  unfold Fits src field at *
  split <;> omega

theorem allow {a : Args} {i : Nat} (le : i+8 ≤ 32) (q) (h : Within (a.out+i) 8 q) :
    Writable a q := by unfold Within at h; unfold Writable extent Within; omega

structure Write (m : Memory) (p v : Nat) (f : Memory) : Prop where
  holds : HoldsU64 f p v
  frame : ∀ q, ¬Within p 8 q → f q = m q

private theorem readLE_inj (m m' : Memory) (a b : Nat) :
    ∀ w, readLE m' a w = readLE m b w → ∀ i < w, m' (addr (a + i)) = m (addr (b + i))
  | 0, _, _, hi => by omega
  | w + 1, heq, i, hi => by
    have ih := readLE_inj m m' (a + 1) (b + 1) w
    have hb1 : (byteAt m' a).toNat < 256 := (byteAt m' a).toBitVec.isLt
    have hb2 : (byteAt m b).toNat < 256 := (byteAt m b).toBitVec.isLt
    simp only [readLE] at heq
    have hhead : (byteAt m' a).toNat = (byteAt m b).toNat := by omega
    have htail : readLE m' (a + 1) w = readLE m (b + 1) w := by omega
    cases i with
    | zero =>
      simp only [Nat.add_zero]
      exact congrArg UInt8.toBitVec (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hhead))
    | succ j =>
      have hj := ih htail j (by omega)
      rwa [show a + (j + 1) = (a + 1) + j by omega, show b + (j + 1) = (b + 1) + j by omega]


theorem extend {m f g : Memory} {a : Args} (he : Entry m a) {n : Nat}
    (h : Copied m a f n) (al : n%8 = 0) (le : n+8 ≤ 32) (w : Write f (a.out+n) (u64At m (src a+field n)) g) :
    Copied m a g (n+8) := by
  constructor
  · intro q hq
    exact (w.frame q (fun hw => hq (allow le q hw))).trans (h.frame q hq)
  · intro i hi
    by_cases hlt : i < n
    · have hf := he.outFits
      unfold Fits at hf
      refine (w.frame _ ?_).trans (h.bytes i hlt)
      simp only [Within,addr,BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    · have eq := readLE_inj m g (a.out+n) (src a+field n) 8 w.holds.2 (i-n) (by omega)
      rwa [show a.out+n+(i-n) = a.out+i by omega,show src a+field n+(i-n) = src a+field i by unfold field;omega] at eq


theorem after {m f : Memory} {a : Args} (he : Entry m a)
    (h : Copied m a f 32) : Post m a 0 f := by
  refine ⟨⟨rfl,?_⟩,h.frame⟩
  intro j
  rw [selected he, hashAt, Vector.getElem_ofFn]
  exact UInt8.eq_of_toBitVec_eq (h.bytes j j.isLt)

def spec : Spec Args where
  name := "lantern_node_el_hash"
  entry := Entry
  readable := fun _ => Readable
  writable := fun _ => Writable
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
  change result m a status m' at h
  unfold result at h
  rw [h.1]; decide

abbrev ControlTrace (machine : Machine Args)
    (executed : machine.Env → machine.Final → List Address → Prop) : Prop :=
  ∀ (e₁ e₂ : machine.Env) (m₁ m₂ : Memory) (a : Args) (f₁ f₂ : machine.Final)
    (pcs₁ pcs₂ : List Address), Entry m₁ a → Entry m₂ a →
    machine.admissible e₁ m₁ a → machine.admissible e₂ m₂ a → machine.samePublic e₁ e₂ →
    (∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) →
    executed e₁ f₁ pcs₁ → executed e₂ f₂ pcs₂ → pcs₁ = pcs₂

end Lantern.Reference.NodeElHash
