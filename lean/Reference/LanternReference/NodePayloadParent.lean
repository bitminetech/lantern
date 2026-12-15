import LanternReference.GetCurrentEpoch
import LanternReference.GetMaxPayloadGasLimit
import LanternReference.AppFork

namespace Lantern.Reference.NodePayloadParent

open Lantern.Models Lantern.Contract
open EthLib.Consensus (BeaconState)
open Lantern.Reference.ComputeEpochAtSlot (toEthLibPreset)

inductive Variant where
  | absent | mainnet | minimal
  deriving DecidableEq, Repr

def variant (p : Preset) (f : Fork) : Variant :=
  match f with
  | .phase0 | .altair | .gloas => .absent
  | _ => match p with
    | .mainnet => .mainnet
    | .minimal => .minimal

def offset : Variant → Nat
  | .absent => 0
  | .mainnet => 0x29c258
  | .minimal => 0x2858

structure Args where
  version : Variant
  state : Nat
  out : Nat
  stateBytes : Nat
  relative : Nat
  deriving DecidableEq, Repr

def argsList (a : Args) := [a.state,a.out]

def extent (_a : Args) := 40
def src (a : Args) := a.state + a.relative
def slot (a : Args) := a.state + offset a.version
def field (i : Nat) := if i < 8 then 0x1a0+i else 0x1e8+i

structure Entry (m : Memory) (a : Args) : Prop where
  stateFit : Fits a.state a.stateBytes
  stateAligned : a.state % 8 = 0
  outFits : Fits a.out 40
  outAligned : a.out % 8 = 0
  apart : Apart a.out 40 a.state a.stateBytes
  room : a.version ≠ .absent → offset a.version + 16 ≤ a.relative ∧ a.relative + 0x210 ≤ a.stateBytes
  pointer : a.version ≠ .absent → u64At m (slot a) = a.relative
  aligned : a.version ≠ .absent → a.relative % 8 = 0

def ref (m : Memory) (a : Args) : Option (UInt64 × EthLib.Base.Hash32) :=
  if a.version = .absent then none else
    let b := a.state + u64At m (slot a)
    some (UInt64.ofNat (u64At m (b+0x1a0)), Vector.ofFn fun i => byteAt m (b+0x1f0+i.val))

def present (f : Fork) := EthLib.Base.Fork.bellatrix ≤ forkToEthLib f ∧
  forkToEthLib f < EthLib.Base.Fork.glamsterdam

theorem available (p : Preset) (f : Fork) : variant p f ≠ .absent ↔ present f := by
  unfold present
  cases p <;> cases f <;> decide

theorem corresponds (p : Preset) (f : Fork) (m : Memory) (a : Args) (he : Entry m a)
    (version : a.version = variant p f) (s : BeaconState (toEthLibPreset p) (forkToEthLib f))
    (hf : present f)
    (number : UInt64.ofNat (u64At m (src a+0x1a0)) = (s.latestExecutionPayloadHeader hf).blockNumber)
    (hash : (Vector.ofFn fun i : Fin 32 => byteAt m (src a+0x1f0+i.val)) =
      (s.latestExecutionPayloadHeader hf).blockHash) :
    ref m a = some ((s.latestExecutionPayloadHeader hf).blockNumber,
      (s.latestExecutionPayloadHeader hf).blockHash) := by
  have ok : a.version ≠ .absent := version ▸ (available p f).mpr hf
  rw [ref,ite_eq_right ok,he.pointer ok,← number,← hash]
  rfl

theorem unavailable (p : Preset) (f : Fork) (m : Memory) (a : Args)
    (version : a.version = variant p f) (hf : ¬present f) :
    ref m a = none := by
  have h : a.version = .absent := by
    rw [version]
    exact Classical.byContradiction (fun hn => hf ((available p f).mp hn))
  exact ite_eq_left h

def Writable (a : Args) (q : Address) := Within a.out (extent a) q


def result (m : Memory) (a : Args) (status : Nat) (f : Memory) :=
  match ref m a with
  | none => status = 57 ∧ f = m
  | some (n,hash) => status = Status.OK ∧ HoldsU64 f a.out n.toNat ∧
      ∀ j : Fin 32, byteAt f (a.out+8+j.val) = hash[j.val]

theorem onFailure {m f : Memory} {a : Args} {status : Nat}
    (h : result m a status f) (bad : status ≠ 0) : f = m := by
  unfold result at h
  split at h
  · exact h.2
  · exact (bad h.1).elim

def Post (m : Memory) (a : Args) (status : Nat) (f : Memory) :=
  result m a status f ∧ ∀ q, ¬Writable a q → f q = m q

structure Copied (m : Memory) (a : Args) (f : Memory) (n : Nat) : Prop where
  frame : ∀ q, ¬Writable a q → f q = m q
  bytes : ∀ i < n, f (addr (a.out+i)) = m (addr (src a+field i))

theorem start (m : Memory) (a : Args) : Copied m a m 0 :=
  ⟨fun _ _ => rfl,fun _ h => (Nat.not_lt_zero _ h).elim⟩

theorem disjoint {m : Memory} {a : Args} (he : Entry m a) {q : Address}
    (hs : Within a.state a.stateBytes q) : ¬Writable a q := by
  have := he.apart
  unfold Apart at this
  unfold Within at hs
  unfold Writable extent Within
  omega


theorem sourceWithin {m : Memory} {a : Args} (he : Entry m a) (ok : a.version ≠ .absent)
    {q : Address} (h : Within (src a) 0x210 q) : Within a.state a.stateBytes q := by
  have := he.room ok
  unfold Within src at *
  omega

theorem slotRoom {m : Memory} {a : Args} (he : Entry m a) (ok : a.version ≠ .absent) :
    offset a.version + 8 ≤ a.stateBytes := by have := he.room ok;omega

theorem srcFit {m : Memory} {a : Args} (he : Entry m a) (ok : a.version ≠ .absent) :
    Fits (src a) 0x210 := by
  have := he.room ok
  have := he.stateFit
  unfold Fits src at *
  omega

theorem limit {i : Nat} (le : i+8 ≤ 40) : field i + 8 ≤ 0x210 := by unfold field;split <;> omega

theorem equalWord {m f : Memory} {a : Args} {n i : Nat} (he : Entry m a) (ok : a.version ≠ .absent)
    (h : Copied m a f n) (le : i+8 ≤ 40) :
    u64At f (src a+field i) = u64At m (src a+field i) := by
  apply GetMaxPayloadGasLimit.u64At_congr
  intro j hj
  apply h.frame
  apply disjoint he
  apply sourceWithin he ok
  have := he.stateFit
  have := he.room ok
  have := limit le
  simp only [Within,addr,BitVec.toNat_ofNat,src]
  unfold Fits at *
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem wordBounds {m : Memory} {a : Args} (he : Entry m a) (ok : a.version ≠ .absent) {i : Nat} (le : i+8 ≤ 40)
    (al : i % 8 = 0) : Fits (src a+field i) 8 ∧ (src a+field i) % 8 = 0 ∧
      Fits (a.out+i) 8 ∧ (a.out+i) % 8 = 0 := by
  have := he.room ok
  have := limit le
  have := he.stateFit
  have := he.stateAligned
  have := he.outFits
  have := he.outAligned
  have := he.aligned ok
  have : field i % 8 = 0 := by unfold field;split <;> omega
  unfold Fits src at *
  omega

theorem allow {a : Args} {i : Nat} (le : i+8 ≤ 40) (q) (h : Within (a.out+i) 8 q) :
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
    (h : Copied m a f n) (al : n%8 = 0) (le : n+8 ≤ 40) (w : Write f (a.out+n) (u64At m (src a+field n)) g) :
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
      rwa [show a.out+n+(i-n) = a.out+i by omega,show src a+field n+(i-n) = src a+field i by unfold field;split <;> split <;> omega] at eq

private theorem readLE_congr (m m' : Memory) (a b : Nat) :
    ∀ w, (∀ i < w, m' (addr (a + i)) = m (addr (b + i))) → readLE m' a w = readLE m b w
  | 0, _ => rfl
  | w + 1, h => by
    have h0 : m' (addr a) = m (addr b) := by simpa using h 0 (by omega)
    have hb : byteAt m' a = byteAt m b := UInt8.eq_of_toBitVec_eq h0
    have htail : readLE m' (a + 1) w = readLE m (b + 1) w :=
      readLE_congr m m' (a + 1) (b + 1) w fun i hi => by
        have hi' := h (i + 1) (by omega)
        rwa [show a + (i + 1) = (a + 1) + i by omega,
             show b + (i + 1) = (b + 1) + i by omega] at hi'
    simp [readLE, hb, htail]



theorem after {m f : Memory} {a : Args} (he : Entry m a) (ok : a.version ≠ .absent)
    (h : Copied m a f 40) : Post m a 0 f := by
  refine ⟨?_,h.frame⟩
  rw [result,ref,ite_eq_right ok,he.pointer ok]
  refine ⟨rfl,?_,?_⟩
  · rw [UInt64.toNat_ofNat_of_lt' (GetCurrentEpoch.u64At_lt _ _)]
    refine ⟨GetCurrentEpoch.u64At_lt _ _,?_⟩
    apply readLE_congr
    intro j hj
    simpa only [field,ite_eq_left hj,src,Nat.add_assoc] using h.bytes j (by omega)
  · intro j
    rw [Vector.getElem_ofFn]
    apply UInt8.eq_of_toBitVec_eq
    have hh := h.bytes (8+j.val) (by omega)
    rw [field,ite_eq_right (by omega : ¬8+j.val < 8),← Nat.add_assoc 488 8,show 488+8=496 by decide] at hh
    simpa only [Nat.add_assoc,src,byteAt] using hh

theorem early {m : Memory} {a : Args} (no : a.version = .absent) : Post m a 57 m := by
  refine ⟨?_,fun _ _ => rfl⟩
  rw [result,ref,ite_eq_left no]
  exact ⟨rfl,rfl⟩

def spec : Spec Args where
  name := "lantern_node_payload_parent"
  entry := Entry
  readable := fun _ a q => Within a.state a.stateBytes q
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
  split at h <;> rw [h.1] <;> decide

abbrev ControlTrace (machine : Machine Args)
    (executed : machine.Env → machine.Final → List Address → Prop) : Prop :=
  ∀ (e₁ e₂ : machine.Env) (m₁ m₂ : Memory) (a : Args) (f₁ f₂ : machine.Final)
    (pcs₁ pcs₂ : List Address), Entry m₁ a → Entry m₂ a →
    machine.admissible e₁ m₁ a → machine.admissible e₂ m₂ a → machine.samePublic e₁ e₂ →
    (∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) →
    executed e₁ f₁ pcs₁ → executed e₂ f₂ pcs₂ → pcs₁ = pcs₂

end Lantern.Reference.NodePayloadParent
