import LanternReference.GetCurrentEpoch
import LanternReference.GetMaxPayloadGasLimit
import LanternReference.AppFork

namespace Lantern.Reference.NodeProposerLookahead

open Lantern.Models Lantern.Contract
open EthLib.Consensus (BeaconState)
open Lantern.Reference.ComputeEpochAtSlot (toEthLibPreset)

inductive Variant where
  | earlier | mainnetF | mainnetG | minimalF | minimalG
  deriving DecidableEq, Repr

def variant (p : Preset) (f : Fork) : Variant :=
  match p, f with
  | .mainnet,.fulu => .mainnetF
  | .mainnet,.gloas => .mainnetG
  | .minimal,.fulu => .minimalF
  | .minimal,.gloas => .minimalG
  | _,_ => .earlier

def count : Variant → Nat
  | .earlier => 0
  | .mainnetF | .mainnetG => 64
  | .minimalF | .minimalG => 16

def size (p : Variant) := 8 * count p

def offset : Variant → Nat
  | .earlier => 0
  | .mainnetF => 0x29c2e8
  | .mainnetG => 0x29c2f8
  | .minimalF => 0x28e8
  | .minimalG => 0x28f8

structure Args where
  version : Variant
  state : Nat
  out : Nat
  stateBytes : Nat
  deriving DecidableEq, Repr

def argsList (a : Args) := [a.state,a.out]
def extent (a : Args) := size a.version

structure Entry (_m : Memory) (a : Args) : Prop where
  stateFit : Fits a.state a.stateBytes
  stateAligned : a.state % 8 = 0
  room : offset a.version + extent a ≤ a.stateBytes
  outFits : Fits a.out (extent a)
  outAligned : a.out % 8 = 0
  apart : Apart a.out (extent a) a.state a.stateBytes

def src (a : Args) := a.state + offset a.version

def ref (m : Memory) (a : Args) : Option (Vector UInt64 (count a.version)) :=
  if a.version = .earlier then none else
    some (Vector.ofFn fun i => UInt64.ofNat (u64At m (src a + 8*i.val)))

theorem available (p : Preset) (f : Fork) :
    variant p f ≠ .earlier ↔ EthLib.Base.Fork.fusaka ≤ forkToEthLib f := by
  cases p <;> cases f <;> decide

theorem corresponds (p : Preset) (f : Fork) (m : Memory) (a : Args)
    (version : a.version = variant p f) (s : BeaconState (toEthLibPreset p) (forkToEthLib f))
    (hf : EthLib.Base.Fork.fusaka ≤ forkToEthLib f)
    (inp : ∀ i : Fin (count a.version), ∀ j, i.val = j.val →
      UInt64.ofNat (u64At m (src a + 8*i.val)) = (s.proposerLookahead hf).get j) :
    (ref m a).map Vector.toList = some (s.proposerLookahead hf).toList := by
  have ok : a.version ≠ .earlier := version ▸ (available p f).mpr hf
  have eq : count a.version =
      ((toEthLibPreset p).MIN_SEED_LOOKAHEAD.toNat+1)*(toEthLibPreset p).SLOTS_PER_EPOCH.toNat := by
    rw [version]
    clear inp
    cases p <;> cases f <;> first | rfl | exact (False.elim (by revert hf;decide))
  rw [ref,ite_eq_right ok,Option.map_some]
  congr 1
  apply List.ext_getElem
  · simpa only [Vector.length_toList] using eq
  · intro i h h'
    simp only [Vector.getElem_toList,Vector.getElem_ofFn]
    exact inp ⟨i,by simpa using h⟩ ⟨i,by simpa using h'⟩ rfl

theorem unavailable (p : Preset) (f : Fork) (m : Memory) (a : Args)
    (version : a.version = variant p f) (hf : ¬EthLib.Base.Fork.fusaka ≤ forkToEthLib f) :
    ref m a = none := by
  have h : a.version = .earlier := by
    rw [version]
    exact Classical.byContradiction (fun hn => hf ((available p f).mp hn))
  exact ite_eq_left h

def Writable (a : Args) (q : Address) := Within a.out (extent a) q

def result (m : Memory) (a : Args) (status : Nat) (f : Memory) :=
  match ref m a with
  | none => status = 66 ∧ f = m
  | some v => status = Status.OK ∧ ∀ i : Fin (count a.version),
      HoldsU64 f (a.out+8*i.val) v[i.val].toNat

theorem onFailure {m f : Memory} {a : Args} {status : Nat}
    (h : result m a status f) (bad : status ≠ 0) : f = m := by
  unfold result at h
  split at h
  · exact h.2
  · exact (bad h.1).elim

def Post (m : Memory) (a : Args) (status : Nat) (f : Memory) :=
  result m a status f ∧ ∀ q, ¬Writable a q → f q = m q

theorem layout {m : Memory} {a : Args} (he : Entry m a) : offset a.version + extent a ≤ a.stateBytes :=
  he.room

structure Copied (m : Memory) (a : Args) (f : Memory) (n : Nat) : Prop where
  frame : ∀ q, ¬Writable a q → f q = m q
  bytes : ∀ i < n, f (addr (a.out+i)) = m (addr (src a+i))

theorem start (m : Memory) (a : Args) : Copied m a m 0 :=
  ⟨fun _ _ => rfl,fun _ h => (Nat.not_lt_zero _ h).elim⟩

theorem disjoint {m : Memory} {a : Args} (he : Entry m a) {q : Address}
    (hs : Within a.state a.stateBytes q) : ¬Writable a q := by
  have := he.apart
  unfold Apart at this
  unfold Within at hs
  unfold Writable Within
  omega

theorem sourceWithin {m : Memory} {a : Args} (he : Entry m a) {q : Address}
    (hs : Within (src a) (extent a) q) : Within a.state a.stateBytes q := by
  have := layout he
  unfold Within src at hs
  unfold Within
  omega

theorem equalWord {m f : Memory} {a : Args} {n i : Nat} (he : Entry m a)
    (h : Copied m a f n) (le : i+8 ≤ (extent a)) :
    u64At f (src a+i) = u64At m (src a+i) := by
  apply GetMaxPayloadGasLimit.u64At_congr
  intro j hj
  apply h.frame
  apply disjoint he
  apply sourceWithin he
  have := he.stateFit
  have := layout he
  simp only [Within,addr,BitVec.toNat_ofNat,src]
  unfold Fits at *
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem wordBounds {m : Memory} {a : Args} (he : Entry m a) {i : Nat} (le : i+8 ≤ (extent a))
    (al : i % 8 = 0) : Fits (src a+i) 8 ∧ (src a+i) % 8 = 0 ∧
      Fits (a.out+i) 8 ∧ (a.out+i) % 8 = 0 := by
  have := layout he
  have := he.stateFit
  have := he.stateAligned
  have := he.outFits
  have := he.outAligned
  have : offset a.version % 8 = 0 := by cases a.version <;> decide
  unfold Fits src at *
  omega

theorem allow {a : Args} {i : Nat} (le : i+8 ≤ (extent a)) (q) (h : Within (a.out+i) 8 q) :
    Writable a q := by unfold Within at h; unfold Writable Within; omega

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
    (h : Copied m a f n) (le : n+8 ≤ (extent a)) (w : Write f (a.out+n) (u64At m (src a+n)) g) :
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
    · have eq := readLE_inj m g (a.out+n) (src a+n) 8 w.holds.2 (i-n) (by omega)
      rwa [show a.out+n+(i-n) = a.out+i by omega,show src a+n+(i-n) = src a+i by omega] at eq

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


theorem after {m f : Memory} {a : Args} (ok : a.version ≠ .earlier)
    (h : Copied m a f (extent a)) : Post m a 0 f := by
  refine ⟨?_,h.frame⟩
  rw [result,ref,ite_eq_right ok]
  refine ⟨rfl,?_⟩
  intro i
  rw [Vector.getElem_ofFn, UInt64.toNat_ofNat_of_lt' (GetCurrentEpoch.u64At_lt _ _)]
  refine ⟨GetCurrentEpoch.u64At_lt _ _,?_⟩
  apply readLE_congr
  intro j hj
  simp only [Nat.add_assoc]
  exact h.bytes _ (by unfold extent size;omega)

theorem early {m : Memory} {a : Args} (no : a.version = .earlier) : Post m a 66 m := by
  refine ⟨?_,fun _ _ => rfl⟩
  rw [result,ref,ite_eq_left no]
  exact ⟨rfl,rfl⟩

def spec : Spec Args where
  name := "lantern_node_proposer_lookahead"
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

end Lantern.Reference.NodeProposerLookahead
