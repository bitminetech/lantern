import LanternReference.GetCurrentEpoch
import LanternReference.UpdateCheckpoints
import LanternReference.GetMaxPayloadGasLimit

namespace Lantern.Reference.NodeStateCheckpoints

open Lantern.Models Lantern.Contract
open Lantern.Reference.UpdateCheckpoints (checkpointAt HoldsCheckpoint holdsCheckpoint_checkpointAt_iff)
open EthLib.Consensus (Checkpoint BeaconState)
open Lantern.Reference.ComputeEpochAtSlot (toEthLibPreset)

structure Args where
  preset : Preset
  state : Nat
  out : Nat
  stateBytes : Nat
  deriving DecidableEq, Repr

def argsList (a : Args) := [a.state,a.out]

structure Entry (_m : Memory) (a : Args) : Prop where
  stateFit : Fits a.state a.stateBytes
  stateAligned : a.state % 8 = 0
  room : GetCurrentEpoch.beaconStateMinBytes a.preset ≤ a.stateBytes
  outFits : Fits a.out 120
  outAligned : a.out % 8 = 0
  apart : Apart a.out 120 a.state a.stateBytes

def offset : Preset → Nat
  | .mainnet => 0x290170
  | .minimal => 0x1b70

def src (a : Args) := a.state + offset a.preset

def ref (m : Memory) (a : Args) : Checkpoint × Checkpoint × Checkpoint :=
  (checkpointAt m (src a), checkpointAt m (src a+40), checkpointAt m (src a+80))

def finality {p f} (s : BeaconState p f) :=
  (s.previousJustifiedCheckpoint,s.currentJustifiedCheckpoint,s.finalizedCheckpoint)

theorem corresponds {f} (m : Memory) (a : Args) (s : BeaconState (toEthLibPreset a.preset) f)
    (prev : checkpointAt m (src a) = s.previousJustifiedCheckpoint)
    (curr : checkpointAt m (src a+40) = s.currentJustifiedCheckpoint)
    (fin : checkpointAt m (src a+80) = s.finalizedCheckpoint) :
    ref m a = finality s := by rw [ref,prev,curr,fin];rfl

def Writable (a : Args) (q : Address) := Within a.out 120 q

def result (m : Memory) (a : Args) (status : Nat) (f : Memory) :=
  status = Status.OK ∧ HoldsCheckpoint f a.out (ref m a).1 ∧
    HoldsCheckpoint f (a.out+40) (ref m a).2.1 ∧ HoldsCheckpoint f (a.out+80) (ref m a).2.2

def Post (m : Memory) (a : Args) (status : Nat) (f : Memory) :=
  result m a status f ∧ ∀ q, ¬Writable a q → f q = m q

theorem layout {m : Memory} {a : Args} (he : Entry m a) : offset a.preset + 120 ≤ a.stateBytes := by
  have eq : offset a.preset + 120 = GetCurrentEpoch.beaconStateMinBytes a.preset := by cases a.preset <;> decide
  exact eq ▸ he.room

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
    (hs : Within (src a) 120 q) : Within a.state a.stateBytes q := by
  have := layout he
  unfold Within src at hs
  unfold Within
  omega

theorem equalWord {m f : Memory} {a : Args} {n i : Nat} (he : Entry m a)
    (h : Copied m a f n) (le : i+8 ≤ 120) :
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

theorem wordBounds {m : Memory} {a : Args} (he : Entry m a) {i : Nat} (le : i+8 ≤ 120)
    (al : i % 8 = 0) : Fits (src a+i) 8 ∧ (src a+i) % 8 = 0 ∧
      Fits (a.out+i) 8 ∧ (a.out+i) % 8 = 0 := by
  have := layout he
  have := he.stateFit
  have := he.stateAligned
  have := he.outFits
  have := he.outAligned
  have : offset a.preset % 8 = 0 := by cases a.preset <;> decide
  unfold Fits src at *
  omega

theorem allow {a : Args} {i : Nat} (le : i+8 ≤ 120) (q) (h : Within (a.out+i) 8 q) :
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
    (h : Copied m a f n) (le : n+8 ≤ 120) (w : Write f (a.out+n) (u64At m (src a+n)) g) :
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

theorem after {m f : Memory} {a : Args} (h : Copied m a f 120) : Post m a 0 f := by
  refine ⟨⟨rfl,?_,?_,?_⟩,h.frame⟩
  all_goals
    apply (holdsCheckpoint_checkpointAt_iff ..).mpr
    intro i hi
    change i < 40 at hi
    try simp only [Nat.add_assoc]
    exact h.bytes _ (by omega)

def spec : Spec Args where
  name := "lantern_node_state_checkpoints"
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
  have hz : status = Status.OK := h.1
  rw [hz]
  decide

abbrev ControlTrace (machine : Machine Args)
    (executed : machine.Env → machine.Final → List Address → Prop) : Prop :=
  ∀ (e₁ e₂ : machine.Env) (m₁ m₂ : Memory) (a : Args) (f₁ f₂ : machine.Final)
    (pcs₁ pcs₂ : List Address), Entry m₁ a → Entry m₂ a →
    machine.admissible e₁ m₁ a → machine.admissible e₂ m₂ a → machine.samePublic e₁ e₂ →
    (∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) →
    executed e₁ f₁ pcs₁ → executed e₂ f₂ pcs₂ → pcs₁ = pcs₂

end Lantern.Reference.NodeStateCheckpoints
