import EthLib.Consensus.Transition.EpochUpdates
import LanternReference.GetCurrentEpoch
import LanternReference.GetMaxPayloadGasLimit

namespace Lantern.Reference.EpochReset

open Lantern.Models Lantern.Contract
open ComputeEpochAtSlot (toEthLibPreset log2SlotsPerEpoch)
open EthLib.Consensus (getCurrentEpoch processEth1DataReset processSlashingsReset BeaconState)
open EthLib.Base.Uint64 (addChecked)

inductive Kind where
  | votes | slashings
  deriving DecidableEq, Repr

structure Args where
  preset : Preset
  state : Nat
  config : Nat
  scratch : Nat
  out : Nat
  stateBytes : Nat
  configBytes : Nat
  scratchBytes : Nat
  deriving DecidableEq, Repr

def argsList (a : Args) := [a.state,a.config,a.scratch,a.out]

structure Entry (_m : Memory) (a : Args) : Prop where
  stateFit : Fits a.state a.stateBytes
  stateAligned : a.state % 8 = 0
  room : GetCurrentEpoch.beaconStateMinBytes a.preset ≤ a.stateBytes
  outFits : Fits a.out 8
  outAligned : a.out % 8 = 0
  apart : Apart a.out 8 a.state a.stateBytes
  configFit : Fits a.config a.configBytes
  configAligned : a.config % 8 = 0
  scratchFit : Fits a.scratch a.scratchBytes
  scratchAligned : a.scratch % 8 = 0
  apartConfig : Apart a.out 8 a.config a.configBytes
  apartScratch : Apart a.out 8 a.scratch a.scratchBytes
  stateConfig : Apart a.state a.stateBytes a.config a.configBytes
  stateScratch : Apart a.state a.stateBytes a.scratch a.scratchBytes
  scratchConfig : Apart a.scratch a.scratchBytes a.config a.configBytes

def slot (m : Memory) (a : Args) := u64At m (a.state+48)
def epoch (m : Memory) (a : Args) :=
  EthLib.Consensus.computeEpochAtSlot (toEthLibPreset a.preset) (UInt64.ofNat (slot m a))
def period (k : Kind) (p : Preset) : UInt64 :=
  match k with
  | .votes => (toEthLibPreset p).EPOCHS_PER_ETH1_VOTING_PERIOD
  | .slashings => (toEthLibPreset p).EPOCHS_PER_SLASHINGS_VECTOR

def ref (k : Kind) (m : Memory) (a : Args) :=
  ((epoch m a + 1) % period k a.preset).toNat

theorem arithmetic (m : Memory) (a : Args) :
    (epoch m a).toNat = slot m a >>> log2SlotsPerEpoch a.preset :=
  ComputeEpochAtSlot.ref_eq_shift _ _ (GetCurrentEpoch.u64At_lt m _)

theorem safeAdd (m : Memory) (a : Args) : (epoch m a).toNat + 1 < 2^64 := by
  rw [arithmetic,Nat.shiftRight_eq_div_pow]
  have h : slot m a < 2^64 := GetCurrentEpoch.u64At_lt m _
  cases a.preset <;> simp only [log2SlotsPerEpoch] <;> omega

theorem ref_eq (k : Kind) (m : Memory) (a : Args) :
    ref k m a = ((slot m a >>> log2SlotsPerEpoch a.preset)+1) % (period k a.preset).toNat := by
  rw [ref, UInt64.toNat_mod, UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl,
    Nat.mod_eq_of_lt (safeAdd m a),arithmetic]

private theorem checked {f} (m : Memory) (a : Args) (s : BeaconState (toEthLibPreset a.preset) f)
    (h : s.slot = UInt64.ofNat (slot m a)) :
    addChecked (getCurrentEpoch s) 1 = .ok (epoch m a + 1) := by
  have eq : getCurrentEpoch s = epoch m a := by rw [getCurrentEpoch,h]; rfl
  rw [eq,addChecked,show (1 : UInt64).toNat = 1 from rfl,ite_eq_left (safeAdd m a)]

theorem votesCorrespond {f} (before : f < EthLib.Base.Fork.hegota)
    (m : Memory) (a : Args) (s : BeaconState (toEthLibPreset a.preset) f)
    (h : s.slot = UInt64.ofNat (slot m a)) :
    processEth1DataReset before s = .ok (if ref .votes m a = 0 then
      {s with eth1DataVotes := fun _ => ⟨#[], by simp⟩} else s) := by
  rw [processEth1DataReset, checked m a s h]
  have test : ref .votes m a = 0 ↔ (epoch m a + 1) % period .votes a.preset = 0 :=
    by unfold ref; exact @UInt64.toNat_inj _ 0
  simp only [test]
  change (if (epoch m a + 1) % period .votes a.preset = 0 then
    Except.ok {s with eth1DataVotes := fun _ => ⟨#[], by simp⟩} else Except.ok s) = _
  split <;> rfl

theorem validIndex (k : Kind) (m : Memory) (a : Args) :
    ref k m a < (period k a.preset).toNat := by
  rw [ref_eq]
  exact Nat.mod_lt _ (by cases k <;> cases a.preset <;> decide)

theorem slashingsCorrespond {f} (m : Memory) (a : Args) (s : BeaconState (toEthLibPreset a.preset) f)
    (h : s.slot = UInt64.ofNat (slot m a)) :
    processSlashingsReset s = .ok
      {s with slashings := s.slashings.set (ref .slashings m a) 0 (validIndex .slashings m a)} := by
  have nz : (toEthLibPreset a.preset).EPOCHS_PER_SLASHINGS_VECTOR ≠ 0 := by
    cases a.preset <;> decide
  rw [processSlashingsReset, checked m a s h]
  simp only [EthLib.Consensus.writeCircularRooted, dite_eq_right nz]
  rfl

def offset (k : Kind) (p : Preset) : Nat :=
  match k,p with
  | .votes,.mainnet => 0x80118
  | .votes,.minimal => 0x1118
  | .slashings,.mainnet => 0x280148
  | .slashings,.minimal => 0x1948

def delta (k : Kind) (m : Memory) (a : Args) : Nat :=
  offset k a.preset + (if k = .votes then 0 else 8*ref k m a)

def destination (k : Kind) (m : Memory) (a : Args) := a.state + delta k m a

def reset (k : Kind) (m : Memory) (a : Args) : Prop := k = .slashings ∨ ref k m a = 0
instance (k : Kind) (m : Memory) (a : Args) : Decidable (reset k m a) := by
  unfold reset
  infer_instance

theorem layout {m : Memory} {a : Args} (he : Entry m a) (k : Kind) :
    48+8 ≤ a.stateBytes ∧ delta k m a + 8 ≤ a.stateBytes ∧ delta k m a % 8 = 0 := by
  have bound := validIndex k m a
  have room := he.room
  cases k <;> cases hp : a.preset <;> rw [hp] at bound room
  · change 0x2901e8 ≤ a.stateBytes at room
    simp only [delta,hp,offset,ite_true,Nat.add_zero]
    exact ⟨by omega,by omega,trivial⟩
  · change 0x1be8 ≤ a.stateBytes at room
    simp only [delta,hp,offset,ite_true,Nat.add_zero]
    exact ⟨by omega,by omega,trivial⟩
  · change 0x2901e8 ≤ a.stateBytes at room
    change _ < 8192 at bound
    simp only [delta,hp,offset,reduceCtorEq,ite_false]
    omega
  · change 0x1be8 ≤ a.stateBytes at room
    change _ < 64 at bound
    simp only [delta,hp,offset,reduceCtorEq,ite_false]
    omega

def Writable (k : Kind) (m : Memory) (a : Args) (q : Address) : Prop :=
  Within a.out 8 q ∨ (reset k m a ∧ Within (destination k m a) 8 q)

def result (k : Kind) (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  status = Status.OK ∧ HoldsU64 m' a.out 0 ∧
  (reset k m a → HoldsU64 m' (destination k m a) 0)

def spec (k : Kind) : Spec Args where
  name := if k = .votes then "lantern_process_eth1_data_reset" else "lantern_process_slashings_reset"
  entry := Entry
  readable := fun _ a q => Within a.state a.stateBytes q
  writable := Writable k
  state := fun _ a q => Within a.state a.stateBytes q
  resourceFootprint := fun _ _ _ => False
  result := result k
  sufficient := fun _ _ => True
  secret := fun _ _ _ => False
  callees := []
  effects := fun _ _ _ es => es = []
  stackBound
    | .x86_64, _, _ => 8
    | _, _, _ => 0

structure Write (m : Memory) (p v : Nat) (f : Memory) : Prop where
  holds : HoldsU64 f p v
  frame : ∀ q, ¬Within p 8 q → f q = m q

def Post (k : Kind) (m : Memory) (a : Args) (status : Nat) (f : Memory) :=
  result k m a status f ∧ ∀ q, ¬Writable k m a q → f q = m q

def Interim (k : Kind) (m : Memory) (a : Args) (g : Memory) :=
  (reset k m a → Write m (destination k m a) 0 g) ∧ (¬reset k m a → g = m)

theorem fits {m : Memory} {a : Args} (he : Entry m a) (k : Kind) : Fits (destination k m a) 8 := by
  have h := (layout he k).2.1
  have := he.stateFit
  unfold Fits destination at *
  omega

theorem after {k : Kind} {m g f : Memory} {a : Args} (he : Entry m a)
    (hw : Interim k m a g) (v : Write g a.out 0 f) : Post k m a 0 f := by
  refine ⟨⟨rfl,v.holds,?_⟩,?_⟩
  · intro h
    have w := hw.1 h
    refine ⟨w.holds.1,Eq.trans (GetMaxPayloadGasLimit.u64At_congr ?_) w.holds.2⟩
    intro j hj
    apply v.frame
    have hf := fits he k
    have ha := he.apart
    have hd := (layout he k).2.1
    unfold Fits destination at hf
    unfold Apart at ha
    simp only [Within,destination,addr,BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · intro q hq
    rw [v.frame q (fun h => hq (Or.inl h))]
    by_cases yes : reset k m a
    · exact (hw.1 yes).frame q (fun h => hq (Or.inr ⟨yes,h⟩))
    · rw [hw.2 yes]

theorem same {k : Kind} {m₁ m₂ : Memory} {a : Args}
    (hm : ∀ q, (spec k).readable m₁ a q → ¬(spec k).secret m₁ a q → m₁ q = m₂ q)
    (he : Entry m₁ a) : ref k m₁ a = ref k m₂ a := by
  have eq : slot m₁ a = slot m₂ a := by
    apply GetMaxPayloadGasLimit.u64At_congr
    intro j hj
    apply hm _ _ (fun h => h)
    have hf := he.stateFit
    have h := (layout he k).1
    unfold Fits at hf
    change Within a.state a.stateBytes (addr (a.state+48+j))
    simp only [Within,addr,BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  rw [ref_eq,ref_eq,eq]

theorem mask (k : Kind) (m : Memory) (a : Args) :
    ((addr (slot m a) >>> log2SlotsPerEpoch a.preset) + 1) &&&
      addr ((period k a.preset).toNat - 1) = addr (ref k m a) := by
  rw [ref_eq]
  have h : slot m a < 2^64 := GetCurrentEpoch.u64At_lt m _
  have ht := safeAdd m a
  rw [arithmetic] at ht
  have hr : (addr (slot m a) >>> log2SlotsPerEpoch a.preset) =
      addr (slot m a >>> log2SlotsPerEpoch a.preset) := by
    apply BitVec.eq_of_toNat_eq
    have hl := Nat.shiftRight_le (slot m a) (log2SlotsPerEpoch a.preset)
    simp only [BitVec.toNat_ushiftRight,addr,BitVec.toNat_ofNat,Nat.mod_eq_of_lt h,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hl h)]
  rw [hr,show (1 : BitVec 64) = addr 1 from rfl,← BitVec.ofNat_add]
  generalize (slot m a >>> log2SlotsPerEpoch a.preset) + 1 = n at *
  have modulus (b : Nat) :
      addr n &&& addr (2^b-1) = addr (n % 2^b) := by
    rw [show addr n &&& addr (2^b-1) = addr (n &&& (2^b-1)) from (BitVec.ofNat_and ..).symm,
      Nat.and_two_pow_sub_one_eq_mod]
  cases k <;> cases a.preset
  · exact modulus 6
  · exact modulus 2
  · exact modulus 13
  · exact modulus 6

theorem capacity (k : Kind) : (spec k).CapacityRulesOutTooSmall := by
  intro m a status m' _ _ h
  have hz : status = Status.OK := h.1
  rw [hz]
  decide

abbrev ControlTrace (k : Kind) (machine : Machine Args)
    (executed : machine.Env → machine.Final → List Address → Prop) : Prop :=
  ∀ (e₁ e₂ : machine.Env) (m₁ m₂ : Memory) (a : Args) (f₁ f₂ : machine.Final)
    (pcs₁ pcs₂ : List Address), Entry m₁ a → Entry m₂ a →
    machine.admissible e₁ m₁ a → machine.admissible e₂ m₂ a → machine.samePublic e₁ e₂ →
    (∀ p, (spec k).readable m₁ a p → ¬(spec k).secret m₁ a p → m₁ p = m₂ p) →
    executed e₁ f₁ pcs₁ → executed e₂ f₂ pcs₂ → pcs₁ = pcs₂

end Lantern.Reference.EpochReset
