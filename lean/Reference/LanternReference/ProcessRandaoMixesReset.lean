import LanternReference.EpochReset
import LanternReference.GetRandaoMix

namespace Lantern.Reference.ProcessRandaoMixesReset

open Lantern.Models Lantern.Contract
open Lantern.Reference.EpochReset (Write epoch slot)
open ComputeEpochAtSlot (toEthLibPreset log2SlotsPerEpoch)
open EthLib.Consensus (getCurrentEpoch processRandaoMixesReset BeaconState)

abbrev Args := EpochReset.Args
abbrev Entry := EpochReset.Entry
abbrev argsList (a : Args) := [a.state,a.config,a.scratch,a.out]
abbrev offset := GetRandaoMix.randaoMixesOffset
def period (p : Preset) := (toEthLibPreset p).EPOCHS_PER_HISTORICAL_VECTOR
def index (m : Memory) (a : Args) (next : Bool) :=
  ((if next then epoch m a + 1 else epoch m a) % period a.preset).toNat
def delta (m : Memory) (a : Args) (next : Bool) :=
  offset a.preset + 32 * index m a next
def mix (m : Memory) (a : Args) (next : Bool) := a.state + delta m a next

def ref (m : Memory) (a : Args) : Vector UInt8 32 :=
  Vector.ofFn fun i => byteAt m (mix m a false + i.val)

theorem validIndex (m : Memory) (a : Args) (next : Bool) :
    index m a next < (period a.preset).toNat := by
  rw [index,UInt64.toNat_mod]
  exact Nat.mod_lt _ (by cases a.preset <;> decide)

private theorem checked {f} (m : Memory) (a : Args) (s : BeaconState (toEthLibPreset a.preset) f)
    (h : s.slot = UInt64.ofNat (slot m a)) :
    EthLib.Base.Uint64.addChecked (getCurrentEpoch s) 1 = .ok (epoch m a + 1) := by
  have eq : getCurrentEpoch s = epoch m a := by rw [getCurrentEpoch,h]; rfl
  rw [eq,EthLib.Base.Uint64.addChecked,show (1 : UInt64).toNat = 1 from rfl,ite_eq_left (EpochReset.safeAdd m a)]


theorem corresponds {f} (m : Memory) (a : Args) (s : BeaconState (toEthLibPreset a.preset) f)
    (h : s.slot = UInt64.ofNat (slot m a))
    (input : s.randaoMixes.elements[index m a false]'(validIndex m a false) = ref m a) :
    processRandaoMixesReset s = .ok
      {s with randaoMixes := s.randaoMixes.set (index m a true) (ref m a) (validIndex m a true)} := by
  have nz : (toEthLibPreset a.preset).EPOCHS_PER_HISTORICAL_VECTOR ≠ 0 := by
    cases a.preset <;> decide
  have eq : getCurrentEpoch s = epoch m a := by rw [getCurrentEpoch,h]; rfl
  rw [processRandaoMixesReset,checked m a s h,eq,← input]
  simp only [EthLib.Consensus.getRandaoMix,EthLib.Consensus.readCircular,
    EthLib.Consensus.writeCircularRooted,dite_eq_right nz]
  rfl

theorem layout {m : Memory} {a : Args} (he : Entry m a) (next : Bool) :
    48+8 ≤ a.stateBytes ∧ delta m a next + 32 ≤ a.stateBytes ∧ delta m a next % 8 = 0 := by
  have bound := validIndex m a next
  have room := he.room
  unfold delta
  cases hp : a.preset <;> rw [hp] at bound room
  · change 0x2901e8 ≤ a.stateBytes at room
    change _ < 65536 at bound
    simp only [offset,GetRandaoMix.randaoMixesOffset]
    omega
  · change 0x1be8 ≤ a.stateBytes at room
    change _ < 64 at bound
    simp only [offset,GetRandaoMix.randaoMixesOffset]
    omega

theorem fits {m : Memory} {a : Args} (he : Entry m a) (next : Bool) :
    Fits (mix m a next) 32 := by
  have h := (layout he next).2.1
  have := he.stateFit
  unfold Fits mix at *
  omega

theorem scaled (m : Memory) (a : Args) (next : Bool) :
    let e := addr (slot m a) >>> log2SlotsPerEpoch a.preset
    let v := if next then e+1 else e
    v &&& addr ((period a.preset).toNat-1) = addr (index m a next) := by
  intro e v
  let n := if next then epoch m a + 1 else epoch m a
  have he : e = addr (epoch m a).toNat := by
    have h : slot m a < 2^64 := GetCurrentEpoch.u64At_lt m _
    rw [EpochReset.arithmetic]
    unfold e
    apply BitVec.eq_of_toNat_eq
    have hl := Nat.shiftRight_le (slot m a) (log2SlotsPerEpoch a.preset)
    simp only [BitVec.toNat_ushiftRight,addr,BitVec.toNat_ofNat,Nat.mod_eq_of_lt h,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hl h)]
  have hv : v = addr n.toNat := by
    cases next
    · exact he
    · change e+1 = addr (epoch m a + 1).toNat
      rw [he,UInt64.toNat_add,show (1 : UInt64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (EpochReset.safeAdd m a),show (1 : BitVec 64) = addr 1 from rfl,← BitVec.ofNat_add]
  rw [hv,index,UInt64.toNat_mod]
  have modulus (b : Nat) :
      addr n.toNat &&& addr (2^b-1) = addr (n.toNat % 2^b) := by
    rw [show addr n.toNat &&& addr (2^b-1) = addr (n.toNat &&& (2^b-1)) from (BitVec.ofNat_and ..).symm,
      Nat.and_two_pow_sub_one_eq_mod]
  cases a.preset
  · exact modulus 16
  · exact modulus 6

theorem wordLayout {m : Memory} {a : Args} (he : Entry m a) {d : Nat}
    (b : Bool) (le : d+8 ≤ 32) (al : d % 8 = 0) :
    Fits (mix m a b + d) 8 ∧ (mix m a b + d) % 8 = 0 ∧ delta m a b + d + 8 ≤ a.stateBytes := by
  have h := fits he b
  have hs := he.stateAligned
  have hd := (layout he b).2
  unfold Fits mix at *
  omega

def shifted (m : Memory) (a : Args) (b : Bool) : BitVec 64 :=
  let e := addr (slot m a) >>> log2SlotsPerEpoch a.preset
  if b then e+1 else e

theorem indexMask (m : Memory) (a : Args) (b : Bool) :
    shifted m a b &&& addr ((period a.preset).toNat-1) = addr (index m a b) := scaled m a b

theorem mulMask (m : Memory) (a : Args) (b : Bool) :
    (shifted m a b <<< 5) &&& addr (((period a.preset).toNat-1)*32) = addr (32*index m a b) := by
  rw [show addr (32*index m a b) = addr (index m a b) * addr 32 by rw [Nat.mul_comm];exact BitVec.ofNat_mul ..,← indexMask]
  rw [show addr (((period a.preset).toNat-1)*32) =
      addr ((period a.preset).toNat-1) <<< 5 by cases a.preset <;> rfl,
    ← BitVec.shiftLeft_and_distrib,BitVec.shiftLeft_eq_mul_twoPow]
  rfl

def Writable (m : Memory) (a : Args) (q : Address) :=
  Within a.out 8 q ∨ Within (mix m a true) 32 q

def result (m : Memory) (a : Args) (status : Nat) (f : Memory) :=
  status = Status.OK ∧ HoldsU64 f a.out 0 ∧
    ∀ i : Fin 32, byteAt f (mix m a true+i.val) = (ref m a)[i]

def Post (m : Memory) (a : Args) (status : Nat) (f : Memory) :=
  result m a status f ∧ ∀ q, ¬Writable m a q → f q = m q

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

def mixWord (m : Memory) (a : Args) (off : Nat) := u64At m (mix m a false + off)

set_option maxHeartbeats 1000000 in
theorem after {m m1 m2 m3 m4 f : Memory} {a : Args} (he : Entry m a)
    (w0 : Write m (mix m a true + 0) (mixWord m a 0) m1)
    (w1 : Write m1 (mix m a true + 8) (mixWord m a 8) m2)
    (w2 : Write m2 (mix m a true + 16) (mixWord m a 16) m3)
    (w3 : Write m3 (mix m a true + 24) (mixWord m a 24) m4)
    (v : Write m4 a.out 0 f) : Post m a 0 f := by
  refine ⟨⟨rfl,v.holds,?_⟩,?_⟩
  · intro i
    change _ = (ref m a)[i.val]
    rw [ref,Vector.getElem_ofFn]
    have hf := fits he true
    unfold Fits at hf
    have hu : (addr (mix m a true+i.val)).toNat = mix m a true + i.val :=
      Nat.mod_eq_of_lt (by omega)
    have dis : ¬Within a.out 8 (addr (mix m a true + i.val)) := by
      have ha := he.apart
      have hd := (layout he true).2.1
      unfold Apart at ha
      rw [Within,hu]
      unfold mix
      omega
    apply UInt8.eq_of_toBitVec_eq
    change f (addr (mix m a true + i.val)) = m (addr (mix m a false + i.val))
    rw [v.frame _ dis]
    by_cases h0 : i.val < 8
    · rw [w3.frame _ (by rw [Within,hu]; omega)]
      rw [w2.frame _ (by rw [Within,hu]; omega)]
      rw [w1.frame _ (by rw [Within,hu]; omega)]
      have eq := readLE_inj m m1 (mix m a true + 0) (mix m a false + 0) 8
        w0.holds.2 (i.val-0) (by omega)
      rwa [show mix m a true + 0 + (i.val-0) = mix m a true+i.val by omega,
        show mix m a false + 0 + (i.val-0) = mix m a false+i.val by omega] at eq
    by_cases h1 : i.val < 16
    · rw [w3.frame _ (by rw [Within,hu]; omega)]
      rw [w2.frame _ (by rw [Within,hu]; omega)]
      have eq := readLE_inj m m2 (mix m a true + 8) (mix m a false + 8) 8
        w1.holds.2 (i.val-8) (by omega)
      rwa [show mix m a true + 8 + (i.val-8) = mix m a true+i.val by omega,
        show mix m a false + 8 + (i.val-8) = mix m a false+i.val by omega] at eq
    by_cases h2 : i.val < 24
    · rw [w3.frame _ (by rw [Within,hu]; omega)]
      have eq := readLE_inj m m3 (mix m a true + 16) (mix m a false + 16) 8
        w2.holds.2 (i.val-16) (by omega)
      rwa [show mix m a true + 16 + (i.val-16) = mix m a true+i.val by omega,
        show mix m a false + 16 + (i.val-16) = mix m a false+i.val by omega] at eq
    have h3 : i.val < 32 := i.isLt
    · have eq := readLE_inj m m4 (mix m a true + 24) (mix m a false + 24) 8
        w3.holds.2 (i.val-24) (by omega)
      rwa [show mix m a true + 24 + (i.val-24) = mix m a true+i.val by omega,
        show mix m a false + 24 + (i.val-24) = mix m a false+i.val by omega] at eq
  · intro q hq
    have h : ¬Within (mix m a true) 32 q := fun h => hq (Or.inr h)
    unfold Within at h
    rw [v.frame _ (fun h => hq (Or.inl h)),w3.frame _ (by unfold Within; omega),
      w2.frame _ (by unfold Within; omega),w1.frame _ (by unfold Within; omega),
      w0.frame _ (by unfold Within; omega)]

def spec : Spec Args where
  name := "lantern_process_randao_mixes_reset"
  entry := Entry
  readable := fun _ a q => Within a.state a.stateBytes q
  writable := Writable
  state := fun _ a q => Within a.state a.stateBytes q
  resourceFootprint := fun _ _ _ => False
  result := result
  sufficient := fun _ _ => True
  secret := fun _ _ _ => False
  callees := []
  effects := fun _ _ _ es => es = []
  stackBound
    | .x86_64, _, _ => 8
    | _, _, _ => 0

theorem same {m₁ m₂ : Memory} {a : Args}
    (hm : ∀ q, spec.readable m₁ a q → ¬spec.secret m₁ a q → m₁ q = m₂ q)
    (he : Entry m₁ a) : ∀ b, mix m₁ a b = mix m₂ a b := by
  have eq : slot m₁ a = slot m₂ a := by
    apply GetMaxPayloadGasLimit.u64At_congr
    intro j hj
    apply hm _ _ (fun h => h)
    have hf := he.stateFit
    have h := (layout he false).1
    unfold Fits at hf
    change Within a.state a.stateBytes (addr (a.state+48+j))
    simp only [Within,addr,BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  intro b
  simp only [mix,delta,index,epoch,eq]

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

end Lantern.Reference.ProcessRandaoMixesReset
