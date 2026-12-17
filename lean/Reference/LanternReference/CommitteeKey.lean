import LanternReference.GetBlockRootAtSlot
import LanternReference.SeenSize
import LanternReference.EpochReset

namespace Lantern.Reference.CommitteeKey

open Lantern.Models Lantern.Contract

structure Args where
  preset : Preset
  view : Nat
  epoch : Nat
  out : Nat
  number : Nat
  current : Nat
  deriving DecidableEq, Repr

def argsList (a : Args) := [a.view,a.epoch,a.out]
def shift : Preset → Nat
  | .mainnet => 5
  | .minimal => 3
abbrev window := GetBlockRootAtSlot.slotsPerHistoricalRoot
abbrev presetOf := GetBlockRootAtSlot.toEthLibPreset

theorem slots (p : Preset) : 2 ^ shift p = (presetOf p).SLOTS_PER_EPOCH.toNat := by
  cases p <;> decide

def extent (a : Args) := 184 + 32 * window a.preset
def Readable (a : Args) (q : Address) :=
  Within a.view (extent a) q ∨ Within a.epoch 8 q ∨ Within a.out 96 q
def Writable (a : Args) (q : Address) := Within (a.out+32) 64 q

structure Entry (m : Memory) (a : Args) : Prop where
  viewFit : Fits a.view (extent a)
  viewAligned : a.view % 8 = 0
  epochFit : Fits a.epoch 8
  epochAligned : a.epoch % 8 = 0
  outFits : Fits a.out 96
  outAligned : a.out % 8 = 0
  apart : Apart a.out 96 a.view (extent a)
  separate : Apart a.out 96 a.epoch 8
  numberEq : u64At m a.epoch = a.number
  currentEq : u64At m (a.view+48) = a.current

/-- Last slot of epoch E-5, clamped to genesis for the first five epochs.
The slot and its age are computed in Nat, including at the uint64 boundary. -/
def target (a : Args) := (a.number-4) * 2 ^ shift a.preset - 1
def Hit (a : Args) := target a < a.current ∧ a.current - target a ≤ window a.preset
instance (a : Args) : Decidable (Hit a) := by unfold Hit;infer_instance
def offset (a : Args) := 184 + 32 * (target a % window a.preset)
def root (a : Args) := a.view + offset a
def dest (a : Args) (i : Nat) := a.out + 32 + i*8

def word (m : Memory) (a : Args) (i : Nat) :=
  if i < 4 then
    if Hit a then SeenSize.ethRead m (root a+i*8) 8 else 0
  else SeenSize.ethRead m (a.view+16+(i-4)*8) 8

structure Copied (m f : Memory) (a : Args) (i : Nat) : Prop where
  values : ∀ j, j < i → HoldsU64 f (dest a j) (word m a j)
  frame : ∀ p, ¬Within (a.out+32) (i*8) p → f p = m p

def result (m : Memory) (a : Args) (status : Nat) (f : Memory) : Prop :=
  status = Status.OK ∧ (∀ j, j < 8 → HoldsU64 f (dest a j) (word m a j)) ∧ SameBytes m f a.out 32

def Post (m : Memory) (a : Args) (status : Nat) (f : Memory) :=
  result m a status f ∧ ∀ p, ¬Writable a p → f p = m p

def spec : Spec Args where
  name := "lantern_committee_key"
  entry := Entry
  readable := fun _ a => Readable a
  writable := fun _ a => Writable a
  state := fun _ a => Within a.out 96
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
  intro m a status f _ _ h
  change result m a status f at h
  unfold result at h
  rw [h.1];decide

abbrev ControlTrace (machine : Machine Args)
    (executed : machine.Env → machine.Final → List Address → Prop) : Prop :=
  ∀ (e₁ e₂ : machine.Env) (m₁ m₂ : Memory) (a : Args) (f₁ f₂ : machine.Final)
    (pcs₁ pcs₂ : List Address), Entry m₁ a → Entry m₂ a →
    machine.admissible e₁ m₁ a → machine.admissible e₂ m₂ a → machine.samePublic e₁ e₂ →
    (∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) →
    executed e₁ f₁ pcs₁ → executed e₂ f₂ pcs₂ → pcs₁ = pcs₂


variable {m f g : Memory} {a : Args} {i : Nat}

theorem epochBound (h : Entry m a) : a.number < 2^64 :=
  h.numberEq ▸ SeenSize.u64At_lt m a.epoch
theorem currentBound (h : Entry m a) : a.current < 2^64 :=
  h.currentEq ▸ SeenSize.u64At_lt m (a.view+48)

/-- The selected 32 bytes are the result of ETHLIB's circular access
on its BeaconState view. As in GetBlockRootAtSlot, test the distance
directly so that adding the history length cannot wrap. -/
theorem agrees (h : Entry m a) (ok : Hit a) :
    EthLib.Consensus.readCircular (n := (presetOf a.preset).SLOTS_PER_HISTORICAL_ROOT)
      (Vector.ofFn fun idx => Vector.ofFn fun b : Fin 32 =>
        byteAt m (a.view+184+32*idx.val+b.val)) (UInt64.ofNat (target a)) =
      .ok (Vector.ofFn fun b : Fin 32 => byteAt m (root a+b.val)) := by
  have nz : (presetOf a.preset).SLOTS_PER_HISTORICAL_ROOT ≠ 0 := by
    cases a.preset <;> decide
  have ht := Nat.lt_trans ok.1 (currentBound h)
  have eq : (UInt64.ofNat (target a) % (presetOf a.preset).SLOTS_PER_HISTORICAL_ROOT).toNat =
      target a % window a.preset := by
    rw [UInt64.toNat_mod, show (UInt64.ofNat (target a)).toNat = target a from Nat.mod_eq_of_lt ht,
      GetBlockRootAtSlot.slotsPerHistoricalRoot_eq]
  unfold EthLib.Consensus.readCircular
  rw [dite_eq_right nz]
  simp [eq,root,offset,Nat.add_assoc]

theorem empty (m : Memory) (a : Args) : Copied m m a 0 :=
  ⟨fun _ h => by omega,fun _ _ => rfl⟩

theorem keepWord {p v q w : Nat} (y : EpochReset.Write f p v g) (fit : Fits q 8)
    (apart : Apart p 8 q 8) (old : HoldsU64 f q w) : HoldsU64 g q w := by
  refine ⟨old.1,Eq.trans (GetMaxPayloadGasLimit.u64At_congr ?_) old.2⟩
  intro i hi
  apply y.frame
  unfold Within Fits Apart at *
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega


theorem Copied.push (c : Copied m f a i) (h : Entry m a)
    (hi : i < 8) {v : Nat} (value : word m a i = v)
    (w : EpochReset.Write f (dest a i) v g) :
    Copied m g a (i+1) := by
  constructor
  · intro j hj
    by_cases lt : j < i
    · exact keepWord w (by have := h.outFits;unfold dest Fits at *;omega) (.inr (by unfold dest;omega)) (c.values j lt)
    · have : j = i := by omega
      subst j;rw [value];exact w.holds
  · intro q nq
    exact (w.frame q (by unfold dest Within at *;omega)).trans
      (c.frame q (by unfold Within at *;omega))


theorem Copied.finish (c : Copied m f a 8) (h : Entry m a) : Post m a 0 f := by
  refine ⟨⟨rfl,c.values,?_⟩,c.frame⟩
  intro j hj
  have := h.outFits
  unfold Fits at *
  apply c.frame
  unfold Within
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

theorem rollback {status : Nat} (r : result m a status f) (bad : status ≠ 0) (q : Address) :
    f q = m q := (bad r.1).elim

end Lantern.Reference.CommitteeKey
