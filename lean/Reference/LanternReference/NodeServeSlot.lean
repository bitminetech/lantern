import EthLib.Base.Uint64
import LanternReference.ComputeStartSlotAtEpoch
import LanternReference.ComputeEpochAtSlot
import EthLib.Base.Proofs.ByteOrder
import LanternReference.SeenSize

namespace Lantern.Reference.NodeServeSlot

open Lantern.Models Lantern.Contract EthLib.Base

structure Args where
  preset : Preset
  slot : Nat
  epochs : Nat
  out : Nat
  deriving DecidableEq, Repr

def argsList (a : Args) := [a.slot, a.epochs, a.out]

def Readable (a : Args) (p : Address) :=
  Within a.slot 8 p ∨ Within a.epochs 8 p

structure Entry (_ : Memory) (a : Args) : Prop where
  slotAligned : a.slot % 8 = 0
  slotFits : Fits a.slot 8
  epochsAligned : a.epochs % 8 = 0
  epochsFits : Fits a.epochs 8
  outAligned : a.out % 8 = 0
  outFits : Fits a.out 8
  outSlot : Apart a.out 8 a.slot 8
  outEpochs : Apart a.out 8 a.epochs 8


/-- The first block to retain starts the earliest epoch in the request
window. The fork-specific lookback is supplied by the caller. -/
def firstSlot (p : Preset) (slot epochs : UInt64) : Option Nat :=
  let current := EthLib.Consensus.computeEpochAtSlot (ComputeEpochAtSlot.toEthLibPreset p) slot
  ComputeStartSlotAtEpoch.ref p (Uint64.saturatingSub current epochs).toNat

def input (m : Memory) (p : Nat) := UInt64.ofNat (SeenSize.ethRead m p 8)

def ref (m : Memory) (a : Args) : Nat :=
  (firstSlot a.preset (input m a.slot) (input m a.epochs)).getD 0

abbrev amount := ComputeEpochAtSlot.log2SlotsPerEpoch
def epoch (m : Memory) (a : Args) := (u64At m a.slot) >>> amount a.preset
def earliest (m : Memory) (a : Args) := epoch m a - u64At m a.epochs
def room (m : Memory) (a : Args) := earliest m a <<< amount a.preset

theorem sat_nat (x y : UInt64) : (Uint64.saturatingSub x y).toNat = x.toNat - y.toNat := by
  unfold Uint64.saturatingSub
  split
  · rename_i h
    exact UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp h)))
  · rename_i h
    rw [UInt64.lt_iff_toNat_lt] at h
    exact (Nat.sub_eq_zero_of_le (by omega)).symm

theorem input_nat (m : Memory) (p : Nat) : (input m p).toNat = u64At m p := by
  rw [input,SeenSize.ethRead_eq]
  exact UInt64.toNat_ofNat_of_lt' (SeenSize.u64At_lt m p)

theorem room_bound (m : Memory) (a : Args) : room m a ≤ u64At m a.slot := by
  unfold room earliest epoch
  rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) (Nat.div_mul_le_self _ _)

theorem representable (m : Memory) (a : Args) :
    firstSlot a.preset (input m a.slot) (input m a.epochs) = some (room m a) := by
  have first : (EthLib.Consensus.computeEpochAtSlot (ComputeEpochAtSlot.toEthLibPreset a.preset)
      (input m a.slot)).toNat = epoch m a := by
    rw [input,SeenSize.ethRead_eq]
    exact ComputeEpochAtSlot.ref_eq_shift _ _ (SeenSize.u64At_lt _ _)
  have h := SeenSize.u64At_lt m a.slot
  have he : earliest m a ≤ epoch m a := Nat.sub_le _ _
  have he' : earliest m a < 2^64 := by
    unfold epoch at he
    rw [Nat.shiftRight_eq_div_pow] at he
    exact Nat.lt_of_le_of_lt (Nat.le_trans he (Nat.div_le_self _ _)) h
  have hz : earliest m a >>> ComputeStartSlotAtEpoch.shiftLimit a.preset = 0 := by
    unfold epoch at he
    rw [Nat.shiftRight_eq_div_pow] at he ⊢
    cases hp : a.preset <;> rw [hp] at he <;>
      simp [ComputeStartSlotAtEpoch.shiftLimit, ComputeStartSlotAtEpoch.log2SlotsPerEpoch,
        amount, ComputeEpochAtSlot.log2SlotsPerEpoch] at he ⊢ <;> omega
  unfold firstSlot
  dsimp only
  rw [sat_nat, first, input_nat, ← earliest, ComputeStartSlotAtEpoch.ref_eq_if _ _ he', ite_eq_left hz]
  unfold room
  cases a.preset <;> rfl

theorem ref_eq (m : Memory) (a : Args) : ref m a = room m a := by
  rw [ref, representable]
  rfl

theorem word (m : Memory) (p : Nat) : (addr (u64At m p)).toNat = u64At m p :=
  Nat.mod_eq_of_lt (SeenSize.u64At_lt m p)

def shifted (m : Memory) (a : Args) := addr (u64At m a.slot) >>> amount a.preset

def sat (x y : BitVec 64) := if x.toNat < y.toNat then 0 else x - y
def pick (m : Memory) (a : Args) :=
  sat (shifted m a) (addr (u64At m a.epochs)) <<< amount a.preset

theorem sat_word (x y : BitVec 64) : (sat x y).toNat = x.toNat - y.toNat := by
  unfold sat
  split
  · exact (Nat.sub_eq_zero_of_le (by omega)).symm
  · exact BitVec.toNat_sub_of_le (by rw [BitVec.le_def];omega)

theorem pick_nat (m : Memory) (a : Args) : (pick m a).toNat = room m a := by
  rw [pick,BitVec.toNat_shiftLeft,sat_word,shifted,BitVec.toNat_ushiftRight,word,word]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (room_bound m a) (SeenSize.u64At_lt m a.slot))

def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  status = Status.OK ∧ HoldsU64 m' a.out (ref m a)

theorem result_iff {m : Memory} {a : Args} {status : Nat} {m' : Memory} :
    result m a status m' ↔ status = Status.OK ∧ HoldsU64 m' a.out (room m a) := by
  rw [result, ref_eq]

structure Write (m : Memory) (p v : Nat) (f : Memory) : Prop where
  holds : HoldsU64 f p v
  frame : ∀ q, ¬Within p 8 q → f q = m q

def Writable (a : Args) (p : Address) := Within a.out 8 p

def Post (m : Memory) (a : Args) (status : Nat) (f : Memory) :=
  result m a status f ∧ ∀ q, ¬Writable a q → f q = m q

theorem post {m f : Memory} {a : Args} (w : Write m a.out (pick m a).toNat f) :
    Post m a 0 f :=
  ⟨result_iff.mpr ⟨rfl,by rw [← pick_nat];exact w.holds⟩,w.frame⟩

def spec : Spec Args where
  name := "lantern_node_serve_slot"
  entry := Entry
  readable := fun _ a x => Readable a x
  writable := fun _ a x => Within a.out 8 x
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

end Lantern.Reference.NodeServeSlot
