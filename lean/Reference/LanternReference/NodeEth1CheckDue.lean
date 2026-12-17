import EthLib.Base.Uint64
import LanternReference.ComputeStartSlotAtEpoch
import LanternReference.ComputeEpochAtSlot
import EthLib.Base.Proofs.ByteOrder
import LanternReference.SeenSize

namespace Lantern.Reference.NodeEth1CheckDue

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


/-- A nonzero result is the new one-based check epoch. The caller publishes
it only after resolving a held head state. Zero means no work is due. -/
def ref (m : Memory) (a : Args) : Nat :=
  let slot := UInt64.ofNat (SeenSize.ethRead m a.slot 8)
  let current := EthLib.Consensus.computeEpochAtSlot
    (ComputeEpochAtSlot.toEthLibPreset a.preset) slot
  let candidate := current.toNat + 1
  if SeenSize.ethRead m a.epochs 8 < candidate then candidate else 0

abbrev amount := ComputeEpochAtSlot.log2SlotsPerEpoch
def epoch (m : Memory) (a : Args) := (u64At m a.slot) >>> amount a.preset
def room (m : Memory) (a : Args) :=
  if epoch m a < u64At m a.epochs then 0 else epoch m a + 1

theorem representable (m : Memory) (a : Args) : epoch m a + 1 < 2^64 := by
  have h := SeenSize.u64At_lt m a.slot
  unfold epoch
  rw [Nat.shiftRight_eq_div_pow]
  cases a.preset <;> simp [amount,ComputeEpochAtSlot.log2SlotsPerEpoch] <;> omega

theorem ref_eq (m : Memory) (a : Args) : ref m a = room m a := by
  have first : (EthLib.Consensus.computeEpochAtSlot (ComputeEpochAtSlot.toEthLibPreset a.preset)
      (UInt64.ofNat (SeenSize.ethRead m a.slot 8))).toNat = epoch m a := by
    rw [SeenSize.ethRead_eq]
    exact ComputeEpochAtSlot.ref_eq_shift _ _ (SeenSize.u64At_lt _ _)
  simp only [ref,first,room]
  rw [SeenSize.ethRead_eq]
  change (if u64At m a.epochs < epoch m a + 1 then epoch m a + 1 else 0) = _
  split <;> split <;> omega

theorem word (m : Memory) (p : Nat) : (addr (u64At m p)).toNat = u64At m p :=
  Nat.mod_eq_of_lt (SeenSize.u64At_lt m p)

def shifted (m : Memory) (a : Args) := addr (u64At m a.slot) >>> amount a.preset

def due (x y : BitVec 64) := if x.toNat < y.toNat then 0 else x + 1
def pick (m : Memory) (a : Args) :=
  due (shifted m a) (addr (u64At m a.epochs))

theorem pick_nat (m : Memory) (a : Args) : (pick m a).toNat = room m a := by
  have h : (shifted m a).toNat = epoch m a := by
    rw [shifted,BitVec.toNat_ushiftRight,word];rfl
  rw [pick,due,word,h,room]
  split
  · rfl
  · rw [BitVec.toNat_add,h]
    exact Nat.mod_eq_of_lt (representable m a)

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
  name := "lantern_node_eth1_check_due"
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

end Lantern.Reference.NodeEth1CheckDue
