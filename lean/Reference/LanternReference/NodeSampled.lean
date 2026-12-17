import LanternReference.NodeColumnCount

namespace Lantern.Reference.NodeSampled

open Lantern.Models Lantern.Contract

structure Args where
  view : Nat
  index : Nat
  out : Nat
  deriving DecidableEq, Repr

def argsList (a : Args) := [a.view, a.index, a.out]

structure Entry (_ : Memory) (a : Args) : Prop where
  viewAligned : a.view % 8 = 0
  viewFit : Fits a.view 16
  outAligned : a.out % 8 = 0
  outFits : Fits a.out 8
  disjoint : Apart a.out 8 a.view 16
  indexAligned : a.index % 8 = 0
  indexFit : Fits a.index 8
  indexApart : Apart a.out 8 a.index 8

def Readable (a : Args) (q : Address) := Within a.view 16 q ∨ Within a.index 8 q

/-- Use the same SSZ bit ordering as the ETHLIB-backed column count.
An index outside the mask has no sample. -/
def ref (m : Memory) (a : Args) : Nat :=
  let mask := NodeColumnCount.mask m ⟨.mainnet, a.view, a.out⟩
  (mask.getLsbD (SeenSize.ethRead m a.index 8)).toNat

def select (lo hi i : BitVec 64) :=
  if i < 64 then lo else if i < 128 then hi else 0

def sample (lo hi i : BitVec 64) := (select lo hi i >>> (i.toNat % 64)) &&& 1

def pick (m : Memory) (a : Args) := sample (addr (u64At m a.view))
  (addr (u64At m (a.view+8))) (addr (u64At m a.index))

def room (m : Memory) (a : Args) := (pick m a).toNat

theorem bit (w : BitVec 64) (j : Nat) :
    ((w >>> j) &&& 1).toNat = (w.getLsbD j).toNat := by
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, show (1 : BitVec 64).toNat = 1 from rfl,
      Nat.and_one_is_mod, BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]
  have := Nat.mod_lt (w.toNat / 2^j) (by decide : 0 < 2)
  cases h : (w.toNat / 2^j) % 2 with
  | zero => rfl
  | succ n => obtain rfl : n = 0 := by omega
              rfl

theorem agrees (lo hi i : BitVec 64) :
    (sample lo hi i).toNat = ((hi ++ lo).getLsbD i.toNat).toNat := by
  have l : i < 64 ↔ i.toNat < 64 := Iff.rfl
  have h : i < 128 ↔ i.toNat < 128 := Iff.rfl
  rw [sample, bit, BitVec.getLsbD_append]
  simp only [select,l,h]
  split
  · congr 2;omega
  · split
    · congr 2;omega
    · rw [BitVec.getLsbD_of_ge hi _ (by omega)]
      exact congrArg Bool.toNat BitVec.getLsbD_zero

theorem ref_eq {m : Memory} {a : Args} (_he : Entry m a) : ref m a = room m a := by
  unfold room pick ref NodeColumnCount.mask
  rw [agrees,NodeColumnCount.word_eq,NodeColumnCount.word_eq,SeenSize.ethRead_eq]
  rw [show (addr (u64At m a.index)).toNat = u64At m a.index from
    Nat.mod_eq_of_lt (SeenSize.u64At_lt _ _)]
  rfl

def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  status = Status.OK ∧ HoldsU64 m' a.out (ref m a)

theorem result_iff {m : Memory} {a : Args} {status : Nat} {m' : Memory} (he : Entry m a) :
    result m a status m' ↔ status = Status.OK ∧ HoldsU64 m' a.out (room m a) := by
  rw [result, ref_eq he]

def spec : Spec Args where
  name := "lantern_node_sampled"
  entry := Entry
  readable := fun _ a => Readable a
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

end Lantern.Reference.NodeSampled
