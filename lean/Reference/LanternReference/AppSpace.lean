import EthLib.Base.Json.Text
import EthLib.Base.Proofs.ByteOrder
import LanternReference.SeenSize

namespace Lantern.Reference.AppSpace

open Lantern.Models Lantern.Contract EthLib.Base

structure Args where
  preset : Preset
  left : Nat
  query : Nat
  out : Nat
  start : Nat
  count : Nat
  secretBase : Nat
  secretBytes : Nat
  deriving DecidableEq, Repr

def argsList (a : Args) := [a.left,a.query,a.out]

def Readable (a : Args) (p : Address) :=
  Within a.left a.count p ∨ Within a.query 16 p

abbrev oct (m : Memory) (a : Args) (i : Nat) : BitVec 64 :=
  (m (addr (a.left+i))).zeroExtend 64

def white (x : BitVec 8) : Bool := EthLib.Base.Json.whitespace (Char.ofNat x.toNat)

structure Entry (m : Memory) (a : Args) : Prop where
  leftAligned : a.left % 8 = 0
  leftFit : Fits a.left a.count
  queryAligned : a.query % 8 = 0
  queryFit : Fits a.query 16
  outAligned : a.out % 8 = 0
  outFits : Fits a.out 8
  apartLeft : Apart a.out 8 a.left a.count
  apartQuery : Apart a.out 8 a.query 16
  startEq : u64At m a.query = a.start
  countEq : u64At m (a.query+8) = a.count
  ordered : a.start ≤ a.count
  secretData : ∀ i, i < a.count → Within a.secretBase a.secretBytes (addr (a.left+i)) →
    white (m (addr (a.left+i))) = false

/-- Bound the scan by the remaining bytes, using ETHLIB's whitespace predicate. -/
def skip (m : Memory) (a : Args) (i : Nat) : Nat → Nat
  | 0 => i
  | n+1 => if white (m (addr (a.left+i))) then skip m a (i+1) n else i

def ref (m : Memory) (a : Args) := skip m a a.start (a.count-a.start)

/-- Public formatting distinguishes four whitespace characters. All other byte
values, including the first digit of a secret, have one trace. -/
def tag (m : Memory) (a : Args) (i : Nat) : BitVec 64 :=
  if white (m (addr (a.left+i))) then oct m a i else 0

theorem white_iff (x : BitVec 8) : white x = true ↔
    x.zeroExtend 64 = 32 ∨ x.zeroExtend 64 = 9 ∨ x.zeroExtend 64 = 10 ∨ x.zeroExtend 64 = 13 := by
  decide +revert

theorem skip_step (m : Memory) (a : Args) (i n : Nat) :
    skip m a i (n+1) =
      if tag m a i = 0 then i else skip m a (i+1) n := by
  rw [skip,tag]
  by_cases h : white (m (addr (a.left+i))) = true
  · rw [ite_eq_left h,ite_eq_left h]
    have nz : oct m a i ≠ 0 := by
      rcases (white_iff _).mp h with h|h|h|h <;> unfold oct <;> rw [h] <;> decide
    rw [ite_eq_right nz]
  · simp [h]

theorem tag_eq (m : Memory) (a : Args) (i : Nat) :
    tag m a i = if oct m a i = 32 then 32 else if oct m a i = 9 then 9 else
      if oct m a i = 10 then 10 else if oct m a i = 13 then 13 else 0 := by
  simp only [tag,white_iff,oct]
  grind

theorem tag_is (m : Memory) (a : Args) (i : Nat) (k : BitVec 64)
    (h : k = 32 ∨ k = 9 ∨ k = 10 ∨ k = 13) : tag m a i = k ↔ oct m a i = k := by
  rw [tag_eq]
  grind

theorem tag_zero (m : Memory) (a : Args) (i : Nat) :
    tag m a i = 0 ↔ oct m a i ≠ 32 ∧ oct m a i ≠ 9 ∧ oct m a i ≠ 10 ∧ oct m a i ≠ 13 := by
  rw [tag_eq]
  grind

theorem countBound {m : Memory} {a : Args} (h : Entry m a) : a.count < 2^64 :=
  h.countEq ▸ SeenSize.u64At_lt m (a.query+8)

def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  status = Status.OK ∧ HoldsU64 m' a.out (ref m a)

def spec : Spec Args where
  name := "lantern_app_space"
  entry := Entry
  readable := fun _ a x => Readable a x
  writable := fun _ a x => Within a.out 8 x
  state := fun _ _ _ => False
  resourceFootprint := fun _ _ _ => False
  result := result
  sufficient := fun _ _ => True
  secret := fun _ a p => Within a.secretBase a.secretBytes p
  callees := []
  effects := fun _ _ _ es => es = []
  stackBound
    | .x86_64, _, _ => 8
    | _, _, _ => 0

theorem tagAgree {m₁ m₂ : Memory} {a : Args}
    (he : Entry m₁ a) (he' : Entry m₂ a)
    (hm : ∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p)
    (i : Nat) (hi : i < a.count) : tag m₁ a i = tag m₂ a i := by
  by_cases hs : Within a.secretBase a.secretBytes (addr (a.left+i))
  · simp [tag,he.secretData i hi hs,he'.secretData i hi hs]
  have ht : Within a.left a.count (addr (a.left+i)) := by
    have h := he.leftFit
    unfold Fits at h
    unfold Within
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    omega
  simp only [tag,oct,hm _ (Or.inl ht) hs]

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

end Lantern.Reference.AppSpace
