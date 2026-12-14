import EthLib.Base.Proofs.ByteOrder
import LanternReference.SeenSize

namespace Lantern.Reference.NodeSegmentEnd

open Lantern.Models Lantern.Contract EthLib.Base

inductive Kind where
  | blocks
  | sidecars
  deriving DecidableEq

structure Args where
  preset : Preset
  query : Nat
  current : Nat
  backfill : Nat
  out : Nat
  deriving DecidableEq, Repr

def argsList (a : Args) := [a.query, a.current, a.backfill, a.out]

def Readable (a : Args) (p : Address) :=
  Within a.query 8 p ∨ Within a.current 16 p ∨ Within a.backfill 16 p

structure Entry (_ : Memory) (a : Args) : Prop where
  queryAligned : a.query % 8 = 0
  queryFits : Fits a.query 8
  currentAligned : a.current % 8 = 0
  currentFits : Fits a.current 16
  backfillAligned : a.backfill % 8 = 0
  backfillFits : Fits a.backfill 16
  outAligned : a.out % 8 = 0
  outFits : Fits a.out 8
  outQuery : Apart a.out 8 a.query 8
  outCurrent : Apart a.out 8 a.current 16
  outBackfill : Apart a.out 8 a.backfill 16

/-- Both journals use the same pair of little-endian words. The current journal
takes precedence if the backfill cursor points at the same segment. -/
def lookup (query current currentEnd backfill backfillEnd : Nat) : Nat :=
  if query = current then currentEnd else if query = backfill then backfillEnd else 0

def encode (query current currentEnd backfill backfillEnd : Nat) : Vector UInt8 8 :=
  ByteOrder.toLE 8 (lookup query current currentEnd backfill backfillEnd)

def ref (m : Memory) (a : Args) : Nat :=
  ByteOrder.ofLE (encode (SeenSize.ethRead m a.query 8)
    (SeenSize.ethRead m a.current 8) (SeenSize.ethRead m (a.current + 8) 8)
    (SeenSize.ethRead m a.backfill 8) (SeenSize.ethRead m (a.backfill + 8) 8))

def room (m : Memory) (a : Args) : Nat :=
  lookup (u64At m a.query) (u64At m a.current) (u64At m (a.current + 8))
    (u64At m a.backfill) (u64At m (a.backfill + 8))

theorem ref_eq (m : Memory) (a : Args) : ref m a = room m a := by
  simp only [ref, encode, SeenSize.ethRead_eq, ByteOrder.ofLE_toLE]
  change room m a % 2^64 = room m a
  apply Nat.mod_eq_of_lt
  unfold room lookup
  split
  · exact SeenSize.u64At_lt _ _
  · split
    · exact SeenSize.u64At_lt _ _
    · decide

def pick (m : Memory) (a : Args) :=
  if addr (u64At m a.query) = addr (u64At m a.current) then addr (u64At m (a.current + 8))
  else if addr (u64At m a.query) = addr (u64At m a.backfill) then addr (u64At m (a.backfill + 8))
  else (0 : BitVec 64)

theorem word (m : Memory) (p : Nat) : (addr (u64At m p)).toNat = u64At m p :=
  Nat.mod_eq_of_lt (SeenSize.u64At_lt m p)

theorem wordEq (m : Memory) (p q : Nat) :
    addr (u64At m p) = addr (u64At m q) ↔ u64At m p = u64At m q := by
  constructor
  · intro h
    rw [← word m p, ← word m q, h]
  · intro h
    rw [h]

theorem pick_nat (m : Memory) (a : Args) : (pick m a).toNat = room m a := by
  simp only [pick, room, lookup, wordEq]
  split
  · exact word _ _
  · split
    · exact word _ _
    · rfl

def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  status = Status.OK ∧ HoldsU64 m' a.out (ref m a)

theorem result_iff {m : Memory} {a : Args} {status : Nat} {m' : Memory} :
    result m a status m' ↔ status = Status.OK ∧ HoldsU64 m' a.out (room m a) := by
  rw [result, ref_eq]

variable (k : Kind)

def spec : Spec Args where
  name := match k with
    | .blocks => "lantern_node_seg_end"
    | .sidecars => "lantern_node_side_end"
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

theorem capacity : (spec k).CapacityRulesOutTooSmall := by
  intro m a status m' _ _ h
  have hz : status = Status.OK := h.1
  rw [hz]
  decide

abbrev ControlTrace (machine : Machine Args)
    (executed : machine.Env → machine.Final → List Address → Prop) : Prop :=
  ∀ (e₁ e₂ : machine.Env) (m₁ m₂ : Memory) (a : Args) (f₁ f₂ : machine.Final)
    (pcs₁ pcs₂ : List Address), Entry m₁ a → Entry m₂ a →
    machine.admissible e₁ m₁ a → machine.admissible e₂ m₂ a → machine.samePublic e₁ e₂ →
    (∀ p, (spec k).readable m₁ a p → ¬(spec k).secret m₁ a p → m₁ p = m₂ p) →
    executed e₁ f₁ pcs₁ → executed e₂ f₂ pcs₂ → pcs₁ = pcs₂

end Lantern.Reference.NodeSegmentEnd
