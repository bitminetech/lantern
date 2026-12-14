import LanternReference.GetMaxPayloadGasLimit
import EthLib.Base.Proofs.ByteOrder
import LanternReference.SeenSize

namespace Lantern.Reference.DbWord

open Lantern.Models Lantern.Contract EthLib.Base

/-- The supplied count bits are public, the data bytes may vary. -/
structure Args where
  preset : Preset
  table : Nat
  query : Nat
  out : Nat
  count : Nat
  deriving DecidableEq, Repr

/-- Clamp a signed two's-complement count to the length of a u64. -/
def width (n : Nat) : Nat := if n < 2^63 then min n 8 else 0

def Args.bytes (a : Args) := width a.count

theorem bytes_le (a : Args) : a.bytes ≤ 8 := by
  unfold Args.bytes width
  split <;> omega

def argsList (a : Args) := [a.table,a.query,a.out]

def Readable (a : Args) (p : Address) :=
  Within a.table a.bytes p ∨ Within a.query 8 p

structure Entry (m : Memory) (a : Args) : Prop where
  tableFit : Fits a.table a.bytes
  queryAligned : a.query % 8 = 0
  queryFit : Fits a.query 8
  outAligned : a.out % 8 = 0
  outFits : Fits a.out 8
  apartTable : Apart a.out 8 a.table a.bytes
  apartQuery : Apart a.out 8 a.query 8
  countEq : u64At m a.query = a.count

def ref (m : Memory) (a : Args) : Nat :=
  SeenSize.ethRead m a.table (width (SeenSize.ethRead m a.query 8))

theorem countBound {m : Memory} {a : Args} (h : Entry m a) : a.count < 2^64 :=
  h.countEq ▸ SeenSize.u64At_lt m a.query

/-- At index i the accumulator contains the high bytes already visited. -/
def suffix (m : Memory) (a : Args) (i : Nat) :=
  readLE m (a.table+i) (a.bytes-i)

theorem suffix_end (m : Memory) (a : Args) : suffix m a a.bytes = 0 := by
  simp only [suffix,Nat.sub_self,readLE]

theorem suffix_start {m : Memory} {a : Args} (h : Entry m a) :
    suffix m a 0 = ref m a := by
  have eq : SeenSize.ethRead m a.query 8 = a.count := (SeenSize.ethRead_eq _ _ _).trans h.countEq
  simp only [ref,eq,SeenSize.ethRead_eq,suffix,Args.bytes,Nat.sub_zero,Nat.add_zero]

theorem ref_bound {m : Memory} {a : Args} (h : Entry m a) : ref m a < 2^64 := by
  have eq : SeenSize.ethRead m a.query 8 = a.count := (SeenSize.ethRead_eq _ _ _).trans h.countEq
  rw [ref,eq]
  apply Nat.lt_of_lt_of_le (ByteOrder.ofLE_lt _)
  exact Nat.pow_le_pow_right (by decide : 0 < 256) (bytes_le a)

theorem suffix_step {m : Memory} {a : Args} {i : Nat} (hi : i < a.bytes) :
    (addr (suffix m a (i+1)) <<< 8) + (m (addr (a.table+i))).zeroExtend 64 =
      addr (suffix m a i) := by
  have hs : a.bytes-i = (a.bytes-(i+1))+1 := by omega
  have byte : (m (addr (a.table+i))).zeroExtend 64 = addr (byteAt m (a.table+i)).toNat := by
    change _ = BitVec.ofNat 64 (m (addr (a.table+i))).toNat
    rw [BitVec.ofNat_toNat]
  unfold suffix
  rw [hs,readLE,byte,Nat.add_assoc,BitVec.add_comm]
  unfold addr
  rw [BitVec.ofNat_add,BitVec.ofNat_mul]
  rw [BitVec.mul_comm,BitVec.shiftLeft_eq_mul_twoPow]
  rfl

theorem small {a : Args} (h : a.count < 8) : a.bytes = a.count := by
  unfold Args.bytes width
  rw [ite_eq_left (by omega : a.count < 2^63), Nat.min_eq_left (by omega)]

theorem full {a : Args} (h : ¬a.count < 8) (pos : a.count < 2^63) : a.bytes = 8 := by
  unfold Args.bytes width
  rw [ite_eq_left pos,Nat.min_eq_right (by omega)]

theorem negative {a : Args} (h : ¬a.count < 2^63) : a.bytes = 0 := by
  unfold Args.bytes width
  rw [ite_eq_right h]

theorem topBit {n : Nat} (h : n < 2^64) : (addr n >>> 63) = 0 ↔ n < 2^63 := by
  rw [← BitVec.toNat_inj, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt h, Nat.shiftRight_eq_div_pow]
  change n / 2^63 = 0 ↔ n < 2^63
  omega

def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  status = Status.OK ∧ HoldsU64 m' a.out (ref m a)

def spec : Spec Args where
  name := "lantern_db_word"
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

end Lantern.Reference.DbWord
