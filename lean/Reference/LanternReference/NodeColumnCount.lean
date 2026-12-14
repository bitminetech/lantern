import EthLib.Base.Proofs.BitVec.Popcount
import LanternReference.GetMaxPayloadGasLimit
import EthLib.Base.Proofs.ByteOrder
import LanternReference.SeenSize

namespace Lantern.Reference.NodeColumnCount

open Lantern.Models Lantern.Contract EthLib.Base

structure Args where
  preset : Preset
  columns : Nat
  out : Nat
  deriving DecidableEq, Repr

def argsList (a : Args) := [a.columns, a.out]

structure Entry (m : Memory) (a : Args) : Prop where
  columnsAligned : a.columns % 8 = 0
  columnsFit : Fits a.columns 16
  outAligned : a.out % 8 = 0
  outFits : Fits a.out 8
  disjoint : Apart a.out 8 a.columns 16

/-- Decode the two little-endian halves of the public SSZ sampling mask. -/
def word (m : Memory) (p : Nat) : BitVec 64 := addr (SeenSize.ethRead m p 8)

theorem word_eq (m : Memory) (p : Nat) : word m p = addr (u64At m p) := by
  rw [word, SeenSize.ethRead_eq]
  rfl

def mask (m : Memory) (a : Args) : BitVec 128 :=
  word m (a.columns+8) ++ word m a.columns

/-- Number of set bits, in SSZ order, using ETHLIB's population count identity. -/
def ref (m : Memory) (a : Args) : Nat :=
  ∑ i ∈ Finset.range 128, ((mask m a).getLsbD i).toNat

abbrev count (v : BitVec 64) := v.cpop.toNat

theorem ref_eq (m : Memory) (a : Args) :
    ref m a = count (word m a.columns) + count (word m (a.columns+8)) := by
  unfold ref mask count
  rw [← EthLib.Base.BitVec.toNat_cpop_eq_sum, BitVec.toNat_cpop_append]
  omega

theorem bound (m : Memory) (a : Args) : ref m a ≤ 128 := by
  unfold ref
  rw [← EthLib.Base.BitVec.toNat_cpop_eq_sum]
  exact BitVec.toNat_cpop_le _

theorem clearOne {w : Nat} (x : BitVec w) :
    x ≠ 0 → (x &&& (x-1)).cpop.toNat + 1 = x.cpop.toNat := by
  induction x using BitVec.concat_induction with
  | nil => exact fun h => (h rfl).elim
  | @concat w v b ih =>
    intro hn
    have one : (1 : BitVec (w+1)).toNat = 1 := BitVec.toNat_one (by omega)
    cases b
    · have hv : v ≠ 0 := by
        intro h
        exact hn (by rw [h]; exact BitVec.zero_concat_false)
      have pos : 0 < v.toNat := by
        by_contra! h
        exact hv (BitVec.eq_of_toNat_eq (by simp;omega))
      have hw : 0 < w := by
        have := v.isLt
        by_contra! h
        have hw : w = 0 := by omega
        subst w
        omega
      have one' : (1 : BitVec w).toNat = 1 := BitVec.toNat_one hw
      have pred : v.concat false - 1 = (v-1).concat true := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def,one,BitVec.toNat_concat];omega),
          BitVec.toNat_concat,BitVec.toNat_concat,one,
          BitVec.toNat_sub_of_le (by rw [BitVec.le_def,one'];omega),one']
        simp;omega
      rw [pred,BitVec.concat_and_concat,BitVec.toNat_cpop_concat,BitVec.toNat_cpop_concat]
      simpa using ih hv
    · have pred : v.concat true - 1 = v.concat false := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def,one,BitVec.toNat_concat];simp),
          BitVec.toNat_concat,BitVec.toNat_concat,one]
        simp
      rw [pred,BitVec.concat_and_concat,BitVec.toNat_cpop_concat,BitVec.toNat_cpop_concat]
      simp [Nat.add_comm]

theorem sameWord {m₁ m₂ : Memory} {p : Nat}
    (h : ∀ q, Within p 8 q → m₁ q = m₂ q) (hf : Fits p 8) :
    word m₁ p = word m₂ p := by
  rw [word_eq,word_eq]
  apply congrArg addr
  apply GetMaxPayloadGasLimit.u64At_congr
  intro i hi
  apply h
  unfold Fits at hf
  unfold Within
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

theorem Entry.first {m : Memory} {a : Args} (he : Entry m a) : Fits a.columns 8 := by
  have := he.columnsFit
  unfold Fits at *
  omega

theorem Entry.second {m : Memory} {a : Args} (he : Entry m a) : Fits (a.columns+8) 8 := by
  have := he.columnsFit
  unfold Fits at *
  omega

theorem Entry.highAligned {m : Memory} {a : Args} (he : Entry m a) : (a.columns+8)%8 = 0 := by
  have := he.columnsAligned
  omega

theorem left {p : Address} {a : Args} (h : Within a.columns 8 p) : Within a.columns 16 p := by
  unfold Within at *
  omega

theorem right {p : Address} {a : Args} (h : Within (a.columns+8) 8 p) : Within a.columns 16 p := by
  unfold Within at *
  omega


def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  status = Status.OK ∧ HoldsU64 m' a.out (ref m a)

def spec : Spec Args where
  name := "lantern_node_column_count"
  entry := Entry
  readable := fun _ a x => Within a.columns 16 x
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

end Lantern.Reference.NodeColumnCount
