import LanternReference.GetMaxPayloadGasLimit
import EthLib.Base.Proofs.ByteOrder
import LanternReference.SeenSize

namespace Lantern.Reference.DbDiffer

open Lantern.Models Lantern.Contract EthLib.Base

set_option maxHeartbeats 1500000

/-- Pointers, lengths and the requested index are public. -/
structure Args where
  preset : Preset
  base : Nat
  state : Nat
  range : Nat
  out : Nat
  common : Nat
  size : Nat
  word : Nat
  deriving DecidableEq, Repr

def Args.start (a : Args) := a.word * 8
def Args.stop (a : Args) := min a.size (a.start + 8)

def argsList (a : Args) := [a.base, a.state, a.range, a.out]

def Data (a : Args) (p : Address) :=
  Within a.base a.common p ∨ Within a.state a.size p

def Readable (a : Args) (p : Address) := Data a p ∨ Within a.range 24 p

structure Entry (m : Memory) (a : Args) : Prop where
  baseAligned : a.base % 8 = 0
  baseFit : Fits a.base a.common
  stateAligned : a.state % 8 = 0
  stateFit : Fits a.state a.size
  rangeAligned : a.range % 8 = 0
  rangeFit : Fits a.range 24
  outAligned : a.out % 8 = 0
  outFits : Fits a.out 8
  apartBase : Apart a.out 8 a.base a.common
  apartState : Apart a.out 8 a.state a.size
  apartRange : Apart a.out 8 a.range 24
  commonEq : u64At m a.range = a.common
  sizeEq : u64At m (a.range+8) = a.size
  wordEq : u64At m (a.range+16) = a.word
  shorter : a.common ≤ a.size
  enough : a.start < a.size
  bounded : a.size + 8 ≤ 2^64

/-- Decode both independently truncated words with ETHLIB's little-endian decoder. -/
def ref (m : Memory) (a : Args) : Nat :=
  let off := SeenSize.ethRead m (a.range+16) 8 * 8
  let x := SeenSize.ethRead m (a.state+off) (min 8 (SeenSize.ethRead m (a.range+8) 8 - off))
  let y := SeenSize.ethRead m (a.base+off) (min 8 (SeenSize.ethRead m a.range 8 - off))
  if x = y then 0 else 1

def flag (v : BitVec 64) : Nat := if v = 0 then 0 else 1

def delta (m : Memory) (a : Args) (i : Nat) : BitVec 64 :=
  (m (addr (a.state+i))).zeroExtend 64 ^^^
    (if i < a.common then (m (addr (a.base+i))).zeroExtend 64 else 0)

/-- The remaining words together with the accumulated mismatch determine the result. -/
def Good (m : Memory) (a : Args) (i : Nat) (v : BitVec 64) :=
  (if v = 0 ∧ readLE m (a.state+i) (a.stop-i) =
       readLE m (a.base+i) (min a.common a.stop-i) then 0 else 1) = ref m a

variable {m : Memory} {a : Args} {i : Nat} {v : BitVec 64}

theorem Entry.bounds (h : Entry m a) :
    a.start < a.stop ∧ a.stop ≤ a.size ∧ a.stop ≤ a.start+8 ∧
    a.start+8 < 2^64 ∧ a.size < 2^64 ∧ a.common < 2^64 := by
  have := h.bounded
  have := h.enough
  have := h.shorter
  unfold Args.stop
  omega

theorem startGood (h : Entry m a) : Good m a a.start 0 := by
  have h1 := h.commonEq
  have h2 := h.sizeEq
  have h3 := h.wordEq
  unfold u64At at h1 h2 h3
  have := h.shorter
  have es : a.stop-a.start = min 8 (a.size-a.start) := by unfold Args.stop; omega
  have eb : min a.common a.stop-a.start = min 8 (a.common-a.start) := by unfold Args.stop; omega
  simp only [Good,ref,SeenSize.ethRead_eq,h1,h2,h3,es,eb,true_and]
  rfl

theorem full (h : Entry m a) (hf : a.start + 8 ≤ a.common) :
    flag (addr (u64At m (a.state+a.start)) ^^^ addr (u64At m (a.base+a.start))) = ref m a := by
  have hg := startGood h
  have := h.shorter
  have es : a.stop-a.start = 8 := by unfold Args.stop; omega
  have eb : min a.common a.stop-a.start = 8 := by unfold Args.stop; omega
  have hz : ∀ x y : BitVec 64, x ^^^ y = 0 ↔ x = y := by intros; exact BitVec.xor_eq_zero_iff
  have inj (p q : Nat) : addr (u64At m p) = addr (u64At m q) ↔ u64At m p = u64At m q := by
    rw [← BitVec.toNat_inj, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (SeenSize.u64At_lt _ _),Nat.mod_eq_of_lt (SeenSize.u64At_lt _ _)]
  simp only [flag, hz, inj]
  simp only [Good,es,eb,true_and] at hg
  unfold u64At
  rw [← hg]

theorem Good.step (hg : Good m a i v) (hi : i < a.stop) :
    Good m a (i+1) (v ||| delta m a i) := by
  have hz (x y z : BitVec 64) : x ||| (y ^^^ z) = 0 ↔ x = 0 ∧ y = z := by
    exact BitVec.or_eq_zero_iff.trans (and_congr_right fun _ => BitVec.xor_eq_zero_iff)
  have hv (p : Nat) : (m (addr p)).zeroExtend 64 = addr (byteAt m p).toNat := by
    change _ = BitVec.ofNat 64 (m (addr p)).toNat
    rw [BitVec.ofNat_toNat]
  have hn (p : Nat) : (addr (byteAt m p).toNat).toNat = (byteAt m p).toNat := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := (byteAt m p).toNat_lt; omega)]
  have es : a.stop-i = a.stop-(i+1)+1 := by omega
  unfold Good at hg ⊢
  rw [← hg, es, readLE, delta]
  simp only [hz,hv]
  have byNat (x y : BitVec 64) : x = y ↔ x.toNat = y.toNat := BitVec.toNat_inj.symm
  simp only [← Nat.add_assoc]
  have sx := (byteAt m (a.state+i)).toNat_lt
  have bx := (byteAt m (a.base+i)).toNat_lt
  by_cases hb : i < a.common
  · have eb : min a.common a.stop-i = min a.common a.stop-(i+1)+1 := by omega
    rw [ite_eq_left hb,eb,readLE]
    simp only [byNat, hn]
    split <;> split <;> first | rfl | omega
  · rw [ite_eq_right hb,
      Nat.sub_eq_zero_of_le (show min a.common a.stop ≤ i by omega),
      Nat.sub_eq_zero_of_le (show min a.common a.stop ≤ i+1 by omega),readLE]
    simp only [byNat,hn,show (0 : BitVec 64).toNat = 0 by rfl,readLE]
    split <;> split <;> first | rfl | omega

theorem Good.finish (hg : Good m a a.stop v) : flag v = ref m a := by
  simpa only [Good, Nat.sub_self, Nat.sub_eq_zero_of_le (Nat.min_le_right a.common a.stop),
    readLE, and_true, flag] using hg

theorem flag_bound (w : BitVec 64) : flag w < 2^64 := by unfold flag; split <;> decide

def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  status = Status.OK ∧ HoldsU64 m' a.out (ref m a)

def spec : Spec Args where
  name := "lantern_db_differ"
  entry := Entry
  readable := fun _ a x => Readable a x
  writable := fun _ a x => Within a.out 8 x
  state := fun _ _ _ => False
  resourceFootprint := fun _ _ _ => False
  result := result
  sufficient := fun _ _ => True
  secret := fun _ a p => Data a p ∧ ¬Within a.range 24 p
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

end Lantern.Reference.DbDiffer
