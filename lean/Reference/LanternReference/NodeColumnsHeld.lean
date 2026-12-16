import EthLib.Consensus.DataAvailability.Column
import LanternReference.ConsensusEquality
import LanternReference.SeenSize

namespace Lantern.Reference.NodeColumnsHeld

open Lantern.Models Lantern.Contract EthLib.Base

/-- The owner supplies the accessible record count, independently of the wire length. -/
structure Args where
  preset : Preset
  table : Nat
  root : Nat
  query : Nat
  out : Nat
  count : Nat
  deriving DecidableEq, Repr

def Args.stride (_ : Args) : Nat := 72
def argsList (a : Args) := [a.table,a.root,a.query,a.out]

def Readable (a : Args) (p : Address) :=
  Within a.table (a.count*a.stride) p ∨ Within a.query 200 p ∨ Within a.root 32 p

structure Entry (m : Memory) (a : Args) : Prop where
  tableAligned : a.table % 8 = 0
  tableFit : Fits a.table (a.count*a.stride)
  queryAligned : a.query % 8 = 0
  queryFit : Fits a.query 200
  rootAligned : a.root % 8 = 0
  rootFit : Fits a.root 32
  outAligned : a.out % 8 = 0
  outFits : Fits a.out 16
  apartTable : Apart a.out 16 a.table (a.count*a.stride)
  apartQuery : Apart a.out 16 a.query 200
  apartRoot : Apart a.out 16 a.root 32
  countEq : u64At m (a.query+8) = a.count

def atIndex (a : Args) (i : Nat) := a.table + i*a.stride

theorem countBound {m : Memory} {a : Args} (h : Entry m a) : a.count < 2^64 :=
  h.countEq ▸ SeenSize.u64At_lt m (a.query+8)

theorem nextIndex (a : Args) (i : Nat) :
    atIndex a i + a.stride = atIndex a (i+1) := by
  simp only [atIndex,Nat.succ_mul,Nat.add_assoc]

theorem alignedAt {m : Memory} {a : Args} (h : Entry m a) (i : Nat) :
    atIndex a i % 8 = 0 := by
  simp [atIndex,Nat.add_mod,Nat.mul_mod,h.tableAligned,Args.stride]

theorem word (m : Memory) (p : Nat) : (addr (u64At m p)).toNat = u64At m p :=
  Nat.mod_eq_of_lt (SeenSize.u64At_lt m p)


/-- A column is identified by its block root and ETHLIB column index. -/
def identifier (m : Memory) (p : Nat) :
    EthLib.Consensus.Root × EthLib.Consensus.DataAvailability.ColumnIndex :=
  (ConsensusEquality.root m p, ConsensusEquality.scalar m (p+32))

def matchesId (m : Memory) (a : Args) (k i : Nat) : Bool :=
  decide (ConsensusEquality.scalar m (atIndex a i + 56) = 2 ∧
    identifier m (atIndex a i) = (ConsensusEquality.root m a.root, UInt64.ofNat k))

def part (upper : Bool) : Nat := if upper then 1 else 0
def sample (m : Memory) (a : Args) (upper : Bool) :=
  addr (u64At m (a.query + (184 + 8 * part upper)))

/-- For each sampled column, test membership independently. Ordering, duplicate
    rows and indices outside the 128-column matrix do not affect the result. -/
def missing (m : Memory) (a : Args) (upper : Bool) (k : Nat) : Bool :=
  (sample m a upper).getLsbD k &&
    !(List.range a.count).any (matchesId m a (64 * part upper + k))

def refWord (m : Memory) (a : Args) (upper : Bool) : BitVec 64 :=
  (BitVec.ofBoolListLE ((List.range 64).map (missing m a upper))).cast (by simp)

def ref (m : Memory) (a : Args) : Nat × Nat :=
  ((refWord m a false).toNat, (refWord m a true).toNat)

def lane (m : Memory) (p q : Nat) := addr (u64At m p) ^^^ addr (u64At m q)

def rootDiff (m : Memory) (p q : Nat) :=
  ((lane m p q ||| lane m (p+8) (q+8)) ||| lane m (p+16) (q+16)) ||| lane m (p+24) (q+24)

def indexWord (m : Memory) (a : Args) (i : Nat) := addr (u64At m (atIndex a i + 32))

def diff (m : Memory) (a : Args) (i : Nat) : BitVec 64 :=
  rootDiff m (atIndex a i) a.root ||| (addr (u64At m (atIndex a i + 56)) ^^^ 2#64)

def mismatch (m : Memory) (a : Args) (i : Nat) (upper : Bool) : BitVec 64 :=
  diff m a i ||| ((indexWord m a i >>> (6 : Nat)) ^^^ addr (part upper))

def bit (m : Memory) (a : Args) (i : Nat) (upper : Bool) : BitVec 64 :=
  (if mismatch m a i upper = 0#64 then 1#64 else 0#64) <<< ((indexWord m a i).toNat % 64)

def collect (m : Memory) (a : Args) (upper : Bool) : Nat → Nat → BitVec 64 → BitVec 64
  | _, 0, acc => acc
  | i, n+1, acc => collect m a upper (i+1) n (acc ||| bit m a i upper)

def answer (m : Memory) (a : Args) (lo hi : BitVec 64) : Nat × Nat :=
  (((lo ^^^ BitVec.allOnes 64) &&& sample m a false).toNat,
   ((hi ^^^ BitVec.allOnes 64) &&& sample m a true).toNat)

def search (m : Memory) (a : Args) (i n : Nat) (lo hi : BitVec 64) :=
  answer m a (collect m a false i n lo) (collect m a true i n hi)

theorem scalar_nat (m : Memory) (p : Nat) : (ConsensusEquality.scalar m p).toNat = u64At m p := by
  rw [ConsensusEquality.scalar,SeenSize.ethRead_eq]
  exact UInt64.toNat_ofNat_of_lt' (SeenSize.u64At_lt _ _)

theorem lane_zero (m : Memory) (p q : Nat) : lane m p q = 0#64 ↔ u64At m p = u64At m q := by
  rw [lane,BitVec.xor_eq_zero_iff,← BitVec.toNat_inj,word,word]

theorem root_zero (m : Memory) (p q : Nat) :
    rootDiff m p q = 0#64 ↔ ConsensusEquality.root m p = ConsensusEquality.root m q := by
  simp only [rootDiff,BitVec.or_eq_zero_iff,lane_zero,ConsensusEquality.root_eq,
    ConsensusEquality.words,Bool.and_eq_true,decide_eq_true_eq,and_true,and_assoc,Nat.add_assoc]
  <;> rfl

theorem valid_iff (m : Memory) (a : Args) (i : Nat) (u : Bool) :
    mismatch m a i u = 0#64 ↔
      ConsensusEquality.root m (atIndex a i) = ConsensusEquality.root m a.root ∧
      ConsensusEquality.scalar m (atIndex a i + 56) = 2 ∧ (indexWord m a i).toNat / 64 = part u := by
  have hu : (addr (part u)).toNat = part u := by cases u <;> rfl
  rw [mismatch,diff,BitVec.or_eq_zero_iff,BitVec.or_eq_zero_iff,root_zero,BitVec.xor_eq_zero_iff,
    BitVec.xor_eq_zero_iff,← BitVec.toNat_inj,word,← BitVec.toNat_inj,BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow,hu,← UInt64.toNat_inj,scalar_nat,and_assoc]
  rfl

theorem bit_iff (m : Memory) (a : Args) (u : Bool) (k i : Nat) (hk : k < 64) :
    (bit m a i u).getLsbD k = true ↔ matchesId m a (64 * part u + k) i = true := by
  have hindex : (indexWord m a i).toNat = (ConsensusEquality.scalar m (atIndex a i + 32)).toNat := by
    rw [indexWord,word,scalar_nat]
  have hu : part u ≤ 1 := by cases u <;> decide
  have hmatch : matchesId m a (64 * part u + k) i = true ↔
      mismatch m a i u = 0#64 ∧ (indexWord m a i).toNat % 64 = k := by
    rw [valid_iff,matchesId,decide_eq_true_eq,hindex]
    simp only [identifier,Prod.mk.injEq]
    rw [← UInt64.toNat_inj (a := ConsensusEquality.scalar m (atIndex a i + 32)),
        UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size;omega)]
    constructor
    · rintro ⟨st,rt,h⟩
      exact ⟨⟨rt,st,by omega⟩,by omega⟩
    · rintro ⟨⟨rt,st,h⟩,h'⟩
      exact ⟨st,rt,by omega⟩
  rw [hmatch,bit]
  by_cases hit : mismatch m a i u = 0#64
  · simp [hit,hk]
    omega
  · simp [hit]

theorem collect_iff (m : Memory) (a : Args) (u : Bool) (k i n : Nat) (hk : k < 64) (acc : BitVec 64) :
    (collect m a u i n acc).getLsbD k = true ↔ acc.getLsbD k = true ∨
      (List.range' i n).any (matchesId m a (64 * part u + k)) = true := by
  induction n generalizing i acc with
  | zero => simp [collect]
  | succ n ih =>
    rw [collect, ih, BitVec.getLsbD_or, Bool.or_eq_true, bit_iff _ _ _ _ _ hk, List.range'_succ,
      List.any_cons, Bool.or_eq_true, or_assoc]

theorem refWord_eq (m : Memory) (a : Args) (u : Bool) :
    refWord m a u = (collect m a u 0 a.count 0 ^^^ BitVec.allOnes 64) &&& sample m a u := by
  rw [BitVec.eq_of_getLsbD_eq_iff]
  intro k hk
  have h : (collect m a u 0 a.count 0).getLsbD k =
      (List.range a.count).any (matchesId m a (64 * part u + k)) := by
    apply Bool.eq_iff_iff.mpr
    rw [collect_iff _ _ _ _ _ _ hk]
    simp [List.range_eq_range']
  rw [refWord, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE, BitVec.getLsbD_and,
    BitVec.getLsbD_xor, BitVec.getLsbD_allOnes, h]
  simp [List.getD,hk,missing,Bool.and_comm]

theorem ref_eq {m : Memory} {a : Args} (_he : Entry m a) :
    ref m a = search m a 0 a.count 0 0 := by
  rw [ref,refWord_eq,refWord_eq]
  rfl

theorem empty (m : Memory) (a : Args) (i : Nat) (lo hi : BitVec 64) :
    search m a i 0 lo hi = answer m a lo hi := rfl

theorem more (m : Memory) (a : Args) (i n : Nat) (lo hi : BitVec 64) :
    search m a i (n+1) lo hi =
      search m a (i+1) n (lo ||| bit m a i false) (hi ||| bit m a i true) := rfl

def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  status = Status.OK ∧ HoldsU64 m' a.out (ref m a).1 ∧ HoldsU64 m' (a.out+8) (ref m a).2

def spec : Spec Args where
  name := "lantern_node_columns_held"
  entry := Entry
  readable := fun _ a x => Readable a x
  writable := fun _ a x => Within a.out 16 x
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

end Lantern.Reference.NodeColumnsHeld
