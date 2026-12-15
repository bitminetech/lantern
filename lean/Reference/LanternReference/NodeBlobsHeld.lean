import EthLib.Consensus.DataAvailability.Blob
import LanternReference.ConsensusEquality
import LanternReference.SeenSize

namespace Lantern.Reference.NodeBlobsHeld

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
  Within a.table (a.count*a.stride) p ∨ Within a.query 16 p ∨ Within a.root 32 p

def wanted (m : Memory) (a : Args) := u64At m a.query

structure Entry (m : Memory) (a : Args) : Prop where
  tableAligned : a.table % 8 = 0
  tableFit : Fits a.table (a.count*a.stride)
  queryAligned : a.query % 8 = 0
  queryFit : Fits a.query 16
  rootAligned : a.root % 8 = 0
  rootFit : Fits a.root 32
  outAligned : a.out % 8 = 0
  outFits : Fits a.out 8
  apartTable : Apart a.out 8 a.table (a.count*a.stride)
  apartQuery : Apart a.out 8 a.query 16
  apartRoot : Apart a.out 8 a.root 32
  countEq : u64At m (a.query+8) = a.count
  positive : 0 < wanted m a
  maxCount : wanted m a ≤ 64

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


def identifier (m : Memory) (p : Nat) : EthLib.Consensus.BlobIdentifier :=
  ⟨ConsensusEquality.root m p, ConsensusEquality.scalar m (p+32)⟩

def matchesId (m : Memory) (a : Args) (k i : Nat) : Bool :=
  decide (ConsensusEquality.scalar m (atIndex a i + 56) = 2 ∧
    identifier m (atIndex a i) = (⟨ConsensusEquality.root m a.root, UInt64.ofNat k⟩ :
      EthLib.Consensus.BlobIdentifier))

/-- Membership uses the Beacon Chain's full BlobIdentifier. The cache status
    records prior validation, independently of the table's order and duplicates. -/
def ref (m : Memory) (a : Args) : Nat :=
  if (List.range (ConsensusEquality.scalar m a.query).toNat).all fun k =>
      (List.range a.count).any (matchesId m a k) then 1 else 0

def lane (m : Memory) (p q : Nat) := addr (u64At m p) ^^^ addr (u64At m q)

def rootDiff (m : Memory) (p q : Nat) :=
  ((lane m p q ||| lane m (p+8) (q+8)) ||| lane m (p+16) (q+16)) ||| lane m (p+24) (q+24)

def indexWord (m : Memory) (a : Args) (i : Nat) := addr (u64At m (atIndex a i + 32))

def mismatch (m : Memory) (a : Args) (i : Nat) : BitVec 64 :=
  (rootDiff m (atIndex a i) a.root ||| (addr (u64At m (atIndex a i + 56)) ^^^ 2#64)) |||
    (indexWord m a i >>> (6 : Nat))

def bit (m : Memory) (a : Args) (i : Nat) : BitVec 64 :=
  (if mismatch m a i = 0#64 then 1#64 else 0#64) <<< ((indexWord m a i).toNat % 64)

def collect (m : Memory) (a : Args) : Nat → Nat → BitVec 64 → BitVec 64
  | _, 0, acc => acc
  | i, n+1, acc => collect m a (i+1) n (acc ||| bit m a i)

def mask (m : Memory) (a : Args) := BitVec.allOnes 64 >>> (64 - wanted m a)
def answer (m : Memory) (a : Args) (v : BitVec 64) : Nat :=
  if v &&& mask m a = mask m a then 1 else 0
def search (m : Memory) (a : Args) (i n : Nat) (acc : BitVec 64) :=
  answer m a (collect m a i n acc)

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

theorem valid_iff (m : Memory) (a : Args) (i : Nat) :
    mismatch m a i = 0#64 ↔
      ConsensusEquality.root m (atIndex a i) = ConsensusEquality.root m a.root ∧
      ConsensusEquality.scalar m (atIndex a i + 56) = 2 ∧ (indexWord m a i).toNat < 64 := by
  rw [mismatch,BitVec.or_eq_zero_iff,BitVec.or_eq_zero_iff,root_zero,BitVec.xor_eq_zero_iff,
    ← BitVec.toNat_inj,word,← BitVec.toNat_inj,BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow,← UInt64.toNat_inj,scalar_nat,and_assoc]
  change (_ ∧ _ = 2 ∧ _ / 64 = 0) ↔ (_ ∧ _ = 2 ∧ _)
  simp only [Nat.div_eq_zero_iff,show (64 : Nat) ≠ 0 by decide,false_or]

theorem bit_iff (m : Memory) (a : Args) (k i : Nat) (hk : k < 64) :
    (bit m a i).getLsbD k = true ↔ matchesId m a k i = true := by
  have hindex : (indexWord m a i).toNat = (identifier m (atIndex a i)).index.toNat := by
    rw [indexWord,word,identifier]
    exact (scalar_nat _ _).symm
  have hmatch : matchesId m a k i = true ↔
      mismatch m a i = 0#64 ∧ (indexWord m a i).toNat = k := by
    rw [valid_iff,matchesId,decide_eq_true_eq,hindex]
    simp only [identifier,EthLib.Consensus.BlobIdentifier.mk.injEq]
    rw [← UInt64.toNat_inj (a := ConsensusEquality.scalar m (atIndex a i + 32)),
        UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size;omega)]
    constructor
    · rintro ⟨st,rt,h⟩
      exact ⟨⟨rt,st,h ▸ hk⟩,h⟩
    · rintro ⟨⟨rt,st,_⟩,h⟩
      exact ⟨st,rt,h⟩
  rw [hmatch,bit]
  by_cases hit : mismatch m a i = 0#64
  · have hi := ((valid_iff m a i).mp hit).2.2
    simp [hit,hk,Nat.mod_eq_of_lt hi]
    omega
  · simp [hit]

theorem collect_iff (m : Memory) (a : Args) (k i n : Nat) (hk : k < 64) (acc : BitVec 64) :
    (collect m a i n acc).getLsbD k = true ↔ acc.getLsbD k = true ∨
      (List.range' i n).any (matchesId m a k) = true := by
  induction n generalizing i acc with
  | zero => simp [collect]
  | succ n ih =>
    rw [collect, ih, BitVec.getLsbD_or, Bool.or_eq_true, bit_iff _ _ _ _ hk, List.range'_succ,
      List.any_cons, Bool.or_eq_true, or_assoc]

theorem mask_bit {m : Memory} {a : Args} (he : Entry m a) (k : Nat) :
    (mask m a).getLsbD k = true ↔ k < wanted m a := by
  have h := he.maxCount
  rw [mask,BitVec.getLsbD_ushiftRight,BitVec.getLsbD_allOnes,decide_eq_true_eq]
  omega

theorem covers {m : Memory} {a : Args} (he : Entry m a) (v : BitVec 64) :
    v &&& mask m a = mask m a ↔ ∀ k < wanted m a, v.getLsbD k = true := by
  rw [BitVec.eq_of_getLsbD_eq_iff]
  constructor
  · intro h k hk
    have h' := h k (Nat.lt_of_lt_of_le hk he.maxCount)
    simpa only [BitVec.getLsbD_and,(mask_bit he k).mpr hk,Bool.and_true] using h'
  · intro h k _
    rw [BitVec.getLsbD_and]
    cases hm : (mask m a).getLsbD k with
    | false => simp
    | true => rw [h k ((mask_bit he k).mp hm)];rfl

theorem ref_eq {m : Memory} {a : Args} (he : Entry m a) :
    ref m a = search m a 0 a.count 0 := by
  have h : (List.range (wanted m a)).all
      (fun k => (List.range a.count).any (matchesId m a k)) = true ↔
      collect m a 0 a.count 0 &&& mask m a = mask m a := by
    rw [List.all_eq_true,covers he]
    simp only [List.mem_range]
    apply forall_congr'
    intro k
    apply forall_congr'
    intro hk
    rw [collect_iff m a k _ _ (Nat.lt_of_lt_of_le hk he.maxCount)]
    simp [List.range_eq_range']
  rw [ref,scalar_nat,search,answer]
  simp only [← show wanted m a = u64At m a.query from rfl,h]

theorem empty (m : Memory) (a : Args) (i : Nat) (acc : BitVec 64) :
    search m a i 0 acc = answer m a acc := rfl

theorem more (m : Memory) (a : Args) (i n : Nat) (acc : BitVec 64) :
    search m a i (n+1) acc = search m a (i+1) n (acc ||| bit m a i) := rfl

theorem leftShift {m : Memory} {a : Args} (he : Entry m a) :
    (64#64 - addr (wanted m a)).toNat % 64 = 64 - wanted m a := by
  have hp := he.positive
  have hb := he.maxCount
  have hw : (addr (wanted m a)).toNat = wanted m a := word m a.query
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def,hw];exact hb),hw]
  exact Nat.mod_eq_of_lt (by change 64 - wanted m a < 64;omega)

theorem answer_lt (m : Memory) (a : Args) (v : BitVec 64) : answer m a v < 2^64 := by
  unfold answer
  split <;> decide

def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  status = Status.OK ∧ HoldsU64 m' a.out (ref m a)

def spec : Spec Args where
  name := "lantern_node_blobs_held"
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

end Lantern.Reference.NodeBlobsHeld
