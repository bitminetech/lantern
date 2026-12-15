import EthLib.Networking.Enr.Record
import LanternReference.AppNameIs
import LanternReference.U256Lo

namespace Lantern.Reference.NodeEnrPair

open Lantern.Models Lantern.Contract
open EthLib.Networking.Enr EthLib.Serialization.Rlp

structure Args where
  preset : Preset
  enr : Nat
  bytes : Nat
  query : Nat
  out : Nat
  size : Nat
  count : Nat
  len : Nat
  deriving DecidableEq, Repr

def argsList (a : Args) := [a.enr,a.bytes,a.query,a.out]

def Readable (a : Args) (p : Address) :=
  Within a.enr 3208 p ∨ Within a.bytes a.size p ∨ Within a.query 16 p

def row (a : Args) (i : Nat) := a.enr+136+24*i
def keyOff (m : Memory) (a : Args) (i : Nat) := u32At m (row a i)
def keyLen (m : Memory) (a : Args) (i : Nat) := u32At m (row a i+4)
def keyPtr (m : Memory) (a : Args) (i : Nat) := a.bytes+keyOff m a i
def valOff (m : Memory) (a : Args) (i : Nat) := u32At m (row a i+8)
def valLen (m : Memory) (a : Args) (i : Nat) := u32At m (row a i+12)
def kind (m : Memory) (a : Args) (i : Nat) := u32At m (row a i+16)
def descriptor (m : Memory) (a : Args) (i : Nat) := u64At m (row a i+8)

structure Entry (m : Memory) (a : Args) : Prop where
  enrFit : Fits a.enr 3208
  enrAligned : a.enr % 8 = 0
  bytesFit : Fits a.bytes a.size
  bytesAligned : a.bytes % 8 = 0
  queryFit : Fits a.query 16
  queryAligned : a.query % 8 = 0
  outFits : Fits a.out 8
  outAligned : a.out % 8 = 0
  apartEnr : Apart a.out 8 a.enr 3208
  apartBytes : Apart a.out 8 a.bytes a.size
  apartQuery : Apart a.out 8 a.query 16
  countEq : u64At m (a.enr+128) = a.count
  lenEq : u64At m a.query = a.len
  recordBound : a.size ≤ MAX_RECORD_SIZE
  pairBound : a.count ≤ 128
  shortKey : a.len ≤ 8
  keys : ∀ i < a.count, keyOff m a i + keyLen m a i ≤ a.size
  values : ∀ i < a.count, 0 < valOff m a i ∧ valOff m a i + valLen m a i ≤ a.size

def key (m : Memory) (a : Args) (i : Nat) :=
  AppNameIs.packed m (keyPtr m a i) (keyLen m a i)

def wanted (m : Memory) (a : Args) := AppNameIs.packed m (a.query+8) (u64At m a.query)

/-- ENR byte strings carry their exact payload. List contents are unobservable here. -/
def item (m : Memory) (a : Args) (i : Nat) : Item :=
  if kind m a i = 1 then .bytes (AppNameIs.packed m (a.bytes+valOff m a i) (valLen m a i))
  else .list []

def record (m : Memory) (a : Args) (is : List Nat) : Enr :=
  ⟨ByteArray.empty,0,is.map (fun i => (key m a i,item m a i))⟩

/-- ETHLIB selects the first pair. A byte string is projected to the offset and
length from that pair, allowing the caller to borrow the payload in place. -/
def lookup (m : Memory) (a : Args) (is : List Nat) :=
  match (record m a is).get (wanted m a) with
  | some (.bytes _) =>
    match is.find? (fun i => decide (key m a i = wanted m a)) with
    | some i => descriptor m a i
    | none => 0
  | _ => 0

def ref (m : Memory) (a : Args) :=
  lookup m a (List.range' 0 (u64At m (a.enr+128)))

theorem descriptor_eq (m : Memory) (a : Args) (i : Nat) :
    descriptor m a i = valOff m a i + 2^32 * valLen m a i := by
  simp only [descriptor,valOff,valLen,u64At,u32At,readLE,Nat.add_assoc,Nat.reduceAdd]
  omega

def hit (m : Memory) (a : Args) (i j : Nat) :=
  m (addr (keyPtr m a i+j)) = m (addr (a.query+8+j))

instance (m : Memory) (a : Args) (i j : Nat) : Decidable (hit m a i j) := by
  unfold hit;infer_instance

def matchesAt (m : Memory) (a : Args) (i : Nat) : Nat → Bool
  | 0 => true
  | j+1 => if hit m a i j then matchesAt m a i j else false

theorem matches_iff (m : Memory) (a : Args) (i n : Nat) :
    matchesAt m a i n = true ↔ ∀ j < n, hit m a i j := by
  induction n with
  | zero => simp [matchesAt]
  | succ n ih =>
    rw [matchesAt]
    by_cases h : hit m a i n
    · rw [ite_eq_left h,ih]
      exact ⟨fun e j hj => if q : j = n then q.symm ▸ h else e j (by omega),
        fun e j hj => e j (by omega)⟩
    · rw [ite_eq_right h]
      exact ⟨by intro hf; contradiction,fun e => (h (e n (by omega))).elim⟩

variable {m : Memory} {a : Args}

theorem key_eq (he : Entry m a) (i : Nat) :
    key m a i = wanted m a ↔ keyLen m a i = a.len ∧ matchesAt m a i a.len = true := by
  rw [key,wanted,he.lenEq,matches_iff]
  constructor
  · intro e
    have eq : keyLen m a i = a.len := by
      simpa [AppNameIs.packed,EthLib.Base.packBytes,ByteArray.size] using congrArg ByteArray.size e
    refine ⟨eq,fun j hj => ?_⟩
    rw [eq] at e
    have x := congrArg (fun b : ByteArray => b.data[j]?) e
    simp [AppNameIs.packed,EthLib.Base.packBytes,hj,byteAt] at x
    exact x
  · rintro ⟨eq,h⟩
    rw [eq]
    unfold AppNameIs.packed
    congr 1
    ext j hj
    simpa [byteAt,hit] using h j hj

def search (m : Memory) (a : Args) (i : Nat) : Nat → Nat
  | 0 => 0
  | n+1 =>
    if keyLen m a i = a.len ∧ matchesAt m a i a.len = true then
      if kind m a i = 1 then descriptor m a i else 0
    else search m a (i+1) n

theorem lookup_eq (he : Entry m a) (i n : Nat) :
    lookup m a (List.range' i n) = search m a i n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [search,← ih,List.range'_succ]
    by_cases h : key m a i = wanted m a
    · rw [ite_eq_left ((key_eq he i).mp h)]
      by_cases k : kind m a i = 1 <;>
        simp [lookup,record,Enr.get,List.find?,h,item,k]
    · rw [ite_eq_right (mt (key_eq he i).mpr h)]
      simp [lookup,record,Enr.get,List.find?,h]

theorem ref_eq (he : Entry m a) : ref m a = search m a 0 a.count := by
  rw [ref,he.countEq,lookup_eq he]

theorem searchBound (m : Memory) (a : Args) (i n : Nat) : search m a i n < 2^64 := by
  induction n generalizing i with
  | zero => exact Nat.zero_lt_succ _
  | succ n ih =>
    rw [search]
    split
    · split
      · exact U256Lo.u64At_lt m _
      · decide
    · exact ih _

def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  status = Status.OK ∧ HoldsU64 m' a.out (ref m a)

def spec : Spec Args where
  name := "lantern_node_enr_pair"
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

end Lantern.Reference.NodeEnrPair
