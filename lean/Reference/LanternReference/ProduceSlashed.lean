import LanternReference.ProduceInSlashing

namespace Lantern.Reference.ProduceSlashed
open Lantern.Models Lantern.Contract
open EthLib.Consensus (AttesterSlashing ProposerSlashing ValidatorIndex slashableIndices)

structure Record where
  kind : Nat
  size : Nat
  proposer : ValidatorIndex
  first : List ValidatorIndex
  second : List ValidatorIndex
  deriving Inhabited, DecidableEq

def stride (r : Record) := 16 + roundUp8 r.size

def used : List Record → Nat
  | [] => 0
  | r :: rs => stride r + used rs

structure Args where
  index : Nat
  records : Nat
  length : Nat
  out : Nat
  key : ValidatorIndex
  draft : List Record
  deriving DecidableEq

def argsList (a : Args) := [a.index,a.records,a.length,a.out]

def child (a : Args) (p : Nat) (r : Record) : ProduceInSlashing.Args :=
  ⟨a.index,p,a.out,r.first.length,r.second.length⟩

def Readable (a : Args) (q : Address) : Prop :=
  Within a.index 8 q ∨ Within a.records (used a.draft) q ∨ Within a.length 8 q

/-- Public record data. The index lists may be empty, unsorted or contain
duplicates. No assumption is made about ignored records or padding. -/
structure Encoded (m : Memory) (a : Args) (p : Nat) (r : Record) : Prop where
  kind : u64At m p = r.kind
  size : u64At m (p+8) = r.size
  proposer : r.kind = 5 → 16 ≤ r.size ∧ u64At m (p+24) = r.proposer.toNat
  attester : r.kind = 6 →
    let c := child a p r
    r.size = ProduceInSlashing.total c ∧
    u32At m (p+16) = 8 ∧ u32At m (p+16+4) = ProduceInSlashing.mid c ∧
    u32At m (p+16+8) = 228 ∧ u32At m (p+16+ProduceInSlashing.mid c) = 228 ∧
    ProduceInSlashing.indices m c 236 c.first = r.first ∧
    ProduceInSlashing.indices m c (ProduceInSlashing.mid c+228) c.second = r.second

def Records (m : Memory) (a : Args) : Nat → List Record → Prop
  | _, [] => True
  | p, r :: rs => Encoded m a p r ∧ Records m a (p+stride r) rs

structure Entry (m : Memory) (a : Args) : Prop where
  indexFit : Fits a.index 8
  recordsFit : Fits a.records (used a.draft)
  lengthFit : Fits a.length 8
  outFit : Fits a.out 8
  indexAligned : a.index % 8 = 0
  recordsAligned : a.records % 8 = 0
  lengthAligned : a.length % 8 = 0
  outAligned : a.out % 8 = 0
  apartIndex : Apart a.out 8 a.index 8
  apartRecords : Apart a.out 8 a.records (used a.draft)
  apartLength : Apart a.out 8 a.length 8
  small : used a.draft < 2^32
  indexEq : u64At m a.index = a.key.toNat
  lengthEq : u64At m a.length = used a.draft
  recordsEq : Records m a a.records a.draft

def hit (k : ValidatorIndex) (r : Record) :=
  if r.kind = 5 then decide (r.proposer = k)
  else if r.kind = 6 then decide (k ∈ r.first ∧ k ∈ r.second) else false

def search (k : ValidatorIndex) (rs : List Record) : Bool := rs.any (hit k)
def ref (a : Args) : Nat := (search a.key a.draft).toNat

theorem attester_iff {p f} (s : AttesterSlashing p f) (k : ValidatorIndex) (r : Record)
    (kind : r.kind = 6) (l : s.attestation1.attestingIndices.data.toList = r.first)
    (u : s.attestation2.attestingIndices.data.toList = r.second) :
    hit k r = true ↔ k ∈ slashableIndices s := by
  simp [hit,kind,slashableIndices,l,u,List.mem_eraseDups]

theorem proposer_iff (s : ProposerSlashing) (k : ValidatorIndex) (r : Record)
    (kind : r.kind = 5) (p : s.signedHeader1.message.proposerIndex = r.proposer) :
    hit k r = true ↔ s.signedHeader1.message.proposerIndex = k := by
  simp [hit,kind,p]

theorem corresponds (a : Args) :
    ref a = 1 ↔ ∃ r ∈ a.draft, hit a.key r = true := by
  rw [ref,search,← List.any_eq_true]
  cases a.draft.any (hit a.key) <;> decide

def result (_ : Memory) (a : Args) (v : Nat) (b : Memory) :=
  v = Status.OK ∧ HoldsU64 b a.out (ref a)

def cost : List Record → Nat
  | [] => 0
  | r::rs => 80 + (if r.kind = 6 then 10*(r.first.length + r.second.length) else 0) + cost rs

def budget (a : Args) := 96 + cost a.draft

def spec : Spec Args where
  name := "lantern_produce_slashed"
  entry := Entry
  readable := fun _ => Readable
  writable := fun _ a => Within a.out 8
  state := fun _ _ _ => False
  resourceFootprint := fun _ _ _ => False
  result := result
  sufficient := fun _ _ => True
  secret := fun _ _ _ => False
  callees := ["lantern_produce_in_slashing"]
  effects := fun _ _ _ es => es = []
  stackBound
    | .x86_64, _, _ => 104
    | _, _, _ => 96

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

end Lantern.Reference.ProduceSlashed
