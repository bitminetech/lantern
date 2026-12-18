import EthLib.Consensus.Gossip.Operations
import LanternReference.GetMaxPayloadGasLimit
import LanternReference.SeenSize

namespace Lantern.Reference.ProduceTakesSlashing

open Lantern.Models Lantern.Contract
open EthLib.Consensus (AttesterSlashing ProposerSlashing ValidatorIndex slashableIndices)

structure Record where
  kind : Nat
  size : Nat
  proposer : Nat
  deriving DecidableEq, Repr

def stride (r : Record) := 16 + roundUp8 r.size

def used : List Record → Nat
  | [] => 0
  | r::rs => stride r + used rs

def clashes (x : Nat) : List Record → Bool
  | [] => false
  | r::rs => if r.kind = 5 ∧ r.proposer = x then true else clashes x rs

/-- Only the fields used by this decision are constrained. In particular, unrelated
record payloads, attestation data, signatures and previous flag bytes are arbitrary. -/
def Records (m : Memory) : Nat → List Record → Prop
  | _, [] => True
  | p, r::rs =>
      u64At m p = r.kind ∧ u64At m (p+8) = r.size ∧
      (r.kind = 5 → 16 ≤ r.size ∧ u64At m (p+24) = r.proposer) ∧
      Records m (p+stride r) rs

def Indices (m : Memory) : Nat → List Nat → Prop
  | _, [] => True
  | p, x::xs => u64At m p = x ∧ Indices m (p+8) xs

structure Args where
  bytes : Nat
  lengths : Nat
  records : Nat
  out : Nat
  size : Nat
  firstOffset : Nat
  mid : Nat
  inside1 : Nat
  inside2 : Nat
  first : List Nat
  second : List Nat
  draft : List Record
  deriving DecidableEq, Repr

def argsList (a : Args) := [a.bytes,a.lengths,a.records,a.out]

def outer (a : Args) : Prop :=
  464 ≤ a.size ∧ a.size % 8 = 0 ∧ a.firstOffset = 8 ∧ 236 ≤ a.mid ∧ a.mid % 8 = 4 ∧
  a.mid + 228 ≤ a.size
instance (a : Args) : Decidable (outer a) := by unfold outer;infer_instance

def framed (a : Args) : Prop := outer a ∧ a.inside1 = 228 ∧ a.inside2 = 228
instance (a : Args) : Decidable (framed a) := by unfold framed;infer_instance

def Readable (a : Args) (p : Address) :=
  Within a.bytes a.size p ∨ Within a.lengths 16 p ∨ Within a.records (used a.draft) p

structure Entry (m : Memory) (a : Args) : Prop where
  bytesFit : Fits a.bytes a.size
  lengthsFit : Fits a.lengths 16
  recordsFit : Fits a.records (used a.draft)
  outFits : Fits a.out 8
  bytesAligned : a.bytes % 8 = 0
  lengthsAligned : a.lengths % 8 = 0
  recordsAligned : a.records % 8 = 0
  outAligned : a.out % 8 = 0
  apartBytes : Apart a.out 8 a.bytes a.size
  apartLengths : Apart a.out 8 a.lengths 16
  apartRecords : Apart a.out 8 a.records (used a.draft)
  small : a.size < 2^32
  draftSmall : used a.draft < 2^32
  sizeEq : u64At m a.lengths = a.size
  usedEq : u64At m (a.lengths+8) = used a.draft
  validDraft : Records m a.records a.draft
  offsets : 464 ≤ a.size → u32At m a.bytes = a.firstOffset ∧ u32At m (a.bytes+4) = a.mid
  inner : outer a → u32At m (a.bytes+8) = a.inside1 ∧ u32At m (a.bytes+a.mid) = a.inside2
  lists : framed a → a.mid = 236 + 8*a.first.length ∧
    a.size = a.mid + 228 + 8*a.second.length ∧ Indices m (a.bytes+236) a.first ∧
    Indices m (a.bytes+(a.mid+228)) a.second

/-- The initial fuel is the combined length. Every recursive edge consumes at
least one element. -/
def merge (rs : List Record) : Nat → List Nat → List Nat → Bool
  | 0, _, _ => false
  | _+1, [], _ => false
  | _+1, _::_, [] => false
  | n+1, x::xs, y::ys =>
    if x < y then merge rs n xs (y::ys)
    else if y < x then merge rs n (x::xs) ys
    else if clashes x rs then merge rs n xs ys else true

def choose (a : Args) := merge a.draft (a.first.length+a.second.length) a.first a.second
def ref (a : Args) : Nat := if framed a ∧ choose a = true then 1 else 0

theorem bound (a : Args) : ref a < 2^64 := by unfold ref;split <;> decide

theorem clashes_iff (x : Nat) (rs : List Record) :
    clashes x rs = true ↔ ∃ r ∈ rs, r.kind = 5 ∧ r.proposer = x := by
  induction rs with
  | nil => simp [clashes]
  | cons r rs ih =>
    rw [clashes]
    simp only [List.mem_cons,exists_eq_or_imp,← ih]
    split <;> simp_all

theorem merge_iff (rs : List Record) (n : Nat) (xs ys : List Nat)
    (fuel : xs.length+ys.length ≤ n) (left : xs.Pairwise (· < ·)) (right : ys.Pairwise (· < ·)) :
    merge rs n xs ys = true ↔ ∃ x ∈ xs, x ∈ ys ∧ clashes x rs = false := by
  induction n generalizing xs ys with
  | zero =>
    have : xs = [] := List.length_eq_zero_iff.mp (by omega)
    simp [merge,this]
  | succ n ih =>
    cases xs with
    | nil => simp [merge]
    | cons x xs =>
      cases ys with
      | nil => simp [merge]
      | cons y ys =>
        obtain ⟨lx,sx⟩ := List.pairwise_cons.mp left
        obtain ⟨ly,sy⟩ := List.pairwise_cons.mp right
        simp only [List.length_cons] at fuel
        rw [merge]
        split
        next h =>
          rw [ih _ _ (by simp only [List.length_cons];omega) sx right]
          constructor
          · rintro ⟨z,hz,w⟩;exact ⟨z,List.mem_cons_of_mem _ hz,w⟩
          · rintro ⟨z,hz,hz',w⟩
            rcases List.mem_cons.mp hz with rfl|hz
            · rcases List.mem_cons.mp hz' with h'|h'
              · omega
              · have := ly _ h';omega
            · exact ⟨z,hz,hz',w⟩
        next =>
          split
          next h =>
            rw [ih _ _ (by simp only [List.length_cons];omega) left sy]
            constructor
            · rintro ⟨z,hz,hz',w⟩;exact ⟨z,hz,List.mem_cons_of_mem _ hz',w⟩
            · rintro ⟨z,hz,hz',w⟩
              rcases List.mem_cons.mp hz' with rfl|hz'
              · rcases List.mem_cons.mp hz with h'|h'
                · omega
                · have := lx _ h';omega
              · exact ⟨z,hz,hz',w⟩
          next =>
            have : y = x := by omega
            subst y
            split
            next h =>
              rw [ih _ _ (by omega) sx sy]
              constructor
              · rintro ⟨z,hz,hz',w⟩
                exact ⟨z,List.mem_cons_of_mem _ hz,List.mem_cons_of_mem _ hz',w⟩
              · rintro ⟨z,hz,hz',w⟩
                have ne : z ≠ x := by intro he;rw [he,h] at w;contradiction
                exact ⟨z,(List.mem_cons.mp hz).resolve_left ne,(List.mem_cons.mp hz').resolve_left ne,w⟩
            next h => exact iff_of_true rfl ⟨x,by simp,by simp,by simpa using h⟩

/-- On the sorted indices of a valid indexed attestation, the scan is precisely
ETHLIB's slashable set minus proposers already covered by draft records. -/
theorem corresponds {p f} (a : Args) (s : AttesterSlashing p f) (drafted : List ProposerSlashing)
    (hf : framed a) (ls : a.first.Pairwise (· < ·)) (rs : a.second.Pairwise (· < ·))
    (l : s.attestation1.attestingIndices.data.toList.map UInt64.toNat = a.first)
    (r : s.attestation2.attestingIndices.data.toList.map UInt64.toNat = a.second)
    (hd : ∀ x, (∃ d ∈ drafted, d.signedHeader1.message.proposerIndex.toNat = x) ↔
      ∃ recd ∈ a.draft, recd.kind = 5 ∧ recd.proposer = x) :
    ref a = 1 ↔ ∃ i ∈ slashableIndices s, ∀ d ∈ drafted, d.signedHeader1.message.proposerIndex ≠ i := by
  have test : ref a = 1 ↔ choose a = true := by unfold ref;cases h : choose a <;> simp [hf]
  rw [test]
  simp only [choose,
    merge_iff _ _ _ _ (Nat.le_refl _) ls rs,slashableIndices,List.mem_eraseDups,
    List.mem_filter,List.contains_iff_mem]
  constructor
  · rintro ⟨x,hx,hy,hc⟩
    rw [← l,List.mem_map] at hx
    rw [← r,List.mem_map] at hy
    obtain ⟨i,hi,rfl⟩ := hx
    obtain ⟨j,hj,he⟩ := hy
    have : j = i := UInt64.toNat_inj.mp he
    subst j
    refine ⟨i,⟨hi,hj⟩,?_⟩
    intro d hd' eq
    have h := (clashes_iff _ _).mpr ((hd _).mp ⟨d,hd',congrArg UInt64.toNat eq⟩)
    rw [h] at hc;contradiction
  · rintro ⟨i,⟨hi,hj⟩,hc⟩
    refine ⟨i.toNat,l ▸ List.mem_map_of_mem hi,r ▸ List.mem_map_of_mem hj,?_⟩
    cases h : clashes i.toNat a.draft with
    | false => rfl
    | true =>
      obtain ⟨d,hd',he⟩ := (hd _).mpr ((clashes_iff _ _).mp h)
      exact (hc d hd' (UInt64.toNat_inj.mp he)).elim

def result (_ : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  status = Status.OK ∧ HoldsU64 m' a.out (ref a)

def spec : Spec Args where
  name := "lantern_produce_takes_slashing"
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

end Lantern.Reference.ProduceTakesSlashing
