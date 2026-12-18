import LanternReference.PubkeyLookup
import LanternReference.ConsensusEquality
import LanternReference.GetMaxPayloadGasLimit
import LanternReference.SeenSize

namespace Lantern.Reference.KeySumScan

open Lantern.Models Lantern.Contract

structure Args where
  view : Nat
  cached : Nat
  out : Nat
  deriving DecidableEq, Repr

def argsList (a : Args) := [a.view,a.cached,a.out]
def cell (a : Args) (i : Nat) := a.out+i*8

structure Entry (_ : Memory) (a : Args) : Prop where
  viewAligned : a.view % 8 = 0
  viewFit : Fits a.view 48
  cachedAligned : a.cached % 8 = 0
  cachedFit : Fits a.cached 56
  outAligned : a.out % 8 = 0
  outFit : Fits a.out 8
  apart : Apart a.out 8 a.view 48
  separate : Apart a.out 8 a.cached 56

def Readable (a : Args) (p : Address) := Within a.view 48 p ∨ Within a.cached 56 p
def Writable (a : Args) (p : Address) := Within a.out 8 p

/-- A cache status belongs to the member only when all 48 key bytes match.
Zero means that the caller must collect this index for a cache fill. -/
def ref (m : Memory) (a : Args) (_ : Nat) :=
  if PubkeyLookup.pubkey m a.view = PubkeyLookup.pubkey m (a.cached+8)
  then SeenSize.ethRead m a.cached 8 else 0

/-- The two passes count and then emit exactly the same missing indices.
Out-of-range indices and invalid matching entries abort before publication. -/
def collect (m : Memory) (entry : Nat → Args) (limit : Nat) : List Nat → Option (List Nat)
  | [] => some []
  | i :: rest =>
    if i ≥ limit then none else
    match ref m (entry i) 0 with
    | 0 => (collect m entry limit rest).map (i :: ·)
    | 1 => collect m entry limit rest
    | _ => none

theorem members (m : Memory) (entry : Nat → Args) (limit : Nat) (xs ys : List Nat)
    (h : collect m entry limit xs = some ys) :
    ys = xs.filter (fun i => decide (ref m (entry i) 0 = 0)) ∧
    ∀ i ∈ xs, i < limit ∧ ref m (entry i) 0 ≤ 1 := by
  induction xs generalizing ys with
  | nil => simp [collect] at h; simp [h]
  | cons x xs ih =>
    rw [collect] at h
    by_cases hi : x ≥ limit
    · simp [hi] at h
    have lt : x < limit := by omega
    rw [ite_eq_right hi] at h
    cases hx : ref m (entry x) 0 with
    | zero =>
      rw [hx] at h
      cases htail : collect m entry limit xs with
      | none => simp [htail] at h
      | some zs =>
        obtain ⟨hz,hs⟩ := ih zs htail
        simp [htail] at h
        subst ys
        simp [hx,hz,lt]
        exact hs
    | succ n =>
      rw [hx] at h
      cases n with
      | zero =>
        obtain ⟨hz,hs⟩ := ih ys h
        simp [hx,hz,lt]
        exact hs
      | succ k => contradiction

def result (m : Memory) (a : Args) (st : Nat) (f : Memory) :=
  st = Status.OK ∧ ∀ i < 1, HoldsU64 f (cell a i) (ref m a i)

def spec : Spec Args where
  name := "lantern_key_sum_scan"
  entry := Entry
  readable := fun _ => Readable
  writable := fun _ => Writable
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

abbrev ControlTrace (machine : Machine Args)
    (executed : machine.Env → machine.Final → List Address → Prop) : Prop :=
  ∀ (e₁ e₂ : machine.Env) (m₁ m₂ : Memory) (a : Args) (f₁ f₂ : machine.Final)
    (pcs₁ pcs₂ : List Address), Entry m₁ a → Entry m₂ a →
    machine.admissible e₁ m₁ a → machine.admissible e₂ m₂ a → machine.samePublic e₁ e₂ →
    (∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) →
    executed e₁ f₁ pcs₁ → executed e₂ f₂ pcs₂ → pcs₁ = pcs₂

variable {a : Args} {m m' m'' : Memory}

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro m a st f _ _ h
  rw [show st = Status.OK from h.1]
  decide



theorem fieldFit {p off len : Nat} (fit : Fits p len) (h : off+8 ≤ len) : Fits (p+off) 8 := by
  unfold Fits at *
  omega

theorem fieldAligned {p off : Nat} (align : p%8 = 0) (h : off%8 = 0) : (p+off)%8 = 0 := by
  rw [Nat.add_mod,align,h]

theorem fieldRead {p off len : Nat} (h : off+8 ≤ len) {q : Address} (hp : Within (p+off) 8 q) :
    Within p len q := by
  unfold Within at *;omega

theorem Entry.wordFit (he : Entry m a) {i : Nat} (hi : i < 1) : Fits (cell a i) 8 := by
  have := he.outFit
  simp only [Fits,cell] at *
  omega

theorem Entry.wordAligned (he : Entry m a) (i : Nat) : (cell a i) % 8 = 0 := by
  simp [cell,Nat.add_mod,he.outAligned]

theorem offsetWrite {q : Address} {i : Nat} (hi : i < 1) (hq : Within (cell a i) 8 q) :
    Writable a q := by
  simp only [Writable,Within,cell] at *
  omega

theorem separated (_he : Entry m a) {i j : Nat} (hij : i < j) (_hj : j < 1) :
    Apart (cell a i) 8 (cell a j) 8 := by
  simp only [Apart,cell]
  omega

abbrev W := BitVec 64
def word (m : Memory) (p : Nat) := addr (u64At m p)
def mismatch (m : Memory) (a : Args) : W :=
  (word m (a.view+0) ^^^ word m (a.cached+8)) |||
  (word m (a.view+8) ^^^ word m (a.cached+16)) |||
  (word m (a.view+16) ^^^ word m (a.cached+24)) |||
  (word m (a.view+24) ^^^ word m (a.cached+32)) |||
  (word m (a.view+32) ^^^ word m (a.cached+40)) |||
  (word m (a.view+40) ^^^ word m (a.cached+48))

def output (m : Memory) (a : Args) (_ : Nat) : W :=
  if mismatch m a = 0 then word m a.cached else 0

def value (m : Memory) (a : Args) (i : Nat) := (output m a i).toNat
theorem valueLt (m : Memory) (a : Args) (i : Nat) : value m a i < 2^64 := BitVec.isLt _

theorem decode (m : Memory) (p : Nat) : SeenSize.ethRead m p 8 = (word m p).toNat := by
  rw [SeenSize.ethRead_eq,word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (SeenSize.u64At_lt m p)]
  rfl



theorem wordNat (m : Memory) (p : Nat) : (word m p).toNat = u64At m p := by
  rw [word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (SeenSize.u64At_lt m p)]

theorem matchesKey (m : Memory) (a : Args) : mismatch m a = 0 ↔
    PubkeyLookup.pubkey m a.view = PubkeyLookup.pubkey m (a.cached+8) := by
  rw [PubkeyLookup.windows,ConsensusEquality.root_eq,ConsensusEquality.root_eq]
  change mismatch m a = 0#64 ↔ _
  simp only [mismatch,BitVec.or_eq_zero_iff,BitVec.xor_eq_zero_iff]
  simp only [← BitVec.toNat_inj,wordNat]
  simp [ConsensusEquality.words,Nat.add_assoc,and_assoc] <;> grind only

theorem agrees (m : Memory) (a : Args) : ref m a = value m a := by
  funext i
  simp only [ref,← matchesKey,decode,value,output]
  split <;> rfl

structure Filled (m : Memory) (a : Args) (n : Nat) (mem : Memory) : Prop where
  frame : ∀ p, ¬Writable a p → mem p = m p
  words : ∀ j, j < n → HoldsU64 mem (cell a j) (value m a j)

theorem empty (m : Memory) (a : Args) : Filled m a 0 m :=
  ⟨fun _ _ => rfl, fun _ h => False.elim (Nat.not_lt_zero _ h)⟩

theorem Filled.next {n : Nat} (hc : Filled m a n m') (he : Entry m a) (hn : n < 1)
    (store : HoldsU64 m'' (cell a n) (value m a n))
    (outside : ∀ q, ¬Within (cell a n) 8 q → m'' q = m' q) :
    Filled m a (n+1) m'' := by
  constructor
  · intro q h
    exact (outside q (fun hw => h (offsetWrite hn hw))).trans (hc.frame q h)
  intro j hj
  by_cases e : j = n
  · subst j;exact store
  have h := hc.words j (by omega)
  refine ⟨h.1,Eq.trans (GetMaxPayloadGasLimit.u64At_congr ?_) h.2⟩
  intro i hi
  apply outside
  have := he.wordFit (show j < 1 by omega)
  have sep := separated he (show j < n by omega) hn
  unfold Within Fits Apart at *
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

theorem Filled.finish (hc : Filled m a 1 m') (_he : Entry m a) : result m a Status.OK m' := by
  rw [result,agrees]
  exact ⟨rfl,hc.words⟩

end Lantern.Reference.KeySumScan
