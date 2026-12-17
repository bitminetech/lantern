import EthLib.Consensus.Types
import LanternReference.GetMaxPayloadGasLimit
import LanternReference.SeenSize

namespace Lantern.Reference.NodeArchiveDone

open Lantern.Models Lantern.Contract

structure Args where
  view : Nat
  out : Nat
  deriving DecidableEq, Repr

def argsList (a : Args) := [a.view,a.out]
def cell (a : Args) (i : Nat) := a.out + i*8

structure Entry (m : Memory) (a : Args) : Prop where
  viewAligned : a.view % 8 = 0
  viewFit : Fits a.view 32
  outAligned : a.out % 8 = 0
  outFit : Fits a.out 40
  disjoint : Apart a.out 40 a.view 32
  offset : u64At m (a.view+16) < 2^44
  length : u64At m (a.view+24) ≤ 2^32

def Readable (a : Args) (p : Address) := Within a.view 32 p
def Writable (a : Args) (p : Address) := Within a.out 40 p

/-- Commit the five contiguous archive cursor words after a successful db_add.
The index accepts offsets below DB_OFFSET_MAX and lengths up to DB_RECORD_MAX. -/
def ref (m : Memory) (a : Args) (i : Nat) : Nat :=
  let slot : EthLib.Consensus.Slot := UInt64.ofNat (SeenSize.ethRead m a.view 8)
  let first : EthLib.Consensus.Slot := UInt64.ofNat (SeenSize.ethRead m (a.view+8) 8)
  let off := SeenSize.ethRead m (a.view+16) 8
  let len := SeenSize.ethRead m (a.view+24) 8
  match i with
  | 0 => slot.toNat
  | 1 => min slot.toNat first.toNat
  | 2 => slot.toNat / 8192
  | 3 => off + roundUp8 (len + 80)
  | _ => 0

def result (m : Memory) (a : Args) (st : Nat) (f : Memory) :=
  st = Status.OK ∧ ∀ i < 5, HoldsU64 f (cell a i) (ref m a i)

def spec : Spec Args where
  name := "lantern_node_archive_done"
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


theorem Entry.input (he : Entry m a) {i : Nat} (hi : i < 4) : Fits (a.view+i*8) 8 := by
  have := he.viewFit
  unfold Fits at *
  omega

theorem Entry.wordFit (he : Entry m a) {i : Nat} (hi : i < 5) : Fits (cell a i) 8 := by
  have := he.outFit
  unfold Fits at *
  unfold cell
  omega

theorem Entry.wordAligned (he : Entry m a) (i : Nat) : (cell a i) % 8 = 0 := by
  simp [cell,Nat.add_mod,he.outAligned]

theorem offsetWrite {q : Address} {i : Nat} (hi : i < 5) (hq : Within (cell a i) 8 q) :
    Writable a q := by
  unfold Writable
  simp only [cell,Within] at *
  omega

theorem separated {i j : Nat} (hij : i < j) :
    Apart (cell a i) 8 (cell a j) 8 := by
  simp only [cell,Apart]
  omega

def transition (slot first off len : BitVec 64) : Nat → BitVec 64
  | 0 => slot
  | 1 => if slot < first then slot else first
  | 2 => slot >>> 13
  | 3 => off + ((len + 87) &&& (-8))
  | _ => 0

def value (m : Memory) (a : Args) (i : Nat) : Nat :=
  (transition (addr (u64At m a.view)) (addr (u64At m (a.view+8)))
    (addr (u64At m (a.view+16))) (addr (u64At m (a.view+24))) i).toNat

theorem valueLt (m : Memory) (a : Args) (i : Nat) : value m a i < 2^64 :=
  BitVec.isLt _

theorem endFits (he : Entry m a) :
    u64At m (a.view+16) + roundUp8 (u64At m (a.view+24) + 80) < 2^64 := by
  have := he.offset
  have := he.length
  unfold roundUp8
  omega

theorem agrees (he : Entry m a) : ref m a = value m a := by
  have rd (p : Nat) : (addr (u64At m p)).toNat = u64At m p :=
    Nat.mod_eq_of_lt (SeenSize.u64At_lt _ _)
  have word (p : Nat) : (UInt64.ofNat (SeenSize.ethRead m p 8)).toNat = u64At m p := by
    rw [SeenSize.ethRead_eq,UInt64.toNat_ofNat']
    exact rd p
  have align (n : Nat) (hn : n ≤ 2^32) :
      (addr n + 87) &&& (-8) = addr (roundUp8 (n+80)) := by
    have mask (x : BitVec 64) : x &&& (-8#64) = (x >>> 3) <<< 3 :=
      (BitVec.shiftLeft_ushiftRight (n := 3) (x := x)).symm
    change (addr n + addr 87) &&& (-8#64) = _
    rw [← BitVec.ofNat_add,mask,BitVec.toNat_eq,BitVec.toNat_shiftLeft,BitVec.toNat_ushiftRight,
      BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : n + 87 < 2^64),
      Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,BitVec.toNat_ofNat]
    rfl
  funext i
  match i with
  | 0 => exact (word _).trans (rd _).symm
  | 1 =>
    simp only [ref,word,value,transition,BitVec.lt_def,rd]
    split
    · exact (Nat.min_eq_left (by omega)).trans (rd _).symm
    · exact (Nat.min_eq_right (by omega)).trans (rd _).symm
  | 2 =>
    simp only [ref,word,value,transition,BitVec.toNat_ushiftRight,rd,Nat.shiftRight_eq_div_pow]
  | 3 =>
    simp only [ref,SeenSize.ethRead_eq,value,transition]
    rw [align _ he.length,← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (endFits he)]
    rfl
  | _ + 4 => rfl

structure Filled (m : Memory) (a : Args) (n : Nat) (mem : Memory) : Prop where
  frame : ∀ p, ¬Writable a p → mem p = m p
  words : ∀ j, j < n → HoldsU64 mem (cell a j) (value m a j)

theorem empty (m : Memory) (a : Args) : Filled m a 0 m :=
  ⟨fun _ _ => rfl, fun _ h => False.elim (Nat.not_lt_zero _ h)⟩

theorem Filled.next {n : Nat} (hc : Filled m a n m') (he : Entry m a) (hn : n < 5)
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
  have := he.wordFit (show j < 5 by omega)
  have sep := separated (a := a) (show j < n by omega)
  unfold Within Fits Apart at *
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

theorem Filled.finish (hc : Filled m a 5 m') (he : Entry m a) : result m a Status.OK m' := by
  rw [result,agrees he]
  exact ⟨rfl,hc.words⟩

end Lantern.Reference.NodeArchiveDone
