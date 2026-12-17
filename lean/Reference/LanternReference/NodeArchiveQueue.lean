import LanternReference.ConsensusEquality
import EthLib.Consensus.Types
import LanternReference.GetMaxPayloadGasLimit
import LanternReference.SeenSize

namespace Lantern.Reference.NodeArchiveQueue

open Lantern.Models Lantern.Contract

structure Args where
  view : Nat
  out : Nat
  deriving DecidableEq, Repr

def argsList (a : Args) := [a.view,a.out]
def cell (a : Args) (i : Nat) := a.out + i*8

structure Entry (_ : Memory) (a : Args) : Prop where
  viewAligned : a.view % 8 = 0
  viewFit : Fits a.view 64
  outAligned : a.out % 8 = 0
  outFit : Fits a.out 104
  disjoint : Apart a.out 104 a.view 64

def Readable (a : Args) (p : Address) := Within a.view 64 p
def Writable (a : Args) (p : Address) := Within a.out 104 p

/-- Action payload, starting immediately after the two-word action header.
The previous segment contributes an offset only on a segment match. -/
def ref (m : Memory) (a : Args) (i : Nat) : Nat :=
  let slot : EthLib.Consensus.Slot := UInt64.ofNat (SeenSize.ethRead m a.view 8)
  let segment := slot.toNat / 8192
  let previous := SeenSize.ethRead m (a.view+16) 8
  let offset := if segment = previous then SeenSize.ethRead m (a.view+24) 8 else 0
  match i with
  | 0 => SeenSize.ethRead m (a.view+8) 8
  | 1 => segment
  | 2 => offset
  | 3 => if offset = 0 then 4 else 5
  | 4 => slot.toNat
  | 5 => 0
  | 6 => SeenSize.ethRead m (a.view+32) 8
  | 7 => SeenSize.ethRead m (a.view+40) 8
  | 8 => SeenSize.ethRead m (a.view+48) 8
  | 9 => SeenSize.ethRead m (a.view+56) 8
  | _ => 0

def result (m : Memory) (a : Args) (st : Nat) (f : Memory) :=
  st = Status.OK ∧ (∀ i < 13, HoldsU64 f (cell a i) (ref m a i)) ∧
    ConsensusEquality.root f (a.out+48) = ConsensusEquality.root m (a.view+32)

def spec : Spec Args where
  name := "lantern_node_archive_queue"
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


theorem Entry.input (he : Entry m a) {i : Nat} (hi : i < 8) : Fits (a.view+i*8) 8 := by
  have := he.viewFit
  unfold Fits at *
  omega

theorem Entry.wordFit (he : Entry m a) {i : Nat} (hi : i < 13) : Fits (cell a i) 8 := by
  have := he.outFit
  unfold Fits at *
  unfold cell
  omega

theorem Entry.wordAligned (he : Entry m a) (i : Nat) : (cell a i) % 8 = 0 := by
  simp [cell,Nat.add_mod,he.outAligned]

theorem offsetWrite {q : Address} {i : Nat} (hi : i < 13) (hq : Within (cell a i) 8 q) :
    Writable a q := by
  unfold Writable
  simp only [cell,Within] at *
  omega

theorem separated {i j : Nat} (hij : i < j) :
    Apart (cell a i) 8 (cell a j) 8 := by
  simp only [cell,Apart]
  omega

def word (m : Memory) (a : Args) (i : Nat) := addr (u64At m (a.view+i*8))
def segment (m : Memory) (a : Args) := word m a 0 >>> 13
def offset (m : Memory) (a : Args) :=
  if segment m a = word m a 2 then word m a 3 else 0
def transition (m : Memory) (a : Args) : Nat → BitVec 64
  | 0 => word m a 1
  | 1 => segment m a
  | 2 => offset m a
  | 3 => if offset m a = 0 then 4 else 5
  | 4 => word m a 0
  | 5 => 0
  | 6 => word m a 4
  | 7 => word m a 5
  | 8 => word m a 6
  | 9 => word m a 7
  | _ => 0

def value (m : Memory) (a : Args) (i : Nat) := (transition m a i).toNat

theorem valueLt (m : Memory) (a : Args) (i : Nat) : value m a i < 2^64 := BitVec.isLt _

set_option maxHeartbeats 410000 in
theorem agrees (_he : Entry m a) : ref m a = value m a := by
  have rd (i : Nat) : (word m a i).toNat = u64At m (a.view+i*8) :=
    Nat.mod_eq_of_lt (SeenSize.u64At_lt _ _)
  have slot : (UInt64.ofNat (SeenSize.ethRead m a.view 8)).toNat = u64At m a.view := by
    rw [SeenSize.ethRead_eq,UInt64.toNat_ofNat']
    exact rd 0
  have seg : (segment m a).toNat = u64At m a.view / 8192 := by
    rw [segment,BitVec.toNat_ushiftRight,rd,Nat.shiftRight_eq_div_pow];rfl
  have off : (offset m a).toNat = (if u64At m a.view / 8192 = u64At m (a.view+16)
      then u64At m (a.view+24) else 0) := by
    simp only [offset,← BitVec.toNat_inj,seg,rd]
    split
    · exact rd 3
    · rfl
  have read (p : Nat) : SeenSize.ethRead m p 8 = u64At m p := SeenSize.ethRead_eq _ _ _
  funext i
  match i with
  | 3 =>
    simp only [ref,slot,value,transition]
    have kind (x : BitVec 64) : (if x.toNat = 0 then 4 else 5 : Nat) =
        (if x = 0 then (4 : BitVec 64) else 5).toNat := by
      by_cases h : x = 0
      · subst x;decide
      have hn : x.toNat ≠ 0 := fun e => h (BitVec.eq_of_toNat_eq e)
      rw [ite_eq_right hn,ite_eq_right h];rfl
    simp only [read]
    rw [← off]
    exact kind _
  | 0 => exact (read _).trans (rd 1).symm
  | 1 =>
    simp only [ref,slot,value,transition]
    exact seg.symm
  | 2 =>
    simp only [ref,slot,value,transition]
    simp only [read]
    exact off.symm
  | 4 => exact slot.trans (rd 0).symm
  | 5 => rfl
  | 6 => exact (read _).trans (rd 4).symm
  | 7 => exact (read _).trans (rd 5).symm
  | 8 => exact (read _).trans (rd 6).symm
  | 9 => exact (read _).trans (rd 7).symm
  | _+10 => rfl

structure Filled (m : Memory) (a : Args) (n : Nat) (mem : Memory) : Prop where
  frame : ∀ p, ¬Writable a p → mem p = m p
  words : ∀ j, j < n → HoldsU64 mem (cell a j) (value m a j)

theorem empty (m : Memory) (a : Args) : Filled m a 0 m :=
  ⟨fun _ _ => rfl, fun _ h => False.elim (Nat.not_lt_zero _ h)⟩

theorem Filled.next {n : Nat} (hc : Filled m a n m') (he : Entry m a) (hn : n < 13)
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
  have := he.wordFit (show j < 13 by omega)
  have sep := separated (a := a) (show j < n by omega)
  unfold Within Fits Apart at *
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

theorem Filled.input {n : Nat} (h : Filled m a n m') (he : Entry m a)
    {i : Nat} (hi : i < 8) : u64At m' (a.view+i*8) = u64At m (a.view+i*8) := by
  apply GetMaxPayloadGasLimit.u64At_congr
  intro j hj
  apply h.frame
  have := he.input hi
  have sep := he.disjoint
  unfold Fits Apart at *
  unfold Writable Within
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

theorem rootCopied {f : Memory} (hc : Filled m a 13 f) (he : Entry m a) (h : ∀ i < 13, HoldsU64 f (cell a i) (ref m a i)) :
    ConsensusEquality.root f (a.out+48) = ConsensusEquality.root m (a.view+32) := by
  have keep : ConsensusEquality.root f (a.view+32) = ConsensusEquality.root m (a.view+32) := by
    apply Vector.ext
    intro j hj
    have fit := he.viewFit
    have sep := he.disjoint
    unfold Fits Apart at *
    have same := hc.frame (addr (a.view+32+j)) (by
      unfold Writable Within
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
      omega)
    simpa [ConsensusEquality.root,byteAt] using same
  rw [← keep,ConsensusEquality.root_eq]
  have a6 := (h 6 (by decide)).2
  have a7 := (h 7 (by decide)).2
  have a8 := (h 8 (by decide)).2
  have a9 := (h 9 (by decide)).2
  simp only [ref,SeenSize.ethRead_eq,cell] at a6 a7 a8 a9
  simp only [ConsensusEquality.words,Bool.and_eq_true,decide_eq_true_eq,and_true]
  exact ⟨a6.trans (hc.input he (by decide : 4 < 8)).symm,
    a7.trans (hc.input he (by decide : 5 < 8)).symm,
    a8.trans (hc.input he (by decide : 6 < 8)).symm,
    a9.trans (hc.input he (by decide : 7 < 8)).symm⟩

theorem Filled.finish (hc : Filled m a 13 m') (he : Entry m a) : result m a Status.OK m' := by
  have w : ∀ i < 13, HoldsU64 m' (cell a i) (ref m a i) := by
    rw [agrees he]
    exact hc.words
  exact ⟨rfl,w,rootCopied hc he w⟩

end Lantern.Reference.NodeArchiveQueue
