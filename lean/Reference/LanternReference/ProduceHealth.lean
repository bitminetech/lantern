import LanternReference.ComputeEpochAtSlot
import LanternReference.GetMaxPayloadGasLimit
import LanternReference.SeenSize

namespace Lantern.Reference.ProduceHealth

open Lantern.Models Lantern.Contract

structure Args where
  view : Nat
  out : Nat
  deriving DecidableEq, Repr

def argsList (a : Args) := [a.view,a.out]
def cell (a : Args) (i : Nat) := a.out + i*8

structure Entry (_ : Memory) (a : Args) : Prop where
  viewAligned : a.view % 8 = 0
  viewFit : Fits a.view 40
  outAligned : a.out % 8 = 0
  outFit : Fits a.out 8
  disjoint : Apart a.out 8 a.view 40

def Readable (a : Args) (p : Address) := Within a.view 40 p
def Writable (a : Args) (p : Address) := Within a.out 8 p

/-- Lantern's builder fallback thresholds. All differences saturate at zero. -/
def healthy (slot head epoch finalized skips : Nat) : Nat :=
  if slot - 1 - head ≤ 3 ∧ epoch - finalized ≤ 3 ∧ skips ≤ 8 then 1 else 0

def ref (m : Memory) (a : Args) (_ : Nat) : Nat :=
  let r := fun p => SeenSize.ethRead m (a.view+p) 8
  healthy (r 0) (r 8) (r 16) (r 24) (r 32)

/-- ETHLIB's historical ring, with slot zero excluded from comparisons. -/
def skipped (p : Preset) (slot : Nat) (roots : Nat → EthLib.Consensus.Root) :=
  let n := (ComputeEpochAtSlot.toEthLibPreset p).SLOTS_PER_HISTORICAL_ROOT.toNat
  let lo := slot - ComputeEpochAtSlot.slotsPerEpoch p
  ((List.range' lo (slot-lo)).filter fun s =>
    decide (s ≠ 0 ∧ roots (s % n) = roots ((s-1) % n))).length

theorem projected (p : Preset) (m : Memory) (a : Args) (slot head finalized : UInt64)
    (roots : Nat → EthLib.Consensus.Root)
    (hs : SeenSize.ethRead m a.view 8 = slot.toNat)
    (hh : SeenSize.ethRead m (a.view+8) 8 = head.toNat)
    (he : SeenSize.ethRead m (a.view+16) 8 = slot.toNat / ComputeEpochAtSlot.slotsPerEpoch p)
    (hf : SeenSize.ethRead m (a.view+24) 8 = finalized.toNat)
    (hr : SeenSize.ethRead m (a.view+32) 8 = skipped p slot.toNat roots) :
    ref m a 0 = healthy slot.toNat head.toNat
      (EthLib.Consensus.computeEpochAtSlot (ComputeEpochAtSlot.toEthLibPreset p) slot).toNat
      finalized.toNat (skipped p slot.toNat roots) := by
  simp only [ref,Nat.add_zero,hs,hh,he,hf,hr,EthLib.Consensus.computeEpochAtSlot,
    UInt64.toNat_div,ComputeEpochAtSlot.slotsPerEpoch]

def result (m : Memory) (a : Args) (st : Nat) (f : Memory) :=
  st = Status.OK ∧ ∀ i < 1, HoldsU64 f (cell a i) (ref m a i)

def spec : Spec Args where
  name := "lantern_produce_health"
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


theorem Entry.input (he : Entry m a) {i : Nat} (hi : i < 5) : Fits (a.view+i*8) 8 := by
  have := he.viewFit
  unfold Fits at *
  omega

theorem Entry.wordFit (he : Entry m a) {i : Nat} (hi : i < 1) : Fits (cell a i) 8 := by
  have := he.outFit
  unfold Fits at *
  unfold cell
  omega

theorem Entry.wordAligned (he : Entry m a) (i : Nat) : (cell a i) % 8 = 0 := by
  simp [cell,Nat.add_mod,he.outAligned]

theorem offsetWrite {q : Address} {i : Nat} (hi : i < 1) (hq : Within (cell a i) 8 q) :
    Writable a q := by
  unfold Writable
  simp only [cell,Within] at *
  omega

theorem separated {i j : Nat} (hij : i < j) :
    Apart (cell a i) 8 (cell a j) 8 := by
  simp only [cell,Apart]
  omega

def word (m : Memory) (a : Args) (off : Nat) := addr (u64At m (a.view+off))

def decideHealth (slot head epoch finalized skips : BitVec 64) : BitVec 64 :=
  if slot.toNat - head.toNat < 5 ∧ epoch.toNat - finalized.toNat < 4 ∧ skips.toNat < 9
  then 1 else 0

def value (m : Memory) (a : Args) (_ : Nat) : Nat :=
  let r := word m a
  (decideHealth (r 0) (r 8) (r 16) (r 24) (r 32)).toNat

theorem valueLt (m : Memory) (a : Args) (i : Nat) : value m a i < 2^64 :=
  BitVec.isLt _

theorem agrees (m : Memory) (a : Args) : ref m a = value m a := by
  funext i
  have rd (p : Nat) : (word m a p).toNat = u64At m (a.view+p) :=
    Nat.mod_eq_of_lt (SeenSize.u64At_lt _ _)
  simp only [ref,healthy,SeenSize.ethRead_eq,value,decideHealth,rd,u64At]
  split <;> split <;> first | rfl | omega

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
  have sep := separated (a := a) (show j < n by omega)
  unfold Within Fits Apart at *
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

theorem Filled.finish (hc : Filled m a 1 m') (_he : Entry m a) : result m a Status.OK m' := by
  rw [result,agrees]
  exact ⟨rfl,hc.words⟩

end Lantern.Reference.ProduceHealth
