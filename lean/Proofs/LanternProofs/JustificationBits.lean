import LanternProofs.JustificationArithmetic

namespace Lantern.Proofs.WeighJustificationAndFinalization

open Lantern.Models Lantern.Contract
open Lantern.Reference Lantern.Reference.WeighJustificationAndFinalization
open EthLib.Consensus (Checkpoint weighJustificationAndFinalization justifyCheckpoint
  getCurrentEpoch getPreviousEpoch finalizes shiftJustificationBits liftAccessor liftArith
  getBlockRoot getBlockRootAtSlot readCircular computeStartSlotAtEpoch)
open EthLib.Base.Uint64 (mulChecked addChecked saturatingSub)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

variable {m b c : Memory} {a : Args} {p n i j k : Nat}


def enoughPrev (a : Args) := decide (2*a.total.toNat ≤ 3*a.left.toNat)
def enoughCurr (a : Args) := decide (2*a.total.toNat ≤ 3*a.right.toNat)
def shifted (a : Args) := ((a.words 0).toNat*2) &&& 14
def before (a : Args) := if enoughPrev a then (shifted a ||| 2) else shifted a
def bits (a : Args) := if enoughCurr a then (before a ||| 1) else before a

def vector (a : Args) :=
  let x := shiftJustificationBits (initial a).justificationBits
  (x.set 1 (enoughPrev a || x[1]) (by decide)).set 0 (enoughCurr a) (by decide)

theorem shiftedBound (a : Args) : shifted a ≤ 14 := Nat.and_le_right
theorem bitsBound (a : Args) : bits a < 16 := by
  have lt : ∀ n : Fin 15, ∀ p c : Bool,
      (if c then ((if p then n.val ||| 2 else n.val) ||| 1)
       else (if p then n.val ||| 2 else n.val)) < 16 := by decide
  exact lt ⟨_,Nat.lt_succ_of_le (shiftedBound a)⟩ (enoughPrev a) (enoughCurr a)

theorem vectorEq (a : Args) : vector a = flags (bits a) := by
  apply Vector.ext
  intro i hi
  change i < 4 at hi
  have hs : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  have raw : (initial a).justificationBits.bits = flags (a.words 0).toNat := rfl
  have twice (x : Nat) : x*2 = x <<< 1 := by rw [Nat.shiftLeft_eq]
  rcases hs with h|h|h|h <;> subst i <;>
    cases hp : enoughPrev a <;> cases hc : enoughCurr a <;>
    simp [vector,shiftJustificationBits,raw,bits,before,shifted,flags,twice,hp,hc,
      Nat.testBit_and,Nat.testBit_or,Nat.testBit_shiftLeft,
      show Nat.testBit 1 1 = false from rfl,
      show Nat.testBit 1 2 = false from rfl,
      show Nat.testBit 1 3 = false from rfl,
      show Nat.testBit 2 1 = true from rfl,
      show Nat.testBit 2 2 = false from rfl,
      show Nat.testBit 2 3 = false from rfl,
      show Nat.testBit 14 1 = true from rfl,
      show Nat.testBit 14 2 = true from rfl,
      show Nat.testBit 14 3 = true from rfl]

def enabled (a : Args) (mask : Nat) := decide (bits a &&& mask = mask)

theorem masks (a : Args) :
    ((vector a)[1] && (vector a)[2] && (vector a)[3]) = enabled a 14 ∧
    ((vector a)[1] && (vector a)[2]) = enabled a 6 ∧
    ((vector a)[0] && (vector a)[1] && (vector a)[2]) = enabled a 7 ∧
    ((vector a)[0] && (vector a)[1]) = enabled a 3 := by
  simp only [vectorEq,enabled]
  have h : ∀ i : Fin 16,
      ((flags i.val)[1] && (flags i.val)[2] && (flags i.val)[3]) = decide (i.val &&& 14 = 14) ∧
      ((flags i.val)[1] && (flags i.val)[2]) = decide (i.val &&& 6 = 6) ∧
      ((flags i.val)[0] && (flags i.val)[1] && (flags i.val)[2]) = decide (i.val &&& 7 = 7) ∧
      ((flags i.val)[0] && (flags i.val)[1]) = decide (i.val &&& 3 = 3) := by decide
  exact h ⟨_,bitsBound a⟩

def tooLarge (a : Args) (mask j gap : Nat) :=
  enabled a mask = true ∧ 2^64 ≤ (a.words j).toNat + gap
instance (a : Args) (mask j gap : Nat) : Decidable (tooLarge a mask j gap) := by
  unfold tooLarge;infer_instance
def matchRule (a : Args) (mask j gap : Nat) :=
  enabled a mask && decide ((a.words j).toNat + gap = current a)

theorem rule (a : Args) (mask j : Nat) (gap : UInt64) :
    finalizes (enabled a mask) (a.words j) gap (current a).toUInt64 =
      if tooLarge a mask j gap.toNat then .error (.accessor (.arith .overflow))
      else .ok (matchRule a mask j gap.toNat) := by
  unfold tooLarge matchRule finalizes
  by_cases h : enabled a mask = true
  case neg => simp [h];rfl
  simp only [h]
  by_cases ok : (a.words j).toNat + gap.toNat < 2^64
  · simp only [addChecked,ok,Nat.not_le_of_lt ok,↓reduceIte,liftAccessor,liftArith,Except.mapError,
      pure,Except.pure,bind,Except.bind,Bool.true_and, and_false]
    have hc := epochBound a
    congr 1
    apply Bool.eq_iff_iff.mpr
    rw [beq_iff_eq,decide_eq_true_eq,← UInt64.toNat_inj,addNat _ _ ok,nat64 (by omega)]
  · simp only [addChecked,ok,Nat.le_of_not_lt ok,↓reduceIte,liftAccessor,liftArith,Except.mapError,
      pure,Except.pure,bind,Except.bind,true_and]

end Lantern.Proofs.WeighJustificationAndFinalization
