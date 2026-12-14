import EthLib.Cryptography.Bls.KeyPath
import EthLib.Base.Uint64
import LanternReference.SeenSize

namespace Lantern.Reference.AppDecimal

open Lantern.Models Lantern.Contract EthLib.Base
open EthLib.Cryptography.Bls.KeyPath (decimalValue)

structure Args where
  preset : Preset
  left : Nat
  query : Nat
  out : Nat
  count : Nat
  deriving DecidableEq, Repr

def argsList (a : Args) := [a.left,a.query,a.out]

def Readable (a : Args) (p : Address) :=
  Within a.left a.count p ∨ Within a.query 8 p

structure Entry (m : Memory) (a : Args) : Prop where
  leftFit : Fits a.left a.count
  queryAligned : a.query % 8 = 0
  queryFit : Fits a.query 8
  outAligned : a.out % 8 = 0
  outFits : Fits a.out 8
  apartLeft : Apart a.out 8 a.left a.count
  apartQuery : Apart a.out 8 a.query 8
  countEq : u64At m a.query = a.count

theorem countBound {m : Memory} {a : Args} (h : Entry m a) : a.count < 2^64 :=
  h.countEq ▸ SeenSize.u64At_lt m a.query

def invalid : Nat := 61

def input (m : Memory) (a : Args) (i : Nat) : Nat → List UInt8
  | 0 => []
  | n+1 => byteAt m (a.left+i) :: input m a (i+1) n

/-- Both option values and port numbers accept leading zeroes. -/
def reference (bytes : List UInt8) : Option UInt64 :=
  if bytes.isEmpty then none else (decimalValue bytes 0).bind Uint64.ofNat?

def ref (m : Memory) (a : Args) : Option Nat :=
  (reference (input m a 0 a.count)).map UInt64.toNat

def digit (m : Memory) (a : Args) (i : Nat) : Nat := (byteAt m (a.left+i)).toNat

def scan (m : Memory) (a : Args) (i value : Nat) : Nat → Option Nat
  | 0 => some value
  | n+1 =>
    let b := digit m a i
    if 48 ≤ b ∧ b ≤ 57 then
      if 10*value < 2^64 then
        let w := 10*value + (b-48)
        if w < 2^64 then scan m a (i+1) w n else none
      else none
    else none

private theorem tooBig (bs : List UInt8) (v : Nat) (hv : 2^64 ≤ v) :
    (decimalValue bs v).bind Uint64.ofNat? = none := by
  induction bs generalizing v with
  | nil => simp [decimalValue,Uint64.ofNat?,Nat.not_lt.mpr hv]
  | cons b bs ih =>
    rw [decimalValue]
    split
    · apply ih
      omega
    · rfl

private theorem scan_eq (m : Memory) (a : Args) (i v n : Nat) (hv : v < 2^64) :
    ((decimalValue (input m a i n) v).bind Uint64.ofNat?).map UInt64.toNat =
      scan m a i v n := by
  induction n generalizing i v with
  | zero => simp [input, decimalValue, Uint64.ofNat?, hv, scan]
  | succ n ih =>
    have ok : (48 ≤ byteAt m (a.left+i) ∧ byteAt m (a.left+i) ≤ 57) ↔
        48 ≤ digit m a i ∧ digit m a i ≤ 57 := by
      rfl
    rw [input, decimalValue, scan]
    simp only [Bool.and_eq_true, decide_eq_true_eq, ok]
    split
    · split
      · split
        · exact ih _ _ (by assumption)
        · rw [tooBig _ _ (by unfold digit at *; omega)]
          rfl
      · rw [tooBig _ _ (by omega)]
        rfl
    · rfl

theorem ref_eq (m : Memory) (a : Args) :
    ref m a = if a.count = 0 then none else scan m a 0 0 a.count := by
  unfold ref reference
  have h : (input m a 0 a.count).isEmpty = true ↔ a.count = 0 := by
    cases a.count <;> simp [input]
  simp only [h]
  split
  · rfl
  · exact scan_eq _ _ _ _ _ (by decide)

def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  match ref m a with
  | none => status = invalid
  | some value => status = Status.OK ∧ HoldsU64 m' a.out value

def spec : Spec Args where
  name := "lantern_app_decimal"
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
  change result m a status m' at h
  unfold result at h
  split at h
  · rw [h]
    decide
  · rw [h.1]
    decide

abbrev ControlTrace (machine : Machine Args)
    (executed : machine.Env → machine.Final → List Address → Prop) : Prop :=
  ∀ (e₁ e₂ : machine.Env) (m₁ m₂ : Memory) (a : Args) (f₁ f₂ : machine.Final)
    (pcs₁ pcs₂ : List Address), Entry m₁ a → Entry m₂ a →
    machine.admissible e₁ m₁ a → machine.admissible e₂ m₂ a → machine.samePublic e₁ e₂ →
    (∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) →
    executed e₁ f₁ pcs₁ → executed e₂ f₂ pcs₂ → pcs₁ = pcs₂

end Lantern.Reference.AppDecimal
