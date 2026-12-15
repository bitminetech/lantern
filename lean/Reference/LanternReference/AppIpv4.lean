import EthLib.Cryptography.Bls.KeyPath
import EthLib.Base.Uint64
import LanternReference.SeenSize

namespace Lantern.Reference.AppIpv4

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
  leftAligned : a.left % 8 = 0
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

/-- Each completed octet enters the high end of the four-byte word.
    After four insertions the first octet is the least significant byte. -/
def pack (p v : Nat) := p / 256 + v * 16777216

/-- An endpoint or option takes exactly four decimal octets. Leading zeroes
    count toward the three-character limit. ETHLIB accumulates each digit. -/
def parse : List UInt8 → Nat → Nat → Nat → Nat → Option Nat
  | [], p, g, v, d =>
    if d ≠ 0 ∧ v < 256 ∧ g = 3 then some (pack p v) else none
  | b::bs, p, g, v, d =>
    if b = 46 then
      if d ≠ 0 ∧ v < 256 ∧ g < 3 then parse bs (pack p v) (g+1) 0 0 else none
    else if d < 3 then
      (decimalValue [b] v).bind (fun w => parse bs p g w (d+1))
    else none

def reference (bytes : List UInt8) := parse bytes 0 0 0 0
def ref (m : Memory) (a : Args) := reference (input m a 0 a.count)
def digit (m : Memory) (a : Args) (i : Nat) : Nat := (byteAt m (a.left+i)).toNat

def scan (m : Memory) (a : Args) (i p g v d : Nat) : Nat → Option Nat
  | 0 => if d = 0 then none else if v < 256 then
           if g = 3 then some (pack p v) else none
         else none
  | n+1 =>
    let b := digit m a i
    if b = 46 then
      if d = 0 then none else if v < 256 then
        if g < 3 then scan m a (i+1) (pack p v) (g+1) 0 0 n else none
      else none
    else if 48 ≤ b ∧ b ≤ 57 then
      if d < 3 then scan m a (i+1) p g (10*v+(b-48)) (d+1) n else none
    else none

theorem scan_eq (m : Memory) (a : Args) (i p g v d n : Nat) :
    parse (input m a i n) p g v d = scan m a i p g v d n := by
  induction n generalizing i p g v d with
  | zero => simp only [input,parse,scan]; grind
  | succ n ih =>
    have dot : byteAt m (a.left+i) = 46 ↔ digit m a i = 46 := by
      rw [← UInt8.toNat_inj]; rfl
    have ok : (48 ≤ byteAt m (a.left+i) ∧ byteAt m (a.left+i) ≤ 57) ↔
        48 ≤ digit m a i ∧ digit m a i ≤ 57 := by rfl
    rw [input,parse,scan]
    simp only [dot,decimalValue,Bool.and_eq_true,decide_eq_true_eq,ok]
    split
    · simp only [ih]; grind
    · by_cases h : d < 3 <;> by_cases k : 48 ≤ digit m a i ∧ digit m a i ≤ 57 <;> simp [h,ih,digit] at * <;> grind

theorem ref_eq (m : Memory) (a : Args) : ref m a = scan m a 0 0 0 0 0 a.count :=
  scan_eq _ _ _ _ _ _ _ _

theorem packBound {p v : Nat} (hp : p < 2^32) (hv : v < 256) : pack p v < 2^32 := by
  unfold pack;omega

theorem shiftPack {p v : Nat} (hp : p < 2^32) :
    (addr p >>> (8 : Nat)) + (addr v <<< (24 : Nat)) = addr (pack p v) := by
  have h : (addr p >>> (8 : Nat)) = addr (p/256) := by
    rw [← BitVec.toNat_inj,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
    simp only [addr,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : p < 2^64),
      Nat.mod_eq_of_lt (by omega : p/256 < 2^64)]
  rw [h,BitVec.shiftLeft_eq_mul_twoPow,show BitVec.twoPow 64 24 = addr 16777216 by decide,
    ← BitVec.ofNat_mul,← BitVec.ofNat_add]
  rfl

theorem byteBound (m : Memory) (a : Args) (i : Nat) : digit m a i < 256 :=
  UInt8.toNat_lt _

theorem validDigit (m : Memory) (a : Args) (i : Nat) :
    (addr (digit m a i) - 48#64).toNat < 10 ↔
      48 ≤ digit m a i ∧ digit m a i ≤ 57 := by
  have h := byteBound m a i
  have w : (addr (digit m a i)).toNat = digit m a i := Nat.mod_eq_of_lt (by omega)
  rw [← w]
  simp only [addr,BitVec.ofNat_toNat]
  bv_omega

theorem digitStep {v b : Nat} (hb : 48 ≤ b) :
    ((addr v + (addr v <<< (2 : Nat))) <<< (1 : Nat)) + (addr b - 48#64) =
      addr (10*v+(b-48)) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow, BitVec.shiftLeft_eq_mul_twoPow,
    show BitVec.twoPow 64 2 = addr 4 by decide,show BitVec.twoPow 64 1 = addr 2 by decide,
    show 48#64 = addr 48 from rfl,BitVec.ofNat_sub_ofNat_of_le _ _ (by decide) hb,← BitVec.ofNat_mul,← BitVec.ofNat_add,
    ← BitVec.ofNat_mul,← BitVec.ofNat_add]
  congr 1
  omega

def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  match ref m a with
  | none => status = invalid
  | some value => status = Status.OK ∧ HoldsU64 m' a.out value

def spec : Spec Args where
  name := "lantern_app_ipv4"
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

end Lantern.Reference.AppIpv4
