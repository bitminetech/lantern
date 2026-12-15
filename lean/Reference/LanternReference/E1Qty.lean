import LanternReference.RlpHeader
import EthLib.Base.Hex

namespace Lantern.Reference.E1Qty

open Lantern.Contract Lantern.Models


abbrev Args := RlpHeader.Args
abbrev argsList := RlpHeader.argsList
def value (m : Memory) (a : Args) := u64At m a.view

structure Entry (_ : Memory) (a : Args) : Prop where
  viewAligned : a.view % 8 = 0
  outAligned : a.out % 8 = 0
  viewFits : Fits a.view 8
  outFits : Fits a.out 32
  apart : Apart a.view 8 a.out 32

def readable (_ : Memory) (a : Args) (p : Address) := Within a.view 8 p
def writable (_ : Memory) (a : Args) (p : Address) := Within a.out 32 p

def cursor (i : Nat) := i+2
def port (a : Args) (i : Nat) := a.out + (31-i)
def Suffix (a : Args) (mem : Memory) (xs : List UInt8) : Prop :=
  ∀ (i : Nat) (hi : i < xs.length),
    mem (addr (a.out + (32-xs.length) + i)) = xs[i].toBitVec

def ref (m : Memory) (a : Args) :=
  (EthLib.Base.hexNat 0 (value m a)).toList.map (fun c => UInt8.ofNat c.toNat)

def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  status = Status.OK ∧ HoldsU64 m' a.out (ref m a).length ∧ Suffix a m' (ref m a)

def stackBytes : Isa → Nat
  | .x86_64 => 8
  | .arm64 | .riscv64 => 0

def spec : Spec Args where
  name := "lantern_e1_qty"
  entry := Entry
  readable := readable
  writable := writable
  state _ _ _ := False
  resourceFootprint _ _ _ := False
  result := result
  sufficient _ _ := True
  secret _ _ _ := False
  callees := []
  effects _ _ _ effs := effs = []
  stackBound isa _ _ := stackBytes isa

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro m a status m' _ _ hr
  change result m a status m' at hr
  rw [hr.1];decide

private theorem readLE_congr {m₁ m₂ : Memory} {base n : Nat}
    (h : ∀ i, i < n → m₁ (addr (base + i)) = m₂ (addr (base + i))) :
    readLE m₁ base n = readLE m₂ base n := by
  induction n generalizing base with
  | zero => rfl
  | succ k ih =>
    unfold readLE
    have b0 : byteAt m₁ base = byteAt m₂ base := by
      unfold byteAt
      congr 1
      simpa using h 0 (by omega)
    have tail : readLE m₁ (base + 1) k = readLE m₂ (base + 1) k := by
      apply ih
      intro i hi
      simpa [Nat.add_assoc, Nat.add_comm 1] using h (i + 1) (by omega)
    rw [b0, tail]


variable {m m₁ m₂ : Memory} {a : Args} {d j : Nat}




theorem valueLt (m : Memory) (a : Args) : value m a < 2^64 := DbSize.u64At_lt _ _

def digits (v : Nat) := (Nat.toDigits 16 v).length
def octets (v : Nat) := (Nat.toDigits 16 v).map (fun c => UInt8.ofNat c.toNat)
def digit (v : Nat) := ((if v%16 < 10 then v%16 else v%16 + 39) + 48)

theorem hexDigit (v : Nat) : UInt8.ofNat (digit v) =
    UInt8.ofNat (v%16).digitChar.toNat := by
  unfold digit
  generalize hx : v%16 = d
  have : d < 16 := hx ▸ Nat.mod_lt v (by decide)
  exact (by decide : ∀ i : Fin 16,
    UInt8.ofNat ((if i.val < 10 then i.val else i.val + 39) + 48) =
      UInt8.ofNat i.val.digitChar.toNat) ⟨d,this⟩

theorem digitsEq (v : Nat) : digits v = (if v/16 = 0 then 0 else digits (v/16))+1 := by
  unfold digits
  rw [Nat.toDigits_eq_ite (by decide)]
  split
  · rw [ite_eq_left (by omega : v/16 = 0)];rfl
  · rw [ite_eq_right (by omega : v/16 ≠ 0),List.length_append];rfl

theorem octetsEq (v : Nat) : octets v =
    (if v/16 = 0 then [] else octets (v/16)) ++ [UInt8.ofNat (digit v)] := by
  unfold octets
  rw [hexDigit,Nat.toDigits_eq_ite (by decide)]
  split
  · rename_i h
    rw [ite_eq_left (by omega : v/16 = 0),Nat.mod_eq_of_lt h];rfl
  · rw [ite_eq_right (by omega : v/16 ≠ 0),List.map_append];rfl

theorem digitsLe (m : Memory) (a : Args) : digits (value m a) ≤ 16 := by
  suffices aux : ∀ n v : Nat, v ≠ 0 → v < 16^n → digits v ≤ n by
    by_cases z : value m a = 0
    · rw [z];decide
    · exact aux 16 _ z (valueLt m a)
  intro n
  induction n with
  | zero => intro v nz fit;rw [Nat.pow_zero] at fit;omega
  | succ k ih =>
    intro v nz fit
    rw [digitsEq]
    rw [Nat.pow_succ] at fit
    by_cases h : v/16 = 0
    · rw [ite_eq_left h];omega
    · rw [ite_eq_right h];have := ih _ h (by omega);omega

theorem octets_length (v : Nat) : (octets v).length = digits v := by
  simp only [octets,digits,List.length_map]

theorem ref_eq (m : Memory) (a : Args) : ref m a = 48 :: 120 :: octets (value m a) := by
  simp [ref,EthLib.Base.hexNat,octets]
  <;> rfl

theorem finished {mem : Memory}
    (word : HoldsU64 mem a.out (cursor (digits (value m a))))
    (data : Suffix a mem (48 :: 120 :: octets (value m a))) :
    result m a Status.OK mem := by
  unfold result
  rw [ref_eq,List.length_cons,List.length_cons,octets_length]
  exact ⟨rfl,word,data⟩

theorem readHeader (he : Entry m a) (hd : d+8 ≤ 8) (hj : j < 8) :
    readable m a (addr (a.view+d) + addr j) := RlpHeader.inside he.viewFits hd hj

theorem publicValue (he : Entry m₁ a) (agree : ∀ p, readable m₁ a p → m₁ p = m₂ p) :
    value m₁ a = value m₂ a := by
  apply readLE_congr
  intro j hj
  rw [show addr (a.view+j) = addr a.view + addr j from BitVec.ofNat_add ..]
  exact agree _ (by simpa using readHeader he (d := 0) (by decide) hj)

abbrev ControlTrace (machine : Machine Args)
    (executed : machine.Env → machine.Final → List Address → Prop) : Prop :=
  ∀ (e₁ e₂ : machine.Env) (m₁ m₂ : Memory) (a : Args) (f₁ f₂ : machine.Final)
    (pcs₁ pcs₂ : List Address), Entry m₁ a → Entry m₂ a →
    machine.admissible e₁ m₁ a → machine.admissible e₂ m₂ a → machine.samePublic e₁ e₂ →
    (∀ p, readable m₁ a p → m₁ p = m₂ p) →
    executed e₁ f₁ pcs₁ → executed e₂ f₂ pcs₂ → pcs₁ = pcs₂

end Lantern.Reference.E1Qty
