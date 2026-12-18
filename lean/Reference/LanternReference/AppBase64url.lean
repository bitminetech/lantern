import EthLib.Base.Base64
import LanternReference.GetMaxPayloadGasLimit
import LanternReference.SeenSize

namespace Lantern.Reference.AppBase64url

open Lantern.Models Lantern.Contract

structure Args where
  view : Nat
  table : Nat
  out : Nat
  bits : Nat
  deriving DecidableEq, Repr

def argsList (a : Args) := [a.view,a.table,a.out]
def cell (a : Args) (i : Nat) := a.out+i*8

open EthLib.Base.Base64

def code (c : Char) : Nat := (decodeSextet c).getD (2^24)

def digit (z k : Nat) := z / 2^k % 256
def loc (a : Args) (k : Nat) := a.table + digit a.bits k * 8

def alphabet (m : Memory) (a : Args) (k : Nat) :=
  u64At m (loc a k) = code (Char.ofNat (digit a.bits k))

structure Entry (m : Memory) (a : Args) : Prop where
  viewAligned : a.view % 8 = 0
  viewFit : Fits a.view 8
  tableAligned : a.table % 8 = 0
  tableFit : Fits a.table 2048
  outAligned : a.out % 8 = 0
  outFit : Fits a.out 8
  apart : Apart a.out 8 a.view 8
  separate : Apart a.out 8 a.table 2048

  group : u64At m a.view = a.bits
  small : a.bits < 2^32
  digit0 : alphabet m a 24
  digit1 : alphabet m a 16
  digit2 : alphabet m a 8
  digit3 : alphabet m a 0

def Readable (a : Args) (p : Address) := Within a.view 8 p ∨ Within a.table 2048 p
def Writable (a : Args) (p : Address) := Within a.out 8 p

abbrev W := BitVec 64

def pack (b c d e : W) : W :=
  b ||| (c <<< 6) ||| (d <<< 12) ||| (e <<< 18)

def decodeWord (z : Nat) :=
  let v := fun k => addr (code (Char.ofNat (digit z k)))
  pack (v 24) (v 16) (v 8) (v 0)

def number (a b c d : Nat) := a * 2^18 + b * 2^12 + c * 2^6 + d

theorem packed (a b c d : Nat) (ha : a < 64) (hb : b < 64) (hc : c < 64) (hd : d < 64) :
    (pack (addr d) (addr c) (addr b) (addr a)).toNat = number a b c d := by
  have join (n x y : Nat) (h : x < 2^n) : x ||| (y <<< n) = y * 2^n + x := by
    rw [Nat.or_comm,← Nat.shiftLeft_add_eq_or_of_lt h,Nat.shiftLeft_eq]
  simp only [pack,addr,BitVec.toNat_or,BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,Nat.shiftLeft_eq]
  repeat rw [Nat.mod_eq_of_lt (by omega)]
  rw [← Nat.shiftLeft_eq,join _ _ _ (by omega),← Nat.shiftLeft_eq b,join _ _ _ (by omega),
    ← Nat.shiftLeft_eq a,join _ _ _ (by omega)]
  unfold number
  omega

theorem full (a b c d : Char) (w x y z : Nat)
    (ha : decodeSextet a = some w) (hb : decodeSextet b = some x)
    (hc : decodeSextet c = some y) (hd : decodeSextet d = some z) :
    let n := number w x y z
    decodeList 0 [a,b,c,d] =
      .ok [UInt8.ofNat (n / 2^16), UInt8.ofNat (n / 2^8 % 256), UInt8.ofNat (n % 256)] := by
  simp [decodeList,readSextet,ha,hb,hc,hd,number] <;> rfl

theorem pair (a b : Char) (w x : Nat)
    (ha : decodeSextet a = some w) (hb : decodeSextet b = some x)
    (pad : number w x 0 0 % 2^16 = 0) :
    decodeList 0 [a,b] = .ok [UInt8.ofNat (number w x 0 0 / 2^16)] := by
  simp [number] at pad
  simp [decodeList,readSextet,ha,hb,number,pad,bind,Except.bind,pure,Except.pure]

theorem triple (a b c : Char) (w x y : Nat)
    (ha : decodeSextet a = some w) (hb : decodeSextet b = some x)
    (hc : decodeSextet c = some y) (pad : number w x y 0 % 2^8 = 0) :
    let n := number w x y 0
    decodeList 0 [a,b,c] = .ok [UInt8.ofNat (n / 2^16), UInt8.ofNat (n / 2^8 % 256)] := by
  simp [number] at pad
  simp [decodeList,readSextet,ha,hb,hc,number,pad,bind,Except.bind,pure,Except.pure]

def ref (m : Memory) (a : Args) (_ : Nat) :=
  (decodeWord (SeenSize.ethRead m a.view 8)).toNat

def result (m : Memory) (a : Args) (st : Nat) (f : Memory) :=
  st = Status.OK ∧ ∀ i < 1, HoldsU64 f (cell a i) (ref m a i)

def spec : Spec Args where
  name := "lantern_app_base64url"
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



theorem locBound (a : Args) (k : Nat) : digit a.bits k * 8 + 8 ≤ 2048 := by
  unfold digit
  omega

theorem Entry.locFit (he : Entry m a) (k : Nat) : Fits (loc a k) 8 := by
  have := he.tableFit
  have := locBound a k
  unfold Fits loc at *
  omega

theorem Entry.locAligned (he : Entry m a) (k : Nat) : loc a k % 8 = 0 := by
  simp [loc,Nat.add_mod,he.tableAligned]

theorem tableRead {k : Nat} {q : Address} (h : Within (loc a k) 8 q) : Readable a q := by
  have := locBound a k
  right
  unfold Within loc at *
  omega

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

def word (m : Memory) (p : Nat) := addr (u64At m p)

def value (m : Memory) (a : Args) (_ : Nat) :=
  (pack (word m (loc a 24)) (word m (loc a 16)) (word m (loc a 8)) (word m (loc a 0))).toNat

theorem valueLt (m : Memory) (a : Args) (i : Nat) : value m a i < 2^64 := BitVec.isLt _

theorem agrees (he : Entry m a) : ref m a = value m a := by
  funext i
  have rd : SeenSize.ethRead m a.view 8 = u64At m a.view := by
    rw [SeenSize.ethRead_eq];rfl
  simp only [ref,rd,he.group,decodeWord,value,word,show u64At m (loc a 24) = _ from he.digit0,
    show u64At m (loc a 16) = _ from he.digit1,show u64At m (loc a 8) = _ from he.digit2,
    show u64At m (loc a 0) = _ from he.digit3]

theorem tableOffset (he : Entry m a) (k : Nat) :
    (((addr a.bits >>> k) &&& (255 : W)) <<< 3) = addr (digit a.bits k * 8)
    := by
  have bits : (addr a.bits).toNat = a.bits :=
    Nat.mod_eq_of_lt (by have := he.small;omega)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft,BitVec.toNat_and,BitVec.toNat_ushiftRight,bits,
    show (255 : W).toNat = 2^8-1 by rfl,Nat.and_two_pow_sub_one_eq_mod,Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow]
  rfl

theorem tableAddr (he : Entry m a) (k : Nat) :
    addr a.table + (((addr a.bits >>> k) &&& (255 : W)) <<< 3) = addr (loc a k) := by
  rw [tableOffset he,← BitVec.ofNat_add];rfl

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

theorem Filled.finish (hc : Filled m a 1 m') (he : Entry m a) : result m a Status.OK m' := by
  rw [result,agrees he]
  exact ⟨rfl,hc.words⟩

end Lantern.Reference.AppBase64url
