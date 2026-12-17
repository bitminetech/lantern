import EthLib.Consensus.Time
import LanternReference.GetMaxPayloadGasLimit
import LanternReference.SeenSize

namespace Lantern.Reference.AppMetDelay

open Lantern.Models Lantern.Contract

structure Args where
  view : Nat
  out : Nat
  deriving DecidableEq, Repr

def argsList (a : Args) := [a.view,a.out]
def cell (a : Args) (i : Nat) := a.out+i*8

structure Entry (_ : Memory) (a : Args) : Prop where
  viewAligned : a.view % 8 = 0
  viewFit : Fits a.view 32
  outAligned : a.out % 8 = 0
  outFit : Fits a.out 8
  disjoint : Apart a.out 8 a.view 32

def Readable (a : Args) (p : Address) := Within a.view 32 p
def Writable (a : Args) (p : Address) := Within a.out 8 p

/-- A slot whose start overflows is later than any possible clock reading.
Delay is nonnegative. Clamp to the largest representable microsecond sample. -/
def delay (slot duration now genesis : Nat) : Nat :=
  let config := { EthLib.Consensus.Config.mainnet with SLOT_DURATION_MS := UInt64.ofNat duration }
  match EthLib.Consensus.computeTimeAtSlotMs config (UInt64.ofNat genesis) (UInt64.ofNat slot) with
  | .error _ => 0
  | .ok start => min ((now - start.toNat) * 1000) (2^64-1)

def ref (m : Memory) (a : Args) (_ : Nat) : Nat :=
  delay (SeenSize.ethRead m a.view 8) (SeenSize.ethRead m (a.view+8) 8)
    (SeenSize.ethRead m (a.view+16) 8) (SeenSize.ethRead m (a.view+24) 8)

def result (m : Memory) (a : Args) (st : Nat) (f : Memory) :=
  st = Status.OK ∧ ∀ i < 1, HoldsU64 f (cell a i) (ref m a i)

def spec : Spec Args where
  name := "lantern_app_met_delay"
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



theorem Entry.sub (he : Entry m a) {off : Nat} (h : off+8 ≤ 32) : Fits (a.view+off) 8 := by
  have := he.viewFit
  unfold Fits at *
  omega

theorem Entry.align (he : Entry m a) {off : Nat} (h : off % 8 = 0) : (a.view+off)%8 = 0 := by
  rw [Nat.add_mod,he.viewAligned,h]

theorem allowRead {off : Nat} (h : off+8 ≤ 32) {q : Address} (hp : Within (a.view+off) 8 q) :
    Readable a q := by
  unfold Readable Within at *;omega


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
def high (x y : W) := addr (x.toNat * y.toNat / 2^64)
def product (x y : W) : W := if high x y = 0 then x*y else -1
def minus (x y : W) : W := if x.toNat < y.toNat then 0 else x-y
def sample (slot duration now genesis : W) : W :=
  product (minus (minus now genesis) (product slot duration)) 1000

def output (m : Memory) (a : Args) (_ : Nat) : W :=
  sample (word m a.view) (word m (a.view+8)) (word m (a.view+16)) (word m (a.view+24))

def value (m : Memory) (a : Args) (i : Nat) := (output m a i).toNat
theorem valueLt (m : Memory) (a : Args) (i : Nat) : value m a i < 2^64 := BitVec.isLt _

theorem decode (m : Memory) (p : Nat) : SeenSize.ethRead m p 8 = (word m p).toNat := by
  rw [SeenSize.ethRead_eq,word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (SeenSize.u64At_lt m p)]
  rfl



theorem highZero (x y : W) : high x y = 0 ↔ x.toNat * y.toNat < 2^64 := by
  have lt : x.toNat * y.toNat ≤ (2^64-1)*(2^64-1) :=
    Nat.mul_le_mul (by have := x.isLt;omega) (by have := y.isLt;omega)
  rw [← BitVec.toNat_inj,high,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  change _ = 0 ↔ _
  omega

theorem productNat (x y : W) : (product x y).toNat = min (x.toNat*y.toNat) (2^64-1) := by
  unfold product
  split
  · rename_i h
    have := (highZero x y).mp h
    rw [BitVec.toNat_mul,Nat.mod_eq_of_lt this,Nat.min_eq_left (by omega)]
  · rename_i h
    have := mt (highZero x y).mpr h
    rw [Nat.min_eq_right (by omega)]
    decide

theorem minusNat (x y : W) : (minus x y).toNat = x.toNat-y.toNat := by
  have := x.isLt
  unfold minus
  split
  · change 0 = _
    omega
  · rw [BitVec.toNat_sub]
    omega

theorem delayNat (x y now g : W) :
    delay x.toNat y.toNat now.toNat g.toNat = (sample x y now g).toNat := by
  have nx := x.isLt
  have ny := y.isLt
  have ng := g.isLt
  have nn := now.isLt
  unfold sample
  rw [productNat,minusNat,minusNat,productNat,show (1000 : W).toNat = 1000 by decide]
  let xu := UInt64.ofNat x.toNat
  let yu := UInt64.ofNat y.toNat
  let gu := UInt64.ofNat g.toNat
  have xx : xu.toNat = x.toNat := by simp [xu]
  have yy : yu.toNat = y.toNat := by simp [yu]
  have gg : gu.toNat = g.toNat := by simp [gu]
  change (match (EthLib.Base.Uint64.mulChecked xu yu >>= fun p =>
      EthLib.Base.Uint64.addChecked gu p) with
    | .error _ => 0
    | .ok start => min ((now.toNat - start.toNat) * 1000) (2^64-1)) = _
  by_cases h : x.toNat*y.toNat < 2^64
  · have prod : (xu*yu).toNat = x.toNat*y.toNat := by
      rw [UInt64.toNat_mul,xx,yy,Nat.mod_eq_of_lt h]
    by_cases a : g.toNat+x.toNat*y.toNat < 2^64
    · simp only [EthLib.Base.Uint64.mulChecked,xx,yy,h,ite_true,Bind.bind,Except.bind,
        EthLib.Base.Uint64.addChecked,gg,prod,a,UInt64.toNat_add,Nat.mod_eq_of_lt a]
      rw [Nat.min_eq_left (show x.toNat*y.toNat ≤ 2^64-1 by omega),Nat.sub_sub]
    · simp only [EthLib.Base.Uint64.mulChecked,xx,yy,h,ite_true,Bind.bind,Except.bind,
        EthLib.Base.Uint64.addChecked,gg,prod,a,ite_false]
      omega
  · simp only [EthLib.Base.Uint64.mulChecked,xx,yy,h,ite_false,Bind.bind,Except.bind]
    omega

theorem agrees (m : Memory) (a : Args) : ref m a = value m a := by
  funext i
  simp only [ref,decode,value,output,delayNat]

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

end Lantern.Reference.AppMetDelay
