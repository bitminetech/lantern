import LanternReference.ProduceChoice

namespace Lantern.Proofs.ProduceChoice
open Lantern.Reference Lantern.Reference.ProduceChoice

abbrev Limb := BitVec 64

def divN (x r : Limb) := r.toNat * radix + x.toNat
def quotient (x r : Limb) := addr (divN x r / 100)
def remainder (x r : Limb) := addr (divN x r % 100)

theorem remLt (x r : Limb) : (remainder x r).toNat < 100 := by
  rw [remainder,BitVec.toNat_ofNat]
  omega

theorem quotientNat (x r : Limb) (hr : r.toNat < 100) :
    (quotient x r).toNat = divN x r / 100 := by
  rw [quotient,BitVec.toNat_ofNat,Nat.mod_eq_of_lt]
  unfold divN radix
  omega

theorem remainderNat (x r : Limb) : (remainder x r).toNat = divN x r % 100 := by
  rw [remainder,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

structure Four where
  a : Limb
  b : Limb
  c : Limb
  d : Limb

def Four.n (v : Four) := join v.a.toNat v.b.toNat v.c.toNat v.d.toNat

def divided (v : Four) : Four :=
  let r3 := remainder v.d 0
  let r2 := remainder v.c r3
  let r1 := remainder v.b r2
  ⟨quotient v.a r1, quotient v.b r2, quotient v.c r3, quotient v.d 0⟩

theorem dividedNat (v : Four) : (divided v).n = v.n / 100 := by
  simp only [Four.n,divided,join,quotientNat _ 0 (by decide),quotientNat _ _ (remLt ..)]
  simp only [divN,remainderNat,radix,show (0 : Limb).toNat = 0 by rfl]
  omega

def prodN (x y c : Limb) := x.toNat * y.toNat + c.toNat
def low (x y c : Limb) := addr (prodN x y c)
def high (x y c : Limb) := addr (prodN x y c / radix)

theorem prodBound (x y c : Limb) : prodN x y c < radix * radix := by
  have h := Nat.mul_le_mul (show x.toNat ≤ radix-1 by unfold radix;omega)
    (show y.toNat ≤ radix-1 by unfold radix;omega)
  unfold prodN
  unfold radix at *
  omega

theorem stepNat (x y c : Limb) :
    (low x y c).toNat + radix * (high x y c).toNat = x.toNat * y.toNat + c.toNat := by
  have h := (Nat.div_lt_iff_lt_mul (show 0 < radix by decide)).mpr (prodBound x y c)
  rw [low,high,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt h]
  exact Nat.mod_add_div _ _

def scaled (v : Four) (x : Limb) : Four × Limb :=
  let c0 := high v.a x 0
  let c1 := high v.b x c0
  let c2 := high v.c x c1
  (⟨low v.a x 0,low v.b x c0,low v.c x c1,low v.d x c2⟩,high v.d x c2)

theorem scaledNat (v : Four) (x : Limb) :
    (scaled v x).1.n + 2^256 * (scaled v x).2.toNat = x.toNat * v.n := by
  have z : (0 : Limb).toNat = 0 := rfl
  have a := stepNat v.a x 0
  have b := stepNat v.b x (high v.a x 0)
  have c := stepNat v.c x (high v.b x (high v.a x 0))
  have d := stepNat v.d x (high v.c x (high v.b x (high v.a x 0)))
  rw [Nat.mul_comm x.toNat]
  simp only [scaled,Four.n,join,Nat.add_mul,Nat.mul_assoc]
  unfold radix at *
  omega

def fill (carry x : Limb) : Limb := if carry = 0 then x else -1
def clipped (v : Four) (x : Limb) : Four :=
  let (p,k) := scaled v x
  ⟨fill k p.a,fill k p.b,fill k p.c,fill k p.d⟩

theorem fourLe (v : Four) : v.n ≤ ceiling := by
  unfold Four.n join radix ceiling
  omega

theorem clippedNat (v : Four) (x : Limb) :
    (clipped v x).n = min (x.toNat * v.n) ceiling := by
  have eq := scaledNat v x
  have le := fourLe (scaled v x).1
  by_cases h : (scaled v x).2 = 0
  · rw [h] at eq
    simp only [show (0 : Limb).toNat = 0 by rfl,Nat.mul_zero,Nat.add_zero] at eq
    rw [← eq,Nat.min_eq_left le]
    simp only [clipped,fill,h,ite_true,Four.n]
  · have pos : 0 < (scaled v x).2.toNat := by
      rw [← BitVec.toNat_inj,show (0 : Limb).toNat = 0 by rfl] at h
      omega
    rw [Nat.min_eq_right (by unfold ceiling;omega)]
    simp only [clipped,fill,Four.n,h,ite_false]
    rfl

theorem decideBit (p : Prop) [Decidable p] : (decide p).toNat = if p then 1 else 0 := by
  split
  · rename_i h; rw [decide_eq_true h];rfl
  · rename_i h; rw [decide_eq_false h];rfl

def borrow (x y : Limb) (b : Bool) := decide (x.toNat < y.toNat + b.toNat)
def below (x y : Four) :=
  borrow x.d y.d (borrow x.c y.c (borrow x.b y.b (borrow x.a y.a false)))

theorem belowNat (x y : Four) : below x y = decide (x.n < y.n) := by
  unfold below borrow Four.n join radix
  simp only [decideBit,show false.toNat = 0 by rfl]
  repeat' split
  all_goals simp only [decide_eq_decide] <;> omega

def bid (m : Memory) (a : Args) : Four :=
  ⟨word m a 0,word m a 8,word m a 16,word m a 24⟩

def engine (m : Memory) (a : Args) : Four :=
  ⟨word m a 32,word m a 40,word m a 48,word m a 56⟩

def choice (m : Memory) (a : Args) :=
  below (engine m a) (clipped (divided (bid m a)) (word m a 64))

theorem choice_eq (m : Memory) (a : Args) :
    (choice m a).toNat = value m a 0 := by
  rw [choice,belowNat,clippedNat,dividedNat]
  exact decideBit _

/-- The low and high halves of a full-width multiply, then the incoming carry. -/
def mulLo (x y : Limb) := x * y
def mulHi (x y : Limb) := addr (x.toNat * y.toNat / radix)

theorem lowEq (x y c : Limb) : mulLo x y + c = low x y c := by
  apply BitVec.eq_of_toNat_eq
  simp only [mulLo,low,prodN,BitVec.toNat_add,BitVec.toNat_mul,BitVec.toNat_ofNat,Nat.mod_add_mod]

theorem highEq (x y c : Limb) :
    mulHi x y + addr (decide (radix ≤ (mulLo x y).toNat + c.toNat)).toNat = high x y c := by
  have plus (a b : Nat) : addr a + addr b = addr (a+b) := (BitVec.ofNat_add ..).symm
  rw [mulHi,decideBit,high,plus]
  apply congrArg addr
  have a := Nat.mod_add_div (x.toNat*y.toNat) radix
  have b := Nat.mod_lt (x.toNat*y.toNat) (show radix > 0 by decide)
  unfold prodN mulLo
  rw [BitVec.toNat_mul]
  unfold radix at *
  split <;> omega

abbrev halfBase : Nat := 2^32

def highHalf (v : Limb) := v >>> (32 : Nat)
def lowHalf (v : Limb) := (v <<< (32 : Nat)) >>> (32 : Nat)
def splice (x y : Limb) := x + (y <<< (32 : Nat))
def halfQ (x : Limb) := x / 100
def halfR (x : Limb) := x - halfQ x * 100

theorem highHalfNat (v : Limb) : (highHalf v).toNat = v.toNat / halfBase := by
  rw [highHalf,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]

theorem lowHalfNat (v : Limb) : (lowHalf v).toNat = v.toNat % halfBase := by
  rw [lowHalf,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq]
  unfold halfBase
  omega

theorem spliceNat (x y : Limb) (hx : x.toNat < halfBase) (hy : y.toNat < halfBase) :
    (splice x y).toNat = x.toNat + y.toNat * halfBase := by
  rw [splice,BitVec.toNat_add,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq]
  unfold halfBase at *
  omega

theorem halfQNat (x : Limb) : (halfQ x).toNat = x.toNat / 100 := by
  rw [halfQ,BitVec.toNat_udiv]
  rfl

theorem halfRNat (x : Limb) : (halfR x).toNat = x.toNat % 100 := by
  have t : (halfQ x * 100).toNat = x.toNat / 100 * 100 := by
    rw [BitVec.toNat_mul,halfQNat,show (100 : Limb).toNat = 100 by rfl,Nat.mod_eq_of_lt (by omega)]
  rw [halfR,BitVec.toNat_sub_of_le (by change (halfQ x * 100).toNat ≤ x.toNat;omega),t]
  omega

def upper (x r : Limb) := splice (highHalf x) r
def lower (x r : Limb) := splice (lowHalf x) (halfR (upper x r))

theorem longDivision (x r : Limb) (h : r.toNat < 100) :
    splice (halfQ (lower x r)) (halfQ (upper x r)) = quotient x r ∧
    halfR (lower x r) = remainder x r := by
  have hu : (upper x r).toNat = x.toNat / halfBase + r.toNat * halfBase := by
    rw [upper,spliceNat,highHalfNat]
    · rw [highHalfNat];unfold halfBase;omega
    · unfold halfBase;omega
  have hl : (lower x r).toNat = x.toNat % halfBase + ((upper x r).toNat % 100) * halfBase := by
    rw [lower,spliceNat,lowHalfNat,halfRNat]
    · rw [lowHalfNat];unfold halfBase;omega
    · rw [halfRNat];unfold halfBase;omega
  constructor
  · apply BitVec.eq_of_toNat_eq
    rw [spliceNat,halfQNat,halfQNat,quotientNat _ _ h]
    · unfold divN radix;unfold halfBase at *;omega
    · rw [halfQNat];unfold halfBase at *;omega
    · rw [halfQNat];unfold halfBase at *;omega
  · apply BitVec.eq_of_toNat_eq
    rw [halfRNat,remainderNat]
    unfold divN radix;unfold halfBase at *;omega

end Lantern.Proofs.ProduceChoice
