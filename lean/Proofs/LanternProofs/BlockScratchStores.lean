import LanternReference.BlockScratch
import LanternReference.GetMaxPayloadGasLimit

namespace Lantern.Proofs.BlockScratch

open Lantern.Reference Lantern.Reference.BlockScratch

variable {m m' m'' : Memory} {a : Args}

structure Store (before after : Memory) (p v : Nat) : Prop where
  value : HoldsU64 after p v
  outside : ∀ q, ¬Within p 8 q → after q = before q

theorem outFit (he : Entry m a) {d : Nat} (h : d+8 ≤ 8) : Fits (a.out+d) 8 := by
  have := he.outFits
  unfold Fits at *
  omega

theorem inOut {d : Nat} (h : d+8 ≤ 8) (q : Address) (hw : Within (a.out+d) 8 q) :
    writable m a q := by
  unfold writable Within at *
  omega

theorem inWord (he : Entry m a) {d j : Nat} (h : d+8 ≤ 8) (hj : j < 8) :
    writable m a (addr (a.out+d)+addr j) :=
  RlpHeader.inside he.outFits h hj

theorem out0 (he : Entry m a) : Fits a.out 8 := outFit he (d := 0) (by decide)

def Framed (m : Memory) (a : Args) (mem : Memory) :=
  ∀ q, ¬writable m a q → mem q = m q

theorem Store.frame {d v : Nat} (h : Store m' m'' (a.out+d) v) (le : d+8 ≤ 8)
    (fr : Framed m a m') : Framed m a m'' :=
  fun q hq => (h.outside q (fun w => hq (inOut le q w))).trans (fr q hq)


theorem publishAll {left mem : Memory} (_he : Entry m a)
    (fr : Framed m a left) (x : Store left mem a.out (ref m a)) :
    result m a 0 mem ∧ Framed m a mem :=
  ⟨⟨rfl,x.value⟩,x.frame (d := 0) (by decide) fr⟩

def choose (x y : Address) : Address :=
  let d := y-x
  let w := 0-1-y
  x + (d &&& (((((x ||| w) &&& d) ||| (w &&& x)) >>> 63) - 1))

theorem choose_eq (x y : Address) : (choose x y).toNat = max x.toNat y.toNat := by
  have H (u : Address) : u >>> 63 = if u.toNat < 2^63 then 0#64 else 1#64 := by
    rw [← BitVec.toNat_inj, BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
    have := u.isLt
    split <;> simp only [BitVec.toNat_ofNat] <;> omega
  have hx := x.isLt
  have hy := y.isLt
  have sub := BitVec.toNat_sub y x
  have inv := BitVec.toNat_sub ((0 : Address)-1) y
  rw [show ((0 : Address)-1).toNat = 2^64-1 by decide] at inv
  have all (v : Address) : v &&& (0#64-1) = v := BitVec.and_allOnes ..
  simp only [choose,BitVec.ushiftRight_or_distrib,BitVec.ushiftRight_and_distrib]
  simp only [H]
  split <;> split <;> split <;> simp only [BitVec.or_zero,BitVec.zero_or,BitVec.and_zero,
    BitVec.zero_and,BitVec.or_self,BitVec.and_self,all,show 1#64-1 = 0#64 by decide,BitVec.add_zero,
    BitVec.toNat_add,BitVec.toNat_sub] <;> omega

def test1 (m : Memory) (a : Args) : Address :=
  let n := addr (field m a 0) <<< 3
  choose ((((n <<< 2) + n) <<< 1) + addr (field m a 8)) (n + addr (field m a 16))
def test2 (m : Memory) (a : Args) := choose (test1 m a) (addr (field m a 24))
def test3 (m : Memory) (a : Args) := choose (test2 m a) (addr (field m a 32))
def test4 (m : Memory) (a : Args) := choose (test3 m a) (addr (field m a 40) + addr (field m a 48))

theorem fieldLt (m : Memory) (a : Args) (d : Nat) : field m a d < 2^64 := by
  rw [field, SeenSize.ethRead_eq]
  exact SeenSize.u64At_lt ..

private theorem sizes {n a b : Nat} (hn : n < 2^57) (ha : a < 2^32) (hb : b < 2^32) :
    let v := addr n <<< 3
    ((((v <<< 2) + v) <<< 1) + addr a).toNat = 10*(8*n)+a ∧
    (v + addr b).toNat = 8*n+b := by
  simp only [BitVec.toNat_add,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,BitVec.toNat_ofNat]
  omega

private theorem sum {x y : Nat} (h : x+y < 2^64) : (addr x + addr y).toNat = x+y := by
  rw [BitVec.toNat_add,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
  omega

theorem answer (he : Entry m a) : (test4 m a).toNat = ref m a := by
  obtain ⟨att,sync⟩ := sizes he.validators he.attest he.sync
  rw [test4,choose_eq,test3,choose_eq,test2,choose_eq]
  unfold test1
  dsimp only
  rw [choose_eq,att,sync,sum he.transactions,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (fieldLt m a 24),Nat.mod_eq_of_lt (fieldLt m a 32)]
  rfl

theorem bounds (he : Entry m a) : ref m a < 2^64 := by
  rw [← answer he]
  exact (test4 m a).isLt

end Lantern.Proofs.BlockScratch
