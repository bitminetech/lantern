import LanternReference.ParentRoom

namespace Lantern.Proofs.ParentRoom
open Lantern.Reference Lantern.Reference.ParentRoom

variable {m : Memory} {a : Args}

def difference (m : Memory) (a : Args) (d : Nat) (n : Address) :=
  ((addr (field m a (d+16)) - addr (field m a d)) >>> 3) - n

def scale (k : Nat) (n : Address) : Address :=
  match k with
  | 24 => ((n <<< 1) + n) <<< 3
  | 12 => ((n <<< 1) + n) <<< 2
  | 5 => (n <<< 2) + n
  | 3 => (n <<< 1) + n
  | 2 => n <<< 1
  | _ => n

private theorem product {k : Nat} (hk : k = 24 ∨ k = 12 ∨ k = 5 ∨ k = 3 ∨ k = 2)
    (n : Nat) (hn : n*k < 2^63) : (scale k (addr n)).toNat = n*k := by
  rcases hk with rfl | rfl | rfl | rfl | rfl <;>
    simp only [scale,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,BitVec.toNat_add,BitVec.toNat_ofNat] <;> omega

private theorem fieldLt (m : Memory) (a : Args) (d : Nat) : field m a d < 2^64 := by
  rw [field,SeenSize.ethRead_eq]
  exact SeenSize.u64At_lt ..

private theorem roomIff {d k n : Nat} (hk : k = 24 ∨ k = 12 ∨ k = 5 ∨ k = 3 ∨ k = 2)
    (ok : sane m a d (k*8)) (small : n < 2^58) :
    difference m a d (scale k (addr (field m a (d+8) + n))) >>> 63 = 0#64 ↔
      fitsList m a d (k*8) n := by
  have hs := fieldLt m a d
  have ht := fieldLt m a (d+16)
  unfold sane fitsList at *
  have size : (field m a (d+8) + n)*k < 2^63 := by
    rcases hk with rfl|rfl|rfl|rfl|rfl <;> omega
  rw [difference,← BitVec.toNat_inj,BitVec.toNat_ushiftRight,BitVec.toNat_sub,product hk _ size,
      BitVec.toNat_ushiftRight,BitVec.toNat_sub,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
      Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,show (0#64).toNat = 0 from rfl]
  rcases hk with rfl|rfl|rfl|rfl|rfl <;> omega

def test1 (m : Memory) (a : Args) :=
  (0 : Address) ||| difference m a 0 (scale 24 (addr (field m a 8 + (field m a 88 + field m a 104))))

def test2 (m : Memory) (a : Args) :=
  test1 m a ||| difference m a 16 (scale 3 (addr (field m a 24 + (field m a 96))))

def test3 (m : Memory) (a : Args) :=
  test2 m a ||| difference m a 32 (scale 2 (addr (field m a 40 + (field m a 104))))

def test4 (m : Memory) (a : Args) :=
  test3 m a ||| difference m a 48 (scale 12 (addr (field m a 56 + (field m a 112))))

def test5 (m : Memory) (a : Args) :=
  test4 m a ||| difference m a 64 (scale 5 (addr (field m a 72 + (1))))

theorem status (he : Entry m a) : test5 m a >>> 63 = addr (ref m a) := by
  have limits := he.sizes
  simp only [reservations,counts,List.forall_mem_cons] at limits
  obtain ⟨h0,h1,h2,h3,h4,_⟩ := limits
  have yes : test5 m a >>> 63 = 0#64 ↔ enough m a := by
    simp only [test5,test4,test3,test2,test1,BitVec.ushiftRight_or_distrib,BitVec.or_eq_zero_iff]
    rw [roomIff (k := 24) (by decide) he.deposits h0]
    rw [roomIff (k := 3) (by decide) he.withdrawals h1]
    rw [roomIff (k := 2) (by decide) he.consolidations h2]
    rw [roomIff (k := 12) (by decide) he.builders h3]
    rw [roomIff (k := 5) (by decide) he.pending h4]
    simp only [enough,accommodates,counts,and_assoc,show (0 : Address) >>> 63 = 0#64 from rfl,true_and]
  rw [ref]
  split
  next h => exact yes.mpr h
  next h =>
    have ne := mt yes.mp h
    have bound := (test5 m a).isLt
    rw [←BitVec.toNat_inj,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,
      show (0#64).toNat = 0 from rfl] at ne
    rw [←BitVec.toNat_inj,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,
      show (addr Status.BUFFER_TOO_SMALL).toNat = 1 from rfl]
    omega

end Lantern.Proofs.ParentRoom
