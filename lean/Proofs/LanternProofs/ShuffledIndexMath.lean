import LanternProofs.ShuffledIndexMessage

namespace Lantern.Reference.ShuffledIndex
open EthLib.Consensus.Shuffle

variable {i n p r : Nat}

def candidate (i n p : Nat) := (p+n-i) % n
def position (i n p : Nat) := max i (candidate i n p)

theorem candidateBound (hi : i < n) : candidate i n p < n :=
  Nat.mod_lt _ (by omega)

theorem positionBound (hi : i < n) : position i n p < n :=
  by unfold position;have := candidateBound (p := p) hi;omega

theorem candidateValue (hi : i < n) (hp : p < n) :
    candidate i n p = if p+n-i < n then p+n-i else p+n-i-n := by
  unfold candidate
  split
  · exact Nat.mod_eq_of_lt (by omega)
  · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]

theorem indexValue (v : Seed) (i n r : Nat) :
    indexRound v n r i =
    let k := pivot v r n
    let pos := position i n k
    if bitAt (bucketBits v r (pos/256)) pos then candidate i n k else i := rfl

theorem packedValue (hi : i < 2^40) (hr : r < 256) :
    (addr i &&& (-256#64) ||| addr r) = addr (packed r i) := by
  rw [show -256#64 = BitVec.allOnes 64 <<< 8 from rfl,← BitVec.shiftLeft_ushiftRight]
  apply BitVec.eq_of_toNat_eq
  simp only [addr,BitVec.toNat_or,BitVec.toNat_shiftLeft,BitVec.toNat_ushiftRight,
    BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : i < 2^64),Nat.mod_eq_of_lt (by omega : r < 2^64),
    Nat.mod_eq_of_lt (packFits hr hi)]
  have fit : i >>> 8 <<< 8 < 2^64 := by rw [Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow];omega
  rw [Nat.mod_eq_of_lt fit,← Nat.shiftLeft_add_eq_or_of_lt (by exact hr : r < 2^8),
    Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow,packed]
  omega

theorem modWord {w : BitVec 64} (hn : n < 2^64) :
    w - w / addr n * addr n = addr (w.toNat % n) := by
  have z : (w / addr n).toNat = w.toNat / n := by
    rw [BitVec.toNat_udiv,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hn]
  have eq := Nat.mod_add_div w.toNat n
  rw [Nat.mul_comm n] at eq
  apply BitVec.eq_of_toNat_eq
  have := w.isLt
  rw [BitVec.toNat_sub,BitVec.toNat_mul,z,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hn,
    Nat.mod_eq_of_lt (by omega : w.toNat/n*n < 2^64),BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : w.toNat % n < 2^64)]
  omega

theorem byteLocation (hi : i < 2^64) :
    (addr i >>> 3 &&& 31#64) = addr (i%256/8) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and,BitVec.toNat_ushiftRight,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hi,
    Nat.shiftRight_eq_div_pow,show (31#64).toNat = 2^5-1 from rfl,Nat.and_two_pow_sub_one_eq_mod,
    BitVec.toNat_ofNat]
  omega

theorem bitLocation (hi : i < 2^64) : (addr i &&& 7#64) = addr (i%8) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hi,show (7#64).toNat = 2^3-1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod,BitVec.toNat_ofNat]
  omega

end Lantern.Reference.ShuffledIndex
