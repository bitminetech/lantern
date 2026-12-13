import LanternProofs.RISCV64.lantern_initialize_beacon_state_from_eth1_size.Body

namespace Lantern.Proofs.RISCV64.lantern_initialize_beacon_state_from_eth1_size

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.GenesisSize Lantern.Proofs.GenesisSize
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 6000000

theorem mulLowExact (x y : Addr) : mult_to_bits_half .Signed .Signed x y .Low = x*y := by
  -- The first slice in Sail keeps 128 bits. A second slice keeps the low 64.
  have h' (n : Int) : ((BitVec.ofInt 129 n).extractLsb 127 0).extractLsb 63 0 = BitVec.ofInt 64 n := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb_toNat, Nat.shiftRight_zero, BitVec.toNat_ofInt]
    change ((n % (2^129 : Int)).toNat % 2^128) % 2^64 = (n % (2^64 : Int)).toNat
    rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by decide : 64 ≤ 128))]
    have hx := Int.toNat_emod (x := n % (2^129 : Int)) (y := (2^64 : Int))
      (Int.emod_nonneg _ (by decide)) (by decide)
    change ((n % (2^129 : Int)) % 2^64).toNat = (n % (2^129 : Int)).toNat % 2^64 at hx
    rw [← hx]
    rw [Int.emod_emod_of_dvd _ (by decide : (2^64 : Int) ∣ 2^129)]
  change (((BitVec.ofInt 129 (x.toInt * y.toInt)).extractLsb 127 0).extractLsb 63 0) = _
  rw [h', BitVec.ofInt_mul, BitVec.ofInt_toInt, BitVec.ofInt_toInt]

theorem mulHighExact {n s : Nat} (hn : n < 2^64) (hs : s < 2^64) :
    mult_to_bits_half .Unsigned .Unsigned (addr n) (addr s) .High = addr (n*s / 2^64) := by
  have hmul := Nat.mul_lt_mul'' hn hs
  have hm : n*s < 2^128 := by simpa only [← Nat.pow_add] using hmul
  have hw : n*s < 2^129 := by omega
  have h (n s : Nat) : ((n : Int) * (s : Int)) = ((n*s : Nat) : Int) := Int.natCast_mul n s |>.symm
  apply BitVec.eq_of_toNat_eq
  change (BitVec.extractLsb 127 64
    ((BitVec.ofInt 129 (((addr n).toNat : Int) * ((addr s).toNat : Int))).extractLsb 127 0)).toNat = _
  rw [addrExact hn, addrExact hs, h, BitVec.ofInt_natCast]
  simp only [BitVec.extractLsb_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw,
    Nat.shiftRight_eq_div_pow]
  rw [Nat.pow_zero, Nat.div_one, show 127 - 0 + 1 = 128 by decide,
    show 127 - 64 + 1 = 64 by decide, Nat.mod_eq_of_lt hm]

theorem mulHighNonzero {n s : Nat} (hn : n < 2^64) (hs : s < 2^64) :
    mult_to_bits_half .Unsigned .Unsigned (addr n) (addr s) .High ≠ 0 ↔ 2^64 ≤ n*s := by
  rw [mulHighExact hn hs]
  have hd : n*s / 2^64 < 2^64 := (Nat.div_lt_iff_lt_mul (by decide)).mpr (Nat.mul_lt_mul'' hn hs)
  constructor
  · intro hh
    by_cases hh' : 2^64 ≤ n*s
    · exact hh'
    · have hj : n*s / 2^64 = 0 := by omega
      exact (hh (hj ▸ rfl)).elim
  · intro h hz
    have e := congrArg BitVec.toNat hz
    rw [addrExact hd] at e
    change n*s / 2^64 = 0 at e
    omega

theorem carryTest {n s : Nat} (hn : n < 2^64) (hs : s < 2^64) :
    (addr (n+s)).toNat < (addr s).toNat ↔ 2^64 ≤ n+s := by
  rw [addrExact hs]
  change (n+s) % 2^64 < s ↔ 2^64 ≤ n+s
  by_cases h : n+s < 2^64
  · rw [Nat.mod_eq_of_lt h]
    omega
  · rw [show n+s = (n+s-2^64)+2^64 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega

end Lantern.Proofs.RISCV64.lantern_initialize_beacon_state_from_eth1_size
