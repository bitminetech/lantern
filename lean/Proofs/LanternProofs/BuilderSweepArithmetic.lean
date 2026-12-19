import LanternProofs.BuilderSweepBytes

namespace Lantern.Proofs.GetBuildersSweepWithdrawals
open Lantern.Reference Lantern.Reference.GetBuildersSweepWithdrawals
open Lantern.Reference.GetIndexForNewBuilder (toEthLibPreset log2SlotsPerEpoch slotsPerEpoch_eq_pow)
open Lantern.Models
open AddBuilderToRegistry (addrVal)

variable {a : Args} {m : Memory} {i : Nat}

def maximum (a : Args) := (toEthLibPreset a.preset).MAX_BUILDERS_PER_WITHDRAWALS_SWEEP.toNat
theorem maxLt (a : Args) : maximum a < 2^64 := UInt64.toNat_lt _
theorem clockLt (he : Entry m a) : epoch a < 2^64 :=
  Nat.lt_of_le_of_lt (Nat.div_le_self _ _) he.slotLt
theorem clockShift (he : Entry m a) :
    addr a.slot >>> log2SlotsPerEpoch a.preset = addr (epoch a) := by
  unfold epoch
  rw [slotsPerEpoch_eq_pow,← Nat.shiftRight_eq_div_pow,← he.clock,AddBuilderToRegistry.shiftWord]

theorem flagEq (i : Nat) : addr i ||| addr (2^40) = addr (named i).toNat := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by decide : 2^40 < 2^64),BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (UInt64.toNat_lt _)]
  unfold named EthLib.Consensus.convertBuilderIndexToValidatorIndex
  rw [UInt64.toNat_or]
  rfl

theorem bothLt {n : Nat} (small : n ≤ limit a) (used : a.used ≤ limit a) :
    n+a.used < 2^64 := by have := params a;omega


open EthLib.Consensus (Withdrawal)
variable {b : Memory} {j k : Nat} {ws : Array Withdrawal} {next : UInt64} {w : Withdrawal}

def cursor (a : Args) (j : Nat) := a.prior+j*48
theorem priorAligned (he : Entry m a) (hj : j < a.used) {off : Nat}
    (lo : off%8 = 0) (hi : off+8 ≤ 72) :
    Aligned a (cursor a j+off) 8 := by
  unfold cursor
  rw [Nat.add_assoc]
  exact priorSpan he (by omega) (by omega)

theorem priorRow (row : (prior m a)[j]? = some w) :
    j < a.used ∧ u64At m (cursor a j+32) = w.validatorIndex.toNat ∧
      u64At m (cursor a j+64) = w.amount.toNat := by
  obtain ⟨h,rfl⟩ := Array.getElem?_eq_some_iff.mp row
  rw [priorSize] at h
  simp only [prior,Array.getElem_ofFn,WithdrawalAppend.withdrawalAt,WithdrawalAppend.u64exact]
  exact ⟨h,congrArg (u64At m) (by unfold cursor;omega),congrArg (u64At m) (by unfold cursor;omega)⟩

theorem publishedRow (pub : Published m a b ws next k) (row : ws[j]? = some w) :
    j < ws.size ∧ u64At b (dest a j+48) = w.validatorIndex.toNat ∧
      u64At b (dest a j+80) = w.amount.toNat := by
  obtain ⟨h,rfl⟩ := Array.getElem?_eq_some_iff.mp row
  exact ⟨h,(pub.rows j h 1 (by decide)).2,(pub.rows j h 5 (by decide)).2⟩

theorem tags (w i : UInt64) : addr w.toNat ≠ addr i.toNat ↔ w ≠ i := by
  apply not_congr
  rw [← BitVec.toNat_inj,addrVal (UInt64.toNat_lt _),addrVal (UInt64.toNat_lt _)]
  exact UInt64.toNat_inj

theorem different (x y : BitVec 64) : (!(x-y == 0)) = true ↔ x ≠ y := by
  simp
  bv_omega

theorem carry (x y : UInt64) :
    (addr (x.toNat+y.toNat)).toNat < (addr y.toNat).toNat ↔ 2^64 ≤ x.toNat+y.toNat := by
  rw [addrVal (UInt64.toNat_lt _),BitVec.toNat_ofNat]
  have := UInt64.toNat_lt x
  have := UInt64.toNat_lt y
  by_cases h : x.toNat+y.toNat < 2^64
  · rw [Nat.mod_eq_of_lt h];omega
  rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
  omega

theorem leftShift (n i : Nat) : addr n <<< i = addr (n*2^i) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.shiftLeft_eq,Nat.mod_mul_mod]

theorem rowEnd (p j n : Nat) : addr (p+j*n)+addr (j*n+j*n) = addr (p+j*(n*3)) := by
  rw [show p+j*(n*3) = p+j*n+(j*n+j*n) by rw [← Nat.mul_assoc];omega]
  exact (BitVec.ofNat_add _ _).symm

theorem remainingNat (m : Memory) (a : Args) (i : Nat) (s : UInt64) :
    (remaining m a i s).toNat = balance m a i-s.toNat := by
  rw [remaining,EthLib.Base.Uint64.toNat_saturatingSub,balance,WithdrawalAppend.u64exact]

theorem remWord {s : UInt64} (hp : s.toNat < balance m a i) :
    addr (balance m a i) - addr s.toNat = addr (remaining m a i s).toNat := by
  rw [remainingNat,AddBuilderToRegistry.addrDiff (Nat.le_of_lt hp)]

theorem last (n : UInt64) :
    (addr n.toNat - 18446744073709551615 == 0) = true ↔ n.toNat = 2^64-1 := by
  rw [beq_iff_eq]
  have h : ∀ x y : BitVec 64, x - y = 0 ↔ x = y := by intros;bv_omega
  rw [h,← BitVec.toNat_inj,addrVal (UInt64.toNat_lt _)]
  rfl

theorem wraps (n : UInt64) : addr (n.toNat+1) = 0 ↔ n.toNat = 2^64-1 := by
  rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,show (0 : BitVec 64).toNat = 0 from rfl]
  have := UInt64.toNat_lt n
  by_cases h : n.toNat+1 < 2^64
  · rw [Nat.mod_eq_of_lt h];omega
  rw [show n.toNat+1 = 2^64 by omega,Nat.mod_self]
  omega

theorem oneLt (m : Memory) (q : Nat) : readLE m q 1 < 256 := by
  rw [AddBuilderToRegistry.lowByte,u8At]
  exact BitVec.isLt _

theorem fourLt (m : Memory) (q : Nat) : readLE m q 4 < 2^64 := by
  have le : ∀ q n, readLE m q n < 256^n := by
    intro q n
    induction n generalizing q with
    | zero => simp [readLE]
    | succ n ih =>
      have := ih (q+1)
      have lo := oneLt m q
      simp only [readLE,Nat.pow_succ] at lo ⊢
      omega
  have := le q 4
  omega

def startWrites (a : Args) (pos idx : Nat) (next amount : UInt64) : List (Nat × Nat) :=
  [(dest a pos+80,amount.toNat),(dest a pos+48,(named idx).toNat),
   (a.out,next.toNat+1),(dest a pos+40,next.toNat)]

def opened (a : Args) (pos idx : Nat) (next amount : UInt64) (zero : Bool) :=
  (if zero then [(dest a pos+72,0)] else []) ++ startWrites a pos idx next amount

theorem newCursor (p j : Nat) : addr (p+j*48) + 48 = addr (p+(j+1)*48) := by
  rw [show p+(j+1)*48 = p+j*48+48 by omega]
  exact (BitVec.ofNat_add _ 48).symm

end Lantern.Proofs.GetBuildersSweepWithdrawals
