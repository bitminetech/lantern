import LanternReference.GetIndexForNewBuilder
import LanternProofs.BuilderPaymentsRotation

namespace Lantern.Proofs.ProcessBuilderPendingPayments

open Lantern.Models Lantern.Contract
open Lantern.Reference Lantern.Reference.ProcessBuilderPendingPayments
open EthLib.Consensus (BuilderPendingPayment BuilderPendingWithdrawal processBuilderPendingPayments
  getBuilderPaymentQuorumThreshold shiftPayments releasedPayments)

set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

variable {m b c : Memory} {a : Args} {p n i j k : Nat}


open AddBuilderToRegistry (addrVal addrZero addrDiff)
variable {acc : Nat}

def raised (n : Nat) := max 1000000000 n
def unit (a : Args) (n : Nat) := n / slots a
def scaled (a : Args) (n : Nat) := 6*unit a n
def left (a : Args) (i : Nat) := a.validators-i
def base (a : Args) := a.state+payOffset a.preset
def nextEntry (a : Args) (i : Nat) := entryAt a (a.count+i)

theorem leftShift (n i : Nat) : addr n <<< i = addr (n*2^i) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.shiftLeft_eq,Nat.mod_mul_mod]

theorem unitShift (a : Args) (small : n < 2^64) :
    addr n >>> GetIndexForNewBuilder.log2SlotsPerEpoch a.preset = addr (unit a n) := by
  apply BitVec.eq_of_toNat_eq
  have lt : unit a n < 2^64 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) small
  rw [BitVec.toNat_ushiftRight,addrVal small,addrVal lt,Nat.shiftRight_eq_div_pow]
  unfold unit slots
  cases a.preset <;> rfl

theorem scaledLt (a : Args) (small : n < 2^64) : scaled a n < 2^64 := by
  unfold scaled unit slots
  rw [Nat.mul_comm]
  exact BuilderPaymentQuorum.fitsProduct _ small

theorem carry (x y : Nat) (hx : x < 2^64) (hy : y < 2^64) :
    (addr (x+y)).toNat < (addr x).toNat ↔ 2^64 ≤ x+y := by
  rw [addrVal hx,BitVec.toNat_ofNat];omega

theorem countLt (he : Entry m a) (le : i ≤ slots a) (en : sufficient a) :
    a.count+i < 2^64 := by
  have := bounds he
  have := en.1
  unfold room used at *
  omega

theorem finalLt (he : Entry m a) (en : sufficient a) : finalCount a < 2^64 :=
  countLt he (lengthLe a _) en

theorem roomLt (he : Entry m a) : room a < 2^64 := by
  have := bounds he
  unfold room
  omega

theorem needLt (he : Entry m a) : need a < 2^64 := by
  have := bounds he
  unfold need used at *
  omega

theorem capLt (he : Entry m a) : a.capacity < 2^64 :=
  he.capacity ▸ GetTotalActiveBalance.u64At_lt m _

theorem leftLt (he : Entry m a) (i : Nat) : a.validators-i < 2^64 := by
  have := bounds he
  unfold used at *
  omega

theorem slotsLt (a : Args) : 40*slots a < 2^64 := by have := slotBounds a;omega

theorem currentLt (a : Args) : current a < 2^64 :=
  Nat.lt_of_le_of_lt (Nat.div_le_self _ _) a.slot.toNat_lt

theorem quorumLt (a : Args) (ok : total a < 2^64) : quorum a < 2^64 :=
  BuilderPaymentQuorum.fitsQuorum _ (by omega)

theorem decLeft {i n : Nat} (hi : i < n) :
    addr (n-i)-1 = addr (n-(i+1)) := addrDiff (by omega : 1 ≤ n-i)

theorem nonzero {i n : Nat} (hi : i < n) (small : n ≤ 224) :
    addr (n-(i+1)) ≠ 0#64 ↔ i+1 < n := by
  rw [Ne,addrZero (by omega)]
  omega

theorem plusAddr (x y z : Nat) (eq : x+y = z) :
    addr x + addr y = addr z := by rw [← eq];exact (BitVec.ofNat_add _ _).symm

end Lantern.Proofs.ProcessBuilderPendingPayments
