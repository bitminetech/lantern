import LanternProofs.PayloadIndexAfter

namespace Lantern.Proofs.GetIndexedPayloadAttestation

open Lantern.Models Lantern.Contract
open Lantern.Reference Lantern.Reference.GetIndexedPayloadAttestation
open Lantern.Reference.GetPtc (toEthLibPreset count width extent slotsPerEpoch log2SlotsPerEpoch)
open EthLib.Consensus (getPtc getIndexedPayloadAttestation ptcAttesters)
open Lantern.Reference.ForkDataRoot (Wrote)

set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

variable {m b c : Memory} {a : Args} {p n i j k : Nat}


open AddBuilderToRegistry (addrVal addrZero addrDiff)

theorem requestedAddr (a : Args) :
    addr a.vote + (if a.preset = .mainnet then 96 else 40) = addr (body a+32) := by
  unfold body maskAddr
  rw [Nat.add_assoc]
  generalize a.preset = pr
  cases pr <;> exact (BitVec.ofNat_add ..).symm

theorem asAddr (v : Address) : v = addr v.toNat := by simp [addr]

def delta (a : Args) := (addr (epoch a) + 1 - addr (nowEpoch a)).toNat
def rangeOk (a : Args) := nowEpoch a ≤ epoch a + 1 ∧ epoch a ≤ nowEpoch a + 1
instance (a : Args) : Decidable (rangeOk a) := by unfold rangeOk;infer_instance

theorem deltaAddr (a : Args) : addr (epoch a) + 1 - addr (nowEpoch a) = addr (delta a) :=
  asAddr _

theorem deltaLt (a : Args) : delta a < 2^64 := BitVec.isLt _

theorem deltaOk (he : Entry m a) : delta a < 3 ↔ rangeOk a := by
  have z := GetPtc.deltaOk m (query a)
  unfold GetPtc.delta GetPtc.epoch GetPtc.nowEpoch at z
  rw [show GetPtc.current m (query a) = a.current from he.current,
    show GetPtc.requested m (query a) = a.requested from he.requested] at z
  exact z

def highPart (a : Args) := (addr (delta a) <<< log2SlotsPerEpoch a.preset).toNat
def lowPart (a : Args) := (addr a.requested &&& addr (slotsPerEpoch a.preset - 1)).toNat

theorem highEq (a : Args) :
    addr (delta a) <<< log2SlotsPerEpoch a.preset = addr (highPart a) := asAddr _

theorem lowEq (a : Args) :
    addr a.requested &&& addr (slotsPerEpoch a.preset - 1) = addr (lowPart a) :=
  asAddr _

theorem joinEq (he : Entry m a) (hit : available a) :
    addr (highPart a) + addr (lowPart a) = addr (index a) := by
  rw [← highEq,← lowEq,← deltaAddr]
  have z := GetPtc.offsetEq ((availableEq he).mpr hit)
  unfold GetPtc.delta GetPtc.epoch GetPtc.nowEpoch at z
  rw [indexEq he,show GetPtc.current m (query a) = a.current from he.current,
    show GetPtc.requested m (query a) = a.requested from he.requested] at z
  exact z

theorem capacityLt (he : Entry m a) : a.capacity < 2^64 :=
  he.size ▸ GetPtc.u64At_lt m a.out
theorem currentLt (he : Entry m a) : a.current < 2^64 :=
  he.current ▸ GetPtc.u64At_lt m (a.state+48)
theorem requestedLt (he : Entry m a) : a.requested < 2^64 :=
  he.requested ▸ GetPtc.u64At_lt m (body a+32)
theorem forkLt (he : Entry m a) : a.forkEpoch < 2^64 :=
  he.forkEpoch ▸ GetPtc.u64At_lt m (a.config+112)
theorem needLt (a : Args) : need a < 2^64 := by unfold need;cases a.preset <;> decide
theorem epochLt (he : Entry m a) : epoch a < 2^64 :=
  Nat.lt_of_le_of_lt (Nat.div_le_self ..) (requestedLt he)

theorem decLeft {i n : Nat} (hi : i < n) :
    addr (n-i)-1 = addr (n-(i+1)) := addrDiff (by omega : 1 ≤ n-i)

theorem nonzero {i n : Nat} (hi : i < n) (small : n ≤ 64) :
    addr (n-(i+1)) ≠ 0#64 ↔ i+1 < n := by
  rw [Ne,addrZero (by omega)]
  omega

theorem plusAddr (x y z : Nat) (eq : x+y = z) :
    addr x + addr y = addr z := by rw [← eq];exact (BitVec.ofNat_add _ _).symm

theorem rightShift (small : n < 2^64) (i : Nat) :
    addr n >>> i = addr (n >>> i) := by
  apply BitVec.eq_of_toNat_eq
  have lt := Nat.lt_of_le_of_lt (Nat.shiftRight_le n i) small
  rw [BitVec.toNat_ushiftRight,addrVal small,addrVal lt]

theorem maskLt (he : Entry m a) (hj : j < groups a.preset) (k : Nat) :
    mask a j k < 2^64 := by
  apply Nat.lt_of_le_of_lt (Nat.shiftRight_le ..)
  rw [← he.masks j hj]
  exact GetPtc.u64At_lt ..

theorem shiftMask (he : Entry m a) (hj : j < groups a.preset) (k : Nat) :
    addr (mask a j k) >>> (1:Nat) = addr (mask a j (k+1)) := by
  rw [rightShift (maskLt he hj k)]
  unfold mask
  rw [Nat.shiftRight_add]

theorem bitEq (he : Entry m a) (hj : j < groups a.preset) (k : Nat) :
    addr (mask a j k) &&& 1#64 = addr (mask a j k % 2) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and,addrVal (maskLt he hj k),addrVal (show mask a j k % 2 < 2^64 by omega)]
  exact Nat.and_two_pow_sub_one_eq_mod _ 1

def pos (a : Args) (j k : Nat) := j*bits a.preset+k

theorem posLt (hj : j < groups a.preset) (hk : k < bits a.preset) :
    pos a j k < count a.preset := by
  have := Nat.mul_le_mul_right (bits a.preset) hj
  rw [Nat.succ_mul] at this
  have := sizes a
  unfold pos;omega

theorem zeroBit (hk : k < bits a.preset) :
    addr (mask a j k % 2) = 0#64 ↔ chosen a (pos a j k) ≠ true := by
  have posBits := (sizes a).2.2.1
  have d : pos a j k / bits a.preset = j := by
    rw [pos,Nat.add_comm,Nat.add_mul_div_right _ _ posBits,Nat.div_eq_of_lt hk,Nat.zero_add]
  have r : pos a j k % bits a.preset = k := by
    rw [pos,Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hk]
  rw [addrZero (by omega),chosen,d,r,Ne,decide_eq_true_eq]
  omega

theorem seatAddr (a : Args) :
    addr (index a * width a.preset+a.state) + (if a.preset = .mainnet then 2742080 else 11592) =
    addr (seat a 0) := by
  rw [show (if a.preset = .mainnet then (2742080:Address) else 11592) = addr (GetPtc.start a.preset)
    by cases a.preset <;> rfl]
  apply plusAddr
  simp only [seat,GetPtc.row,query]
  omega

theorem lengthDiff (a : Args) :
    addr (cell a (signers a).length) - addr (a.out+168) = addr (8*(signers a).length) := by
  rw [cell,addrDiff (by omega),Nat.add_sub_cancel_left]

theorem shiftCount (a : Args) :
    addr (8*(signers a).length) >>> (3:Nat) = addr (signers a).length := by
  have := sizes a
  have := lengthBound a
  rw [rightShift (by omega),Nat.shiftRight_eq_div_pow,Nat.mul_comm,Nat.mul_div_cancel _ (by decide)]

end Lantern.Proofs.GetIndexedPayloadAttestation
