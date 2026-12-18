import LanternProofs.OnTick
import LanternReference.ComputeEpochAtSlot

namespace Lantern.Proofs.OnTick
open Lantern.Models Lantern.Reference Lantern.Reference.OnTick
open Lantern.Reference.OnTickPerSlot (slotsPerEpoch u64At_lt)

variable {x y : Nat}

theorem val (h : x < 2^64) : (addr x).toNat = x := Nat.mod_eq_of_lt h

theorem addrDiff {d f : Nat} (le : f ≤ d) : addr d - addr f = addr (d-f) := by
  have z : addr (d-f) + addr f = addr d := by rw [addr,addr,← BitVec.ofNat_add,Nat.sub_add_cancel le]
  exact (congrArg (fun y => y - addr f) z.symm).trans (BitVec.add_sub_cancel _ _)

theorem addrZero {d : Nat} (fit : d < 2^64) : addr d = 0#64 ↔ d = 0 := by
  rw [← BitVec.toNat_inj,val fit];rfl



theorem divAddr (hx : x < 2^64) (hy : y < 2^64) :
    addr x / addr y = addr (x/y) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_udiv,val hx,val hy,val (Nat.lt_of_le_of_lt (Nat.div_le_self x y) hx)]

theorem shiftAddr (p : Preset) (hx : x < 2^64) :
    addr x >>> ComputeEpochAtSlot.log2SlotsPerEpoch p = addr (x / slotsPerEpoch p) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight,val hx,Nat.shiftRight_eq_div_pow,
    val (Nat.lt_of_le_of_lt (Nat.div_le_self x _) hx)]
  cases p <;> rfl

theorem small (m : Memory) (a : Args) (i : Nat) : initial m a i < 2^64 :=
  u64At_lt _ _

theorem prevSmall (m : Memory) (a : Args) : prev (initial m a) < 2^64 :=
  Nat.lt_of_le_of_lt (Nat.le_trans (Nat.div_le_self ..) (Nat.sub_le ..)) (small m a 1)

theorem currSmall (m : Memory) (a : Args) : curr (initial m a) < 2^64 :=
  Nat.lt_of_le_of_lt (Nat.le_trans (Nat.div_le_self ..) (Nat.sub_le ..)) (small m a 53)

theorem nz {m : Memory} {a : Args} (he : Entry m a) :
    addr (initial m a 52) ≠ 0#64 :=
  mt (addrZero (small m a 52)).mp he.duration

end Lantern.Proofs.OnTick
