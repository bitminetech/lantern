import LanternProofs.GetBuilderWithdrawals
import LanternProofs.JustificationDecision

namespace Lantern.Proofs.WeighJustificationAndFinalization

open Lantern.Models Lantern.Contract
open Lantern.Reference Lantern.Reference.WeighJustificationAndFinalization
open EthLib.Consensus (Checkpoint weighJustificationAndFinalization justifyCheckpoint
  getCurrentEpoch getPreviousEpoch finalizes shiftJustificationBits liftAccessor liftArith
  getBlockRoot getBlockRootAtSlot readCircular computeStartSlotAtEpoch)
open EthLib.Base.Uint64 (mulChecked addChecked saturatingSub)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

variable {m b c : Memory} {a : Args} {p n i j k : Nat}


variable {off : Nat}

structure Input (a : Args) (p : Nat) : Prop where
  fit : Fits p 8
  aligned : p%8 = 0
  rd : ∀ q, Within p 8 q → Readable a q

structure Output (a : Args) (p : Nat) : Prop where
  fit : Fits p 8
  aligned : p%8 = 0
  wr : ∀ q, Within p 8 q → Writable a q

structure Both (a : Args) (p : Nat) : Prop extends Output a p where
  rd : ∀ q, Within p 8 q → Readable a q

theorem bounds (he : Entry m a) :
    a.state + a.extent ≤ 2^64 ∧ a.state%8 = 0 ∧ header a%8 = 0 ∧
    header a + 128 ≤ a.state + a.extent ∧ a.state + 184 + 32*history a ≤ header a := by
  have h : offset a.preset%8 = 0 ∧ 184+32*history a ≤ offset a.preset := by
    unfold history; cases a.preset <;> decide
  have := he.fixed
  have := he.stateAligned
  refine ⟨he.stateFit,he.stateAligned,?_⟩
  unfold header;omega

theorem cellSpan (he : Entry m a) (j : Nat) (hj : j < 16) : Both a (cell a j) := by
  have := bounds he
  refine ⟨⟨?_,?_,fun q h => .inr ?_⟩,fun q h => .inl ?_⟩ <;>
    simp only [Fits,Within,cell] at * <;> omega

theorem tableSpan (he : Entry m a) (i k : Nat) (hi : i < history a) (hk : k < 4) :
    Input a (table a i k) := by
  have := bounds he
  refine ⟨?_,?_,fun q h => .inl ?_⟩ <;>
    simp only [Fits,Within,table] at * <;> omega

theorem slotSpan (he : Entry m a) : Input a (a.state+48) := by
  have := bounds he
  refine ⟨?_,?_,fun q h => .inl ?_⟩ <;>
    try simp only [Fits,Within] at *
  all_goals omega

theorem totalSpan (he : Entry m a) : Input a a.totalPtr :=
  ⟨he.totalFit,he.totalAligned,fun _ h => .inr (.inl h)⟩
theorem prevSpan (he : Entry m a) : Input a a.prevPtr :=
  ⟨he.prevFit,he.prevAligned,fun _ h => .inr (.inr (.inl h))⟩
theorem currSpan (he : Entry m a) : Input a a.currPtr :=
  ⟨he.currFit,he.currAligned,fun _ h => .inr (.inr (.inr h))⟩
theorem outSpan (he : Entry m a) : Output a a.out :=
  ⟨he.outFit,he.outAligned,fun _ h => .inl h⟩

def source (a : Args) := if finalIndex a = 11 then 0 else cell a (finalIndex a)
def chosen (a : Args) := pick a - 1
def rowIndex (a : Args) := index a (chosen a)
def rowBase (a : Args) := a.state + 32*rowIndex a

theorem srcIndex (a : Args) : finalIndex a = 1 ∨ finalIndex a = 6 ∨ finalIndex a = 11 := by
  unfold finalIndex;split <;> first | omega | split <;> omega
theorem srcSmall (he : Entry m a) : source a < 2^64 := by
  have := bounds he
  have := srcIndex a
  unfold source cell;split <;> omega
theorem srcZero (a : Args) : source a = 0 ↔ finalIndex a = 11 := by
  have := srcIndex a
  unfold source cell;split <;> omega
theorem srcOK (nz : source a ≠ 0) : finalIndex a < 7 := by
  have := srcIndex a
  rw [Ne,srcZero] at nz;omega
theorem srcEq (nz : source a ≠ 0) : source a = cell a (finalIndex a) := by
  rw [Ne,srcZero] at nz;exact ite_eq_right nz

theorem pickLess (a : Args) : pick a ≤ current a+1 := by
  unfold pick prevPick previous
  split <;> first | omega | split <;> omega
theorem pickLt (a : Args) : pick a < 2^64 :=
  Nat.lt_of_le_of_lt (pickLess a) (epochBound a)
theorem chosenLt (a : Args) : chosen a < 2^64 := by
  have := pickLt a;unfold chosen;omega
theorem indexLt (a : Args) : rowIndex a < history a :=
  Nat.mod_lt _ (by have := params a;omega)

open AddBuilderToRegistry (addrVal addrZero addrDiff)
theorem leftShift (n i : Nat) : addr n <<< i = addr (n*2^i) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.shiftLeft_eq,Nat.mod_mul_mod]

theorem carry (x y : Nat) (hx : x < 2^64) (hy : y < 2^64) :
    (addr (x+y)).toNat < (addr x).toNat ↔ 2^64 ≤ x+y := by
  rw [addrVal hx,BitVec.toNat_ofNat];omega

theorem plusAddr (x y z : Nat) (eq : x+y = z) :
    addr x + addr y = addr z := by rw [← eq];exact (BitVec.ofNat_add _ _).symm

theorem slotShift (a : Args) :
    addr a.slot.toNat >>> GetIndexForNewBuilder.log2SlotsPerEpoch a.preset = addr (current a) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight,addrVal a.slot.toNat_lt,addrVal (by have := epochBound a;omega),
    Nat.shiftRight_eq_div_pow,current,slots,GetIndexForNewBuilder.slotsPerEpoch_eq_pow]
theorem shiftStart (a : Args) (n : Nat) :
    addr n <<< GetIndexForNewBuilder.log2SlotsPerEpoch a.preset = addr (firstSlot a n) := by
  rw [leftShift,firstSlot,slots,GetIndexForNewBuilder.slotsPerEpoch_eq_pow]
theorem andAddr (x y : Nat) : addr x &&& addr y = addr (x &&& y) := by
  exact (BitVec.ofNat_and).symm
theorem orAddr (x y : Nat) : addr x ||| addr y = addr (x ||| y) := by
  exact (BitVec.ofNat_or).symm
theorem ring (a : Args) :
    addr (firstSlot a (chosen a)) &&& addr (history a-1) = addr (rowIndex a) := by
  rw [andAddr,rowIndex,index]
  rcases params a with ⟨_,h⟩|⟨_,h⟩ <;> rw [h]
  · exact congrArg addr (Nat.and_two_pow_sub_one_eq_mod _ 13)
  · exact congrArg addr (Nat.and_two_pow_sub_one_eq_mod _ 6)

end Lantern.Proofs.WeighJustificationAndFinalization
