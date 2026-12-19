import LanternProofs.GetBuilderWithdrawals
import LanternReference.GetIndexForNewBuilder
import LanternProofs.SlashingPenaltyAgreement

namespace Lantern.Proofs.ProcessSlashings

open Lantern.Models Lantern.Contract
open Lantern.Reference Lantern.Reference.ProcessSlashings
open EthLib.Consensus (Validator processSlashings getTotalActiveBalance getCurrentEpoch)
open EthLib.Consensus (TransitionError AccessorError getBalance getValidatorAt decreaseBalance
  liftArith liftAccessor applySlashingPenalty applySlashingPenaltyElectra slashingsSum)
open EthLib.Base.Uint64 (toNat_saturatingSub ofNatChecked addChecked mulChecked divChecked)
open GetEligibleValidatorIndices (toEthLibPreset item)

set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

variable {xs ys : Array UInt64} {err : Nat}
variable {m b c : Memory} {a : Args} {s : Pre a} {p n i j k : Nat}

variable {off : Nat}

structure Input (a : Args) (p : Nat) : Prop where
  fit : Fits p 8
  aligned : p%8 = 0
  rd : ∀ q, Within p 8 q → Readable a q

structure Sink (a : Args) (p : Nat) : Prop where
  fit : Fits p 8
  aligned : p%8 = 0
  wr : ∀ q, Within p 8 q → Writable a q

structure Both (a : Args) (p : Nat) : Prop extends Sink a p where
  rd : ∀ q, Within p 8 q → Readable a q


theorem bounds (he : Entry m a) :
    a.state+a.extent ≤ 2^64 ∧ a.state%8 = 0 ∧ a.offset%8 = 0 ∧
    56 ≤ GetEligibleValidatorIndices.valRef a.preset ∧
    GetEligibleValidatorIndices.valRef a.preset%8 = 0 ∧
    GetEligibleValidatorIndices.valRef a.preset+32 ≤ slashOffset a.preset ∧
    slashOffset a.preset%8 = 0 ∧ slashOffset a.preset+8*window a.preset ≤ a.offset ∧
    a.offset+128*a.validators ≤ a.start ∧ a.start+8*a.validators ≤ a.extent ∧
    a.start%8 = 0 ∧ a.extent < 2^64 ∧ 0 < window a.preset ∧ window a.preset ≤ 8192 := by
  have h : 56 ≤ GetEligibleValidatorIndices.valRef a.preset ∧
      GetEligibleValidatorIndices.valRef a.preset%8 = 0 ∧
      GetEligibleValidatorIndices.valRef a.preset+32 ≤ slashOffset a.preset ∧
      slashOffset a.preset%8 = 0 ∧ slashOffset a.preset+8*window a.preset ≤
        GetEligibleValidatorIndices.fixedBytes a.preset a.fork ∧
      0 < window a.preset ∧ window a.preset ≤ 8192 := by
    cases a.preset <;> cases a.fork <;> decide
  have small : a.extent < 2^64 := by
    rw [show a.extent = u64At m a.state from he.validators.extentEq.symm]
    exact GetTotalActiveBalance.u64At_lt ..
  exact ⟨he.validators.stateFit,he.validators.stateAligned,he.validators.aligned,
    h.1,h.2.1,h.2.2.1,h.2.2.2.1,Nat.le_trans h.2.2.2.2.1 he.validators.fixed,
    he.afterRows,he.fits,he.balancesAligned,small,h.2.2.2.2.2⟩

private theorem stateSpan (he : Entry m a) (lo : a.state ≤ p) (hi : p+8 ≤ a.state+a.extent)
    (align : p%8 = 0) : Input a p := by
  have := bounds he
  refine ⟨by unfold Fits;omega,align,fun _ h => .inl ?_⟩
  unfold Within at *
  omega

theorem fieldSpan (he : Entry m a) (ok : off = 0 ∨ off = 8 ∨ off = 16 ∨ off = 24) : Input a (field a+off) := by
  have := bounds he
  unfold field at *
  apply stateSpan he <;> omega

theorem slotSpan (he : Entry m a) : Input a (a.state+48) := by
  have := bounds he

  apply stateSpan he <;> omega


theorem scratchSpan (he : Entry m a) : Input a a.scratch :=
  ⟨by
    have f : a.scratch+a.capacity ≤ 2^64 := he.validators.outFit
    have h : 8 ≤ a.capacity := he.validators.header
    unfold Fits;omega,
    he.validators.outAligned,fun _ h => .inr h⟩

theorem itemSpan (he : Entry m a) (hi : i < a.validators) (ok : off+8 ≤ 128) (al : off%8 = 0) :
    Input a (record a i+off) := by
  have := bounds he
  unfold record at *
  apply stateSpan he <;> omega

theorem outSpan (he : Entry m a) : Sink a a.out :=
  ⟨he.outFit,he.outAligned,fun _ h => .inl h⟩


theorem slashSpan (he : Entry m a) (hi : i < window a.preset) : Input a (slash a i) := by
  have := bounds he
  unfold slash
  apply stateSpan he <;> omega

theorem cellSpan (he : Entry m a) (hi : i < a.validators) : Both a (cell a i) := by
  have := bounds he
  unfold cell
  refine ⟨⟨by unfold Fits;omega,by omega,fun q h => .inr ?_⟩,fun q h => .inl ?_⟩
  · unfold cell Within at *;omega
  · unfold Within at *;omega

open AddBuilderToRegistry (addrVal addrZero addrDiff)
def unit (a : Args) (n : Nat) := n / slots a.preset
theorem modePreset (a : Args) : a.mode.preset = a.preset := by
  unfold Args.mode
  cases a.preset <;> cases a.fork <;> rfl
theorem leftShift (n i : Nat) : addr n <<< i = addr (n*2^i) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.shiftLeft_eq,Nat.mod_mul_mod]

theorem unitShift (a : Args) (small : n < 2^64) :
    addr n >>> GetIndexForNewBuilder.log2SlotsPerEpoch a.preset = addr (unit a n) := by
  apply BitVec.eq_of_toNat_eq
  have lt : unit a n < 2^64 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) small
  rw [BitVec.toNat_ushiftRight,addrVal small,addrVal lt,Nat.shiftRight_eq_div_pow]
  unfold unit
  cases a.preset <;> rfl

theorem carry (x y : Nat) (hx : x < 2^64) (hy : y < 2^64) :
    (addr (x+y)).toNat < (addr x).toNat ↔ 2^64 ≤ x+y := by
  rw [addrVal hx,BitVec.toNat_ofNat];omega

theorem needLt (he : Entry m a) : need a < 2^64 := by
  have := bounds he
  unfold need at *
  omega


theorem capacityLt (he : Entry m a) : a.capacity < 2^64 := by
  rw [show a.capacity = u64At m a.scratch from he.validators.sizeEq.symm]
  exact GetTotalActiveBalance.u64At_lt ..
theorem leftLt (he : Entry m a) (i : Nat) : a.validators-i < 2^64 := by
  have := validatorsLt he
  omega

theorem decLeft {i n : Nat} (hi : i < n) :
    addr (n-i)-1 = addr (n-(i+1)) := addrDiff (by omega : 1 ≤ n-i)

theorem nonzero {i n : Nat} (hi : i < n) (small : n ≤ 8192) :
    addr (n-(i+1)) ≠ 0#64 ↔ i+1 < n := by
  rw [Ne,addrZero (by omega)]
  omega

theorem plusAddr (x y z : Nat) (eq : x+y = z) :
    addr x + addr y = addr z := by rw [← eq];exact (BitVec.ofNat_add _ _).symm


theorem magic (n : Nat) (h : n < 2^64) :
    n / 512 * 19342813113834067 / 2^64 / 2048 = n / 1000000000 := by
  omega

def forkBit (a : Args) : Nat := if modern a.fork then 1 else 0
def flagWord (m : Memory) (a : Args) (i : Nat) := u64At m (record a i+88)

theorem forkZero (a : Args) : addr (forkBit a) = 0#64 ↔ modern a.fork = false := by
  unfold forkBit
  cases modern a.fork <;> decide

theorem divisorZero (a : Args) (ok : safe a) : addr (divisor a) = 0#64 ↔ modern a.fork = true := by
  have h := stakeLt ok
  have pos : 0 < stake a := by unfold stake;omega
  unfold divisor
  cases modern a.fork
  · simp [addrZero h,Nat.ne_of_gt pos]
  · simp [addr]

theorem nonzero4 (a : Args) (hi : i+4 ≤ window a.preset) :
    addr (window a.preset - i) - 4 = addr (window a.preset - (i+4)) := by
  rw [show (4 : Address) = addr 4 from rfl,addrDiff (by omega)]
  exact congrArg addr (by omega)

theorem test4 (a : Args) (i : Nat) :
    addr (window a.preset - (i+4)) ≠ 0#64 ↔ i+4 < window a.preset := by
  have h : window a.preset ≤ 8192 := by cases a.preset <;> decide
  rw [Ne,addrZero (by omega)]
  omega

theorem hiPart {x y : Nat} (hx : x < 2^64) (hy : y < 2^64) :
    addr (x*y / 2^64) ≠ 0#64 ↔ 2^64 ≤ x*y := by
  have b : x*y ≤ (2^64-1)*(2^64-1) := Nat.mul_le_mul (by omega) (by omega)
  rw [Ne,addrZero (by omega)]
  omega

theorem lowByte (he : Entry m a) (hi : i < a.validators) :
    flagWord m a i % 256 = 0 ↔ slashed a i = false := by
  unfold slashed
  rw [← itemEq he hi]
  change _ ↔ decide (u8At m (record a i + 88) ≠ 0) = false
  rw [decide_eq_false_iff_not]
  have sm : (byteAt m (record a i+88)).toNat < 256 := UInt8.toNat_lt ..
  unfold flagWord u64At u8At
  rw [readLE]
  omega

theorem flagShift (he : Entry m a) (hi : i < a.validators) :
    addr (72057594037927936 * flagWord m a i) = 0#64 ↔ slashed a i = false := by
  rw [← lowByte he hi,← BitVec.toNat_inj,BitVec.toNat_ofNat,BitVec.toNat_zero]
  omega

theorem flagMask (_he : Entry m a) (_hi : i < a.validators) :
    addr (flagWord m a i) &&& 255#64 = addr (flagWord m a i % 256) := by
  change _ &&& (BitVec.ofNat 64 (2^8-1)) = _
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and,BitVec.toNat_ofNat,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
  change flagWord m a i % 2^64 &&& (2^8-1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem notDue {x y : Nat} (hx : x < 2^64) (hy : y < 2^64) :
    addr x ≠ addr y ↔ x ≠ y := by
  rw [Ne,← BitVec.toNat_inj,addrVal hx,addrVal hy]

theorem debitDiff (xs : Array UInt64) (i n : Nat) :
    addr (bal xs i) - addr (min (bal xs i) n) = addr (bal xs i - n) := by
  rw [addrDiff (Nat.min_le_left ..)]
  exact congrArg addr (by omega)

theorem unitsLt (a : Args) (idx : Nat) :
    (a.effective idx).toNat / 1000000000 < 2^64 :=
  Nat.lt_of_le_of_lt (Nat.div_le_self ..) (a.effective idx).toNat_lt

theorem divUnitLt (ok : safe a) : stake a / 1000000000 < 2^64 :=
  Nat.lt_of_le_of_lt (Nat.div_le_self ..) (stakeLt ok)

theorem divUnitNz (a : Args) : stake a / 1000000000 ≠ 0 := by unfold stake;omega
theorem divisorLt (ok : safe a) : divisor a < 2^64 := by
  unfold divisor
  split
  · decide
  · exact stakeLt ok

theorem legacyD (legacy : modern a.fork ≠ true) : divisor a = stake a := ite_eq_right legacy

theorem legacyP (legacy : modern a.fork ≠ true) (i : Nat) :
    product a i / stake a * 1000000000 = penalty a i := by rw [penalty,ite_eq_right legacy]

theorem divNZ (legacy : modern a.fork ≠ true) : divisor a ≠ 0 := by
  rw [legacyD legacy]
  unfold stake
  omega

theorem divBound (h : product a i < 2^64) :
    product a i / stake a < 2^64 := Nat.lt_of_le_of_lt (Nat.div_le_self ..) h

theorem unitDiv {x y : Nat} (hx : x < 2^64) (hy : y < 2^64) (hn : y ≠ 0) :
    (if addr y == 0#64 then 0#64 else addr x / addr y) = addr (x / y) := by
  simp only [beq_iff_eq,addrZero hy,ite_eq_right hn]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_udiv,addrVal hx,addrVal hy,addrVal (Nat.lt_of_le_of_lt (Nat.div_le_self ..) hx)]

theorem highBound {x y : Nat} (hx : x < 2^64) (hy : y < 2^64) : x*y/2^64 < 2^64 := by
  have b : x*y ≤ (2^64-1)*(2^64-1) := Nat.mul_le_mul (by omega) (by omega)
  omega
theorem asFactor (a : Args) : factor a.preset a.fork < 2^64 := by
  cases a.preset <;> cases a.fork <;> decide

theorem scaledHigh (a : Args) (small : raw a < 2^64) :
    addr (scaled a / 2^64) ≠ 0#64 ↔ 2^64 ≤ scaled a :=
  hiPart small (asFactor a)
theorem productHigh (a : Args) (ok : safe a) (idx : Nat) :
    addr (product a idx / 2^64) ≠ 0#64 ↔ 2^64 ≤ product a idx :=
  hiPart (unitsLt a idx) (rateLt ok)
theorem penaltyHigh (a : Args) (legacy : modern a.fork ≠ true) (fit : product a i < 2^64) :
    addr (penalty a i / 2^64) ≠ 0#64 ↔ 2^64 ≤ penalty a i := by
  rw [← legacyP legacy]
  exact hiPart (divBound fit) (by decide)

theorem magicDiv {n : Nat} (h : n < 2^64) :
    addr (n / 512 * 19342813113834067 / 2^64) >>> (11:Nat) = addr (n / 1000000000) := by
  have high := highBound (Nat.lt_of_le_of_lt (Nat.div_le_self n 512) h)
    (by decide : 19342813113834067 < 2^64)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight,addrVal high,Nat.shiftRight_eq_div_pow,
    addrVal (Nat.lt_of_le_of_lt (Nat.div_le_self ..) h)]
  exact magic n h

theorem removeNine {n : Nat} (h : n < 2^64) :
    addr n >>> (9:Nat) = addr (n / 512) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight,addrVal h,Nat.shiftRight_eq_div_pow,
    addrVal (Nat.lt_of_le_of_lt (Nat.div_le_self ..) h)]

end Lantern.Proofs.ProcessSlashings
