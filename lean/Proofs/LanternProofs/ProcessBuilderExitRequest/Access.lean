import LanternReference.GetIndexForNewBuilder
import LanternProofs.ProcessBuilderExitRequest.Search

namespace Lantern.Proofs.ProcessBuilderExitRequest
open Lantern.Models Lantern.Contract
open Lantern.Reference Lantern.Reference.ProcessBuilderExitRequest
open EthLib.Consensus (Builder BuilderPendingWithdrawal BuilderPendingPayment findBuilderByPubkey
  processBuilderExitRequest getBuilder isActiveBuilder getCurrentEpoch getPendingBalanceToWithdrawForBuilder
  initiateBuilderExit pendingBuilderTotal owedBy liftAccessor liftArith FAR_FUTURE_EPOCH)
open EthLib.Base
set_option maxRecDepth 16000
set_option maxHeartbeats 3200000
set_option linter.unusedSimpArgs false
variable {m b c : Memory} {a : Args} {i j k p q n acc : Nat}

structure Input (a : Args) (p n : Nat) : Prop where
  fit : Fits p n
  aligned : p%n = 0
  rd : ∀ q, Within p n q → Readable a q

structure Output (a : Args) (p : Nat) : Prop where
  fit : Fits p 8
  aligned : p%8 = 0
  wr : ∀ q, Within p 8 q → Writable a q

theorem bounds (he : Entry m a) :
    a.state+a.extent ≤ 2^64 ∧ a.state%8 = 0 ∧ a.offset%8 = 0 ∧
    a.state+56 ≤ finalizedAt a ∧ finalizedAt a%8 = 0 ∧ finalizedAt a+8 ≤ field a ∧
    field a%8 = 0 ∧ field a+16 ≤ payBase a ∧ payBase a%8 = 0 ∧
    payBase a+56*length a ≤ header a ∧ header a%8 = 0 ∧ header a+16 ≤ a.state+a.offset ∧
    a.offset+96*a.size ≤ a.start ∧ a.start%8 = 0 ∧ a.start+40*a.count ≤ a.extent ∧
    a.extent < 2^64 ∧ 0 < length a ∧ length a ≤ 64 := by
  have small : a.extent < 2^64 := he.extent ▸ GetTotalActiveBalance.u64At_lt m _
  have fs := he.fixed
  have h := he.stateAligned
  refine ⟨he.stateFit,h,he.aligned,?_⟩
  have := he.rows
  have := he.fits
  have := he.alignedQueue
  have layout : 56 ≤ IsActiveBuilder.finalizedCheckpointEpochOffset a.preset ∧
      IsActiveBuilder.finalizedCheckpointEpochOffset a.preset%8 = 0 ∧
      IsActiveBuilder.finalizedCheckpointEpochOffset a.preset+8 ≤ IsActiveBuilder.buildersOffset a.preset ∧
      IsActiveBuilder.buildersOffset a.preset%8 = 0 ∧ IsActiveBuilder.buildersOffset a.preset+16 ≤
      GetPendingBalanceToWithdrawForBuilder.builderPendingPaymentsOffset a.preset ∧
      GetPendingBalanceToWithdrawForBuilder.builderPendingPaymentsOffset a.preset%8 = 0 ∧
      GetPendingBalanceToWithdrawForBuilder.builderPendingPaymentsOffset a.preset+56*length a ≤
      GetPendingBalanceToWithdrawForBuilder.builderPendingWithdrawalsOffset a.preset ∧
      GetPendingBalanceToWithdrawForBuilder.builderPendingWithdrawalsOffset a.preset%8 = 0 ∧
      GetPendingBalanceToWithdrawForBuilder.builderPendingWithdrawalsOffset a.preset+16 ≤
      GetTotalActiveBalance.beaconStateFixedBytes a.preset .gloas ∧ 0 < length a ∧ length a ≤ 64 := by
    unfold length cfg
    cases a.preset <;> decide
  unfold finalizedAt field payBase header
  omega

theorem stateSpan (he : Entry m a) (lo : a.state ≤ p) (hi : p+n ≤ a.state+a.extent)
    (align : p%n = 0) : Input a p n := by
  have := he.stateFit
  refine ⟨by unfold Fits at *;omega,align,fun _ h => .inl ?_⟩
  unfold Within at *
  omega

theorem querySpan (he : Entry m a) (lo : a.request ≤ p) (hi : p+n ≤ a.request+68)
    (align : p%n = 0) : Input a p n := by
  have := he.requestFit
  refine ⟨by unfold Fits at *;omega,align,fun _ h => .inr (.inl ?_)⟩
  unfold Within at *
  omega

theorem delaySpan (he : Entry m a) : Input a (a.config+1312) 8 := by
  have := he.configFit
  refine ⟨by unfold Fits at *;omega,by have := he.configAligned;omega,fun _ h => .inr (.inr ?_)⟩
  unfold Within at *
  omega

theorem outSpan (he : Entry m a) : Output a a.out :=
  ⟨he.outFit,he.outAligned,fun _ h => .inr h⟩

theorem exitSpan (he : Entry m a) (hi : i < a.size) : Output a (record a i+88) := by
  have := bounds he
  unfold record
  refine ⟨by unfold Fits;omega,by omega,fun q h => .inl ?_⟩
  unfold Within at *
  omega

theorem readByte {x : Vector UInt8 n} (h : Bytes m p x) (hk : k < n) :
    readLE m (p+k) 1 = x[k]!.toNat := by
  simp only [readLE,h _ hk,getElem!_pos x k hk,Nat.mul_zero,Nat.add_zero]

theorem readKey {x : Vector UInt8 48} (h : Bytes m p x) (hk : k+4 ≤ 48) :
    readLE m (p+k) 4 = pack x k := by
  have a : k < 48 := by omega
  have b : k+1 < 48 := by omega
  have c : k+2 < 48 := by omega
  have d : k+3 < 48 := by omega
  simp only [readLE,pack,Nat.add_assoc,Nat.reduceAdd,h _ a,h _ b,h _ c,h _ d,
    getElem!_pos x k a,getElem!_pos x (k+1) b,getElem!_pos x (k+2) c,getElem!_pos x (k+3) d,
    Nat.mul_zero,Nat.add_zero]

theorem packLt (v : Vector UInt8 48) (k : Nat) : pack v k < 2^32 := by
  have := v[k]!.toNat_lt
  have := v[k+1]!.toNat_lt
  have := v[k+2]!.toNat_lt
  have := v[k+3]!.toNat_lt
  unfold pack
  omega

theorem plusAddr (x y z : Nat) (eq : x+y = z) :
    addr x + addr y = addr z := by rw [← eq];exact (BitVec.ofNat_add _ _).symm

theorem epochEq (a : Args) : epoch a = ComputeEpochAtSlot.ref a.preset a.slot.toNat := by
  unfold epoch EthLib.Consensus.getCurrentEpoch ComputeEpochAtSlot.ref
  simp only [initial,UInt64.ofNat_toNat]
  unfold cfg
  cases a.preset <;> rfl

theorem epochLt (a : Args) : epoch a < 2^64 := UInt64.toNat_lt _

theorem shiftEpoch (a : Args) :
    addr a.slot.toNat >>> GetIndexForNewBuilder.log2SlotsPerEpoch a.preset = addr (epoch a) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (epochLt a),Nat.mod_eq_of_lt a.slot.toNat_lt,epochEq,
    ComputeEpochAtSlot.ref_eq_shift _ _ a.slot.toNat_lt]
  cases a.preset <;> rfl

theorem carry (x y : Nat) (hx : x < 2^64) (hy : y < 2^64) :
    (addr (x+y)).toNat < (addr y).toNat ↔ 2^64 ≤ x+y := by
  simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt hy];omega

theorem sameAddr {x y : Nat} (hx : x < 2^64) (hy : y < 2^64) :
    addr x = addr y ↔ x = y := by
  rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy]

theorem decLeft {i n : Nat} (hi : i < n) :
    addr (n-i)-1 = addr (n-(i+1)) := by
  have h : n-i = (n-(i+1))+1 := by omega
  rw [h,addr,BitVec.ofNat_add]
  exact BitVec.add_sub_cancel _ _

theorem subNe {x y : Nat} (hx : x < 2^64) (hy : y < 2^64) :
    addr x - addr y ≠ 0 ↔ x ≠ y := by
  have h : addr x - addr y = 0 ↔ addr x = addr y := by
    constructor
    · intro e
      rw [← BitVec.sub_add_cancel (addr x) (addr y),e];exact BitVec.zero_add _
    · intro e;rw [e,BitVec.sub_self];rfl
  rw [Ne,h,sameAddr hx hy]

theorem farEq (a : Args) (i : Nat) : far a i ↔ (a.builder i).withdrawableEpoch.toNat = 2^64-1 := by
  rw [far,← UInt64.toNat_inj];rfl

theorem farSucc (a : Args) (i : Nat) :
    addr ((a.builder i).withdrawableEpoch.toNat+1) ≠ 0 ↔ ¬far a i := by
  have := (a.builder i).withdrawableEpoch.toNat_lt
  rw [farEq,Ne,← BitVec.toNat_inj,BitVec.toNat_ofNat,show (0 : BitVec 64).toNat = 0 from rfl]
  omega

theorem fieldSpan (he : Entry m a) : Input a (field a) 8 := by
  have := bounds he
  apply stateSpan he <;> omega

theorem sizeSpan (he : Entry m a) : Input a (field a+8) 8 := by
  have := bounds he
  apply stateSpan he <;> omega

theorem headerSpan (he : Entry m a) : Input a (header a) 8 := by
  have := bounds he
  apply stateSpan he <;> omega

theorem countSpan (he : Entry m a) : Input a (header a+8) 8 := by
  have := bounds he
  apply stateSpan he <;> omega

theorem slotSpan (he : Entry m a) : Input a (a.state+48) 8 := by
  have := bounds he
  apply stateSpan he <;> omega

theorem finalSpan (he : Entry m a) : Input a (finalizedAt a) 8 := by
  have := bounds he
  apply stateSpan he <;> omega

theorem depositSpan (he : Entry m a) (hi : i < a.size) : Input a (record a i+80) 8 := by
  have := bounds he
  unfold record
  apply stateSpan he <;> omega

theorem withdrawSpan (he : Entry m a) (hi : i < a.size) : Input a (record a i+88) 8 := by
  have := bounds he
  unfold record
  apply stateSpan he <;> omega

theorem keySpan (he : Entry m a) (hi : i < a.size) (hk : k%4 = 0) (le : k+4 ≤ 48) : Input a (record a i+k) 4 := by
  have := bounds he
  unfold record
  apply stateSpan he <;> omega

theorem addressSpan (he : Entry m a) (hi : i < a.size) (hk : k < 20) : Input a (record a i+49+k) 1 := by
  have := bounds he
  unfold record
  apply stateSpan he <;> omega

theorem wantSpan (he : Entry m a) (hk : k%4 = 0) (le : k+4 ≤ 48) : Input a (a.request+20+k) 4 := by
  have := he.requestAligned
  apply querySpan he <;> omega

theorem sourceSpan (he : Entry m a) (hk : k < 20) : Input a (a.request+k) 1 := by
  have := he.requestAligned
  apply querySpan he <;> omega

theorem amountSpan (he : Entry m a) {pay : Bool} (hj : j < limit a pay) : Input a (row a pay j+24) 8 := by
  have := bounds he
  cases pay <;> simp only [row,limit,ite_true,Bool.false_eq_true,ite_false] at hj ⊢ <;>
    apply stateSpan he <;> omega

theorem indexSpan (he : Entry m a) {pay : Bool} (hj : j < limit a pay) : Input a (row a pay j+32) 8 := by
  have := bounds he
  cases pay <;> simp only [row,limit,ite_true,Bool.false_eq_true,ite_false] at hj ⊢ <;>
    apply stateSpan he <;> omega

end Lantern.Proofs.ProcessBuilderExitRequest
