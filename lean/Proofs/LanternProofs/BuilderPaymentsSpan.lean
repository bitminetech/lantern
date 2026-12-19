import LanternProofs.GetBuilderWithdrawals
import LanternProofs.BuilderPaymentsAgreement

namespace Lantern.Proofs.ProcessBuilderPendingPayments

open Lantern.Models Lantern.Contract
open Lantern.Reference Lantern.Reference.ProcessBuilderPendingPayments
open EthLib.Consensus (BuilderPendingPayment BuilderPendingWithdrawal processBuilderPendingPayments
  getBuilderPaymentQuorumThreshold shiftPayments releasedPayments)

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
    a.state+a.extent ≤ 2^64 ∧ a.state%8 = 0 ∧ a.offset%8 = 0 ∧
    56 ≤ GetTotalActiveBalance.validatorsOffset a.preset ∧
    GetTotalActiveBalance.validatorsOffset a.preset%8 = 0 ∧
    GetTotalActiveBalance.validatorsOffset a.preset+16 ≤ payOffset a.preset ∧
    payOffset a.preset%8 = 0 ∧ payOffset a.preset+112*slots a+24 ≤ a.offset ∧
    a.offset+128*a.validators ≤ a.start ∧ used a ≤ a.stop ∧ a.stop ≤ a.extent ∧
    a.start%8 = 0 ∧ a.stop%8 = 0 ∧ a.extent < 2^64 ∧ 0 < slots a ∧ slots a ≤ 32 := by
  have h : 56 ≤ GetTotalActiveBalance.validatorsOffset a.preset ∧
      GetTotalActiveBalance.validatorsOffset a.preset%8 = 0 ∧
      GetTotalActiveBalance.validatorsOffset a.preset+16 ≤ payOffset a.preset ∧
      payOffset a.preset%8 = 0 ∧ payOffset a.preset+112*slots a+24 ≤
        GetTotalActiveBalance.beaconStateFixedBytes a.preset .gloas := by
    unfold slots
    cases a.preset <;> decide
  have s := slotBounds a
  have small : a.extent < 2^64 := he.extent ▸ GetTotalActiveBalance.u64At_lt m _
  exact ⟨he.stateFit,he.stateAligned,he.aligned,h.1,h.2.1,h.2.2.1,h.2.2.2.1,
    Nat.le_trans h.2.2.2.2 he.fixed,he.rows,he.live,he.fits,he.alignedQueue,
    he.alignedStop,small,by omega,by omega⟩

theorem padding (he : Entry m a) :
    a.state ≤ pay a 0 ∧ pay a 0+112*slots a = header a ∧ header a+24 ≤ entryAt a 0 ∧
    entryAt a a.count = a.state+used a ∧ a.state+used a+room a ≤ a.state+a.extent := by
  have := bounds he
  unfold header pay entryAt room used at *
  omega

private theorem stateSpan (he : Entry m a) (lo : a.state ≤ p) (hi : p+8 ≤ a.state+a.extent)
    (align : p%8 = 0) : Input a p := by
  have := bounds he
  refine ⟨by unfold Fits;omega,align,fun _ h => .inl ?_⟩
  unfold Within at *
  omega

theorem fieldSpan (he : Entry m a) (ok : off = 0 ∨ off = 8) : Input a (field a+off) := by
  have := bounds he
  unfold field used at *
  apply stateSpan he <;> omega

theorem headerSpan (he : Entry m a) (ok : off = 0 ∨ off = 8 ∨ off = 16) :
    Input a (header a+off) := by
  have := bounds he
  unfold header pay used at *
  apply stateSpan he <;> omega

theorem slotSpan (he : Entry m a) : Input a (a.state+48) := by
  have := bounds he
  unfold used at *
  apply stateSpan he <;> omega

theorem scratchSpan (he : Entry m a) : Input a a.scratch :=
  ⟨by have := he.scratchFit;have := he.scratchHeader;unfold Fits at *;omega,
    he.scratchAligned,fun _ h => .inr h⟩

theorem itemSpan (he : Entry m a) (hi : i < a.validators) (ok : off+8 ≤ 128) (al : off%8 = 0) :
    Input a (record a i+off) := by
  have := bounds he
  unfold used record at *
  apply stateSpan he <;> omega

theorem outSpan (he : Entry m a) : Output a a.out :=
  ⟨he.outFit,he.outAligned,fun _ h => .inl h⟩

theorem paySpan (he : Entry m a) (hi : i < 14*slots a) : Both a (pay a i) := by
  have := bounds he
  unfold used pay at *
  refine ⟨⟨by unfold Fits;omega,by omega,fun q h => .inr (.inl ?_)⟩,fun q h => .inl ?_⟩
  · unfold pay Within at *;omega
  · unfold Within at *;omega

theorem countSpan (he : Entry m a) : Output a (header a+8) :=
  let h := headerSpan he (off:=8) (by decide)
  ⟨h.fit,h.aligned,fun _ w => .inr (.inr (.inl w))⟩

theorem dstSpan (he : Entry m a) (en : sufficient a) (hi : i < slots a) (hj : j < 5) :
    Output a (entryAt a (a.count+i)+8*j) := by
  have := bounds he
  have := en.1
  unfold room used entryAt at *
  refine ⟨by unfold Fits;omega,by omega,fun q h => .inr (.inr (.inr ?_))⟩
  unfold entryAt room used Within at *
  omega

end Lantern.Proofs.ProcessBuilderPendingPayments
