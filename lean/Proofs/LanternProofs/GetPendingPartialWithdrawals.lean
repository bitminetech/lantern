import LanternReference.GetPendingPartialWithdrawals
import LanternProofs.GetBuilderWithdrawals

namespace Lantern.Proofs.GetPendingPartialWithdrawals

open Lantern.Reference Lantern.Reference.GetPendingPartialWithdrawals
open Lantern.Reference.GetBuilderWithdrawals (maxCount listBytes)
open Lantern.Reference.ForkDataRoot (Wrote)
open Lantern.Reference.WithdrawalAppend (word)
open EthLib.Consensus (Withdrawal)
open GetIndexForNewBuilder (u64At_lt)
open Lantern.Models
set_option maxHeartbeats 2500000
set_option maxRecDepth 24000

variable {a : Args} {m b c : Memory} {p n i j k off : Nat}

theorem params (a : Args) :
    limit a ≤ 15 ∧ listBytes a.preset ≤ 792 ∧ extent a = 40+maxCount a.preset*48 ∧
    limit a < maxCount a.preset ∧ validatorsOffset a.preset%8 = 0 ∧ 56 ≤ validatorsOffset a.preset := by
  unfold limit extent
  cases a.preset <;> decide

theorem inside (a : Args) : 40+limit a*48 ≤ extent a := by
  have := params a
  omega

structure Input (a : Args) (p n : Nat) : Prop where
  fit : Fits p n
  rd : ∀ q, Within p n q → Readable a q

structure Aligned (a : Args) (p n : Nat) : Prop extends Input a p n where
  aligned : p%8 = 0

theorem scratchSpan (he : Entry m a) : Aligned a a.scratch 8 :=
  ⟨⟨he.scratchFit,fun _ h => .inr (.inr (.inr (.inr (.inr (.inl h)))))⟩,he.scratchAligned⟩

theorem indexSpan (he : Entry m a) : Aligned a a.number 8 :=
  ⟨⟨he.numFit,fun _ h => .inr (.inr (.inr (.inl h)))⟩,he.numAligned⟩

theorem priorSpan (he : Entry m a) (lo : off%8 = 0)
    (hi : off+8 ≤ 24+a.used*48) : Aligned a (a.prior+off) 8 := by
  have := he.priorFit
  have := he.priorAligned
  refine ⟨⟨by unfold Fits at *;omega,fun q h => .inr (.inr (.inr (.inr (.inl ?_))))⟩,by omega⟩
  unfold Within at *
  omega

theorem fieldSpan (he : Entry m a) (lo : off%8 = 0) (hi : off+8 ≤ 24) :
    Aligned a (field a+off) 8 := by
  have := he.stateFit
  have := params a
  have := he.stateAligned
  refine ⟨⟨by unfold field;unfold Fits at *;omega,fun q h => .inr (.inl ?_)⟩,by unfold field;omega⟩
  unfold Within at *
  omega

theorem slotSpan (he : Entry m a) : Aligned a (a.state+48) 8 :=
  ⟨⟨by have := params a;have := he.stateFit;unfold Fits at *;omega,
    fun _ h => .inl h⟩,by have := he.stateAligned;omega⟩

theorem itemSpan (he : Entry m a) (hi : i < a.validators) (lim : off+n ≤ 128) :
    Input a (source a i+off) n := by
  have := he.rows
  unfold source
  refine ⟨by unfold Fits at *;omega,fun q h => .inr (.inr (.inl ?_))⟩
  unfold Within at *
  omega

theorem itemAligned (he : Entry m a) (hi : i < a.validators) (lo : off%8 = 0) (lim : off+8 ≤ 128) :
    Aligned a (source a i+off) 8 := by
  have := he.stateAligned
  have := he.aligned
  exact ⟨itemSpan he hi lim,by unfold source base;omega⟩

theorem cursorSpan (he : Entry m a) {off : Nat} (lo : off%8 = 0) (hi : off+8 ≤ 16) :
    Aligned a (cursorAddr a+off) 8 := by
  have h : cursorOffset a.preset a.era%8 = 0 := by cases a.preset <;> cases a.era <;> decide
  have := he.cursorFit
  have := he.stateAligned
  refine ⟨⟨by unfold Fits at *;omega,fun _ h => .inr (.inr (.inr (.inr (.inr (.inr (.inl ?_))))))⟩,
    by unfold cursorAddr;omega⟩
  unfold Within at *
  omega

theorem pendingSpan (he : Entry m a) (hk : k < a.queued) {off : Nat}
    (lo : off%8 = 0) (hi : off+8 ≤ 24) : Aligned a (pending a k+off) 8 := by
  have := he.pendingFit
  have := he.stateAligned
  have := he.pendingAligned
  unfold pending
  refine ⟨⟨by unfold Fits at *;omega,fun _ h => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ?_)))))))⟩,
    by unfold queueBase;omega⟩
  unfold Within at *
  omega

theorem accountSpan (he : Entry m a) (hi : i < a.validators) : Aligned a (account a i) 8 := by
  have := he.money
  have := he.stateAligned
  have := he.fundsAligned
  unfold account
  refine ⟨⟨by unfold Fits at *;omega,fun q h => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ?_)))))))⟩,
    by unfold pool;omega⟩
  unfold Within at *
  omega

structure Output (a : Args) (p n : Nat) : Prop where
  fit : Fits p n
  aligned : n = 8 → p%8 = 0
  wr : ∀ q, Within p n q → Writable a q

theorem outSpan (he : Entry m a) (lo : off%8 = 0) (lim : off+8 ≤ 40) :
    Output a (a.out+off) 8 := by
  have := inside a
  have := he.outFit
  have := he.outAligned
  refine ⟨by unfold Fits at *;omega,by intros;omega,?_⟩
  intro q h
  unfold Writable Within at *
  omega

theorem destSpan (he : Entry m a) (hi : i < limit a)
    (lo : n = 8 → off%8 = 0) (lim : off+n ≤ 88) : Output a (dest a i+off) n := by
  have := inside a
  have := he.outFit
  have := he.outAligned
  unfold dest
  refine ⟨by unfold Fits at *;omega,by intro h;have := lo h;omega,?_⟩
  intro q h
  unfold Writable Within at *
  omega

def Frame (m : Memory) (a : Args) (b : Memory) :=
  ∀ q, ¬Writable a q → b q = m q

theorem Frame.read (h : Frame m a b) (he : Entry m a) (f : Input a p n) :
    readLE b p n = readLE m p n := by
  apply GetMaxPayloadGasLimit.readLE_congr
  intro l hl
  exact h _ (he.separate _ (f.rd _ (AddBuilderToRegistry.atByte f.fit hl)))

theorem Frame.step (h : Frame m a b) (o : Output a p n)
    (w : Wrote b c p n k) : Frame m a c :=
  fun q nq => (w.frame q (fun hw => nq (o.wr q hw))).trans (h q nq)

end Lantern.Proofs.GetPendingPartialWithdrawals
