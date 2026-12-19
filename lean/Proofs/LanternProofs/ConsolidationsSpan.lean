import LanternProofs.ConsolidationsAgreement

namespace Lantern.Proofs.ProcessPendingConsolidations

open Lantern.Models Lantern.Contract
open Lantern.Reference Lantern.Reference.ProcessPendingConsolidations
open EthLib.Consensus (Validator PendingConsolidation TransitionError AccessorError getCurrentEpoch
  getBalance getValidator decreaseBalance increaseBalance liftArith liftAccessor
  passPendingConsolidations processPendingConsolidations)
open EthLib.Base.Uint64 (toNat_saturatingSub ofNatChecked addChecked subChecked)
open GetEligibleValidatorIndices (item)

set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

variable {m b c : Memory} {a : Args} {s : Pre a} {xs ys : Array UInt64} {err : Nat} {p n i j k : Nat}


variable {off : Nat}

structure Input (a : Args) (p n : Nat) : Prop where
  fit : Fits p n
  rd : ∀ q, Within p n q → Readable a q
  apart : Apart p n (cell a 0) (8*a.validators)

structure Aligned (a : Args) (p : Nat) : Prop extends Input a p 8 where
  aligned : p%8 = 0

structure Output (a : Args) (p : Nat) : Prop where
  fit : Fits p 8
  aligned : p%8 = 0
  wr : ∀ q, Within p 8 q → Writable a q

structure Balance (a : Args) (p : Nat) : Prop extends Output a p where
  rd : ∀ q, Within p 8 q → Readable a q

theorem bounds (he : Entry m a) :
    a.state+a.extent ≤ 2^64 ∧ a.state%8 = 0 ∧ a.offset%8 = 0 ∧
    56 ≤ validatorsOffset a.mode ∧ validatorsOffset a.mode%8 = 0 ∧
    validatorsOffset a.mode+32 ≤ queueOffset a.mode ∧ queueOffset a.mode%8 = 0 ∧
    queueOffset a.mode+16 ≤ a.offset ∧
    a.offset+128*a.validators ≤ a.start ∧ a.start+8*a.validators ≤ a.pending ∧
    a.pending+16*a.count ≤ a.extent ∧ a.start%8 = 0 ∧ a.pending%8 = 0 := by
  have shape : 56 ≤ validatorsOffset a.mode ∧ validatorsOffset a.mode%8 = 0 ∧
      validatorsOffset a.mode+32 ≤ queueOffset a.mode ∧ queueOffset a.mode%8 = 0 := by
    cases a.mode <;> decide
  have limit : queueOffset a.mode+16 ≤ GetEligibleValidatorIndices.fixedBytes a.preset a.fork := by
    have ok := a.electra
    unfold Args.mode
    revert ok
    cases a.preset <;> cases a.fork <;> decide
  exact ⟨he.validators.stateFit,he.validators.stateAligned,he.validators.aligned,shape.1,shape.2.1,
    shape.2.2.1,shape.2.2.2,Nat.le_trans limit he.validators.fixed,he.afterRows,he.afterBalances,
    he.fits,he.balancesAligned,he.queueAligned⟩

private theorem stateSpan (he : Entry m a) (lo : a.state ≤ p) (hi : p+n ≤ cell a 0) :
    Input a p n := by
  have := bounds he
  unfold cell at *
  refine ⟨by unfold Fits;omega,fun _ h => ?_,Or.inl hi⟩
  unfold Readable Within at *
  omega

theorem fieldSpan (he : Entry m a) (ok : off = 0 ∨ off = 16) : Aligned a (field a+off) := by
  have := bounds he
  unfold field
  refine ⟨stateSpan he (by omega) (by unfold cell;omega),by omega⟩

theorem queueSpan (he : Entry m a) (ok : off = 0 ∨ off = 8) :
    Aligned a (queueField a+off) := by
  have := bounds he
  unfold queueField
  refine ⟨stateSpan he (by omega) (by unfold cell;omega),by omega⟩

theorem slotSpan (he : Entry m a) : Aligned a (a.state+48) := by
  have := bounds he
  exact ⟨stateSpan he (by omega) (by unfold cell;omega),by omega⟩

theorem itemSpan (he : Entry m a) (hi : i < a.count) (ok : off+n ≤ 128) :
    Input a (record a (src a i)+off) n := by
  have := bounds he
  have := he.indices i hi
  unfold record
  apply stateSpan he (by omega)
  unfold cell
  omega

theorem itemAligned (he : Entry m a) (hi : i < a.count) (ok : off+8 ≤ 128) (al : off%8 = 0) :
    Aligned a (record a (src a i)+off) := by
  have := bounds he
  exact ⟨itemSpan he hi ok,by unfold record;omega⟩

theorem ticketSpan (he : Entry m a) (hi : i < a.count) (ok : off = 0 ∨ off = 8) :
    Aligned a (ticket a i+off) := by
  have := bounds he
  unfold ticket
  refine ⟨⟨by unfold Fits;omega,fun q h => ?_,.inr (by unfold cell;omega)⟩,by omega⟩
  unfold Readable Within at *
  omega

theorem outSpan (he : Entry m a) : Output a a.out :=
  ⟨he.outFit,he.outAligned,fun _ h => .inl h⟩

theorem cellSpan (he : Entry m a) (hj : j < a.validators) : Balance a (cell a j) := by
  have := bounds he
  unfold cell
  refine ⟨⟨by unfold Fits;omega,by omega,fun q h => .inr (.inl ?_)⟩,fun q h => ?_⟩
  · unfold cell Within at *;omega
  · unfold Readable Within at *;omega

theorem countSpan (he : Entry m a) : Output a (queueField a+8) :=
  ⟨(queueSpan he (off:=8) (by decide)).fit,(queueSpan he (off:=8) (by decide)).aligned,
    fun _ h => .inr (.inr (.inl h))⟩

theorem copySpan (he : Entry m a) (hi : i < a.count) (ok : off = 0 ∨ off = 8) :
    Output a (ticket a i+off) := by
  have h := ticketSpan he hi ok
  refine ⟨h.fit,h.aligned,fun q hq => .inr (.inr (.inr ?_))⟩
  unfold Within ticket at *
  omega

end Lantern.Proofs.ProcessPendingConsolidations
