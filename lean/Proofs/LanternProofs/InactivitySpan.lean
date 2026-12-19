import LanternProofs.GetBuilderWithdrawals
import LanternProofs.InactivityFold

namespace Lantern.Proofs.ProcessInactivityUpdates

open Lantern.Models Lantern.Contract
open Lantern.Reference Lantern.Reference.ProcessInactivityUpdates
open EthLib.Consensus (Validator Config TransitionError AccessorError getCurrentEpoch getPreviousEpoch
  getUnslashedParticipatingIndices getActiveValidatorIndicesChecked getValidator hasFlag
  markIndices isActiveValidator liftArith liftAccessor getEligibleValidatorIndices
  getFinalityDelay isInInactivityLeak nextInactivityScore updateInactivityScore processInactivityUpdates)
open EthLib.Base.Uint64 (toNat_saturatingSub ofNatChecked addChecked subChecked)
open GetEligibleValidatorIndices (item)

set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

variable {m b c : Memory} {a : Args} {s : Pre a} {cfg : Config} {p n i j k : Nat}


variable {off : Nat}

structure Input (a : Args) (p n : Nat) : Prop where
  fit : Fits p n
  rd : ∀ q, Within p n q → Readable a q
  apart : Apart p n (dest a 0) (8*a.validators)

structure Aligned (a : Args) (p : Nat) : Prop extends Input a p 8 where
  aligned : p%8 = 0

structure Output (a : Args) (p : Nat) : Prop where
  fit : Fits p 8
  aligned : p%8 = 0
  wr : ∀ q, Within p 8 q → Writable a q

structure Score (a : Args) (p : Nat) : Prop extends Output a p where
  rd : ∀ q, Within p 8 q → Readable a q

theorem bounds (he : Entry m a) :
    a.state+a.extent ≤ 2^64 ∧ a.state%8 = 0 ∧ a.offset%8 = 0 ∧
    56 ≤ validatorsOffset a.preset ∧ validatorsOffset a.preset%8 = 0 ∧
    validatorsOffset a.preset+16 ≤ flagsOffset a.preset ∧ flagsOffset a.preset%8 = 0 ∧
    flagsOffset a.preset+176 ≤ a.offset ∧
    a.offset+128*a.validators ≤ a.prev ∧ a.prev+a.validators ≤ a.start ∧
    a.start+8*a.validators ≤ a.extent := by
  have params (p : Preset) (f : Fork) (ok : .altair ≤ forkToEthLib f) :
      56 ≤ validatorsOffset p ∧ validatorsOffset p%8 = 0 ∧
      validatorsOffset p+16 ≤ flagsOffset p ∧ flagsOffset p%8 = 0 ∧
      flagsOffset p+176 ≤ GetEligibleValidatorIndices.fixedBytes p f := by
    cases p <;> cases f <;> first | decide | exact False.elim (by revert ok;decide)
  obtain ⟨h1,h2,h3,h4,h5⟩ := params a.preset a.fork a.altair
  exact ⟨he.validators.stateFit,he.validators.stateAligned,he.validators.aligned,h1,h2,h3,h4,
    Nat.le_trans h5 he.validators.fixed,he.afterRows,he.afterFlags,he.fits⟩

theorem sizeLt (he : Entry m a) : need a < 2^64 := by
  have := bounds he
  unfold need
  omega

theorem workLt (he : Entry m a) : a.capacity < 2^64 := by
  have h : u64At m a.scratch = a.capacity := he.validators.sizeEq
  rw [← h]
  exact GetEligibleValidatorIndices.u64At_lt _ _

private theorem stateSpan (he : Entry m a) (lo : a.state ≤ p) (hi : p+n ≤ dest a 0) :
    Input a p n := by
  have := bounds he
  unfold dest at *
  refine ⟨by unfold Fits;omega,fun _ h => Or.inl ?_,Or.inl hi⟩
  unfold Within at *
  omega

theorem scratchSpan (he : Entry m a) : Aligned a a.scratch := by
  have h : a.scratch+a.capacity ≤ 2^64 := he.validators.outFit
  have : 8 ≤ a.capacity := he.validators.header
  have sep : Apart a.state a.extent a.scratch a.capacity := he.validators.apart
  have := he.fits
  refine ⟨⟨by unfold Fits;omega,fun _ x => .inr (.inr x),?_⟩,he.validators.outAligned⟩
  unfold Apart dest at *
  omega

theorem configSpan (he : Entry m a) (lo : off = 192 ∨ off = 200) : Aligned a (a.config+off) := by
  have := he.configAligned
  have := he.configFit
  have := he.stateConfig
  have := he.fits
  unfold Fits Apart at *
  refine ⟨⟨by unfold Fits;omega,fun _ h => .inr (.inl ?_),?_⟩,by omega⟩
  · unfold Within at *;omega
  · unfold dest Apart;omega

theorem fieldSpan (he : Entry m a) (ok : off = 0 ∨ off = 8) : Aligned a (field a+off) := by
  have := bounds he
  unfold field
  refine ⟨stateSpan he (by omega) (by unfold dest;omega),by omega⟩

theorem flagsSpan (he : Entry m a) (ok : off = 0 ∨ off = 120 ∨ off = 160) :
    Aligned a (flagsField a+off) := by
  have := bounds he
  unfold flagsField
  refine ⟨stateSpan he (by omega) (by unfold dest;omega),by omega⟩

theorem slotSpan (he : Entry m a) : Aligned a (a.state+48) := by
  have := bounds he
  exact ⟨stateSpan he (by omega) (by unfold dest;omega),by omega⟩

theorem itemSpan (he : Entry m a) (hi : i < a.validators) (ok : off+n ≤ 128) :
    Input a (source a i+off) n := by
  have := bounds he
  unfold source
  apply stateSpan he (by omega)
  unfold dest
  omega

theorem itemAligned (he : Entry m a) (hi : i < a.validators) (ok : off+8 ≤ 128) (al : off%8 = 0) :
    Aligned a (source a i+off) := by
  have := bounds he
  exact ⟨itemSpan he hi ok,by unfold source;omega⟩

theorem flagSpan (he : Entry m a) (hi : i < a.validators) : Input a (atFlag a i) 1 := by
  have := bounds he
  unfold atFlag
  apply stateSpan he (by omega)
  unfold dest
  omega

theorem outSpan (he : Entry m a) : Output a a.out :=
  ⟨he.outFit,he.outAligned,fun _ h => .inl h⟩

theorem destSpan (he : Entry m a) (hi : i < a.validators) : Score a (dest a i) := by
  have := bounds he
  have := he.scoreAligned
  unfold dest
  refine ⟨⟨by unfold Fits;omega,by omega,fun _ h => .inr ?_⟩,fun _ h => .inl ?_⟩
  · unfold dest Within at *;omega
  · unfold Within at *;omega

end Lantern.Proofs.ProcessInactivityUpdates
