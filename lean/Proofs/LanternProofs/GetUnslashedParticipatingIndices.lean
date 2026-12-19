import LanternReference.GetUnslashedParticipatingIndices
import LanternProofs.GetBuilderWithdrawals

namespace Lantern.Proofs.GetUnslashedParticipatingIndices

open Lantern.Reference Lantern.Reference.GetUnslashedParticipatingIndices
open Lantern.Reference.ForkDataRoot (Wrote)
open GetIndexForNewBuilder (u64At_lt)
open Lantern.Models
set_option maxHeartbeats 1200000
set_option maxRecDepth 24000

variable {m b c : Memory} {a : Args} {p n i j k off : Nat}

theorem params (a : Args) : validatorsOffset a.preset%8 = 0 ∧ flagsOffset a.preset%8 = 0 ∧
    56 ≤ validatorsOffset a.preset ∧ validatorsOffset a.preset+16 ≤ flagsOffset a.preset := by
  cases a.preset <;> decide

theorem sizeLt (he : Entry m a) : need a < 2^64 := by
  have := he.rows
  unfold Fits at this
  unfold need extent
  omega

structure Input (a : Args) (p n : Nat) : Prop where
  fit : Fits p n
  rd : ∀ q, Within p n q → Readable a q

structure Aligned (a : Args) (p n : Nat) : Prop extends Input a p n where
  aligned : p%8 = 0

theorem scratchSpan (he : Entry m a) : Aligned a a.scratch 8 :=
  ⟨⟨he.scratchFit,fun _ h => .inr (.inr (.inr (.inr (.inr (.inl h)))))⟩,he.scratchAligned⟩

theorem bitSpan (he : Entry m a) : Aligned a a.bitPtr 8 :=
  ⟨⟨he.bitFit,fun _ h => .inr (.inr (.inr (.inl h)))⟩,he.bitAligned⟩

theorem epochSpan (he : Entry m a) : Aligned a a.epochPtr 8 :=
  ⟨⟨he.epochFit,fun _ h => .inr (.inr (.inr (.inr (.inl h))))⟩,he.epochAligned⟩

theorem roomSpan (he : Entry m a) : Aligned a a.out 8 := by
  have := he.outFit
  have := he.header
  exact ⟨⟨by unfold Fits at *;omega,fun _ h =>
    .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr h))))))))⟩,he.outAligned⟩

theorem fieldSpan (he : Entry m a) (lo : off%8 = 0) (hi : off+8 ≤ 16) :
    Aligned a (field a+off) 8 := by
  have := he.stateFit
  have := params a
  have := he.stateAligned
  refine ⟨⟨by unfold field;unfold Fits at *;omega,fun q h => .inr (.inl ?_)⟩,by unfold field;omega⟩
  unfold Within at *
  omega

theorem flagsSpan (he : Entry m a) (lo : off%8 = 0) (hi : off+8 ≤ 24) :
    Aligned a (flagsField a+off) 8 := by
  have := he.stateFit
  have := params a
  have := he.stateAligned
  refine ⟨⟨by unfold flagsField;unfold Fits at *;omega,fun q h => .inr (.inr (.inr (.inr (.inr (.inr (.inl ?_))))))⟩,by unfold flagsField;omega⟩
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

theorem flagSpan (he : Entry m a) (hi : i < a.validators) : Input a (atFlag a i) 1 := by
  unfold atFlag selected
  split
  · have := he.curFit
    refine ⟨by unfold Fits at *;omega,fun q h =>
      .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ?_))))))))⟩
    unfold Within at *
    omega
  · have := he.prevFit
    refine ⟨by unfold Fits at *;omega,fun q h =>
      .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ?_)))))))⟩
    unfold Within at *
    omega

structure Output (a : Args) (p n : Nat) : Prop where
  fit : Fits p n
  aligned : n = 8 → p%8 = 0
  wr : ∀ q, Within p n q → Writable a q

theorem outSpan (he : Entry m a) (room : extent a ≤ a.room)
    (ok : off = 8 ∨ off = 16) : Output a (a.out+off) 8 := by
  have := he.outFit
  have := he.outAligned
  unfold extent at room
  refine ⟨by unfold Fits at *;omega,by intros;omega,?_⟩
  intro q h
  unfold Writable Within at *
  omega

theorem destSpan (he : Entry m a) (room : extent a ≤ a.room)
    (hi : i < a.validators) : Output a (dest a i+24) 8 := by
  have := he.outFit
  have := he.outAligned
  unfold extent at room
  unfold dest
  refine ⟨by unfold Fits at *;omega,by intros;omega,?_⟩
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

end Lantern.Proofs.GetUnslashedParticipatingIndices
