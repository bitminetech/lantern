import LanternProofs.PayloadIndexAgreement

namespace Lantern.Proofs.GetIndexedPayloadAttestation

open Lantern.Models Lantern.Contract
open Lantern.Reference Lantern.Reference.GetIndexedPayloadAttestation
open Lantern.Reference.GetPtc (toEthLibPreset count width extent slotsPerEpoch log2SlotsPerEpoch)
open EthLib.Consensus (getPtc getIndexedPayloadAttestation ptcAttesters)
open Lantern.Reference.ForkDataRoot (Wrote)

set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

variable {m b c : Memory} {a : Args} {p n i j k : Nat}

structure Input (a : Args) (p : Nat) : Prop where
  fit : Fits p 8
  aligned : p%8 = 0
  rd : ∀ q, Within p 8 q → Readable a q

structure Sink (a : Args) (p : Nat) : Prop where
  fit : Fits p 8
  aligned : p%8 = 0
  wr : ∀ q, Within p 8 q → Writable a q


theorem bounds (he : Entry m a) :
    a.state+extent a.preset ≤ 2^64 ∧ a.vote+(8*groups a.preset+144) ≤ 2^64 ∧
    a.out+a.capacity ≤ 2^64 ∧ a.config+1928 ≤ 2^64 ∧ a.state%8 = 0 ∧ a.vote%8 = 0 ∧
    a.out%8 = 0 ∧ a.config%8 = 0 ∧ 8 ≤ a.capacity :=
  ⟨he.stateFit,he.voteFit,he.outFit,he.configFit,he.stateAligned,he.voteAligned,
    he.outAligned,he.configAligned,he.header⟩

theorem visit (he : Entry m a) (hit : available a) :
    a.state ≤ GetPtc.row (query a) (index a) ∧
    GetPtc.row (query a) (index a) + 8*count a.preset ≤ a.state + extent a.preset := by
  rw [← indexEq he]
  exact GetPtc.srcBounds ((availableEq he).mpr hit)

theorem lengthBound (a : Args) : (signers a).length ≤ count a.preset := selectedLe ..

theorem selectedLt (yes : chosen a i = true) (hi : i < count a.preset) :
    (selected a i).length < (signers a).length := by
  have h := prefixLe a hi
  rw [oneMore,ite_eq_left yes,List.length_append,List.length_singleton] at h
  exact h

theorem headerSpan (he : Entry m a) : Input a a.out := by
  have := bounds he
  exact ⟨by unfold Fits;omega,he.outAligned,fun _ h => .inr (.inr (.inr (.inl h)))⟩

theorem currentSpan (he : Entry m a) : Input a (a.state+48) := by
  have := bounds he
  have := sizes a
  refine ⟨by unfold Fits;omega,by omega,fun _ h => .inl ?_⟩
  unfold Within at *;omega

theorem forkSpan (he : Entry m a) : Input a (a.config+112) := by
  have := bounds he
  refine ⟨by unfold Fits;omega,by omega,fun _ h => .inr (.inr (.inl ?_))⟩
  unfold Within at *;omega

theorem voteSpan (he : Entry m a) (lo : a.vote ≤ p)
    (hi : p+8 ≤ a.vote+(8*groups a.preset+144)) (al : p%8 = 0) : Input a p := by
  have := bounds he
  refine ⟨by unfold Fits;omega,al,fun _ h => .inr (.inl ?_)⟩
  unfold Within at *;omega

theorem payloadSpan (he : Entry m a) (hi : i < 18) : Input a (payloadAddr a i) := by
  have := bounds he
  unfold payloadAddr body maskAddr
  apply voteSpan he <;> omega

theorem maskSpan (he : Entry m a) (hj : j < groups a.preset) : Input a (maskAddr a j) := by
  have := bounds he
  unfold maskAddr
  apply voteSpan he <;> omega

theorem seatSpan (he : Entry m a) (hit : available a) (hi : i < count a.preset) :
    Input a (seat a i) := by
  have := bounds he
  have := visit he hit
  unfold seat
  refine ⟨by unfold Fits;omega,?_,fun _ h => .inl ?_⟩
  · have off : GetPtc.start a.preset%8 = 0 := by cases a.preset <;> decide
    have w : width a.preset%8 = 0 := by cases a.preset <;> decide
    simp [GetPtc.row,query,Nat.add_mod,he.stateAligned,off,Nat.mul_mod,w]
  · unfold Within at *;omega

theorem endAt (a : Args) (en : sufficient a) :
    a.out+8+(160+8*(signers a).length) ≤ a.out+a.capacity := by
  have := lengthBound a
  unfold sufficient need GetPtc.width at en;omega

theorem outSpan (he : Entry m a) (en : sufficient a) (hit : available a)
    (lo : a.out+8 ≤ p) (hi : p+8 ≤ a.out+8+(160+8*(signers a).length)) (al : p%8 = 0) :
    Sink a p := by
  have := bounds he
  have := endAt a en
  refine ⟨by unfold Fits;omega,al,fun _ h => ⟨en,hit,?_⟩⟩
  unfold Within at *;omega

theorem fixedSpan (he : Entry m a) (en : sufficient a) (hit : available a)
    {off : Nat} (h : off = 8 ∨ off = 16) : Sink a (a.out+off) := by
  have := he.outAligned
  apply outSpan he en hit <;> omega

theorem destSpan (he : Entry m a) (en : sufficient a) (hit : available a)
    (hi : i < 18) : Sink a (dest a i) := by
  have := he.outAligned
  unfold dest
  apply outSpan he en hit <;> omega

theorem cellSpan (he : Entry m a) (en : sufficient a) (hit : available a)
    (hi : i < count a.preset) (yes : chosen a i = true) : Sink a (cell a (selected a i).length) := by
  have := he.outAligned
  have := selectedLt yes hi
  unfold cell
  apply outSpan he en hit <;> omega

end Lantern.Proofs.GetIndexedPayloadAttestation
