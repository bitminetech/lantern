import LanternProofs.PayloadIndexSpan

namespace Lantern.Proofs.GetIndexedPayloadAttestation

open Lantern.Models Lantern.Contract
open Lantern.Reference Lantern.Reference.GetIndexedPayloadAttestation
open Lantern.Reference.GetPtc (toEthLibPreset count width extent slotsPerEpoch log2SlotsPerEpoch)
open EthLib.Consensus (getPtc getIndexedPayloadAttestation ptcAttesters)
open Lantern.Reference.ForkDataRoot (Wrote)

set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

variable {m b c : Memory} {a : Args} {p n i j k : Nat}

theorem keep (wr : Wrote b c p 8 k) (fit : Fits n 8) (sep : Apart n 8 p 8) :
    u64At c n = u64At b n := by
  apply GetMaxPayloadGasLimit.readLE_congr
  intro l hl
  have := AddBuilderToRegistry.atByte fit hl
  apply wr.frame
  unfold Within Apart at *
  omega



def Unchanged (m : Memory) (a : Args) (b : Memory) :=
  ∀ q, ¬Writable a q → b q = m q

theorem Unchanged.push (h : Unchanged m a b) (span : Sink a p) (w : Wrote b c p 8 k) :
    Unchanged m a c :=
  fun q hq => (w.frame q (fun v => hq (span.wr q v))).trans (h q hq)

theorem Unchanged.read (_he : Entry m a) (h : Unchanged m a b) (span : Input a p)
    (sep : Apart p 8 a.out a.capacity) : u64At b p = u64At m p := by
  apply GetMaxPayloadGasLimit.readLE_congr
  intro l hl
  have := AddBuilderToRegistry.atByte span.fit hl
  apply h
  rintro ⟨en,_,w⟩
  have := endAt a en
  unfold Within Apart at *
  omega

theorem Unchanged.readMask (he : Entry m a) (h : Unchanged m a b) (hj : j < groups a.preset) :
    u64At b (maskAddr a j) = a.masks j := by
  have := he.voteOut
  rw [h.read he (maskSpan he hj) (by unfold Apart maskAddr at *;omega)]
  exact he.masks _ hj

theorem Unchanged.readPayload (he : Entry m a) (h : Unchanged m a b) (hi : i < 18) :
    u64At b (payloadAddr a i) = a.payload i := by
  have := he.voteOut
  rw [h.read he (payloadSpan he hi) (by unfold Apart payloadAddr body maskAddr at *;omega)]
  exact he.payload _ hi

theorem Unchanged.readSeat (he : Entry m a) (h : Unchanged m a b) (hit : available a)
    (hi : i < count a.preset) :
    u64At b (seat a i) = (a.members i).toNat := by
  have := he.stateOut
  have := visit he hit
  rw [h.read he (seatSpan he hit hi) (by unfold Apart seat at *;omega)]
  exact he.members hit _ hi

theorem elementFit (he : Entry m a) (en : sufficient a) (hi : i < count a.preset) :
    Fits (cell a i) 8 := by
  have := bounds he
  unfold sufficient need GetPtc.width at en
  unfold Fits cell
  omega

structure Progress (m : Memory) (a : Args) (b : Memory) (i : Nat) : Prop where
  frame : Unchanged m a b
  stored : SortU64.Stored b (sortArgs a) (selected a i)

theorem begin (m : Memory) (a : Args) : Progress m a m 0 := by
  refine ⟨fun _ _ => rfl,?_⟩
  simp [SortU64.Stored,selected]

theorem Progress.skip (h : Progress m a b i) (no : chosen a i ≠ true) :
    Progress m a b (i+1) := by
  refine ⟨h.frame,?_⟩
  rw [oneMore,ite_eq_right no,List.append_nil]
  exact h.stored

theorem Progress.push (he : Entry m a) (en : sufficient a) (hit : available a)
    (h : Progress m a b i) (hi : i < count a.preset) (yes : chosen a i = true)
    (w : Wrote b c (cell a (selected a i).length) 8 (a.members i).toNat) :
    Progress m a c (i+1) := by
  refine ⟨h.frame.push (cellSpan he en hit hi yes) w,?_⟩
  rw [oneMore,ite_eq_left yes]
  intro j hj
  change u64At c (cell a j) = _
  by_cases lt : j < (selected a i).length
  · have := selectedLe a i
    rw [List.getElem_append_left lt,keep w (elementFit he en (by omega)) (by unfold Apart cell;omega)]
    exact h.stored j lt
  · rw [List.length_append,List.length_singleton] at hj
    have eq : j = (selected a i).length := by omega
    subst j
    simp only [List.getElem_append_right (Nat.le_refl _),Nat.sub_self]
    exact w.value

theorem childEntry (he : Entry m a) (en : sufficient a)
    (len : u64At b (a.out+16) = (signers a).length)
    (data : SortU64.Stored b (sortArgs a) (signers a)) : SortU64.Entry b (sortArgs a) := by
  have := endAt a en
  have := bounds he
  refine ⟨?_,?_,?_,?_,?_,len,data⟩ <;> simp only [sortArgs,Fits,Apart] <;> omega

structure Copied (m : Memory) (a : Args) (b : Memory) (i : Nat) : Prop where
  frame : Unchanged m a b
  offset : HoldsU64 b (a.out+8) 168
  len : HoldsU64 b (a.out+16) (signers a).length
  stored : SortU64.Stored b (sortArgs a) (signers a)
  words : ∀ j, j < i → u64At b (dest a j) = a.payload j

theorem preserve (he : Entry m a) (en : sufficient a)
    (data : SortU64.Stored b (sortArgs a) (signers a))
    (w : Wrote b c p 8 k) (lo : p+8 ≤ a.out+168) :
    SortU64.Stored c (sortArgs a) (signers a) := by
  intro j hj
  change u64At c (cell a j) = _
  have := lengthBound a
  rw [keep w (elementFit he en (by omega)) (by unfold Apart cell;omega)]
  exact data j hj

theorem Progress.headers (he : Entry m a) (en : sufficient a) (hit : available a)
    (h : Progress m a b (count a.preset)) {d : Memory}
    (w : Wrote b c (a.out+8) 8 168) (v : Wrote c d (a.out+16) 8 (signers a).length) :
    Copied m a d 0 := by
  have f := fixedSpan he en hit (off:=8) (by decide)
  have g := fixedSpan he en hit (off:=16) (by decide)
  have := lengthBound a
  have := sizes a
  exact ⟨(h.frame.push f w).push g v,⟨by decide,(keep v f.fit (.inl (Nat.le_refl _))).trans w.value⟩,
    ⟨by omega,v.value⟩,preserve he en (preserve he en h.stored w (by omega)) v (by omega),
    fun _ hj => (Nat.not_lt_zero _ hj).elim⟩

theorem Copied.push (he : Entry m a) (en : sufficient a) (hit : available a)
    (h : Copied m a b i) (hi : i < 18) (w : Wrote b c (dest a i) 8 (a.payload i)) :
    Copied m a c (i+1) := by
  have f := fixedSpan he en hit (off:=8) (by decide)
  have g := fixedSpan he en hit (off:=16) (by decide)
  refine ⟨h.frame.push (destSpan he en hit hi) w,
    ⟨h.offset.1,(keep w f.fit (by unfold Apart dest;omega)).trans h.offset.2⟩,
    ⟨h.len.1,(keep w g.fit (by unfold Apart dest;omega)).trans h.len.2⟩,
    preserve he en h.stored w (by unfold dest;omega),fun j hj => ?_⟩
  by_cases eq : i = j
  · subst j;exact w.value
  rw [keep w (destSpan he en hit (by omega)).fit (by unfold Apart dest;omega)]
  exact h.words j (by omega)

end Lantern.Proofs.GetIndexedPayloadAttestation
