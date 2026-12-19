import LanternProofs.PayloadIndexMemory

namespace Lantern.Proofs.GetIndexedPayloadAttestation

open Lantern.Models Lantern.Contract
open Lantern.Reference Lantern.Reference.GetIndexedPayloadAttestation
open Lantern.Reference.GetPtc (toEthLibPreset count width extent slotsPerEpoch log2SlotsPerEpoch)
open EthLib.Consensus (getPtc getIndexedPayloadAttestation ptcAttesters)
open Lantern.Reference.ForkDataRoot (Wrote)

set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

variable {m b c : Memory} {a : Args} {p n i j k : Nat}


theorem childWrite (en : sufficient a) (hit : available a)
    (q : Address) (w : SortU64.Writable (sortArgs a) q) : Writable a q := by
  refine ⟨en,hit,?_⟩
  simp only [SortU64.Writable,sortArgs,Within] at *
  omega

theorem childRead (en : sufficient a) (hit : available a)
    (q : Address) (r : SortU64.Readable (sortArgs a) q) : Readable a q := by
  right;right;right;right
  rcases r with r|r
  · exact childWrite en hit q r
  refine ⟨en,hit,?_⟩
  simp only [sortArgs,Within] at *
  omega

theorem childKeeps (fr : ∀ q, ¬SortU64.Writable (sortArgs a) q → c q = b q)
    (fit : Fits p 8) (lo : p+8 ≤ a.out+168) : u64At c p = u64At b p := by
  apply GetMaxPayloadGasLimit.readLE_congr
  intro l hl
  have := AddBuilderToRegistry.atByte fit hl
  apply fr
  simp only [SortU64.Writable,sortArgs,Within] at *
  omega

theorem finish (he : Entry m a) (en : sufficient a) (hit : available a)
    (pre : Copied m a b 18) (res : SortU64.result b (sortArgs a) n c)
    (fr : ∀ q, ¬SortU64.Writable (sortArgs a) q → c q = b q) :
    Unchanged m a c ∧ Result m a n c := by
  refine ⟨fun q h => (fr q (fun w => h (childWrite en hit q w))).trans (pre.frame q h),?_⟩
  rw [Result,ite_eq_left en,ite_eq_left hit]
  refine ⟨agreement he,res.1,⟨pre.offset.1,?_⟩,⟨pre.len.1,?_⟩,fun i hi => ?_,res.2⟩
  · exact (childKeeps fr (fixedSpan he en hit (off:=8) (by decide)).fit (by omega)).trans pre.offset.2
  · exact (childKeeps fr (fixedSpan he en hit (off:=16) (by decide)).fit (by omega)).trans pre.len.2
  · exact (childKeeps fr (destSpan he en hit hi).fit (by unfold dest;omega)).trans (pre.words i hi)

theorem fullEntry (he : Entry m a) (en : sufficient a) (pre : Copied m a b 18) :
    SortU64.Entry b (sortArgs a) := childEntry he en pre.len.2 pre.stored

theorem short (no : ¬sufficient a) : Result m a 1 m := by
  rw [Result,ite_eq_right no]
  exact ⟨rfl,rfl⟩

theorem invalid (he : Entry m a) (en : sufficient a) (no : ¬available a) : Result m a 71 m := by
  rw [Result,ite_eq_left en,ite_eq_right no]
  exact ⟨agreement he,rfl,rfl⟩

end Lantern.Proofs.GetIndexedPayloadAttestation
