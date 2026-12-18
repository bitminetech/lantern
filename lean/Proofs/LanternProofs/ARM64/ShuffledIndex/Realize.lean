import LanternProofs.ARM64.ShuffledIndex.Local

namespace Lantern.ARM64.ShuffledIndex

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.ShuffledIndex
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep conditionLo subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3800000
set_option maxRecDepth 16000

open Lantern.Proofs.ARM64.lantern_sha256_short
  (linkedWords linkedArr linkedWords_length shaAddress shaOffset mkEvent fixEnv)
variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s t : State}
  {i p k n : Nat}

open Lantern.ARM64.ForkDataRoot (Stable platform field store)
open Lantern.Reference.ForkDataRoot (Wrote)


variable {v : Seed} {x j : Nat} {l : List Event}

theorem History.length (h : History e v n x j l) : l.length ≤ 18100*j := by
  induction h with
  | start => exact Nat.le_refl _
  | @step s t u w l r tail j _ first second ih =>
    have left : l.length ≤ 9000 := first.result.steps
    have right : r.length ≤ 9000 := second.result.steps
    have mid (x n p : Nat) : (middle e x n p).length ≤ 12 := by
      unfold middle flipEvents;split <;> simp [pivotEvents]
    have msg (k : Nat) : (preparations e k).length = 7 := rfl
    have fin (k : Nat) : (finishRound e k).length = 9 := rfl
    simp only [pass,List.length_append,msg,fin,List.length_cons,List.length_nil]
    have := mid (prefixIndex v n x j) n (EthLib.Consensus.Shuffle.pivot v j n)
    omega

theorem traceLength (h : trace e a x n v l) : l.length ≤ stepBound m a := by
  have len : (longGuard e a).length = 15 := rfl
  have fin : (closing true e).length = 8 := rfl
  unfold stepBound
  unfold trace at h
  split at h
  · split at h
    · obtain ⟨tail,hist,rfl⟩ := h
      have b := hist.length
      simp only [List.length_append,len,show (seedCopy e a).length = 6 by rfl,
        show (ending e a).length = 11 by rfl]
      omega
    · rw [h,List.length_append,len,fin];omega
  · rw [h,List.length_append,show (shortGuard e a).length = 12 by rfl,fin];omega

theorem realize (he : Entry m a) (ha : admitted e m a) :
    ∃ f l, Walk e e.state f l ∧ spec.Guarantees .arm64 stepBound (stack e) m a (project e f l) ∧
      machine.returned e f := by
  obtain ⟨f,l,walk,⟨ret,res,frame⟩,hist⟩ := execute he ha
  have safe := traceSafe he ha hist
  have total := traceLength (m := m) hist
  refine ⟨f,_,walk,?_,ret⟩
  refine ⟨res,fun q hq => Or.inl (safe.access true q hq),?_,
    fun q nw _ ns => frame q nw ns,fun _ _ no => no.elim,fun _ => rfl,safe.names,
    stackUse_le_of_all e _ 736 safe.low,total,rfl⟩
  intro q hq
  exact (show Readable a q ∨ Writable a q from safe.access false q hq).imp id Or.inl

theorem equal : spec.Equal .arm64 stepBound machine := by
  intro e m a he ha
  obtain ⟨f,l,w,g,r⟩ := realize he ha
  refine ⟨⟨f,_,l,w,rfl⟩,?_⟩
  intro f' run ex
  obtain ⟨l',w',rfl⟩ := ex
  obtain ⟨rfl,rfl⟩ := DWalk.unique w w'
  exact ⟨g,r⟩

end Lantern.ARM64.ShuffledIndex
