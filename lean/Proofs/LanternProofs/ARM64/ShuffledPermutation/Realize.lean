import LanternProofs.ARM64.ShuffledPermutation.Access

namespace Lantern.ARM64.ShuffledPermutation

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.ShuffledPermutation
open Lantern.Reference.ShuffledIndex (rounds roundBound prefixIndex prefixBound seedAt Seed inside rootExt)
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



variable {v : Seed} {l : List Event} {j : Nat}

theorem mapBound (f : Nat → List Event) (size : Nat) (lim : ∀ i, (f i).length ≤ size) (k : Nat) :
    ((List.range k).flatMap f).length ≤ size*k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,List.length_append,Nat.mul_succ]
    exact Nat.add_le_add ih (lim k)

theorem BucketLog.length (h : BucketLog e a k l) : l.length ≤ 9100*k := by
  induction h with
  | nil => exact Nat.le_refl _
  | @step k log xs u w hist run ih =>
    have b : log.length ≤ 9000 := run.result.steps
    simp only [bucketEvents,List.length_append,show (preparations e 60).length = 7 by rfl,
      List.length_cons,List.length_nil]
    omega

theorem swapLength (e : Env) (a : Args) (v : Seed) (n j : Nat) : (swapLog e a v n j n).length ≤ 30*n := by
  apply mapBound
  intro k
  simp only [stepLog,chooseLog,firstLoad,flipEvents,byteLog,writeLog,List.length_append,
    List.length_cons,List.length_nil]
  split <;> simp only [List.length_cons,List.length_nil] <;> decide

theorem History.length (h : History e a v n j l) :
    l.length ≤ (9100 + 9100*buckets n + 30*n)*j := by
  induction h with
  | start => exact Nat.le_refl _
  | @step u w log r xs j hist run bs ih =>
    have b : log.length ≤ 9000 := run.result.steps
    have d := bs.length
    have c := swapLength e a v n j
    simp only [pass,preparedPivot,List.length_append,show (preparations e 45).length = 7 by rfl,
      show (pivotEvents e).length = 4 by rfl,List.length_cons,List.length_nil,Nat.mul_succ]
    omega

theorem traceLength (h : trace e a (u64At m a.count) v l) : l.length ≤ stepBound m a := by
  have lim : (limitLog e a).length = 14 := rfl
  have work : (workLog e a).length = 21 := rfl
  have cap : (capacityLog e a).length = 26 := rfl
  have hd : (headLog e a).length = 30 := rfl
  have fin (z) : (closing z e).length = 8 := rfl
  unfold stepBound
  unfold trace at h
  split at h
  case isFalse => rw [h,List.length_append,lim,fin];omega
  split at h
  case isFalse => rw [h,List.length_append,work,fin];omega
  split at h
  case isFalse => rw [h,List.length_append,cap,fin];omega
  split at h
  · rw [h,List.length_append,hd,fin];omega
  obtain ⟨tail,hist,rfl⟩ := h
  have b := hist.length
  have identity : (identityLog e a (u64At m a.count)).length ≤ 4*u64At m a.count :=
    mapBound _ 4 (fun _ => Nat.le_refl _) _
  simp only [bodyLog,List.length_append,hd,show (seedCopy e a).length = 7 by rfl,
    show (ending e).length = 10 by rfl,List.length_cons,List.length_nil]
  omega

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

end Lantern.ARM64.ShuffledPermutation
