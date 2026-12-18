import LanternProofs.ARM64.ShuffledPermutation.Realize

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


variable {v : Seed} {x j : Nat} {l : List Event}

private theorem namesEq (ha : admitted e m a) {e' : Env} {m' : Reference.Memory}
    (ha' : admitted e' m' a) (pub : SamePublic e e')
    (ht : ∀ z ∈ l, z.target = none ∨ z.target = some (shaAddress e)) :
    calls e l = calls e' l := by
  have eq : shaAddress e = shaAddress e' := by unfold shaAddress shaOffset;rw [pub.1,pub.2.1]
  have v1 : e.calleeName (shaAddress e) = "crypto_sha256" := ha.1.nested.2.2.2.2.1
  have v2 : e'.calleeName (shaAddress e') = "crypto_sha256" := ha'.1.nested.2.2.2.2.1
  induction l with
  | nil => rfl
  | cons z l ih =>
    have tail := ih (fun v hv => ht v (.tail _ hv))
    unfold calls
    unfold calls at tail
    rcases ht z (.head _) with hz|hz
    · simp only [List.filterMap_cons,hz,Option.map_none,tail]
    · rw [eq] at v1
      simp only [List.filterMap_cons,hz,Option.map_some,v1,eq,v2,tail]

theorem HashRun.same {e' : Env} {m' : Reference.Memory} {s' t' : State} {l' : List Event}
    (ha : admitted e m a) (ha' : admitted e' m' a) (h : HashRun e i n p s t l)
    (h' : HashRun e' i n k s' t' l') (d : Destination e a p) (d' : Destination e' a k) (ptr : p = k)
    (pub : SamePublic e e') : l = l' ∧ calls e l = calls e' l' := by
  have lo : low e = low e' := congrArg (fun x : BitVec 64 => x.toNat - 176) pub.2.2.2.2.2.1
  have eq : hashArgs (buf e) p = hashArgs (buf e') k := by rw [buf,buf,lo,ptr]
  have entry : Sha256Short.entry s'.mem.read8 (hashArgs (buf e) p) := eq.symm ▸ h'.entry
  have adm := h'.call.admissible ha' d' h'.len h'.small
  rw [← eq] at adm
  have len : (hashArgs (buf e) p).byteCount s.mem.read8 = (hashArgs (buf e) p).byteCount s'.mem.read8 :=
    h.len.trans (by rw [eq];exact h'.len.symm)
  obtain ⟨evs,target⟩ := Lantern.Proofs.ARM64.lantern_sha256_short.pairedEvents
    (sub e s) (sub e' s') s.mem.read8 s'.mem.read8 (hashArgs (buf e) p) t t' l l'
    h.entry entry (h.call.admissible ha d h.len h.small) adm pub.1 pub.2.1
    (h.call.sp.trans ((congrArg addr lo).trans h'.call.sp.symm)) len h.path h'.path
  exact ⟨evs,(namesEq ha ha' pub target).trans (congrArg (calls e') evs)⟩


theorem prepCalls (ha : admitted e m a) (i : Nat) :
    calls e (preparations e i) = ["lantern_sha256_short"] := by
  change [e.calleeName e.base] = _
  rw [ha.1.call]

theorem BucketLog.same {e' : Env} {m' : Reference.Memory} {l' : List Event}
    (ha : admitted e m a) (ha' : admitted e' m' a) (pub : SamePublic e e')
    (lay : Layout m a n) (lay' : Layout m' a n)
    (h : BucketLog e a k l) (h' : BucketLog e' a k l') (le : k ≤ buckets n) :
    l = l' ∧ calls e l = calls e' l' := by
  have lo : low e = low e' := congrArg (fun x : BitVec 64 => x.toNat - 176) pub.2.2.2.2.2.1
  induction h generalizing l' with
  | nil => cases h';exact ⟨rfl,rfl⟩
  | step prev run ih =>
    cases h' with
    | step prev' run' =>
      obtain ⟨eq,cs⟩ := ih prev' (by omega)
      obtain ⟨eq1,cs1⟩ := HashRun.same ha ha' run run'
        (digestDest ha lay (by omega)) (digestDest ha' lay' (by omega)) rfl pub
      constructor
      · simp only [bucketEvents,preparations,ev,callEvent,atPC,startPC,pub.1,lo,eq,eq1]
      · simp only [bucketEvents,callsApp,prepCalls ha,prepCalls ha',cs1,cs];rfl

theorem flatSilent (e : Env) (f : Nat → List Event) (hf : ∀ j, calls e (f j) = []) (k : Nat) :
    calls e ((List.range k).flatMap f) = [] := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,callsApp,ih,hf];rfl

theorem swapSilent (e : Env) (a : Args) (v : Seed) (n j : Nat) : calls e (swapLog e a v n j n) = [] := by
  apply flatSilent
  intro k
  unfold stepLog chooseLog flipEvents
  split <;> rfl

theorem History.same {e' : Env} {m' : Reference.Memory} {l' : List Event}
    (ha : admitted e m a) (ha' : admitted e' m' a) (pub : SamePublic e e')
    (lay : Layout m a n) (lay' : Layout m' a n)
    (h : History e a v n j l) (h' : History e' a v n j l') :
    l = l' ∧ calls e l = calls e' l' := by
  have lo : low e = low e' := congrArg (fun x : BitVec 64 => x.toNat - 176) pub.2.2.2.2.2.1
  induction h generalizing l' with
  | start => cases h';exact ⟨rfl,rfl⟩
  | @step u w log r xs j prev first second ih =>
    cases h' with
    | step prev' first' second' =>
      obtain ⟨eq,cs⟩ := ih prev'
      obtain ⟨eq1,cs1⟩ := HashRun.same ha ha' first first' (pivotDest ha) (pivotDest ha')
        (by rw [buf,buf,lo]) pub
      obtain ⟨eq2,cs2⟩ := BucketLog.same ha ha' pub lay lay' second second' (Nat.le_refl _)
      have same : stepLog e a v n j = stepLog e' a v n j := by
        funext k
        simp only [stepLog,chooseLog,firstLoad,flipEvents,byteLog,writeLog,ev,atPC,startPC,pub.1,lo]
      constructor
      · simp only [pass,preparedPivot,preparations,pivotEvents,swapLog,ev,callEvent,atPC,startPC,pub.1,
          lo,eq,eq1,eq2,same]
      · simp only [pass,preparedPivot,callsApp,prepCalls ha,prepCalls ha',swapSilent,cs1,cs2,cs];rfl

end Lantern.ARM64.ShuffledPermutation
