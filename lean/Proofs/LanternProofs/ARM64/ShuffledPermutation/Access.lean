import LanternProofs.ARM64.ShuffledPermutation.Local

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



open ShuffledIndex (positionBound)
variable {v : Seed} {l r : List Event} {j : Nat}

theorem BucketLog.safe (ha : admitted e m a) (lay : Layout m a n)
    (h : BucketLog e a k l) (le : k ≤ buckets n) : Safe e a l := by
  induction h with
  | nil => exact safeNil
  | @step k log xs u w hist run ih =>
    have one := run.safe ha (digestDest ha lay (by omega))
    exact (ih (by omega)).join (((quiet4Safe ha).join ((prepSafe ha 60).join one)).join (quiet5Safe ha))

theorem swapSafe (ha : admitted e m a) (lay : Layout m a n) (v : Seed) (j : Nat) :
    Safe e a (swapLog e a v n j n) := by
  apply safeMap
  intro k hk
  have flip (x : Nat) : Safe e a (flipEvents e x n) := by
    unfold flipEvents
    split
    · exact (quiet7Safe ha).join safeNil
    · exact (quiet7Safe ha).join (quiet8Safe ha)
  exact (((((loadSafe ha lay hk).join (flip _)).join (quiet9Safe ha)).join
    (byteSafe ha lay (positionBound (prefixBound v hk j)))).join (quiet10Safe ha)).join (writeSafe ha lay hk)

theorem History.safe (ha : admitted e m a) (lay : Layout m a n) (h : History e a v n j l) : Safe e a l := by
  induction h with
  | start => exact safeNil
  | @step u w log r xs j hist run bs ih =>
    have pivot := ((prepSafe ha 45).join (run.safe ha (pivotDest ha))).join (pivotSafe ha)
    exact ih.join ((((((quiet3Safe ha).join pivot).join (bs.safe ha lay (Nat.le_refl _))).join
      (quiet6Safe ha)).join (swapSafe ha lay v j)).join (quiet11Safe ha))

theorem traceSafe (he : Entry m a) (ha : admitted e m a)
    (h : trace e a (u64At m a.count) v l) : Safe e a l := by
  have lim := limitSafe ha he
  have work := (lim.join (quiet0Safe ha)).join (workReadSafe ha he)
  have out := work.join (outReadSafe ha he)
  unfold trace at h
  split at h
  case isFalse => rw [h];exact lim.join (closeSafe ha .invalid)
  rename_i small
  split at h
  case isFalse => rw [h];exact work.join (closeSafe ha .short)
  rename_i ws
  split at h
  case isFalse => rw [h];exact out.join (closeSafe ha .short)
  rename_i os
  have lay : Layout m a (u64At m a.count) := ⟨he,rfl,small,ws,os⟩
  have head := (out.join (metaSafe ha lay)).join (quiet1Safe ha)
  split at h
  · rw [h];exact head.join (closeSafe ha .ok)
  obtain ⟨tail,hist,rfl⟩ := h
  have init : Safe e a (identityLog e a (u64At m a.count)) := safeMap _ (fun _ hk => initSafe ha lay hk)
  exact ((((head.join (quiet2Safe ha)).join init).join (seedSafe ha he)).join
    (hist.safe ha lay)).join ((quiet3Safe ha).join (closeSafe ha .ok))

end Lantern.ARM64.ShuffledPermutation
