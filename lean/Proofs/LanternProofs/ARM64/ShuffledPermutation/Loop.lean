import LanternProofs.ARM64.ShuffledPermutation.Swap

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



open EthLib.Consensus.Shuffle
variable {j : Nat} {v : Seed}

def pass (e : Env) (a : Args) (v : Seed) (n j : Nat) (l r : List Event) :=
  [ev e 43,ev e 44] ++ preparedPivot e l ++ r ++ [ev e 56,ev e 57,ev e 69] ++
    swapLog e a v n j n ++ [ev e 88,ev e 89]

inductive History (e : Env) (a : Args) (v : Seed) (n : Nat) : Nat → List Event → Prop where
  | start : History e a v n 0 []
  | step {u w l r xs j} : History e a v n j xs → HashRun e 51 33 (buf e+40) u w l →
      BucketLog e a (buckets n) r → History e a v n (j+1) (xs ++ pass e a v n j l r)

theorem iter (l : Layout m a n) (ha : admitted e m a) (pos : 0 < n) (h : Round e m a s 43 n j)
    (hj : j < rounds a.preset) (arr : Table a s.mem.read8 (seedAt m a.seed) n j 0) :
    ∃ u w t log r, HashRun e 51 33 (buf e+40) u w log ∧ BucketLog e a (buckets n) r ∧
      Round e m a t 43 n (j+1) ∧ Segment e s t (pass e a (seedAt m a.seed) n j log r) ∧
      Table a t.mem.read8 (seedAt m a.seed) n (j+1) 0 := by
  have small := Nat.lt_trans hj (roundBound _)
  obtain ⟨s1,h1,p1,m1⟩ := roundCheck ha h (Nat.le_of_lt hj)
  rw [ite_eq_left hj] at h1
  obtain ⟨u,w,s2,log,run,h2,p2,pv,c2,d2⟩ := startRound l ha h1 small pos (by rw [m1];exact arr)
  obtain ⟨s3,r,history,h3,p3,v3,c3,d3,g3⟩ := bucketsLoop l ha h2 small (Nat.le_refl _) c2 d2
  obtain ⟨s4,h4,p4,m4,_,v4⟩ := bucketCheck ha h3 l.limit (Nat.le_refl _) c3
  rw [ite_eq_right (Nat.lt_irrefl _)] at h4
  obtain ⟨s5,h5,p5,x5,r5,m5⟩ := h4.write ha (by decide) (op := movZ 9 0)
    rfl rfl rfl 9 (by decide) (addr 0) (movZStep _ _ _ _) []
    (Event.mk.injEq .. |>.mpr ⟨h4.pc,h4.sp,rfl,rfl⟩)
  have v5 : get s5 25 = addr (pivot (seedAt m a.seed) j n) := by
    rw [r5 _ (by decide) (by decide),v4,v3,pv]
  obtain ⟨s6,h6,p6,_,_,d6,_⟩ := swapLoop l ha h5 pos (Nat.le_refl _) x5 v5
    (by rw [m5,m4];exact d3) (by rw [m5,m4];exact g3)
  rw [ite_eq_right (Nat.lt_irrefl _)] at h6
  obtain ⟨t,ht,p7,m7⟩ := advance ha h6
  exact ⟨_,_,_,_,_,run,history,ht,((((p1.join p2).join p3).join (p4.join p5)).join p6).join p7,
    by rw [m7];exact d6.done⟩

theorem repeatRounds (l : Layout m a n) (ha : admitted e m a) (pos : 0 < n)
    (h : Round e m a s 43 n 0) (arr : Table a s.mem.read8 (seedAt m a.seed) n 0 0)
    (le : j ≤ rounds a.preset) :
    ∃ t log, Round e m a t 43 n j ∧ Segment e s t log ∧ History e a (seedAt m a.seed) n j log ∧
      Table a t.mem.read8 (seedAt m a.seed) n j 0 := by
  induction j with
  | zero => exact ⟨s,[],h,fun _ _ w => w,.start,arr⟩
  | succ j ih =>
    obtain ⟨s',xs,h',p,hist,arr'⟩ := ih (by omega)
    obtain ⟨u,w,t,log,r,run,buckets,ht,q,data⟩ := iter l ha pos h' (by omega) arr'
    exact ⟨_,_,ht,p.join q,.step hist run buckets,data⟩

end Lantern.ARM64.ShuffledPermutation
