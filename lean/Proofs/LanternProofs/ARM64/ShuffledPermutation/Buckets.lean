import LanternProofs.ARM64.ShuffledPermutation.Bucket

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
variable {j : Nat} {v : Seed} {log : List Event}

def bucketEvents (e : Env) (l : List Event) := [ev e 56,ev e 57,ev e 58,ev e 59] ++
  (preparations e 60 ++ l) ++ [ev e 67,ev e 68]

inductive BucketLog (e : Env) (a : Args) : Nat → List Event → Prop where
  | nil : BucketLog e a 0 []
  | step {k l xs u w} : BucketLog e a k xs → HashRun e 66 37 (digest a k) u w l →
      BucketLog e a (k+1) (xs ++ bucketEvents e l)

theorem oneBucket (l : Layout m a n) (ha : admitted e m a) (h : Round e m a s 56 n j)
    (hj : j < 256) (hk : k < buckets n) (bc : get s 28 = addr k)
    (arr : Table a s.mem.read8 v n j 0) (dig : Digests a s.mem.read8 (seedAt m a.seed) j k) :
    ∃ u w t log, HashRun e 66 37 (digest a k) u w log ∧ Round e m a t 56 n j ∧
      Segment e s t (bucketEvents e log) ∧ get t 25 = get s 25 ∧ get t 28 = addr (k+1) ∧
      Table a t.mem.read8 v n j 0 ∧ Digests a t.mem.read8 (seedAt m a.seed) j (k+1) := by
  have small : k < 2^32 := by have := l.limit;unfold buckets at hk;omega
  obtain ⟨b,hb,p56,m56,c56,k56⟩ := bucketCheck ha h l.limit (Nat.le_of_lt hk) bc
  rw [ite_eq_left hk] at hb
  obtain ⟨c,hc,p58,x58,k58,c58,m58⟩ := pack ha hb hj small c56
  have a0 : Table a c.mem.read8 v n j 0 := by rw [m58,m56];exact arr
  have d0 : Digests a c.mem.read8 (seedAt m a.seed) j k := by rw [m58,m56];exact dig
  have loc : get c 27 + (get c 28 <<< 5) = addr (digest a k) := by
    rw [hc.work,c58,digest,show addr (a.work+8+32*k) = addr (a.work+8)+addr (32*k) from BitVec.ofNat_add _ _]
    congr 1
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.shiftLeft_eq,
      Nat.mod_mul_mod];simp [Nat.mul_comm]
  obtain ⟨u,w,log,run,hw,p60,seed,last,k60,c60,out,work⟩ :=
    resume l ha hc (bucketSite a.preset) (by omega : j+256*k < 2^64) x58 (digestDest ha l hk) (by simpa using loc)
  have val := bucketValue seed hj last run.len run.result.result
  obtain ⟨t,ht,p67,c67,k67,m67⟩ := increment ha hw (c60.trans c58)
  exact ⟨_,_,_,_,run,ht,((p56.join p58).join p60).join p67,
    by rw [k67,k60,k58,k56],c67,by rw [m67];exact a0.keep l out,
    by rw [m67];exact d0.step l hk val work⟩

theorem bucketsLoop (l : Layout m a n) (ha : admitted e m a) (h : Round e m a s 56 n j)
    (hj : j < 256) (le : k ≤ buckets n) (bc : get s 28 = addr 0)
    (arr : Table a s.mem.read8 v n j 0) :
    ∃ t log, BucketLog e a k log ∧ Round e m a t 56 n j ∧ Segment e s t log ∧
      get t 25 = get s 25 ∧ get t 28 = addr k ∧ Table a t.mem.read8 v n j 0 ∧
      Digests a t.mem.read8 (seedAt m a.seed) j k := by
  induction k with
  | zero => exact ⟨s,[],.nil,h,fun _ _ w => w,rfl,bc,arr,by intro k hk;omega⟩
  | succ k ih =>
    obtain ⟨u,log,hist,hu,path,reg,idx,data,digs⟩ := ih (by omega)
    obtain ⟨w,x,t,xs,hr,ht,p,k1,k2,out,d⟩ := oneBucket l ha hu hj (by omega) idx data digs
    exact ⟨t,_,.step hist hr,ht,path.join p,k1.trans reg,k2,out,d⟩

end Lantern.ARM64.ShuffledPermutation
