import LanternProofs.ARM64.ShuffledIndex.Next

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


open EthLib.Consensus.Shuffle
variable {x j : Nat} {v : Seed}

def pass (e : Env) (x n p : Nat) (l r : List Event) :=
  [ev e 21,ev e 22] ++ (preparations e 23 ++ l) ++ middle e x n p ++
    (preparations e 42 ++ r) ++ finishRound e (position x n p)

def indexAt (m : Reference.Memory) (a : Args) (j : Nat) :=
  prefixIndex (seedAt m a.seed) (u64At m a.count) (u64At m a.index) j

inductive History (e : Env) (v : Seed) (n x : Nat) : Nat → List Event → Prop
  | start : History e v n x 0 []
  | step {s t u w : State} {l r tail : List Event} {j : Nat}
      (prior : History e v n x j tail)
      (first : HashRun e 29 33 s t l) (second : HashRun e 48 37 u w r) :
      History e v n x (j+1) (tail ++ pass e (prefixIndex v n x j) n (pivot v j n) l r)

theorem iter (ha : admitted e m a) (ok : Accepted m a) (h : Round e m a s 21 x j)
    (cnt : u64At m a.count = n) (lt : x < n) (hj : j < rounds a.preset) :
    ∃ a1 b1 a2 b2 t l r, HashRun e 29 33 a1 b1 l ∧ HashRun e 48 37 a2 b2 r ∧
      Round e m a t 21 (indexRound (seedAt m a.seed) n j x) (j+1) ∧
      Segment e s t (pass e x n (pivot (seedAt m a.seed) j n) l r) := by
  have bound : n ≤ 2^40 := cnt ▸ ok.2
  have small := Nat.lt_trans hj (roundBound _)
  obtain ⟨u,hu,check⟩ := testRounds ha h (Nat.le_of_lt hj)
  rw [ite_eq_left hj] at hu
  obtain ⟨a1,b1,l,first,mid,pre,digest⟩ := pivotCall (n := n) ha hu small
  obtain ⟨w,hw,path,msg,alt,pos⟩ := chooseBucket ha mid cnt lt bound small digest
  have hp := Nat.lt_of_lt_of_le (positionBound (p := pivot (seedAt m a.seed) j n) lt) bound
  obtain ⟨a2,b2,r,second,post,pair,bytes,left,right⟩ := bucketCall ha hw small hp msg
  obtain ⟨t,ht,last⟩ := afterBucket ha post (Nat.lt_trans hp (by decide))
    (right.trans pos) (left.trans alt) bytes
  exact ⟨_,_,_,_,_,_,_,first,second,ht,(((check.join pre).join path).join pair).join last⟩

theorem repeatRounds (ha : admitted e m a) (ok : Accepted m a)
    (h : Round e m a s 21 (u64At m a.index) 0) (hj : j ≤ rounds a.preset) :
    ∃ t l, Round e m a t 21 (indexAt m a j) j ∧ Segment e s t l ∧
      History e (seedAt m a.seed) (u64At m a.count) (u64At m a.index) j l := by
  induction j with
  | zero => exact ⟨s,[],h,fun _ _ w => w,.start⟩
  | succ j ih =>
    obtain ⟨u,l,hu,w,hist⟩ := ih (by omega)
    have lt : indexAt m a j < u64At m a.count := prefixBound _ ok.1 _
    obtain ⟨_,_,_,_,t,_,_,first,second,ht,path⟩ := iter ha ok hu rfl lt (by omega)
    refine ⟨t,_,?_,w.join path,.step hist first second⟩
    rw [indexAt,prefixNext]
    exact ht

end Lantern.ARM64.ShuffledIndex
