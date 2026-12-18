import LanternProofs.RISCV64.ShuffledIndex.Test
import LanternProofs.RISCV64.ShuffledIndex.Next

noncomputable section
namespace Lantern.Proofs.RISCV64.ShuffledIndex

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ShuffledIndex
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.RISCV64.lantern_sha256_short (shaOffset CodeLoaded shaAddress)

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}


open EthLib.Consensus.Shuffle
variable {x : Nat}

def pass (e : Env) (seed : Seed) (j x n p : Nat) (l r : List Event) :=
  [quiet e 116,quiet e 120] ++ pivotEvents e l ++ middle e x n p ++
    bucketEvents e r ++ finishRound e (position x n p) (bucketBits seed j (position x n p/256))

def indexAt (m : Reference.Memory) (a : Args) (j : Nat) :=
  prefixIndex (seedAt m a.seed) (u64At m a.count) (u64At m a.index) j

inductive History (e : Env) (a : Args) (seed : Seed) (n x : Nat) : Nat → List Event → Prop
  | start : History e a seed n x 0 []
  | step {u v : SailMachine} {s t : CPU} {f g : Final} {l r tail : List Event} {j : Nat}
      (prior : History e a seed n x j tail)
      (first : HashRun e a 33 u s f l) (second : HashRun e a 37 v t g r) :
      History e a seed n x (j+1) (tail ++ pass e seed j (prefixIndex seed n x j) n (pivot seed j n) l r)

theorem iter (ha : admitted e m a) (ok : Accepted m a) (h : Round e m a u s 116 x j)
    (cnt : u64At m a.count = n) (lt : x < n) (hj : j < rounds a.preset) :
    ∃ a1 b1 f a2 b2 g v t l r, HashRun e a 33 a1 b1 f l ∧ HashRun e a 37 a2 b2 g r ∧
      Round e m a v t 116 (indexRound (seedAt m a.seed) n j x) (j+1) ∧
      Segment e u s v t (pass e (seedAt m a.seed) j x n (pivot (seedAt m a.seed) j n) l r) := by
  have bound : n ≤ 2^40 := cnt ▸ ok.2
  have small := Nat.lt_trans hj (roundBound _)
  obtain ⟨_,_,hu,check⟩ := testRounds h (Nat.le_of_lt hj)
  rw [ite_eq_right (Nat.not_le_of_lt hj)] at hu
  obtain ⟨_,_,_,_,first,mid,pre,digest⟩ := pivotCall (n := n) ha hu small
  obtain ⟨_,_,hw,path,msg,alt,pos⟩ := chooseBucket ha mid cnt lt bound small digest
  have hp := Nat.lt_of_lt_of_le (positionBound (p := pivot (seedAt m a.seed) j n) lt) bound
  obtain ⟨_,_,_,_,second,post,pair,bytes,left,right⟩ := bucketCall ha hw small hp msg
  obtain ⟨_,_,ht,last⟩ := afterBucket ha post (Nat.lt_trans hp (by decide))
    (right.trans pos) (left.trans alt) bytes
  exact ⟨_,_,_,_,_,_,_,_,_,_,first,second,ht,(((check.join pre).join path).join pair).join last⟩

theorem repeatRounds (ha : admitted e m a) (ok : Accepted m a)
    (h : Round e m a u s 116 (u64At m a.index) 0) (hj : j ≤ rounds a.preset) :
    ∃ v t l, Round e m a v t 116 (indexAt m a j) j ∧ Segment e u s v t l ∧
      History e a (seedAt m a.seed) (u64At m a.count) (u64At m a.index) j l := by
  induction j with
  | zero => exact ⟨u,s,[],h,⟨fun _ _ _ w => w,SystemRegistersAgree.refl _⟩,.start⟩
  | succ j ih =>
    obtain ⟨_,_,_,hu,w,hist⟩ := ih (by omega)
    have lt : indexAt m a j < u64At m a.count := prefixBound _ ok.1 _
    obtain ⟨_,_,_,_,_,_,_,_,_,_,first,second,ht,path⟩ := iter ha ok hu rfl lt (by omega)
    refine ⟨_,_,_,?_,w.join path,.step hist first second⟩
    rw [indexAt,prefixNext]
    exact ht

end Lantern.Proofs.RISCV64.ShuffledIndex
