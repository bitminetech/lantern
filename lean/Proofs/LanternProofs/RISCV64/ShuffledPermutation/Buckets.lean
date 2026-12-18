import LanternProofs.ShuffledPermutationHeaders
import LanternProofs.RISCV64.ShuffledPermutation.Bucket

noncomputable section
namespace Lantern.Proofs.RISCV64.ShuffledPermutation

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ShuffledPermutation
open Lantern.Reference.ShuffledIndex (rounds roundBound prefixIndex prefixBound seedAt Seed inside rootExt)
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


variable {seed : Seed}

def bucketEvents (e : Env) (l : List Event) :=
  (([quiet e 256] ++ packEvents e ++ setupEvents e 288) ++ l) ++ [quiet e 304,quiet e 308]

inductive BucketLog (e : Env) (a : Args) : Nat → List Event → Prop where
  | nil : BucketLog e a 0 []
  | step {k l xs u s f} : BucketLog e a k xs → HashRun e a 37 (digest a k) u s f l →
      BucketLog e a (k+1) (xs ++ bucketEvents e l)

theorem oneBucket (l : Layout m a n) (ha : admitted e m a) (h : Round e m a u s 256 n j)
    (hj : j < 256) (hk : k < buckets n) (bc : s.reg 26 = addr k)
    (arr : Table a s.mem seed n j 0) (dig : Digests a s.mem (seedAt m a.seed) j k) :
    ∃ v t f log w r, HashRun e a 37 (digest a k) v t f log ∧ Round e m a w r 256 n j ∧
      Segment e u s w r (bucketEvents e log) ∧ r.reg 23 = s.reg 23 ∧ r.reg 26 = addr (k+1) ∧
      Table a r.mem seed n j 0 ∧ Digests a r.mem (seedAt m a.seed) j (k+1) := by
  have small : k < 2^32 := by have := l.limit;unfold buckets at hk;omega
  obtain ⟨ua,c,hc,check,mc,idx,pv⟩ := bucketCheck h l.limit (by omega) bc
  rw [ite_eq_left hk] at hc
  obtain ⟨ub,b,hb,pre,same,orig,first,cnt,last,len⟩ := packBucket l ha hc hj small idx
  have kb := (same 26 (by decide)).trans idx
  obtain ⟨v,t,call,cpu,mem,keep⟩ := setup37 ha hb.toReady first cnt hb.data kb
  have fr : Frame e a m t.mem := mem.symm ▸ hb.frame
  have sd : seedAt t.mem (low e) = seedAt m a.seed := mem.symm ▸ hb.copied
  rw [← mem] at last len
  obtain ⟨f,log,hash⟩ := call.run ha (digestDest ha l hk) fr len (by decide)
  obtain ⟨ret,regs,path,out,work⟩ := hash.resume l ha hb keep mem
  have val := bucketValue (p := digest a k) (f := f.cpu.mem) (j := (f.cpu.reg 10).toNat) sd hj last len hash.result.result
  obtain ⟨w,r,hr,inc,ix,pivot,mm⟩ := increment ret ((regs _ (by decide)).trans kb)
  have prior (q) (hw : Writable a q) : b.mem q = s.mem q := by rw [orig.keep ha q hw,mc]
  refine ⟨_,_,_,_,_,_,hash,hr,(((check.join pre).join cpu).join path).join inc,
    by rw [pivot,regs _ (by decide),same _ (by decide),pv],ix,?_,?_⟩
  · rw [mm];exact arr.keep l (fun q hq => (out q hq).trans (prior q (.inr hq)))
  · rw [mm];exact dig.step l hk val (fun q hq nw => (work q hq nw).trans (prior q (.inl hq)))

theorem bucketsLoop (l : Layout m a n) (ha : admitted e m a) (h : Round e m a u s 256 n j)
    (hj : j < 256) (le : k ≤ buckets n) (bc : s.reg 26 = addr 0)
    (arr : Table a s.mem seed n j 0) :
    ∃ v t log, BucketLog e a k log ∧ Round e m a v t 256 n j ∧ Segment e u s v t log ∧
      t.reg 23 = s.reg 23 ∧ t.reg 26 = addr k ∧ Table a t.mem seed n j 0 ∧
      Digests a t.mem (seedAt m a.seed) j k := by
  induction k with
  | zero => exact ⟨u,s,[],.nil,h,⟨fun _ _ _ z => z,SystemRegistersAgree.refl _⟩,rfl,bc,arr,by intro i hi;omega⟩
  | succ k ih =>
    obtain ⟨v,t,log,hist,ht,path,reg,idx,data,digs⟩ := ih (by omega)
    obtain ⟨_,_,_,_,_,_,hr,fin,p,k1,k2,out,d⟩ := oneBucket l ha ht hj (by omega) idx data digs
    exact ⟨_,_,_,.step hist hr,fin,path.join p,k1.trans reg,k2,out,d⟩

end Lantern.Proofs.RISCV64.ShuffledPermutation
