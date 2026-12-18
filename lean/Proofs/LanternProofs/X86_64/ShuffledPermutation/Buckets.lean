import LanternProofs.ShuffledPermutationHeaders
import LanternProofs.X86_64.ShuffledPermutation.Increment

namespace Lantern.X86_64.ShuffledPermutation

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.ShuffledPermutation
open Lantern.Reference.ShuffledIndex (rounds roundBound prefixIndex prefixBound seedAt Seed inside rootExt)
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.X86_64.lantern_sha256_at (shaOffset shaAddress)
open Lantern.Proofs.X86_64.lantern_sha256_short (linkedBytes)
open Lantern.Proofs.X86_64.CryptoCall (fetchWithSha)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}




open EthLib.Consensus.Shuffle
variable {j : Nat} {v : Seed}

def pivotTrace (e : Env) :=
  ((localTrace (moves33 e) (movesAcc e)).cat (hashTrace e 33 (buf e+40))).cat
    ((localTrace (divLog e) (divAcc e)).cat (localTrace (resetLog e) [wr (low e+16) 8]))

theorem startRound (l : Layout m a n) (ha : admitted e m a) (h : Round e m a s 188 n j)
    (hj : j < 256) (pos : 0 < n) (arr : Table a s.mem.read (seedAt m a.seed) n j 0) :
    ∃ t log, Flow e a s t log (pivotTrace e) (80+Crypto.X86_64.callSteps 33) ∧
      Round e m a t 244 n j ∧ t.regs.get .r15 = addr (pivot (seedAt m a.seed) j n) ∧
      u64At t.mem.read (low e+16) = 0 ∧ Table a t.mem.read (seedAt m a.seed) n j 0 := by
  obtain ⟨u,prep,stage,_,same,_⟩ := prepare33 l ha h h.number (by omega)
  obtain ⟨t,b,log,run,hb,_,seed,last,_,out,_⟩ := hashStep l ha (pivotDest ha) prep
  have dg : u64At b.mem.read (buf e+40) % n = pivot (seedAt m a.seed) j n :=
    ShuffledIndex.pivotValue seed hj last run.size run.result.result
  obtain ⟨r,hr,div,mem,pv⟩ := divide ha hb (by have := l.limit;omega) pos dg
  obtain ⟨z,hz,init,idx,bc,keep⟩ := reset l ha hr
  have a1 := stage.flow a (movesSafe ha) 5 le_rfl
  have a2 := run.flow ha (pivotDest ha)
  have a3 := div.flow a (by
    intro x hx;rcases List.mem_singleton.mp hx with rfl;exact sk ha false 80 (by decide)) 3 le_rfl
  have a4 := init.flow a (by
    intro x hx;rcases List.mem_singleton.mp hx with rfl;exact sk ha true 16 (by decide)) 2 le_rfl
  refine ⟨_,_,((a1.join a2).join (a3.join a4)).relax (by omega),hz,idx.trans pv,bc,arr.keep l ?_⟩
  intro q hq
  rw [keep q (.inr hq),mem,out q hq,same q (.inr hq)]

def checkTrace (e : Env) := localTrace (checkLog e) (checkAcc e)
theorem checkFlow (ha : admitted e m a) (h : Segment e s t (checkLog e) (checkAcc e)) :
    Flow e a s t (checkLog e) (checkTrace e) 3 := by
  apply h.flow a _ _ le_rfl
  intro x hx
  simp only [checkAcc,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl
  · exact sk ha false 16 (by decide)
  · exact sk ha false 8 (by decide)

def bucketTrace (e : Env) (a : Args) (k : Nat) :=
  ((((checkTrace e).cat (localTrace (packLog e) [])).cat (localTrace (moves37 e) (movesAcc e))).cat
    (hashTrace e 37 (digest a k))).cat (localTrace (incLog e) (incAcc e))

def bucketBound := 140 + Crypto.X86_64.callSteps 37
theorem oneBucket (l : Layout m a n) (ha : admitted e m a) (h : Round e m a s 244 n j)
    (hj : j < 256) (hk : k < buckets n) (bc : u64At s.mem.read (low e+16) = k)
    (arr : Table a s.mem.read v n j 0) (dig : Digests a s.mem.read (seedAt m a.seed) j k) :
    ∃ t log, Flow e a s t log (bucketTrace e a k) bucketBound ∧ Round e m a t 244 n j ∧
      t.regs.get .r15 = s.regs.get .r15 ∧ u64At t.mem.read (low e+16) = k+1 ∧
      Table a t.mem.read v n j 0 ∧ Digests a t.mem.read (seedAt m a.seed) j (k+1) := by
  have small : k < 2^32 := by have := l.limit;unfold buckets at hk;omega
  obtain ⟨c,hc,check,mc,idx,pv⟩ := bucketCheck ha h l.limit (by omega) bc
  rw [ite_eq_left hk] at hc
  obtain ⟨r,hr,pack,mr,val,ix,p1⟩ := packBucket ha hc hj small idx
  obtain ⟨u,prep,stage,kept,same,ctr⟩ := prepare37 l ha hr val (by omega) ix
  have dst := digestDest ha l hk
  obtain ⟨t,b,log,run,hb,regs,sd,last,cnt,out,work⟩ := hashStep l ha dst prep
  have bytes := bucketValue sd hj last run.size run.result.result
  obtain ⟨z,hz,inc,p2,bc',keep⟩ := increment l ha hb small (by rw [cnt,ctr,mr,mc,bc])
  have a1 := checkFlow ha check
  have a2 := pack.empty a 3 le_rfl
  have a3 := stage.flow a (movesSafe ha) 6 le_rfl
  have a4 := run.flow ha dst
  have a5 := inc.flow a (by
    intro x hx
    simp only [incAcc,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl
    · exact sk ha false 16 (by decide)
    · exact sk ha true 16 (by decide)) 2 le_rfl
  have saved : GPR.r15 ∈ sysvCalleeSaved := by simp [sysvCalleeSaved]
  refine ⟨_,_,((((a1.join a2).join a3).join a4).join a5).relax (by unfold bucketBound;omega),hz,
    by rw [p2,regs _ saved,kept _ saved,p1,pv],bc',arr.keep l ?_,dig.step l hk ?_ ?_⟩
  · intro q hq;rw [keep q (.inr hq),out q hq,same q (.inr hq),mr,mc]
  · exact (preserveSeed (l.digestFit hk) (fun q hq => keep q (.inl (l.digestRange hk hq)))).trans bytes
  · intro q hq nw;rw [keep q (.inl hq),work q hq nw,same q (.inl hq),mr,mc]

def bucketHistory (e : Env) (a : Args) : Nat → Trace
  | 0 => localTrace [] []
  | k+1 => (bucketHistory e a k).cat (bucketTrace e a k)

theorem bucketsLoop (l : Layout m a n) (ha : admitted e m a) (h : Round e m a s 244 n j)
    (hj : j < 256) (le : k ≤ buckets n) (bc : u64At s.mem.read (low e+16) = 0)
    (arr : Table a s.mem.read v n j 0) :
    ∃ t log, Flow e a s t log (bucketHistory e a k) (bucketBound*k) ∧ Round e m a t 244 n j ∧
      t.regs.get .r15 = s.regs.get .r15 ∧ u64At t.mem.read (low e+16) = k ∧
      Table a t.mem.read v n j 0 ∧ Digests a t.mem.read (seedAt m a.seed) j k := by
  induction k with
  | zero =>
    have empty : Segment e s s [] [] := ⟨.nil _,by simp,rfl,by simp [obs,observe]⟩
    exact ⟨_,_,empty.empty a 0 le_rfl,h,rfl,bc,arr,by intro i hi;omega⟩
  | succ k ih =>
    obtain ⟨u,log,path,hu,reg,idx,data,digs⟩ := ih (by omega)
    obtain ⟨t,xs,p,ht,k1,k2,out,d⟩ := oneBucket l ha hu hj (by omega) idx data digs
    rw [Nat.mul_succ]
    exact ⟨_,_,path.join p,ht,k1.trans reg,k2,out,d⟩

end Lantern.X86_64.ShuffledPermutation
