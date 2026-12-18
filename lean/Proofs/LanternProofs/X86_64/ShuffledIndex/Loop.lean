import LanternProofs.X86_64.ShuffledIndex.Flow

namespace Lantern.X86_64.ShuffledIndex

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.ShuffledIndex
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.X86_64.lantern_sha256_at (shaOffset shaAddress)
open Lantern.Proofs.X86_64.lantern_sha256_short (linkedBytes)
open Lantern.Proofs.X86_64.CryptoCall (fetchWithSha)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open EthLib.Consensus.Shuffle
variable {x j : Nat}
attribute [local irreducible] Crypto.X86_64.callSteps

def iterationBound := 300 + Crypto.X86_64.callSteps 33 + Crypto.X86_64.callSteps 37
def pass (e : Env) (a : Args) (p : Nat) : Trace :=
  localTrace (testLog e a) []
    |>.cat (localTrace (moves33 e) (movesAcc e))
    |>.cat (hashTrace e 33)
    |>.cat (localTrace (divLog e) (divAcc e))
    |>.cat (localTrace (flipLog e) [])
    |>.cat (localTrace (packLog e) [])
    |>.cat (localTrace (moves37 e) (movesAcc e))
    |>.cat (hashTrace e 37)
    |>.cat (localTrace (byteLog e) (byteAcc e p))
    |>.cat (localTrace (nextLog e) [])

theorem Flow.relax {l : Log} {v : Trace} (h : Flow e a s t l v k) (le : k ≤ n) :
    Flow e a s t l v n :=
  ⟨{h.toPath with size := h.size.trans le},h.close⟩

theorem iter (ha : admitted e m a) (ok : Accepted m a) (h : Round e m a s 84 x j)
    (cnt : u64At m a.count = n) (lt : x < n) (hj : j < rounds a.preset) :
    ∃ t l, Round e m a t 84 (indexRound (seedAt m a.seed) n j x) (j+1) ∧
      Flow e a s t l (pass e a (position x n (pivot (seedAt m a.seed) j n))) iterationBound := by
  have bound : n ≤ 2^40 := cnt ▸ ok.2
  have small := Nat.lt_trans hj (roundBound _)
  obtain ⟨u,hu,check⟩ := testRounds ha h (Nat.le_of_lt hj)
  rw [ite_eq_left hj] at hu
  obtain ⟨s1,h1,pre,_⟩ := prepare33 ha hu hu.number (by omega)
  obtain ⟨t1,b1,l,first,mid,_,seed1,last1⟩ := hashStep ha h1
  let pv := pivot (seedAt m a.seed) j n
  have pvlt : pv < n := Nat.mod_lt _ (by omega)
  have candidateLt := candidateBound (p := pv) lt
  have hp := Nat.lt_of_lt_of_le (positionBound (p := pv) lt) bound
  have digest : u64At b1.mem.read (buf e+40) % n = pv :=
    pivotValue (f := b1.mem.read) (j := (b1.regs.get .rax).toNat) seed1 small last1 first.size first.result.result
  obtain ⟨d,hd,q1,rem⟩ := divide ha mid cnt lt digest
  obtain ⟨f,hf,q2,y⟩ := flip ha hd cnt lt bound pvlt rem
  obtain ⟨w,hw,q3,alt,pos,msg⟩ := packInput ha hf (lt.trans_le bound) (candidateLt.trans_le bound) small y
  obtain ⟨s2,h2,pair,k1⟩ := prepare37 ha hw msg (packFits small hp)
  obtain ⟨t2,b2,r,second,post,k2,seed2,last2⟩ := hashStep ha h2
  have bytes := bucketValue (f := b2.mem.read) (j := (b2.regs.get .rax).toNat)
    seed2 small last2 second.size second.result.result
  have kept := k1.trans k2
  obtain ⟨v,hv,bytesPath,value,bit,held⟩ := load ha post (Nat.lt_trans hp (by decide))
    ((kept .r15 (by simp [sysvCalleeSaved])).trans pos) bytes
  obtain ⟨t,ht,last⟩ := update ha hv value bit (held.trans ((kept .r13 (by simp [sysvCalleeSaved])).trans alt))
  have divSafe : ∀ z ∈ divAcc e, Safe e a z := by
    intro z hz;obtain rfl := List.mem_singleton.mp hz;exact sk ha false 80 (by decide)
  have trail := check.empty a 2 (by exact le_rfl)
    |>.join (pre.flow a (movesSafe ha) 5 (by exact le_rfl))
    |>.join (first.flow ha)
    |>.join (q1.flow a divSafe 3 (by exact le_rfl))
    |>.join (q2.empty a 6 (by exact le_rfl))
    |>.join (q3.empty a 6 (by exact le_rfl))
    |>.join (pair.flow a (movesSafe ha) 5 (by exact le_rfl))
    |>.join (second.flow ha)
    |>.join (bytesPath.flow a (byteSafe ha _) 6 (by exact le_rfl))
    |>.join (last.empty a 5 (by exact le_rfl))
  refine ⟨_,_,ht,trail.relax ?_⟩
  unfold iterationBound;omega

def indexAt (m : Memory) (a : Args) (j : Nat) :=
  prefixIndex (seedAt m a.seed) (u64At m a.count) (u64At m a.index) j

def history (e : Env) (a : Args) (v : Seed) (n x : Nat) : Nat → Trace
  | 0 => ⟨[],[],[]⟩
  | j+1 => (history e a v n x j).cat (pass e a (position (prefixIndex v n x j) n (pivot v j n)))

theorem repeatRounds (ha : admitted e m a) (ok : Accepted m a)
    (h : Round e m a s 84 (start m a) 0) (hj : j ≤ rounds a.preset) :
    ∃ t l, Round e m a t 84 (indexAt m a j) j ∧
      Flow e a s t l (history e a (seedAt m a.seed) (total m a) (start m a) j) (iterationBound*j) := by
  induction j with
  | zero =>
    have empty : Segment e s s [] [] := ⟨.nil _,by simp,rfl,by simp [obs,observe]⟩
    exact ⟨s,[],h,empty.empty a 0 (by decide)⟩
  | succ j ih =>
    obtain ⟨u,l,hu,w⟩ := ih (by omega)
    have lt : indexAt m a j < u64At m a.count := prefixBound _ ok.1 _
    obtain ⟨t,_,ht,path⟩ := iter ha ok hu rfl lt (by omega)
    rw [Nat.mul_succ]
    refine ⟨t,_,?_,w.join path⟩
    rw [indexAt,prefixNext]
    exact ht

end Lantern.X86_64.ShuffledIndex
