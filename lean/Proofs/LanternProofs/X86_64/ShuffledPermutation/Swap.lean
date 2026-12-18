import LanternProofs.ShuffledPermutationHeaders
import LanternProofs.X86_64.ShuffledPermutation.Write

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
open Lantern.Reference.ShuffledIndex (candidate candidateValue candidateBound position positionBound bitLocation indexValue)
variable {x j : Nat}


variable {v : Seed}
def stepLog (e : Env) := flipLog e ++ byteLog e ++ writeLog e
def stepAcc (a : Args) (v : Seed) (n j k : Nat) := [rd (slot a k) 8] ++
  byteAcc a (position (prefixIndex v n k j) n (pivot v j n)) ++ [wr (slot a k) 8]

theorem applySwap (l : Layout m a n) (ha : admitted e m a) (h : Round e m a s 312 n j)
    (hk : k < n) (ix : s.regs.get .r8 = addr k) (pv : s.regs.get .r15 = addr (pivot v j n))
    (arr : Table a s.mem.read v n j k) (dg : Digests a s.mem.read v j (buckets n)) :
    ∃ t, Round e m a t (if k+1 < n then 312 else 383) n j ∧
      Segment e s t (stepLog e) (stepAcc a v n j k) ∧ t.regs.get .r8 = addr (k+1) ∧
      t.regs.get .r15 = addr (pivot v j n) ∧ Table a t.mem.read v n j (k+1) ∧
      Digests a t.mem.read v j (buckets n) := by
  let x := prefixIndex v n k j
  let p := pivot v j n
  have pl : p < n := Nat.mod_lt _ (by omega)
  have lt := prefixBound v hk j
  have cl := candidateBound (p := p) lt
  obtain ⟨u,hu,p1,f1,x1,i1,v1,m1⟩ := flip l ha h hk ix pv lt pl (arr.get hk)
  obtain ⟨w,hw,p2,m2,i2,v2,x2⟩ := lookupByte l ha hu lt cl x1 f1
  have value : w.regs.get .rsi = addr (indexRound v n j x) := by
    have hp := positionBound (p := p) lt
    unfold position at hp
    rw [x2,m1,dg.get hp,matchBit];rfl
  have bound : indexRound v n j (prefixIndex v n k j) < n := by
    rw [← ShuffledIndex.prefixNext];exact prefixBound v hk _
  obtain ⟨t,ht,p3,i3,v3,wr⟩ := commitValue l ha hw hk (i2.trans i1) bound value
  rw [m2,m1] at wr
  refine ⟨_,ht,(p1.join p2).join p3,i3,v3.trans (v2.trans v1),arr.step l wr,dg.keep l (Nat.le_refl _) ?_⟩
  intro q hw
  exact wr.frame q (fun ho => Lantern.Reference.ShuffledPermutation.disjoint l.entry hw (l.slotRange hk ho))

theorem stepSafe (l : Layout m a n) (hk : k < n) :
    ∀ d ∈ stepAcc a v n j k, Safe e a d := by
  intro d hd q hq _
  simp only [stepAcc,byteAcc,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl|rfl
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hq
    exact Or.inr (Or.inr (l.slotRange hk (within_of_add (l.slotFit hk) (List.mem_range.mp hi))))
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hq
    have z : i = 0 := by have : i < 1 := List.mem_range.mp hi;omega
    subst i
    have hp := positionBound (p := pivot v j n) (prefixBound v hk j)
    exact Or.inr (Or.inl (by simpa using (byteRange l hp).2))
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hq
    exact Or.inr (l.slotRange hk (within_of_add (l.slotFit hk) (List.mem_range.mp hi)))

def swapTrace (e : Env) (a : Args) (v : Seed) (n j : Nat) : Nat → Trace
  | 0 => localTrace [] []
  | k+1 => (swapTrace e a v n j k).cat (localTrace (stepLog e) (stepAcc a v n j k))

theorem swapLoop (l : Layout m a n) (ha : admitted e m a) (h : Round e m a s 312 n j)
    (pos : 0 < n) (le : k ≤ n) (ix : s.regs.get .r8 = addr 0) (pv : s.regs.get .r15 = addr (pivot v j n))
    (arr : Table a s.mem.read v n j 0) (dg : Digests a s.mem.read v j (buckets n)) :
    ∃ t log, Round e m a t (if k < n then 312 else 383) n j ∧
      Flow e a s t log (swapTrace e a v n j k) (40*k) ∧
      t.regs.get .r8 = addr k ∧ t.regs.get .r15 = addr (pivot v j n) ∧
      Table a t.mem.read v n j k ∧ Digests a t.mem.read v j (buckets n) := by
  induction k with
  | zero =>
    rw [ite_eq_left pos]
    have empty : Segment e s s [] [] := ⟨.nil _,by simp,rfl,by simp [obs,observe]⟩
    exact ⟨_,_,h,empty.empty a 0 le_rfl,ix,pv,arr,dg⟩
  | succ k ih =>
    have hk : k < n := by omega
    obtain ⟨u,log,hu,path,idx,reg,data,digs⟩ := ih (by omega)
    rw [ite_eq_left hk] at hu
    obtain ⟨t,ht,p,i1,k1,out,d⟩ := applySwap l ha hu hk idx reg data digs
    rw [Nat.mul_succ]
    exact ⟨_,_,ht,path.join (p.flow a (stepSafe l hk) 40 (by change 21 ≤ 40;decide)),i1,k1,out,d⟩

end Lantern.X86_64.ShuffledPermutation
