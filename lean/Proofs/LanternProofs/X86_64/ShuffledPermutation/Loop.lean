import LanternProofs.ShuffledPermutationHeaders
import LanternProofs.X86_64.ShuffledPermutation.Swap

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


theorem beginSwap (ha : admitted e m a) (h : Round e m a s 309 n j) :
    ∃ t, Round e m a t 312 n j ∧ Segment e s t [entry e 309 i309] [] ∧
      t.regs.get .r8 = addr 0 ∧ t.regs.get .r15 = s.regs.get .r15 ∧ t.mem = s.mem := by
  let s309 := s
  have h309 : Ready e a s309 309 := h.toReady
  generalize st309 : X86.step i309 s309 = s312
  obtain ⟨pc309,l309,fp309,df309,m309,x309,r309⟩ := exec309 h309.live st309.symm
  have p309 := single ha h309 i309 rfl (by decide) (by decide) st309.symm (xs := []) (rfl)
  have h312 : Ready e a s312 312 := h309.move pc309 l309 fp309 df309 m309 .r8 r309 ((r309 _ (by decide)).trans h309.slot)
  have mm : s312.mem = s.mem := by rw [m309]
  have keep := h.carry h312 mm (by
    intro g hg;rcases hg with rfl|rfl|rfl|rfl <;> rw [r309 _ (by decide)])

  exact ⟨_,keep,p309,x309,r309 _ (by decide),mm⟩

def nextLog (e : Env) := [entry e 383 i383,entry e 386 i386]
theorem advance (ha : admitted e m a) (h : Round e m a s 383 n j) :
    ∃ t, Round e m a t 178 n (j+1) ∧ Segment e s t (nextLog e) [] ∧ t.mem = s.mem := by
  let s383 := s
  have h383 : Ready e a s383 383 := h.toReady
  generalize st383 : X86.step i383 s383 = s386
  obtain ⟨pc383,l383,fp383,df383,m383,x383,r383⟩ := exec383 h383.live st383.symm
  have p383 := single ha h383 i383 rfl (by decide) (by decide) st383.symm (xs := []) (rfl)
  have h386 : Ready e a s386 386 := h383.move pc383 l383 fp383 df383 m383 .r14 r383 ((r383 _ (by decide)).trans h383.slot)
  have pc : s386.rip + addr 5 + (-213) = origin e + addr 178 := by
    rw [h386.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have can : canonical (s386.rip + addr 5 + (-213)) = true := by
    rw [pc];exact bytesLoaded_canonical_at (initial ha).1 178 (by rw [bodySize];decide)
  let t := {s386 with rip := origin e + addr 178}
  have eq : t = step i386 s386 := by rw [i386,step_jmp_rel _ h386.live can,pc]
  have p386 := single ha h386 i386 rfl (by decide) (by decide) eq (xs := []) rfl

  have ht : Ready e a t 178 := ⟨rfl,h386.live,h386.slot,h386.fp,h386.df,h386.frame⟩
  have mm : t.mem = s.mem := m383
  have reg (g) (ne : g ≠ GPR.r14) : t.regs.get g = s.regs.get g := r383 g ne
  refine ⟨_,⟨ht,⟨mm.symm ▸ h.saved,mm.symm ▸ h.heads,mm.symm ▸ h.bc,
    (reg _ (by decide)).trans h.count,(reg _ (by decide)).trans h.out,(reg _ (by decide)).trans h.data,
    ?_,mm.symm ▸ h.seed⟩⟩,p383.join p386,mm⟩
  change s386.regs.get .r14 = _
  rw [x383,h.number];exact (BitVec.ofNat_add j 1).symm

def pass (e : Env) (a : Args) (v : Seed) (n j : Nat) :=
  ((((((localTrace (testLog e a) []).cat (pivotTrace e)).cat (bucketHistory e a (buckets n))).cat
    (checkTrace e)).cat (localTrace [entry e 309 i309] [])).cat (swapTrace e a v n j n)).cat
    (localTrace (nextLog e) [])

def iterationBound (n : Nat) := 300 + Crypto.X86_64.callSteps 33 + bucketBound*buckets n + 40*n

theorem iter (l : Layout m a n) (ha : admitted e m a) (pos : 0 < n) (h : Round e m a s 178 n j)
    (hj : j < rounds a.preset) (arr : Table a s.mem.read (seedAt m a.seed) n j 0) :
    ∃ t log, Round e m a t 178 n (j+1) ∧ Flow e a s t log (pass e a (seedAt m a.seed) n j) (iterationBound n) ∧
      Table a t.mem.read (seedAt m a.seed) n (j+1) 0 := by
  have small := Nat.lt_trans hj (roundBound _)
  obtain ⟨_,h1,m1,p1⟩ := testRounds ha h (Nat.le_of_lt hj)
  rw [ite_eq_left hj] at h1
  obtain ⟨_,_,p2,h2,pv,c2,d2⟩ := startRound l ha h1 small pos (by rw [m1];exact arr)
  obtain ⟨_,_,p3,h3,v3,c3,d3,g3⟩ := bucketsLoop l ha h2 small (Nat.le_refl _) c2 d2
  obtain ⟨_,h4,p4,m4,_,v4⟩ := bucketCheck ha h3 l.limit (Nat.le_refl _) c3
  rw [ite_eq_right (Nat.lt_irrefl _)] at h4
  obtain ⟨_,h5,p5,x5,v5,m5⟩ := beginSwap ha h4
  obtain ⟨_,_,h6,p6,_,_,d6,_⟩ := swapLoop l ha h5 pos (Nat.le_refl _) x5 (v5.trans (v4.trans (v3.trans pv)))
    (by rw [m5,m4];exact d3) (by rw [m5,m4];exact g3)
  rw [ite_eq_right (Nat.lt_irrefl _)] at h6
  obtain ⟨_,ht,p7,m7⟩ := advance ha h6
  have flow := ((((((p1.empty a 2 le_rfl).join p2).join p3).join (checkFlow ha p4)).join
    (p5.empty a 1 le_rfl)).join p6).join (p7.empty a 2 le_rfl)
  exact ⟨_,_,ht,flow.relax (by unfold iterationBound;omega),by rw [m7];exact d6.done⟩

def history (e : Env) (a : Args) (v : Seed) (n : Nat) : Nat → Trace
  | 0 => localTrace [] []
  | j+1 => (history e a v n j).cat (pass e a v n j)

theorem repeatRounds (l : Layout m a n) (ha : admitted e m a) (pos : 0 < n)
    (h : Round e m a s 178 n 0) (arr : Table a s.mem.read (seedAt m a.seed) n 0 0)
    (le : j ≤ rounds a.preset) :
    ∃ t log, Round e m a t 178 n j ∧ Flow e a s t log (history e a (seedAt m a.seed) n j) (iterationBound n*j) ∧
      Table a t.mem.read (seedAt m a.seed) n j 0 := by
  induction j with
  | zero =>
    have empty : Segment e s s [] [] := ⟨.nil _,by simp,rfl,by simp [obs,observe]⟩
    exact ⟨_,_,h,empty.empty a 0 le_rfl,arr⟩
  | succ j ih =>
    obtain ⟨_,_,h',p,arr'⟩ := ih (by omega)
    obtain ⟨_,_,ht,q,data⟩ := iter l ha pos h' (by omega) arr'
    rw [Nat.mul_succ]
    exact ⟨_,_,ht,p.join q,data⟩

end Lantern.X86_64.ShuffledPermutation
