import LanternProofs.ShuffledPermutationHeaders
import LanternProofs.X86_64.ShuffledPermutation.Admissible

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




variable {x j v : Nat}
theorem hashStep (l : Layout m a x) (ha : admitted e m a) (dest : Destination e a p)
    (prep : Staged e m a s x j n v p) :
    ∃ t b l, HashRun e a s t b n p l ∧ Round e m a b (back n) x j ∧
      Keep s b ∧ seedAt t.mem.read (buf e) = seedAt m a.seed ∧
      u64At t.mem.read (buf e+32) = v ∧
      u64At b.mem.read (low e+16) = u64At s.mem.read (low e+16) ∧
      (∀ q, Within a.out a.outBytes q → b.mem.read q = s.mem.read q) ∧
      ∀ q, Within a.work a.workBytes q → ¬Within p 32 q → b.mem.read q = s.mem.read q := by
  obtain ⟨t,h⟩ := callStep ha prep
  have fit := lowFit ha (i := 40) (n := 80) (by decide)
  change Fits (buf e) 80 at fit
  have len : u64At t.mem.read (buf e+72) = n :=
    (wordEq (by unfold Fits at *;omega) (fun q hq => h.mem q (by unfold Within buf at *;omega))).trans prep.size
  have small : n ≤ 40 := by rcases prep.valid with rfl|rfl <;> decide
  have entry := hashEntry fit (by have := ha.2.1.aligned;unfold buf low;omega) len small dest.fit dest.align dest.sep
  obtain ⟨log,b,w,c,g,⟨pc,sp',held,df⟩,live,fp,pcs,acc,_,_,names,_,steps⟩ :=
    Lantern.Proofs.X86_64.lantern_sha256_short.runPreserved (shaAddress e)
      (tailEnv e t) t.mem.read (hashArgs (buf e) p) entry ha.1.tail (h.admissible ha dest len small) rfl
  have size : (hashArgs (buf e) p).byteCount t.mem.read = n := len
  simp only [size,tailEnv,h.sp] at pcs acc steps
  have other (q) (ns : ¬localArea e q) (nw : ¬Within p 32 q) : b.mem.read q = s.mem.read q :=
    (g.unchanged q nw (fun no => no.elim) (fun hs => ns (childStack ha h.sp hs).1)).trans
      (h.mem q (fun z => ns (localByte ha (i := 0) (n := 8) (by decide) z)))
  have same : Frame e a b := by
    intro q nw ns
    exact (other q ns (fun hw => (dest.kind q hw).elim (fun z => ns (inDigest ha z))
      (fun z => nw (.inl z.1)))).trans (prep.frame q nw ns)
  have out (q) (ho : Within a.out a.outBytes q) : b.mem.read q = s.mem.read q := by
    have ns : ¬localArea e q := fun hs => (ha.2.1.stackApart q (inStack ha hs)).2.2 (.inr ho)
    exact other q ns (fun hw => (dest.kind q hw).elim (fun v => ns (inDigest ha v))
      (fun v => Lantern.Reference.ShuffledPermutation.disjoint l.entry v.1 ho))
  have work (q) (hw : Within a.work a.workBytes q) := other q
    (fun hs => (ha.2.1.stackApart q (inStack ha hs)).2.2 (.inl hw))
  have heads : Headers a b.mem.read x := by
    apply prep.heads.keep l
    have wf := l.entry.workHeader
    have ofit := l.enough.2
    intro q hq
    rcases hq with hw|ho
    · have ww : Within a.work a.workBytes q := by unfold Within at *;omega
      apply work q ww
      intro z
      rcases dest.kind q z with v|v
      · exact (ha.2.1.stackApart q (inStack ha (inDigest ha v))).2.2 (.inl ww)
      exact v.2 hw
    · exact out q (by unfold Within at *;omega)
  have stable (q) (loc : Within (low e+128) 48 q ∨ Within (buf e) 32 q ∨ Within (low e+8) 16 q) :
      b.mem.read q = s.mem.read q := by
    refine Eq.trans (g.unchanged q ?_ (fun no => no.elim) ?_) (h.mem q ?_)
    · intro hw
      rcases dest.kind q hw with z|z
      · unfold Within buf at *;omega
      exact (ha.2.1.stackApart q (inStack ha (localByte ha (i := 0) (n := 176) (by decide)
        (by unfold Within buf at *;omega)))).2.2 (.inl z.1)
    · intro hs
      apply (childStack ha h.sp hs).2
      unfold Within buf at *;omega
    · unfold Within buf at *;omega
  have slot : b.regs.get .rsp = sp e (back n) := by
    refine sp'.trans ?_
    change t.regs.get .rsp + 8 = _
    rw [h.sp]
    rcases prep.valid with rfl|rfl <;> exact (BitVec.ofNat_add _ 8).symm
  have keep : Keep s b := fun g hg => (held g hg).trans (h.regs g hg)
  have ready : Ready e a b (back n) :=
    ⟨pc.trans h.ret,live,slot,fp.trans h.fp,df,same⟩
  have fits : Fits (buf e) 32 := by unfold Fits at *;omega
  refine ⟨t,b,log,⟨h,len,small,entry,w,c,g,pcs,acc,names,steps⟩,
    ⟨ready,⟨prep.saved.keep ha (fun q hq => stable q (.inl hq)),heads,
      (wordEq (lowFit ha (by decide)) (fun q hq => stable q (.inr (.inr (by unfold Within at *;omega))))).trans prep.bc,
      (keep .rbx (by simp [sysvCalleeSaved])).trans prep.count,(keep .r13 (by simp [sysvCalleeSaved])).trans prep.out,
      (keep .r12 (by simp [sysvCalleeSaved])).trans prep.data,(keep .r14 (by simp [sysvCalleeSaved])).trans prep.number,
      (preserveSeed fits (fun q hq => stable q (.inr (.inl hq)))).trans prep.seed⟩⟩,keep,?_,?_,wordEq (lowFit ha (by decide)) (fun q hq => stable q (.inr (.inr (by unfold Within at *;omega)))),out,work⟩
  · exact (preserveSeed fits (fun q hq => h.mem q (by unfold Within buf at *;omega))).trans prep.seed
  · exact (wordEq (by unfold Fits at *;omega) (fun q hq => h.mem q (by unfold Within buf at *;omega))).trans prep.suffix


end Lantern.X86_64.ShuffledPermutation
