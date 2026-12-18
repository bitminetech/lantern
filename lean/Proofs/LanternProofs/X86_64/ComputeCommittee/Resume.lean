import LanternProofs.ComputeCommitteeBounds
import LanternProofs.X86_64.ComputeCommittee.Call

namespace Lantern.X86_64.ComputeCommittee

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.ComputeCommittee
open Lantern.Reference.ShuffledIndex (rounds roundBound prefixIndex prefixBound seedAt Seed inside rootExt)
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.X86_64.lantern_sha256_at (shaOffset shaAddress)
open Lantern.Proofs.X86_64.lantern_sha256_short (linkedBytes)
open Lantern.Proofs.X86_64.CryptoCall (fetchWithSha)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}




variable {j : Nat}
structure ChildTrace (e : Env) (a : Args) (m : Memory) (j : Nat) (b t : Cpu) (f : Cpu) (l : Log) : Prop where
  call : Call e a b t
  entry : ShuffledIndex.Entry t.mem.read (child e a)
  adm : ShuffledIndex.admitted (tailEnv a.preset e t) t.mem.read (child e a)
  path : ShuffledIndex.Done (tailEnv a.preset e t) t.mem.read (child e a) t f l
    (ShuffledIndex.expected (tailEnv a.preset e t) (child e a) (seedAt m a.seed) (len m a) (start m a+j))
      (ShuffledIndex.stepBound t.mem.read (child e a))

theorem Loop.runChild (l : Layout m a) (hi : j < width m a) (ha : admitted e m a)
    (p : Loop e m a s i j) (h : Call e a b t)
    (keep : Keep s t)
    (fr : Frame e a t)
    (index : u64At t.mem.read ((buf e)+8) = start m a+j)
    (unchanged : ∀ q : Val, Within (low e+80) 48 q ∨ Within (buf e) 8 q ∨ ¬localArea e q →
      t.mem.read q = s.mem.read q)
    : ∃ f log, Loop e m a f 176 j ∧ f.regs.get .rax = 0#64 ∧
      u64At f.mem.read (buf e+16) = selected m a j ∧ ChildTrace e a m j b t f log := by
  have same (q) (r : Source a q) : t.mem.read q = m q :=
    (fr q (r.sep l.entry) (fun st => (ha.2.1.stackApart q (inStack ha st)).2.1 r.read)).trans (ha.2.1.memory q)
  have fit : Fits (buf e) 24 := lowFit ha (i := 40) (by decide)
  have ent : ShuffledIndex.Entry t.mem.read (child e a) :=
    childEntry l.entry fit (by have := ha.2.1.aligned;unfold buf low;omega)
      (fun q z r => (ha.2.1.stackApart q (inStack ha (inBuffer ha z))).2.1 r.read) same
  have data : CallData m a j (buf e) t.mem.read := by
    refine ⟨?_,index,seedKeep l.entry same⟩
    exact (wordEq (by unfold Fits at *;omega) (fun q hq => unchanged q (.inr (.inl hq)))).trans p.count
  have adm := h.admissible l.entry ha

  obtain ⟨f,log,path⟩ := ShuffledIndex.execute ent adm
  obtain ⟨⟨pc,spr,held,df⟩,fp⟩ := path.returned
  obtain ⟨ok,out⟩ := childValue l hi data path.value
  have sameMem (q : Val) (hq : ¬localArea e q ∨ Within (low e+80) 48 q ∨ Within (buf e) 8 q) :
      f.mem.read q = t.mem.read q := by
    apply path.frame q
    · intro hw
      have z := callWrite hw
      rcases hq with ns|ns|ns
      · exact ns (inBuffer ha z.1)
      · unfold Within buf at *;omega
      · exact z.2 (by unfold Within at *;omega)
    · intro hs
      obtain ⟨hs,hno⟩ := childStack ha h.sp (ShuffledIndex.inStack adm hs)
      exact hq.elim (fun ns => ns hs) (fun hh => hno (by unfold Within buf at *;omega))
  have held' : Keep s f := fun d hd => (held d hd).trans (keep d hd)
  have slot : f.regs.get .rsp = sp e 176 := by
    refine spr.trans ?_
    change t.regs.get .rsp + 8 = _
    rw [h.sp];exact (BitVec.ofNat_add _ 8).symm
  have ready : Ready e a f 176 :=
    ⟨pc.trans h.ret,path.live,slot,fp.trans h.fp,df,fun q nw ns => (sameMem q (.inl ns)).trans (fr q nw ns)⟩
  have trace : ChildTrace e a m j b t f log := by
    refine ⟨h,ent,adm,?_⟩
    rw [← data.index,← data.count,← data.seed]
    exact path
  refine ⟨f,log,⟨ready,p.savedData.keep ha ?_,?_,p.list.keep l hi.le ?_,(held' .rbx (by simp [sysvCalleeSaved])).trans p.input,
      (held' .rbp (by simp [sysvCalleeSaved])).trans p.seed,
      (held' .r14 (by simp [sysvCalleeSaved])).trans p.work,
      (held' .r12 (by simp [sysvCalleeSaved])).trans p.cursor,
      (held' .r13 (by simp [sysvCalleeSaved])).trans p.last,
      (held' .r15 (by simp [sysvCalleeSaved])).trans p.dest⟩,BitVec.eq_of_toNat_eq ok,out,trace⟩
  · intro q r
    exact (sameMem q (.inr (.inl r))).trans (unchanged q (.inl r))
  · exact (wordEq (lowFit ha (i := 40) (n := 8) (by decide))
      (fun q r => sameMem q (.inr (.inr r)))).trans data.count
  · intro q w
    have ns : ¬localArea e q := fun st => (ha.2.1.stackApart q (inStack ha st)).2.2 w
    exact (sameMem q (.inl ns)).trans (unchanged q (.inr (.inr ns)))

end Lantern.X86_64.ComputeCommittee
