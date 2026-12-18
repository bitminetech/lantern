import LanternProofs.X86_64.MerkleRoot.Admissible

namespace Lantern.X86_64.MerkleRoot

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.MerkleRoot
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.X86_64.lantern_sha256_at (shaOffset shaAddress callDisp linkedBytes)
open Lantern.Proofs.X86_64.CryptoCall (fetchWithSha)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}

private theorem nestedLive {e : Env}
    (h : Image e)
    {s f : Cpu} {tr : List (Val × Instr)} {d : Nat}
    (hrun : Run (tailFetch e) s tr f)
    (hcl : closes d tr = true)
    (hret : f.rip = link e) : f.ms = none := by
  induction hrun generalizing d with
  | nil _ => simp [closes] at hcl
  | @step s i rest out live fetched hrest ih =>
    by_cases hr : isReturn i = true
    · cases d with
      | zero =>
        simp only [closes, hr, ↓reduceIte, List.isEmpty_iff] at hcl
        subst hcl
        cases hrest
        have hi : i.op = .ret := by
          unfold isReturn at hr
          cases hop : i.op <;> simp [hop] at hr
          rfl
        have hstop : s.stopped = false := by simp [Cpu.stopped, live]
        by_cases hcan : canonical (s.readMem Size.q (s.regs.get GPR.rsp)) = true
        · simp [X86.step, hstop, hi, Op.lockIllegal, hcan, Cpu.setReg, live]
        · exfalso
          have hrip_stay : (X86.step i s).rip = s.rip := by
            simp [X86.step, hstop, hi, Op.lockIllegal, hcan, Cpu.halt, live]
          rw [hrip_stay] at hret
          rw [absent (i := 221) h hret (by decide)] at fetched
          cases fetched
      | succ d' =>
        simp only [closes, hr, ↓reduceIte] at hcl
        exact ih hcl hret
    · have hrf : isReturn i = false := Bool.eq_false_iff.mpr hr
      by_cases hc : isCall i = true
      · simp only [closes, hrf, Bool.false_eq_true, ↓reduceIte, hc] at hcl
        exact ih hcl hret
      · have hcf : isCall i = false := Bool.eq_false_iff.mpr hc
        simp only [closes, hrf, Bool.false_eq_true, ↓reduceIte, hcf] at hcl
        exact ih hcl hret


variable {idx cur : Nat} {v : Reference.MerkleRoot.Root}

structure Resume (e : Env) (m : Memory) (a : Args) (s : Cpu)
    (p idx n : Nat) (v : Reference.MerkleRoot.Root) : Prop where
  ready : Ready e a s 221
  saved : Saved e s.mem.read
  original : Original e m s.mem.read
  branch : s.regs.get .rbx = addr p
  depth : s.regs.get .rbp = addr n
  index : s.regs.get .r12 = addr idx
  root : s.regs.get .r13 = addr (a.z p)
  out : s.regs.get .r14 = addr a.out
  length : rootAt s.mem.read (low e+168) = countBytes a.position
  digest : rootAt s.mem.read (low e+136) = combine m a p idx n v

theorem hashStep (ha : admitted e m a) (prep : Prepared e m a s p idx n v) :
    ∃ t b l, HashRun e a s t b l ∧ Resume e m a b p idx n v := by
  obtain ⟨t,h⟩ := callStep ha prep.ready
  have pairOK := h.pairReady ha prep.pair
  have entry := pairEntry (lowFit ha (i := 40) (by decide)) (by
    have := ha.2.1.aligned;unfold low;omega) pairOK
  obtain ⟨⟨b,_,l,w,c,rfl⟩,all⟩ := lantern_sr_hash.equal (tailEnv e t)
    t.mem.read (pair (buf e)) entry (h.admissible ha)
  obtain ⟨g,ret⟩ := all b _ ⟨l,w,c,rfl⟩
  have same (q) (ns : ¬localArea e q) : b.mem.read q = m q :=
    (g.unchanged q (fun hw => ns (inBuffer ha (pairWrite (b := t.mem.read) hw)))
      (fun no => no.elim) (fun hs => ns (childStack ha h.sp hs).1)).trans
      ((h.mem q (fun z => ns (localByte ha (i := 0) (n := 8) (by decide) z))).trans (prep.original q ns))
  have save : Saved e b.mem.read := by
    refine prep.saved.keep ha fun q hq => Eq.trans (g.unchanged q ?_ (fun no => no.elim) ?_) (h.mem q ?_)
    · intro hw
      have := pairWrite (b := t.mem.read) hw
      unfold Within buf at *;omega
    · intro hs
      apply (childStack ha h.sp hs).2
      unfold Within at *;omega
    · unfold Within at *;omega
  have len : rootAt b.mem.read (low e+168) = countBytes a.position := by
    refine (preserveRoot (lowFit ha (i := 168) (by decide)) ?_).trans prep.length
    intro q hq
    refine Eq.trans (g.unchanged q ?_ (fun no => no.elim) ?_) (h.mem q ?_)
    · intro hw
      have := pairWrite (b := t.mem.read) hw
      unfold Within buf at *;omega
    · intro hs
      apply (childStack ha h.sp hs).2
      unfold Within at *;omega
    · unfold Within at *;omega
  obtain ⟨⟨pc,sp',held,df⟩,fp⟩ := ret
  have loc := pc.trans h.ret
  have slot : b.regs.get .rsp = sp e 221 := by
    refine sp'.trans ?_
    change t.regs.get .rsp + 8 = _
    rw [h.sp];exact (BitVec.ofNat_add _ 8).symm
  have keep : Keep s b := fun j hj => (held j hj).trans (h.regs j hj)
  refine ⟨t,b,l,⟨h,entry,w,c,g,⟨⟨pc,sp',held,df⟩,fp⟩⟩,⟨⟨loc,nestedLive ha.1 w c loc,slot,
    Eq.trans (show platform b = platform t from fp) h.fp,df,
    fun q _ ns => (same q ns).trans (ha.2.1.memory q).symm⟩,save,same,
    (keep .rbx (by simp [sysvCalleeSaved])).trans prep.branch,
    (keep .rbp (by simp [sysvCalleeSaved])).trans prep.depth,
    (keep .r12 (by simp [sysvCalleeSaved])).trans prep.index,
    (keep .r13 (by simp [sysvCalleeSaved])).trans prep.root,
    (keep .r14 (by simp [sysvCalleeSaved])).trans prep.out,len,
    Reference.MerkleRoot.pairResult pairOK (f := b.mem.read) (u := (b.regs.get .rax).toNat) g.result⟩⟩

theorem HashRun.same {e' : Env} {m' : Memory} {s' t' b' : Cpu} {l l' : Log}
    (ha : admitted e m a) (ha' : admitted e' m' a) (h : HashRun e a s t b l) (h' : HashRun e' a s' t' b' l')
    (pub : SamePublic e e') :
    l.map Prod.fst = l'.map Prod.fst ∧ accessList (obs t l) = accessList (obs t' l') ∧
      calls e (obs t l) = calls e' (obs t' l') := by
  have lo : low e = low e' := congrArg (fun x : Val => x.toNat - 256) pub.2.2.2.2.2.1
  have eq : pair (buf e) = pair (buf e') := by rw [buf,buf,lo]
  have ent := h'.entry
  have adm := h'.call.admissible ha'
  rw [← eq] at ent adm
  exact Lantern.Proofs.X86_64.lantern_sha256_at.observationsAtSameAddresses
    (tailEnv e t) (tailEnv e' t') t.mem.read t'.mem.read (pair (buf e)) b b' l l'
    h.entry.1 ent.1 (h.call.admissible ha).2 adm.2 pub.1 pub.2.1
    (h.call.sp.trans ((congrArg addr lo).trans h'.call.sp.symm)) h.path h.close h'.path h'.close

end Lantern.X86_64.MerkleRoot
