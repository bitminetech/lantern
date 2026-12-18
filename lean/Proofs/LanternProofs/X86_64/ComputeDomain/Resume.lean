import LanternProofs.X86_64.ComputeDomain.Admissible

namespace Lantern.X86_64.ComputeDomain

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.ComputeDomain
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
          rw [absent (i := 32) h hret (by decide)] at fetched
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


abbrev Guarantee (e : Env) (s t : Cpu) (a : Args) (l : Log) :=
  ForkDataRoot.spec.Guarantees .x86_64 ForkDataRoot.stepBound
    (stack (sub e s)) s.mem.read (fork a (dst e)) (project (sub e s) t l)

structure Resume (e : Env) (m : Memory) (a : Args) (t : Cpu) : Prop where
  ready : Ready e a t 32
  saved : Saved e a t.mem.read
  frame : ∀ q, ¬Writable a q → ¬stack e q → t.mem.read q = m q
  enough : required ≤ a.capacity → t.regs.get .rax = 0 ∧ Digest m a (dst e) t.mem.read
  short : ¬required ≤ a.capacity → t.regs.get .rax = 1 ∧
    ∀ q, Within a.out 32 q ∨ Within a.work a.capacity q → t.mem.read q = m q


theorem Call.resume (he : Entry m a) (ha : admitted e m a) (h : Call e a s)
    {l : Log} (w : Run (tailFetch e) s l t) (c : closes 0 l = true) (g : Guarantee e s t a l)
    (ret : ForkDataRoot.machine.returned (sub e s) t) : Resume e m a t := by
  have pre := h.prepared ha
  have fr : Frame e a t := by
    intro q nw ns
    refine (g.unchanged q ?_ (fun no => no.elim) (fun hs => ns (childStack ha h.sp hs).1)).trans (h.frame q nw ns)
    exact fun hw => (writeFork _ _ hw).elim nw (fun hd => ns (localByte ha (i := 24) (n := 32) (by decide) hd))
  have stackWords (j : Nat) (hj : 8 ≤ j ∧ j+8 ≤ 24) :
      u64At t.mem.read (low e+j) = u64At s.mem.read (low e+j) := by
    apply wordEq (lowFit ha (by omega : j+8 ≤ 72))
    intro q hq
    have loc := inStack ha (localByte ha (by omega : j+8 ≤ 64) hq)
    refine g.unchanged q ?_ (fun no => no.elim) ?_
    · intro hw
      rcases writeFork a (dst e) hw with data|tmp
      · exact (ha.2.1.stackApart q loc).2.2 data
      · unfold Within dst at *;omega
    · intro hs
      apply (childStack ha h.sp hs).2
      unfold Within at *
      omega
  obtain ⟨⟨pc,sp',held,df⟩,fp⟩ := ret
  have loc := pc.trans h.ret
  have slot : t.regs.get .rsp = ComputeDomain.sp e 32 := by
    refine sp'.trans ?_
    change s.regs.get .rsp + 8 = _
    rw [h.sp];exact (BitVec.ofNat_add _ 8).symm
  refine ⟨⟨loc,nestedLive ha.1 w c loc,slot,Eq.trans (show platform t = platform s from fp) h.fp,
    df,fun j hj => (held j hj).trans (h.regs j hj),fr⟩,
    ⟨(stackWords 8 (by decide)).trans h.saved.kind,(stackWords 16 (by decide)).trans h.saved.out⟩,
    fun q nw ns => (fr q nw (fun sk => ns (inStack ha sk))).trans (ha.2.1.memory q),?_,?_⟩
  · intro space
    obtain ⟨zero,dig⟩ := pre.success he (k := (t.regs.get .rax).toNat) (t := t.mem.read) g.result space
    exact ⟨BitVec.eq_of_toNat_eq zero,dig⟩
  · intro no
    obtain ⟨one,mem⟩ := failure (a := a) (d := dst e) (k := (t.regs.get .rax).toNat)
      (b := s.mem.read) (t := t.mem.read) g.result no
    refine ⟨BitVec.eq_of_toNat_eq one,fun q hq => (congrFun mem q).trans ((h.mem q ?_).trans (ha.2.1.memory q))⟩
    intro hs
    have hsep := ha.2.1.stackApart q hs
    exact hq.elim (fun hw => hsep.2.2 (.inr hw)) (fun hr => hsep.2.1 (.inr (.inr (.inr hr))))


theorem Call.runChild (he : Entry m a) (ha : admitted e m a) (h : Call e a s) :
    ∃ t l, Run (tailFetch e) s l t ∧ closes 0 l = true ∧ Guarantee e s t a l ∧ Resume e m a t := by
  obtain ⟨⟨t,_,l,w,c,rfl⟩,all⟩ := lantern_compute_fork_data_root.equal (sub e s)
    s.mem.read (fork a (dst e)) ((h.prepared ha).entry he) (h.admissible ha)
  obtain ⟨g,ret⟩ := all t _ ⟨l,w,c,rfl⟩
  exact ⟨t,l,w,c,g,h.resume he ha w c g ret⟩

end Lantern.X86_64.ComputeDomain
