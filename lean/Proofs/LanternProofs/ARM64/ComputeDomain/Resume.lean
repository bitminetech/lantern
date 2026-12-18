import LanternProofs.ARM64.ComputeDomain.Admissible

namespace Lantern.ARM64.ComputeDomain

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.ComputeDomain
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep conditionLo subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2800000
set_option maxRecDepth 16000

open Lantern.Proofs.ARM64.lantern_sha256_at
  (linkedWords linkedArr linkedWords_length callDisp shaAddress shaOffset mkEvent fixEnv)
variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s t : State}
  {i p k n : Nat}

open Lantern.ARM64.ForkDataRoot (Stable platform field store)
open Lantern.Reference.ForkDataRoot (Wrote)

abbrev Walk (e : Env) (s t : State) := DWalk e.prog e.mkEvent 0 s t
abbrev Guarantee (e : Env) (s t : State) (a : Args) (l : List Event) :=
  ForkDataRoot.spec.Guarantees .arm64 lantern_compute_fork_data_root.stepBound
    (stack (sub e s)) s.mem.read8 (fork a (dst e)) (project (sub e s) t l)

structure Resume (e : Env) (m : Reference.Memory) (a : Args) (t : State) : Prop where
  ready : Ready e 8 t
  saved : Saved e a t.mem.read8
  frame : ∀ q, ¬Writable a q → ¬stack e q → t.mem.read8 q = m q
  enough : required ≤ a.capacity → get t 0 = 0 ∧ Digest m a (dst e) t.mem.read8
  short : ¬required ≤ a.capacity → get t 0 = 1 ∧
    ∀ q, Within a.out 32 q ∨ Within a.work a.capacity q → t.mem.read8 q = m q

theorem Call.resume (he : Entry m a) (ha : admitted e m a) (h : Call e m a s)
    {l : List Event} (w : Walk e s t l) (g : Guarantee e s t a l)
    (ret : Returned (sub e s) t ∧ platform t = platform s) : Resume e m a t := by
  have pre := h.prepared ha
  have same (q : Reference.Address) (ns : ¬stack e q) (nw : ¬Writable a q) : t.mem.read8 q = m q :=
    (g.unchanged q (fun hw => (writeFork a (dst e) hw).elim nw (fun hd => ns (inDst ha hd)))
      (fun no => no.elim) (fun hs => ns (childStack ha h.sp hs).1)).trans (h.mem q ns)
  have stackWords (j : Nat) (hj : j+8 ≤ 32) :
      u64At t.mem.read8 (low e+j) = u64At s.mem.read8 (low e+j) := by
    have lim : j+8 ≤ 64 := by omega
    apply wordEq (localFit ha lim)
    intro q hq
    have loc := localByte ha lim hq
    refine g.unchanged q ?_ (fun no => no.elim) ?_
    · intro hw
      rcases writeFork a (dst e) hw with data|tmp
      · exact (ha.2.stackApart q loc).2.2 data
      · unfold Within dst at *;omega
    · intro hs
      apply (childStack ha h.sp hs).2
      unfold Within at *
      omega
  have runPerm := w
  rw [Walk,ha.1.prog] at runPerm
  obtain ⟨perm,lazy⟩ := Lantern.Proofs.ARM64.lantern_merkle_add.dwalk_noSyscalls_perm_lazy runPerm
  have stable : Stable e t.mem := by
    refine ⟨?_,fun q => (perm q).trans (h.stable.perm q),fun q hq => lazy q (h.stable.lazy q hq)⟩
    intro q im
    exact (same q (fun hs => (ha.2.stackApart q hs).1 im) (fun hw => ha.2.dataApart q hw im)).trans
      (ha.2.memory q).symm
  obtain ⟨⟨pc,sp,held,x18⟩,fp⟩ := ret
  refine ⟨⟨pc.trans h.link,w.alive,sp.trans h.sp,fp.trans h.fp,?_,stable⟩,
    ⟨⟨(stackWords 0 (by decide)).trans h.saved.regs.1,(stackWords 8 (by decide)).trans h.saved.regs.2⟩,
      (stackWords 16 (by decide)).trans h.saved.kind,(stackWords 24 (by decide)).trans h.saved.out⟩,
    fun q nw ns => same q ns nw,?_,?_⟩
  · intro j lo hi
    by_cases x : j = 18
    · subst j; exact x18.trans (h.held _ lo hi)
    · exact (held _ (by omega) (by omega)).trans (h.held j lo hi)
  · intro space
    obtain ⟨zero,dig⟩ := pre.success he (k := (get t 0).toNat) (t := t.mem.read8) g.result space
    exact ⟨BitVec.eq_of_toNat_eq zero,dig⟩
  · intro no
    obtain ⟨one,mem⟩ := failure (a := a) (d := dst e) (k := (get t 0).toNat)
      (b := s.mem.read8) (t := t.mem.read8) g.result no
    refine ⟨BitVec.eq_of_toNat_eq one,fun q hq => (congrFun mem q).trans (h.mem q ?_)⟩
    intro hs
    have hsep := ha.2.stackApart q hs
    exact hq.elim (fun hw => hsep.2.2 (.inr hw)) (fun hr => hsep.2.1 (.inr (.inr (.inr hr))))

theorem Call.run (he : Entry m a) (ha : admitted e m a) (h : Call e m a s) :
    ∃ t l, Walk e s t l ∧ Guarantee e s t a l ∧ Resume e m a t := by
  obtain ⟨⟨t,run,l,w,rfl⟩,all⟩ := lantern_compute_fork_data_root.equal (sub e s)
    s.mem.read8 (fork a (dst e)) ((h.prepared ha).entry he) (h.admissible he ha)
  obtain ⟨g,ret⟩ := all t _ ⟨l,w,rfl⟩
  exact ⟨t,l,w,g,h.resume he ha w g ret⟩

end Lantern.ARM64.ComputeDomain
