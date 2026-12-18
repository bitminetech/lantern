import LanternProofs.RISCV64.ComputeDomain.Admissible

noncomputable section
namespace Lantern.Proofs.RISCV64.ComputeDomain

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ComputeDomain
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open lantern_sha256_at.Steps (shaOffset CodeLoaded)
open lantern_sha256_at (shaAddress)

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args}
abbrev Nested (e : Env) := ForkDataRoot.Walk e.base (shaAddress e) e.textBytes
abbrev Guarantee (e : Env) (u : SailMachine) (s t : CPU) (a : Args) (l : List Event) :=
  ForkDataRoot.spec.Guarantees .riscv64 ForkDataRoot.stepBound
    (stack (sub e u s)) s.mem (fork a (dst e)) (project (sub e u s) t l)

theorem endAgree {base sha : Addr} {len : Nat} {l : List Event}
    (walk : ForkDataRoot.Walk base sha len u s v t l) : StateAgrees ramWindowPred v t := by
  induction walk with
  | last _ _ _ _ ag => exact ag
  | step _ _ _ _ _ _ ih => exact ih
  | tail loc w =>
    clear loc
    induction w with
    | last _ _ _ _ ag => exact ag
    | step _ _ _ _ _ _ ih => exact ih
    | callSha _ _ _ _ _ ih => exact ih

structure Resume (e : Env) (m : Reference.Memory) (a : Args) (v : SailMachine) (t : CPU) : Prop where
  ready : Ready e 40 v t
  held : held e t
  saved : Saved e a t.mem
  frame : ∀ q, ¬Writable a q → ¬stack e q → t.mem q = m q
  enough : required ≤ a.capacity → t.reg 10 = 0 ∧ Digest m a (dst e) t.mem
  short : ¬required ≤ a.capacity → t.reg 10 = 1 ∧
    ∀ q, Within a.out 32 q ∨ Within a.work a.capacity q → t.mem q = m q


theorem Call.resume (he : Entry m a) (ha : admitted e m a) (h : Call e m a u s)
    {l : List Event} (w : Nested e u s v t l) (g : Guarantee e u s t a l)
    (ret : ForkDataRoot.machine.returned (sub e u s) ⟨v,t⟩) : Resume e m a v t := by
  have pre := h.prepared ha
  have same (q : Reference.Address) (ns : ¬stack e q) (nw : ¬Writable a q) : t.mem q = m q :=
    (g.unchanged q (fun hw => (writeFork a (dst e) hw).elim nw (fun hd => ns (inDst ha hd)))
      (fun no => no.elim) (fun hs => ns (childStack ha h.sp hs).1)).trans (h.mem q ns)
  have stackWords (j : Nat) (hj : j+8 ≤ 16 ∨ j = 48) :
      u64At t.mem (low e+j) = u64At s.mem (low e+j) := by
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

  have code : Placed ramWindowPred (start e) t.mem := by
    have old := (ha.1.code.mp ha.2.imageRead).2.2
    refine ⟨old.window,old.aligned,fun j hj => ?_,old.mapped⟩
    have im : image e (start e + addr j) := by
      rw [start,BitVec.add_assoc,← BitVec.ofNat_add]
      apply lantern_sha256_at.callerOffsetWithin e (ha.1.placed.mp ha.2.placed)
      have := ha.1.space
      unfold shaOffset lantern_sha256_at.Linked.shaDelta at this
      omega
    exact (same _ (fun hs => (ha.2.stackApart _ hs).1 im) (fun hw => ha.2.dataApart _ hw im)).trans
      ((ha.2.memory _).symm.trans (old.loaded j hj))
  obtain ⟨⟨pc,regs⟩,_,sys⟩ := ret
  refine ⟨⟨⟨code,endAgree w,h.live.board.of_system sys⟩,pc.trans h.ra,
    (regs 2 (by decide)).trans h.sp⟩,
    fun j hj ne => (regs j hj).trans (h.held j hj ne),
    ⟨(stackWords 48 (by decide)).trans h.saved.ra,(stackWords 0 (by decide)).trans h.saved.kind,
      (stackWords 8 (by decide)).trans h.saved.out⟩,fun q nw ns => same q ns nw,?_,?_⟩
  · intro space
    obtain ⟨zero,dig⟩ := pre.success he (k := (t.reg 10).toNat) (t := t.mem) g.result space
    exact ⟨BitVec.eq_of_toNat_eq zero,dig⟩
  · intro no
    obtain ⟨one,mem⟩ := failure (a := a) (d := dst e) (k := (t.reg 10).toNat)
      (b := s.mem) (t := t.mem) g.result no
    refine ⟨BitVec.eq_of_toNat_eq one,fun q hq => (congrFun mem q).trans (h.mem q ?_)⟩
    intro hs
    have hsep := ha.2.stackApart q hs
    exact hq.elim (fun hw => hsep.2.2 (.inr hw)) (fun hr => hsep.2.1 (.inr (.inr (.inr hr))))


theorem Call.run (he : Entry m a) (ha : admitted e m a) (h : Call e m a u s) :
    ∃ v t l, Nested e u s v t l ∧ Guarantee e u s t a l ∧ Resume e m a v t := by
  obtain ⟨⟨f,run,l,w,rfl⟩,all⟩ := Lantern.RISCV64.lantern_compute_fork_data_root.equal (sub e u s)
    s.mem (fork a (dst e)) ((h.prepared ha).entry he) (h.admissible ha)
  obtain ⟨g,ret⟩ := all f _ ⟨l,w,rfl⟩
  exact ⟨f.sail,f.cpu,l,w,g,h.resume he ha w g ret⟩

end Lantern.Proofs.RISCV64.ComputeDomain
