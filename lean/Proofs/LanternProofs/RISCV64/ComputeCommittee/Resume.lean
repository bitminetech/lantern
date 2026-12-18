import LanternProofs.ComputeCommitteeBounds
import LanternProofs.RISCV64.ComputeCommittee.Call

noncomputable section
namespace Lantern.Proofs.RISCV64.ComputeCommittee

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ComputeCommittee
open Lantern.Reference.ShuffledIndex (rounds roundBound prefixIndex prefixBound seedAt Seed inside rootExt)
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.RISCV64.lantern_sha256_short (shaOffset CodeLoaded shaAddress)

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}


open ShuffledIndex (Same)
theorem endAgree {base sha : Addr} {len : Nat} {l : List Event}
    (walk : ShuffledIndex.Walk base sha len u s v t l) : StateAgrees ramWindowPred v t := by
  induction walk with
  | last _ _ _ _ ag => exact ag
  | step _ _ _ _ _ _ ih => exact ih
  | call _ _ _ _ ih => exact ih

variable {j : Nat}
structure ChildTrace (e : Env) (a : Args) (m : Reference.Memory) (j : Nat) (v : SailMachine) (t : CPU) (l : List Event) : Prop where
  call : Call e a v t
  entry : ShuffledIndex.Entry t.mem (child e a)
  adm : ShuffledIndex.admitted (sub a.preset e v t) t.mem (child e a)
  hist : ShuffledIndex.trace (sub a.preset e v t) (child e a) (Lantern.Reference.ComputeCommittee.start m a+j) (len m a) (seedAt m a.seed) l

theorem Loop.runChild (l : Layout m a) (hi : j < width m a) (ha : admitted e m a)
    (p : Loop e m a u s i j) (h : Call e a v t)
    (keep : Same s t)
    (fr : Frame e a m t.mem)
    (index : u64At t.mem ((low e)+8) = Lantern.Reference.ComputeCommittee.start m a+j)
    (unchanged : ∀ q : Addr, Within (low e+32) 88 q ∨ Within (low e) 8 q ∨ ¬stack e q →
      t.mem q = s.mem q)
    : ∃ f : Final, ∃ log, Loop e m a f.sail f.cpu 192 j ∧ f.cpu.reg 10 = 0#64 ∧
      u64At f.cpu.mem (low e+16) = selected m a j ∧ Segment e v t f.sail f.cpu log ∧
      ChildTrace e a m j v t log := by
  have same (q) (r : Source a q) : t.mem q = m q :=
    (fr q (r.sep l.entry) (fun st => (ha.2.stackApart q st).2.1 r.read)).trans rfl
  have fit : Fits (low e) 24 := localFit ha (i := 0) (by decide)
  have ent : ShuffledIndex.Entry t.mem (child e a) :=
    childEntry l.entry fit (by have := lowAligned ha;omega)
      (fun q z r => (ha.2.stackApart q (localByte ha (i := 0) (n := 24) (by decide) z)).2.1 r.read) same
  have data : CallData m a j (low e) t.mem := by
    refine ⟨?_,index,seedKeep l.entry same⟩
    exact (wordEq (by unfold Fits at *;omega) (fun q hq => unchanged q (.inr (.inl hq)))).trans p.count
  have adm := h.admissible l.entry ha fr

  obtain ⟨f,log,path,⟨⟨pc,regs⟩,_,res,frame⟩,hist⟩ := ShuffledIndex.runAll ent adm
  have walk : ShuffledIndex.Walk e.base (shaAddress e) e.textBytes v t f.sail f.cpu log := path
  obtain ⟨ok,out⟩ := childValue l hi data res
  have sameMem (q : Addr) (hq : ¬stack e q ∨ Within (low e+32) 88 q ∨ Within (low e) 8 q) :
      f.cpu.mem q = t.mem q := by
    apply frame q
    · intro hw
      have z := callWrite hw
      rcases hq with ns|ns|ns
      · exact ns (inLocal ha z.1)
      · exact z.2.2 ns
      · exact z.2.1 (by unfold Within at *;omega)
    · intro hs
      obtain ⟨hs,hno⟩ := childStack ha h.sp hs
      exact hq.elim (fun ns => ns hs) (fun hh => hno (by unfold Within at *;omega))
  have same : Frame e a m f.cpu.mem := fun q nw ns => (sameMem q (.inl ns)).trans (fr q nw ns)
  have code : Placed a.preset ramWindowPred (start e) f.cpu.mem := by
    have old := (ha.1.code.mp ha.2.imageRead).2
    refine ⟨old.window,old.aligned,fun j hj => ?_,old.mapped⟩
    have im : image e (start e + addr j) := by
      rw [start,BitVec.add_assoc,← BitVec.ofNat_add]
      apply lantern_sha256_at.callerOffsetWithin e (ha.1.placed.mp ha.2.placed)
      have := ha.1.space
      unfold shaOffset Lantern.RISCV64.lantern_sha256_short.shaImageSize at this
      omega
    exact (same _ (fun hw => ha.2.dataApart _ hw im) (fun hs => (ha.2.stackApart _ hs).1 im)).trans
      ((ha.2.memory _).symm.trans (old.loaded j hj))

  have held' : Same s f.cpu := by
    intro d hd
    refine Eq.trans ?_ (keep d hd)
    rcases hd with (rfl|rfl|rfl|rfl)|rfl|rfl|rfl|rfl|rfl|rfl
    · exact regs 3 (by decide)
    · exact regs 4 (by decide)
    · exact regs 8 (by decide)
    · exact regs 27 (by decide)
    · exact regs 9 (by decide)
    · exact regs 18 (by decide)
    · exact regs 19 (by decide)
    · exact regs 20 (by decide)
    · exact regs 21 (by decide)
    · exact regs 22 (by decide)


  have ready : Ready e a.preset 192 f.sail f.cpu :=
    ⟨⟨code,endAgree walk,h.live.board.of_system walk.platform⟩,pc.trans h.ra,(regs 2 (by decide)).trans h.sp⟩
  have trace : ChildTrace e a m j v t log := by
    refine ⟨h,ent,adm,?_⟩
    rw [← data.index,← data.count,← data.seed]
    exact hist
  refine ⟨f,log,⟨ready,p.savedData.keep ha le_rfl ?_,same,fun d hd => (held' d (.inl hd)).trans (p.held d hd),
    ?_,p.list.keep l hi.le ?_,(held' 9 (by decide)).trans p.input,
      (held' 18 (by decide)).trans p.seed,
      (held' 21 (by decide)).trans p.work,
      (held' 19 (by decide)).trans p.cursor,
      (held' 20 (by decide)).trans p.last,
      (held' 22 (by decide)).trans p.dest⟩,BitVec.eq_of_toNat_eq ok,out,⟨?_,walk.platform⟩,trace⟩
  · intro q r
    exact (sameMem q (.inr (.inl r))).trans (unchanged q (.inl r))
  · exact (wordEq (localFit ha (i := 0) (n := 8) (by decide))
      (fun q r => sameMem q (.inr (.inr r)))).trans data.count
  · intro q w
    have ns : ¬stack e q := fun st => (ha.2.stackApart q st).2.2 w
    exact (sameMem q (.inl ns)).trans (unchanged q (.inr (.inr ns)))
  · intro mf sf tail after
    exact .call h.pc walk.platform walk after

end Lantern.Proofs.RISCV64.ComputeCommittee
