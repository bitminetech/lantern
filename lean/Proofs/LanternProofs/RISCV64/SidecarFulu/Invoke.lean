import LanternProofs.RISCV64.SidecarFulu.Enter
noncomputable section
set_option maxRecDepth 262144

namespace Lantern.Proofs.RISCV64.SidecarFulu

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models
open Lantern.Models.RISCV64
open Lantern.Reference
open Lantern.Contract
open Lantern.Proofs.RISCV64
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.SailData.Mem

open Lantern.Reference.VerifyDataColumnSidecar
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1400000
set_option maxRecDepth 10000

open _root_.Lantern.RISCV64.lantern_get_total_active_balance (isRet isCall mkEvent)
set_option maxRecDepth 120000

open Lantern.RISCV64.lantern_get_builder_bid_limit (adjustFrame retireAdjustFrame retireSaveSlot
  retireLoadSlot retireFrameReturn)
open Lantern.Reference (Address)

variable {g : Bool} {e : Env} {m : Lantern.Reference.Memory} {a : Args} {l : Site}
    {u v w : SailMachine} {s t f : CPU} {i n : Nat}

open Lantern.RISCV64.lantern_get_total_active_balance (iJalr)
open Lantern.Proofs.RISCV64.lantern_get_blob_parameters (pcs loopAccesses)
open GetBlobParameters (blobScheduleCount blobScheduleCountOffset)
structure Observed (e : Env) (m : Lantern.Reference.Memory) (a : Args) (l : Site) (es : List Event) : Prop where
  bound : es.length ≤ 202
  quiet : ∀ x ∈ es, x.target = none ∧ x.sp = addr (buf e)
  log : ∃ n : Lantern.Reference.Memory, SameSchedule m n a.source ∧ u64At n (buf e) = epoch m a ∧
    es.map Event.pc = pcs l.callee n (inputs e a) ∧
    es.flatMap Event.accesses =
      [⟨false,addr (buf e),8⟩,⟨false,addr (a.source+blobScheduleCountOffset),8⟩] ++
      loopAccesses n (inputs e a) (blobScheduleCount n a.source)

theorem resume (h : Layout g e a l) (v : Valid e m a) (he : Entry m a)
    (p : State g e m a l u s 74) (board : ScalarBoard w)
    (view : StateAgrees ramWindowPred w t) (pc : t.pc = e.base + addr 78)
    (regs : ∀ j ∈ lp64dPreservedRegs, t.reg (BitVec.ofNat 5 j) = s.reg (BitVec.ofNat 5 j))
    (mem : ∀ q, ¬Within (buf e+8) 16 q → t.mem q = s.mem q) :
    State g e m a l w t 78 := by
  have ha := frameEntry h v
  have same (q : Addr) (ns : ¬Within (buf e) 128 q) : t.mem q = s.mem q :=
    mem _ (by unfold Within at *;omega)
  have load : Loaded g e.base l t := by
    intro j hj
    exact (same _ (fun z => (ha.imageApart _ z).2 (imageOffset p.act.windowCode hj))).trans
      (p.act.loaded j hj)
  have fixedRegs (r : Reg) (hf : fixed r) : t.reg r = s.reg r := by
    rcases hf with rfl|rfl|rfl|rfl
    · exact regs 3 (by decide)
    · exact regs 4 (by decide)
    · exact regs 8 (by decide)
    · exact regs 27 (by decide)
  refine ⟨⟨⟨(regs 2 (by decide)).trans p.sp,fun r hr => (fixedRegs _ hr).trans (p.kept _ hr),?_,
    fun q ns no => (same q ns).trans (p.outside q ns no)⟩,
    ⟨p.act.window,p.act.aligned,board,view,load⟩,pc⟩,⟨(regs 9 (by decide)).trans p.side,
    (regs 18 (by decide)).trans p.source,(regs 19 (by decide)).trans p.out⟩,p.clear.1,?_⟩
  · intro j hj
    refine Eq.trans ?_ (p.saved j hj)
    have fit := stepSlotFits ha.fits (saveWordAt g l j).2.2.2.1
    rw [read64Mem_eq_ofNat_u64At _ _ fit,read64Mem_eq_ofNat_u64At _ _ fit]
    apply congrArg addr
    apply u64_same (off := 0) fit _ (by decide)
    intro q hq
    apply mem
    unfold Within savedIndex at *
    omega
  · exact (u64_same (off := 0) he.outFit
      (fun q hq => same _ (fun ns => (v.stackApart _ ((frameStack v q).mp ns)).2.2 hq))
      (by decide)).trans p.clear.2

theorem finalView {es : List Event}
    (walk : Lantern.Proofs.RISCV64.lantern_get_blob_parameters.SailWalk ramWindowPred u s w t es) :
    StateAgrees ramWindowPred w t := by
  induction walk with
  | last _ _ _ a => exact a
  | step _ _ _ _ _ ih => exact ih

theorem invoke (h : Layout g e a l) (v : Valid e m a) (he : Entry m a) (hf : a.era = .fulu)
    (p : State g e m a l u s 74) (ep : u64At s.mem (buf e) = epoch m a)
    (x0 : s.reg 10 = addr (buf e)) (x1 : s.reg 11 = addr a.source) (x2 : s.reg 12 = addr (buf e+8))
    (dest : s.reg 1#5 + l.lo.signExtend 64 = l.callee) :
    ∃ w t es, State g e m a l w t 78 ∧ HoldsU64 t.mem (buf e+16) (limit m a) ∧
      Observed e m a l es ∧ Segment u s w t (tick e 74 [] (some l.callee) :: es) := by
  have even : (s.reg 1#5 + l.lo.signExtend 64).toNat%2 = 0 := by rw [dest];have := h.leaf.2.1;omega
  obtain ⟨b,st,hb,sys⟩ := lowerStep p.toReady even
  let r := cpuStep s (iJalr l.lo)
  have pc : r.pc = l.callee := by
    change Sail.BitVec.update (s.reg 1#5 + l.lo.signExtend 64) 0 0#1 = _
    rw [BuilderPaymentQuorum.sail_update_even _ even,dest]
  have link : r.reg 1#5 = e.base + addr 78 := by
    change (cpuPut s 1#5 (cpuAdvance s 4).pc).reg 1#5 = _
    rw [cpuPut_reg,ite_eq_right (by decide),ite_eq_left rfl,cpuAdvance_pc,p.pc,pcAdvance]
  have keep : Plain s r 1#5 := by
    refine ⟨?_,?_⟩
    · change (cpuPut s 1#5 (cpuAdvance s 4).pc).mem = _;rw [cpuPut_mem]
    intro j ne
    change (cpuPut s 1#5 (cpuAdvance s 4).pc).reg j = _
    rw [cpuPut_reg]
    by_cases z : j = 0
    · subst j;rfl
    rw [ite_eq_right z,ite_eq_right ne]
  have ss := p.toSafe.move keep (by decide) (by decide)
  have adm := enter h v he hf ss hb pc link ((keep.2 _ (by decide)).trans x0)
    ((keep.2 _ (by decide)).trans x1) ((keep.2 _ (by decide)).trans x2)
  obtain ⟨sched,entry⟩ := prepared h v he hf ss
  have epochEq : u64At r.mem (buf e) = epoch m a := by rw [keep.1,ep]
  obtain ⟨w,t,es,walk,_,board,pcsEq,bound,ok,first,last,mem,access,quiet,ret,savedSys⟩ :=
    Lantern.Proofs.RISCV64.lantern_get_blob_parameters.eval_fn (child e l b r) r.mem (inputs e a) entry
      (childImage h) adm
  have lim := scheduledResult hf sched epochEq entry ok first last
  change Lantern.Proofs.RISCV64.lantern_get_blob_parameters.SailWalk ramWindowPred b r w t es at walk
  have view := finalView walk
  have retpc : t.pc = e.base+addr 78 := ret.1.trans link
  have next := resume h v he p board view retpc (fun j hj => by
    refine (ret.2 j hj).trans (keep.2 _ ?_)
    have no : ∀ j ∈ lp64dPreservedRegs, BitVec.ofNat 5 j ≠ 1#5 := by
      intro k hk
      simp only [lp64dPreservedRegs,List.mem_cons,List.not_mem_nil,or_false] at hk
      rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact no j hj) (fun q w => (mem q w).trans (congrFun keep.1 q))
  refine ⟨w,t,es,next,lim,⟨bound,fun x hx => ⟨(quiet x hx).1,(quiet x hx).2.trans ss.sp⟩,
    r.mem,sched,epochEq,pcsEq,access⟩,sys.trans savedSys,?_⟩
  intro z f tail ht
  have ev : mkEvent s (iJalr l.lo) = tick e 74 [] (some l.callee) := by
    change Event.mk s.pc (s.reg 2#5) [] (some (Sail.BitVec.update (s.reg 1#5 + l.lo.signExtend 64) 0 0#1)) = _
    rw [BuilderPaymentQuorum.sail_update_even _ even,dest,p.pc,p.sp];rfl
  rw [← ev]
  exact Walk.call rfl st rfl hb.view walk ht

end Lantern.Proofs.RISCV64.SidecarFulu
