import LanternProofs.RISCV64.AppMetObs.Start
noncomputable section
namespace Lantern.Proofs.RISCV64.AppMetObs

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.AppMetObs
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)

open lantern_zero_deltas (csave crestore cimm cmove caddi wideAdd ret auipcInst jalrInst accesses)
variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n : Nat}
  {m b : Lantern.Reference.Memory} {a : Args}
def view (e : Env) (a : Args) := nested e a e.sail (cpuPut e.cpu 2 (low e))
theorem viewSp (e : Env) (a : Args) : (view e a).cpu.reg 2 = low e := by
  change (cpuPut e.cpu 2 (low e)).reg 2 = _
  rw [cpuPut_reg];rfl

def nestedLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  lantern_metrics_observe.events (view e a) m a.plan

def callEvent (e : Env) (a : Args) : Event := ⟨e.base+addr 8,low e,[],some a.target⟩

theorem lowRange (ha : admitted e m a) : RAMWindow (low e) 16 ∧ (low e).toNat%16 = 0 := by
  have fit : 0x80000000 + 16 ≤ (e.cpu.reg 2#5).toNat ∧ (e.cpu.reg 2#5).toNat ≤ 0x100000000 := ha.2.1.stackRAM
  have al : (e.cpu.reg 2#5).toNat % 16 = 0 := ha.2.1.spAligned
  unfold RAMWindow low bottom top
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : (e.cpu.reg 2#5).toNat - 16 < 2^64)]
  omega

theorem childValid (ha : admitted e m a) (mem : MemoryOK e a s.mem)
    (sp : s.reg 2 = low e)
    (ag : StateAgrees e.canRead u s) (bd : ScalarBoard u)
    (pc : s.pc = a.target) (ra : s.reg 1 = e.base + addr 12)
    (idx : s.reg 10 = addr a.plan.histogram) (ptr : s.reg 11 = addr a.plan.selector)
    (out : s.reg 12 = addr a.plan.value) :
    lantern_metrics_observe.admitted (nested e a u s) s.mem a.plan := by
  have low := lowRange ha
  have no (q : Addr) (hs : stack (nested e a u s) q) : False := by
    change (s.reg 2).toNat - 0 ≤ q.toNat ∧ q.toNat < (s.reg 2).toNat at hs;omega
  obtain ⟨p,hm,old⟩ := ha.1.inner
  have pl : lantern_metrics_observe.Placed p e.canRead a.target s.mem := by
    refine ⟨old.window,old.aligned,fun j hj => ?_,old.mapped⟩
    have code : innerCode a (a.target + addr j) := by
      unfold innerCode Within
      rw [lantern_metrics_observe.pcNat old hj];omega
    have sep := ha.2.2 _ code
    exact (mem.outside _ sep.1 sep.2).trans (old.loaded j hj)
  refine ⟨⟨p,hm.variant,rfl,rfl,pl.window,pl.aligned,rfl,rfl,rfl,ha.1.readableRAM,
      hm.descriptorTarget,hm.limitsTarget,pl.loaded,hm.readOnlyTables,rfl⟩,
    ⟨bd,ag,⟨p,pl⟩,pl.mapped,fun _ => rfl,?_,by change 3 ≤ 8;decide,?_,ha.2.1.argFit,
      ?_,rfl,?_,?_,fun q hs => (no q hs).elim,?_,fun q hs => (no q hs).elim,ha.2.1.readPerm,
      ha.2.1.writePerm⟩⟩
  · change s.pc = a.target + 0#64;rw [pc,BitVec.add_zero]
  · intro j hj
    change j < 3 at hj
    match j with
    | 0 => exact idx
    | 1 => exact ptr
    | 2 => exact out
  · change (s.reg 2).toNat %16 = 0;rw [sp];exact low.2
  · change 0x80000000+0 ≤ (s.reg 2).toNat ∧ (s.reg 2).toNat ≤ 0x100000000
    rw [sp];have := low.1;unfold RAMWindow at this;omega
  · have placed : Placed (reloc e.base a) e.canRead e.base e.cpu.mem := ha.1.placed ▸ ha.2.1.placed
    change (s.reg 1).toNat%2 = 0
    rw [ra,pcNat placed (by decide)]
    have := placed.aligned;omega
  · exact fun q hw hi => (ha.2.2 q hi).2 hw

theorem lastAgree {canRead : Addr → Nat → Bool} {es : List Event}
    (h : lantern_metrics_observe.SailWalk canRead u s v t es) : StateAgrees canRead v t := by
  induction h with
  | last _ _ _ ha => exact ha
  | step _ _ _ _ _ ih => exact ih

open lantern_metrics_observe (initTrace setupTrace scanTrace stopTrace finishTrace event)

theorem invoke (ha : admitted e m a) (he : Entry m a) (h : Live e a 8 u s)
    (loc : s.reg 1 + (reloc e.base a).lo.signExtend 64 = a.target)
    (idx : s.reg 10 = addr a.plan.histogram) (ptr : s.reg 11 = addr a.plan.selector)
    (out : s.reg 12 = addr a.plan.value) (read : ∀ q, Readable a q → s.mem q = m q) :
    ∃ v t, Live e a 12 v t ∧ result m a (t.reg 10).toNat t.mem ∧
      Segment e u s v t (callEvent e a :: nestedLog e m a) := by
  let lo := (reloc e.base a).lo
  let enterCall := jalrInst lo
  obtain ⟨_,_,hp⟩ := ha.1.inner
  have even : a.target.toNat %2 = 0 := by have := hp.aligned;omega
  have rt : lantern_zero_deltas.Retired e.canRead u s 4 enterCall :=
    lantern_zero_deltas.retireCall u s h.ready.agree h.ready.board (reloc e.base a).lo (by rw [loc];exact even)
  obtain ⟨v,rt,bd,ag,sys⟩ := rt
  have step := step32 h.ready.agree h.ready.board h.ready.code 8 (by decide) (by decide)
    h.ready.pc enterCall (wide8 _) (decode8 _ u h.ready.board) rt
  let b := {cpuPut (cpuAdvance s 4) 1 (e.base + addr 12) with pc := a.target}
  have eq : cpuStep s enterCall = b := by
    change ({cpuPut (cpuAdvance s 4) 1 (s.pc+4#64) with
      pc := Sail.BitVec.update (s.reg 1 + (reloc e.base a).lo.signExtend 64) 0 0#1} : CPU) = _
    rw [loc,lantern_zero_deltas.sail_update_even _ even,h.ready.pc,BitVec.add_assoc];rfl
  change StateAgrees e.canRead v (cpuStep s enterCall) at ag
  rw [eq] at ag
  have same (k : Reg) (hk : k ≠ 1) : b.reg k = s.reg k :=
    putOther s 4 1 k (e.base + addr 12) hk
  have sp := (same 2 (by decide)).trans h.sp
  have mem : b.mem = s.mem := cpuPut_mem ..
  have memory : MemoryOK e a b.mem := mem.symm ▸ h.memory
  have read' : ∀ q, Readable a q → b.mem q = m q :=
    fun q hq => (congrFun mem q).trans (read q hq)
  have ent := borrow he read'
  have ret : b.reg 1 = e.base + addr 12 := putSelf s 4 1 _ (by decide)
  have valid := childValid ha memory sp ag bd rfl ret
    ((same 10 (by decide)).trans idx) ((same 11 (by decide)).trans ptr)
    ((same 12 (by decide)).trans out)
  let sub := nested e a v b
  obtain ⟨run⟩ := lantern_metrics_observe.replay sub b.mem a.plan ent valid
  let f := run.final
  have log : lantern_metrics_observe.events sub b.mem a.plan = nestedLog e m a := by
    have spEq : sub.cpu.reg 2 = (view e a).cpu.reg 2 := sp.trans (viewSp e a).symm
    have baseEq : sub.base = (view e a).base := rfl
    simp only [nestedLog,lantern_metrics_observe.events,initTrace,setupTrace,scanTrace,
      stopTrace,finishTrace,event,spEq,baseEq,chosenEq he read']
  have walk : lantern_metrics_observe.SailWalk e.canRead v b f.sail f.cpu (nestedLog e m a) :=
    log ▸ run.walked
  have ok : MemoryOK e a f.cpu.mem := memory.modify ha run.frame
  have returned : Returned sub f := run.abi.1
  have held : Held e f.cpu := fun k hk ne =>
    (returned.2 k hk).trans ((same _ (distinct hk ne 1 (by decide))).trans (h.held _ hk ne))
  have sp' : f.cpu.reg 2 = low e := (returned.2 2 (by decide)).trans sp
  refine ⟨f.sail,f.cpu,⟨⟨returned.1.trans ret,clean ha ok.outside,lastAgree walk,ScalarBoard.of_system bd run.abi.2⟩,sp',held,ok⟩,
    returns he read' run.result,?_,sys.trans run.abi.2⟩
  · intro mf sf tail rest
    have ev : stepEvent false s enterCall = callEvent e a := by
      change Event.mk s.pc (s.reg 2) [] (some (cpuStep s enterCall).pc) = _
      rw [eq,h.ready.pc,h.sp];rfl
    rw [List.cons_append,← ev]
    exact .step (Or.inr (by unfold enterCall; generalize lo = off; by_cases h0 : off = 0 <;> simp [instRet, isRetIns, jalrInst, h0] <;> split <;> first | rfl | (rename_i heq; cases heq))) step eq.symm ag (leafWalk walk rest)


end Lantern.Proofs.RISCV64.AppMetObs
