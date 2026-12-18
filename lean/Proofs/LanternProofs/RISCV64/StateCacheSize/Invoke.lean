import LanternProofs.RISCV64.StateCacheSize.Start
noncomputable section
namespace Lantern.Proofs.RISCV64.StateCacheSize

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.StateCacheSize
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)

open lantern_zero_deltas (csave crestore cimm cmove caddi wideAdd ret auipcInst jalrInst accesses)
variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n : Nat}
  {m b : Lantern.Reference.Memory} {a : Args}
def nested (e : Env) (u : SailMachine) (s : CPU) : Env :=
  {e with sail := u, cpu := s, base := target e, textBytes := 244, entryOffset := 0, bound := 0,
          view := StateAgrees e.canRead u s, board := ScalarBoard u,
          placed := SrLayout.Placed e.canRead (target e) s.mem,
          imageRead := ∀ q, innerCode e q → e.canRead q 1 = true,
          execRun := SrLayout.SailWalk e.canRead}

def view (e : Env) := nested e e.sail (cpuPut e.cpu 2 (low e))
theorem viewSp (e : Env) : (view e).cpu.reg 2 = low e := by
  change (cpuPut e.cpu 2 (low e)).reg 2 = _
  rw [cpuPut_reg];rfl

def nestedLog (e : Env) (a : Args) := SrLayout.footprint (view e) a.plan

def callEvent (e : Env) : Event := ⟨e.base+addr 20,low e,[],some (target e)⟩

theorem lowRange (ha : admitted e m a) : RAMWindow (low e) 32 ∧ (low e).toNat%16 = 0 := by
  have fit : 0x80000000 + 32 ≤ (e.cpu.reg 2#5).toNat ∧ (e.cpu.reg 2#5).toNat ≤ 0x100000000 := ha.2.1.stackRAM
  have al : (e.cpu.reg 2#5).toNat % 16 = 0 := ha.2.1.spAligned
  unfold RAMWindow low bottom top
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : (e.cpu.reg 2#5).toNat - 32 < 2^64)]
  omega

theorem innerLoaded (ha : admitted e m a) (mem : MemoryOK e a b) :
    SrLayout.Placed e.canRead (target e) b := by
  have old := ha.1.inner
  refine ⟨old.window,old.aligned,fun j hj => ?_,old.mapped⟩
  have code : innerCode e (target e + addr j) := by
    unfold innerCode Within
    rw [SrLayout.pcNat old hj];omega
  have sep := ha.2.2.1 _ code
  exact (mem.outside _ sep.1 sep.2).trans (old.loaded j hj)

theorem childValid (ha : admitted e m a) (he : Entry m a) (mem : MemoryOK e a s.mem)
    (sp : s.reg 2 = low e)
    (ag : StateAgrees e.canRead u s) (bd : ScalarBoard u)
    (pc : s.pc = target e) (ra : s.reg 1 = e.base + addr 24)
    (idx : s.reg 10 = addr a.validators) (ptr : s.reg 11 = addr a.table)
    (out : s.reg 12 = addr a.size) (zero : s.reg 13 = 0) :
    SrLayout.admitted (nested e u s) s.mem a.plan := by
  have low := lowRange ha
  have no (q : Addr) (hs : stack (nested e u s) q) : False := by
    change (s.reg 2).toNat - 0 ≤ q.toNat ∧ q.toNat < (s.reg 2).toNat at hs;omega
  refine ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,ha.1.readableRAM,rfl⟩,
    ⟨bd,ag,innerLoaded ha mem,ha.1.inner.mapped,fun _ => rfl,?_,by change 4 ≤ 8;decide,?_,?_,
      ?_,rfl,?_,?_,fun q hs => (no q hs).elim,?_,fun q hs => (no q hs).elim,ha.2.1.readPerm,
      fun q hw => ha.2.1.writePerm q (writable.mp hw)⟩,
    ha.2.2.2.1,ha.2.2.2.2.1,ha.2.2.2.2.2,fun h => (h rfl).elim⟩
  · change s.pc = target e + 0#64;rw [pc,BitVec.add_zero]
  · intro j hj
    change j < 4 at hj
    match j with
    | 0 => exact idx
    | 1 => exact ptr
    | 2 => exact out
    | 3 => exact zero
  · intro n hn
    simp only [Lantern.Reference.SrLayout.argsList,List.mem_cons,List.not_mem_nil,or_false] at hn
    have i := he.countFit
    have o := he.sizeFit
    have t := he.tableFit
    have pos : 0 < Lantern.Reference.SrLayout.header a.plan.rows := by
      unfold Lantern.Reference.SrLayout.header;omega
    have z : a.plan.trees = 0 := rfl
    unfold Fits at i o t
    omega
  · change (s.reg 2).toNat %16 = 0;rw [sp];exact low.2
  · change 0x80000000+0 ≤ (s.reg 2).toNat ∧ (s.reg 2).toNat ≤ 0x100000000
    rw [sp];have := low.1;unfold RAMWindow at this;omega
  · have placed : Placed (reloc e.base a) e.canRead e.base e.cpu.mem := ha.1.placed ▸ ha.2.1.placed
    change (s.reg 1).toNat%2 = 0
    rw [ra,pcNat placed (by decide)]
    have := placed.aligned;omega
  · exact fun q hw hi => (ha.2.2.1 q hi).2 (writable.mp hw)

abbrev enterCall := jalrInst (-272)

theorem invoke (ha : admitted e m a) (he : Entry m a) (h : Live e a 20 u s)
    (ra : s.reg 1 = e.base + addr 16) (idx : s.reg 10 = addr a.validators)
    (ptr : s.reg 11 = addr a.table) (out : s.reg 12 = addr a.size) (zero : s.reg 13 = 0) :
    ∃ v t, Live e a 24 v t ∧ result m a (t.reg 10).toNat t.mem ∧
      Segment e u s v t (callEvent e :: nestedLog e a) := by
  have loc : s.reg 1 + (-272#12).signExtend 64 = target e := by
    rw [ra,show (-272#12).signExtend 64 = -272#64 by decide]; unfold target;bv_omega
  have even : (target e).toNat %2 = 0 := by have := ha.1.inner.aligned;omega
  have rt : lantern_zero_deltas.Retired e.canRead u s 4 enterCall :=
    lantern_zero_deltas.retireCall u s h.ready.agree h.ready.board (-272#12) (by rw [loc];exact even)
  obtain ⟨v,rt,bd,ag,sys⟩ := rt
  have step := step32 h.ready.agree h.ready.board h.ready.code 20 (by decide) (by decide)
    h.ready.pc enterCall (width20 _) (decode20 _ u h.ready.board) rt
  let b := {cpuPut (cpuAdvance s 4) 1 (e.base + addr 24) with pc := target e}
  have eq : cpuStep s enterCall = b := by
    change ({cpuPut (cpuAdvance s 4) 1 (s.pc+4#64) with
      pc := Sail.BitVec.update (s.reg 1 + (-272#12).signExtend 64) 0 0#1} : CPU) = _
    rw [loc,lantern_zero_deltas.sail_update_even _ even,h.ready.pc,BitVec.add_assoc];rfl
  change StateAgrees e.canRead v (cpuStep s enterCall) at ag
  rw [eq] at ag
  have same (k : Reg) (hk : k ≠ 1) : b.reg k = s.reg k :=
    putOther s 4 1 k (e.base + addr 24) hk
  have sp := (same 2 (by decide)).trans h.sp
  have mem : b.mem = s.mem := cpuPut_mem ..
  have memory : MemoryOK e a b.mem := mem.symm ▸ h.memory
  have ent := borrow (b:=b.mem) he (fun q hq =>
    (memory.outside q (fun hs => (ha.2.1.stackApart _ hs).2.1 hq)
      (fun hw => he.apart hq (writable.mpr hw))).trans (ha.2.1.memory q))
  have ret : b.reg 1 = e.base + addr 24 := putSelf s 4 1 _ (by decide)
  have valid := childValid ha he memory sp ag bd rfl ret
    ((same 10 (by decide)).trans idx) ((same 11 (by decide)).trans ptr)
    ((same 12 (by decide)).trans out) ((same 13 (by decide)).trans zero)
  let sub := nested e v b
  obtain ⟨run⟩ := SrLayout.replay sub b.mem a.plan valid ent
  let f := run.final
  have log : SrLayout.footprint sub a.plan = nestedLog e a := by
    apply List.map_congr_left
    intro x _
    exact Event.mk.injEq .. |>.mpr ⟨rfl,sp.trans (viewSp e).symm,rfl,rfl⟩
  have walk : SrLayout.SailWalk e.canRead v b f.sail f.cpu (nestedLog e a) := log ▸ run.walk
  have ok : MemoryOK e a f.cpu.mem := memory.modify ha (fun q hw =>
    run.frame q (fun hq => hw (writable.mp hq)))
  have returned : Returned sub f := run.returnAbi.1
  have held : Held e f.cpu := fun k hk ne =>
    (returned.2 k hk).trans ((same _ (distinct hk ne 1 (by decide))).trans (h.held _ hk ne))
  have sp' : f.cpu.reg 2 = low e := (returned.2 2 (by decide)).trans sp
  refine ⟨f.sail,f.cpu,⟨⟨returned.1.trans ret,clean ha ok.outside,run.agree,run.board⟩,sp',held,ok⟩,
    returns (m:=b.mem) (a:=a) run.written,?_,sys.trans run.returnAbi.2⟩
  · intro mf sf tail rest
    have ev : stepEvent false s enterCall = callEvent e := by
      change Event.mk s.pc (s.reg 2) [] (some (cpuStep s enterCall).pc) = _
      rw [eq,h.ready.pc,h.sp];rfl
    rw [List.cons_append,← ev]
    exact .step (Or.inr rfl) step eq.symm ag (leafWalk walk rest)


end Lantern.Proofs.RISCV64.StateCacheSize
