import LanternProofs.RISCV64.StateCacheInit.Frame
noncomputable section
namespace Lantern.Proofs.RISCV64.StateCacheInit

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.StateCacheInit
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)

open lantern_zero_deltas (csave crestore cimm cmove caddi wideAdd ret auipcInst jalrInst)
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

def plan (e : Env) (a : Args) (k : Bool) := a.plan (bottom e+16) k
def nestedLog (e : Env) (a : Args) (k : Bool) := SrLayout.footprint (view e) (plan e a k)
abbrev site (k : Bool) := if k then 72 else 24
abbrev link (k : Bool) := if k then 68 else 20
abbrev after (k : Bool) := if k then 76 else 28
abbrev rel (k : Bool) : BitVec 12 := if k then -356 else -308

def callEvent (e : Env) (k : Bool) : Event := ⟨e.base+addr (site k),low e,[],some (target e)⟩

theorem lowRange (ha : admitted e m a) : RAMWindow (low e) 48 ∧ (low e).toNat%16 = 0 := by
  have fit : 0x80000000 + 48 ≤ (e.cpu.reg 2#5).toNat ∧ (e.cpu.reg 2#5).toNat ≤ 0x100000000 := ha.2.1.stackRAM
  have al : (e.cpu.reg 2#5).toNat % 16 = 0 := ha.2.1.spAligned
  unfold RAMWindow low bottom top
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : (e.cpu.reg 2#5).toNat - 48 < 2^64)]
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

theorem childValid (ha : admitted e m a) (input : Entry m a) {k : Bool}
    (he : Lantern.Reference.SrLayout.Entry s.mem (plan e a k))
    (ok : Lantern.Reference.StateCacheInit.Ready a k) (mem : MemoryOK e a s.mem)
    (sp : s.reg 2 = low e)
    (ag : StateAgrees e.canRead u s) (bd : ScalarBoard u)
    (pc : s.pc = target e) (ra : s.reg 1 = e.base + addr (after k))
    (idx : s.reg 10 = addr a.validators) (ptr : s.reg 11 = addr a.table)
    (out : s.reg 12 = slot e 16) (zero : s.reg 13 = addr (plan e a k).trees) :
    SrLayout.admitted (nested e u s) s.mem (plan e a k) := by
  have low := lowRange ha
  have no (q : Addr) (hs : stack (nested e u s) q) : False := by
    change (s.reg 2).toNat - 0 ≤ q.toNat ∧ q.toNat < (s.reg 2).toNat at hs;omega
  refine ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,ha.1.readableRAM,rfl⟩,
    ⟨bd,ag,innerLoaded ha mem,ha.1.inner.mapped,fun _ => rfl,?_,by change 4 ≤ 8;decide,?_,?_,
      ?_,rfl,?_,?_,fun q hs => (no q hs).elim,?_,fun q hs => (no q hs).elim,fun q h => ha.2.1.readPerm q (.inl h),?_⟩,
    ha.2.2.2.1,ha.2.2.2.2.1,(slotGeom ha (n:=16) (by decide) (by decide)).1,?_⟩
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
    have pos : 0 < Lantern.Reference.SrLayout.header (plan e a k).rows := by
      unfold Lantern.Reference.SrLayout.header;omega
    have z : (plan e a k).trees < 2^64 := by
      by_cases h : (plan e a k).trees = 0
      · omega
      have := he.foot h
      have l : 24 < (plan e a k).need := (needBounds a).1
      omega
    unfold Fits at i o t
    omega
  · change (s.reg 2).toNat %16 = 0;rw [sp];exact low.2
  · change 0x80000000+0 ≤ (s.reg 2).toNat ∧ (s.reg 2).toNat ≤ 0x100000000
    rw [sp];have := low.1;unfold RAMWindow at this;omega
  · have placed : Placed (reloc e.base a) e.canRead e.base e.cpu.mem := ha.1.placed ▸ ha.2.1.placed
    change (s.reg 1).toNat%2 = 0
    rw [ra,pcNat placed (by cases k <;> decide)]
    have := placed.aligned;cases k <;> simp only [after,Bool.false_eq_true,ite_false,ite_true] <;> omega
  · intro q hw hi
    rcases writePlan (n:=bottom e+16) ok hw with g|g
    · exact (ha.2.2.1 q hi).1 (withinSlot ha (by decide) g)
    · exact (ha.2.2.1 q hi).2 g.2
  · intro q w
    rcases writePlan (n:=bottom e+16) ok w with g|g
    · exact ha.2.1.stackPerm q (withinSlot ha (by decide) g)
    · exact ha.2.1.writePerm q g.2
  · intro nz
    cases k
    · exact (nz rfl).elim
    have sz := ok rfl
    have count := needBounds a
    have fit := input.roomFit
    unfold Fits at fit
    change RAMWindow (addr (a.cache+24)) (if a.cache+24 = 0 then 0 else a.need-24)
    rw [ite_eq_right (by omega),← Lantern.Reference.SrLayout.addrPlus]
    exact ha.2.2.2.2.2.offset (by omega)

def Holds (e : Env) (m : Lantern.Reference.Memory) (a : Args) (k : Bool) (s t : CPU) :=
  if k then Prepared m a s.mem → result m a (t.reg 10).toNat t.mem
  else HoldsU64 t.mem (bottom e + 16) a.need ∧
    (∀ q, Writable a q → t.mem q = s.mem q) ∧
    (∀ n, n+8 ≤ 16 → read64Mem t.mem (slot e n) = read64Mem s.mem (slot e n))

abbrev enterCall (k : Bool) := jalrInst (rel k)

theorem invoke (ha : admitted e m a) (he : Entry m a) (k : Bool)
    (ready : Lantern.Reference.StateCacheInit.Ready a k) (h : Live e a (site k) u s)
    (ra : s.reg 1 = e.base + addr (link k)) (idx : s.reg 10 = addr a.validators)
    (ptr : s.reg 11 = addr a.table) (out : s.reg 12 = slot e 16) (zero : s.reg 13 = addr (plan e a k).trees) :
    ∃ v t, Live e a (after k) v t ∧ Holds e m a k s t ∧
      Segment e u s v t (callEvent e k :: nestedLog e a k) := by
  have loc : s.reg 1 + (rel k).signExtend 64 = target e := by
    rw [ra]
    unfold target
    cases k
    · change e.base + addr 20 + (-308#64) = _
      bv_omega
    · change e.base + addr 68 + (-356#64) = _
      bv_omega
  have even : (target e).toNat %2 = 0 := by have := ha.1.inner.aligned;omega
  have rt : lantern_zero_deltas.Retired e.canRead u s 4 (enterCall k) :=
    lantern_zero_deltas.retireCall u s h.ready.agree h.ready.board (rel k) (by rw [loc];exact even)
  obtain ⟨v,rt,bd,ag,sys⟩ := rt
  have wide : isRVC (half (reloc e.base a) (site k)) = false := by
    cases k
    · exact width24 _
    · exact width72 _
  have dec : Dec32 (reloc e.base a) u (site k) (enterCall k) := by
    cases k
    · exact decode24 _ _ h.ready.board
    · exact decode72 _ _ h.ready.board
  have step := step32 h.ready.agree h.ready.board h.ready.code (site k) (by cases k <;> decide)
    (by cases k <;> decide) h.ready.pc (enterCall k) wide dec rt
  let b := {cpuPut (cpuAdvance s 4) 1 (e.base + addr (after k)) with pc := target e}
  have eq : cpuStep s (enterCall k) = b := by
    change ({cpuPut (cpuAdvance s 4) 1 (s.pc+4#64) with
      pc := Sail.BitVec.update (s.reg 1 + (rel k).signExtend 64) 0 0#1} : CPU) = _
    rw [loc,lantern_zero_deltas.sail_update_even _ even,h.ready.pc,BitVec.add_assoc];cases k <;> rfl
  change StateAgrees e.canRead v (cpuStep s (enterCall k)) at ag
  rw [eq] at ag
  have same (g : Reg) (hk : g ≠ 1) : b.reg g = s.reg g :=
    putOther s 4 1 g (e.base + addr (after k)) hk
  have sp := (same 2 (by decide)).trans h.sp
  have mem : b.mem = s.mem := cpuPut_mem ..
  have memory : MemoryOK e a b.mem := mem.symm ▸ h.memory
  have ent := child (b:=b.mem) he (tempOK ha) ready (fun q hq =>
    (memory.outside q (fun hs => (ha.2.1.stackApart _ hs).2.1 (.inl hq))
      (he.inputApart hq)).trans (ha.2.1.memory q))
  have ret : b.reg 1 = e.base + addr (after k) := putSelf s 4 1 _ (by decide)
  have valid := childValid ha he ent ready memory sp ag bd rfl ret
    ((same 10 (by decide)).trans idx) ((same 11 (by decide)).trans ptr)
    ((same 12 (by decide)).trans out) ((same 13 (by decide)).trans zero)
  let sub := nested e v b
  obtain ⟨run⟩ := SrLayout.replay sub b.mem (plan e a k) valid ent
  let f := run.final
  have log : SrLayout.footprint sub (plan e a k) = nestedLog e a k := by
    apply List.map_congr_left
    intro x _
    exact Event.mk.injEq .. |>.mpr ⟨rfl,sp.trans (viewSp e).symm,rfl,rfl⟩
  have walk : SrLayout.SailWalk e.canRead v b f.sail f.cpu (nestedLog e a k) := log ▸ run.walk
  have ok : MemoryOK e a f.cpu.mem := by
    apply memory.modify ha
    intro q hw g
    apply run.frame
    intro w
    exact (writePlan (n:=bottom e+16) ready w).elim g (fun h => hw h.2)
  have left (q) (w : Writable a q) (nw : ¬Within (plan e a k).trees (plan e a k).extent q) :
      f.cpu.mem q = b.mem q := by
    apply run.frame
    rintro (g|g)
    · exact (tempOK ha).write _ g w
    · exact nw g
  have returned : Returned sub f := run.returnAbi.1
  have held : Held e f.cpu := fun k hk ne =>
    (returned.2 k hk).trans ((same _ (distinct hk ne 1 (by decide))).trans (h.held _ hk ne))
  have sp' : f.cpu.reg 2 = low e := (returned.2 2 (by decide)).trans sp
  refine ⟨f.sail,f.cpu,⟨⟨returned.1.trans ret,clean ha ok.outside,run.agree,run.board⟩,sp',held,ok⟩,
    ?_,?_,sys.trans run.returnAbi.2⟩
  · cases k
    · refine ⟨run.written.2.1,fun q w => (left q w (fun g => Nat.not_lt_zero _ g.2)).trans
        (congrFun mem q),?_⟩
      intro n hn
      rw [← mem]
      apply equalWord (by omega)
      intro q g
      apply run.frame
      rintro (hw|hw)
      · change Within (bottom e+16) 8 q at hw
        unfold Within at *;omega
      · exact Nat.not_lt_zero _ hw.2
    · intro p
      rw [← mem] at p
      apply success he (ready rfl) p run.written
      intro q w g
      apply left q w
      change ¬Within (a.cache+24) (if a.cache+24 = 0 then 0 else a.need-24) q
      rw [ite_eq_right (by omega)]
      exact g
  · intro mf sf tail rest
    have ev : stepEvent false s (enterCall k) = callEvent e k := by
      change Event.mk s.pc (s.reg 2) [] (some (cpuStep s (enterCall k)).pc) = _
      rw [eq,h.ready.pc,h.sp];rfl
    rw [List.cons_append,← ev]
    exact .step (Or.inr (by cases k <;> rfl)) step eq.symm ag (leafWalk walk rest)

end Lantern.Proofs.RISCV64.StateCacheInit
