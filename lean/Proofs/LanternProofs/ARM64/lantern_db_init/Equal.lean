import LanternProofs.ARM64.lantern_seen_size.TailOps
import LanternProofs.ARM64.lantern_store_size.Execution
import LanternReference.GetMaxPayloadGasLimit
import LanternProofs.DbInit
import LanternModels.ARM64.lantern_db_initImage
import LanternProofs.ARM64.lantern_app_store_slot.Loop

namespace Lantern.Proofs.ARM64.lantern_db_init

open Lantern.Proofs.DbSize
open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.DbInit
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6144

private abbrev contract := spec

abbrev stepBound (_ : Lantern.Reference.Memory) (a : Args) := 40+4*DbInit.words a
abbrev Shape := Preset
abbrev shape (a : Args) := a.preset
def words (_ : Shape) := lantern_db_init.words0
def lengthOf (_ : Shape) := 42

private abbrev field (dst base : Nat) (off : BitVec 64) : Instr :=
  .ldr .W64 .X64 false (r dst) (.Offset (r base) off)

private abbrev publish (src : Reg) (base : Nat) (off : BitVec 64) : Instr :=
  .str .X64 src (.Offset (r base) off)

abbrev loadRoots : Instr := .ldr .W64 .X64 false (r 9) (.Offset (r 0) 8)
abbrev zeroRoots : Instr := .cbz .W64 false (r 9) 156
abbrev priorRoot : Instr := .addSubImm .W64 .SUB (r 10) (r 9) 1 false
abbrev testAnd : Instr := .logicalShift .W64 .ANDS .xzr (r 9) (r 10) .LSL 0
abbrev invalidRoots : Instr := .bCond .NE 144
abbrev shiftHigh : Instr := .bitfield .W64 .UBFM (r 10) (r 9) 61 63
abbrev highRoots : Instr := .cbz .W64 true (r 10) 136
abbrev shiftLow : Instr := .bitfield .W64 .UBFM (r 12) (r 9) 61 60
abbrev loadSlots : Instr := .ldr .W64 .X64 false (r 10) (.Offset (r 0) 0)
abbrev loadStride : Instr := movZ 11 104
abbrev mulHigh : Instr := .dataProc3 .W64 .UMULH (r 13) (r 10) (r 11) .xzr
abbrev highSlots : Instr := .cbz .W64 true (r 13) 116
abbrev mulLow : Instr := .dataProc3 .W64 .MADD (r 10) (r 10) (r 11) .xzr
abbrev addParts : Instr := .addSubShift .W64 .ADDS (r 12) (r 12) (r 10) .LSL 0
abbrev highParts : Instr := .bCond .CS 104
abbrev addFixed : Instr := .addSubImm .W64 .ADDS (r 12) (r 12) 64 false
abbrev highFixed : Instr := .bCond .CS 96

def instruction (_ : Shape) : Nat → Instr
  | 0 => loadRoots
  | 1 => zeroRoots
  | 2 => priorRoot
  | 3 => testAnd
  | 4 => invalidRoots
  | 5 => shiftHigh
  | 6 => highRoots
  | 7 => shiftLow
  | 8 => loadSlots
  | 9 => loadStride
  | 10 => mulHigh
  | 11 => highSlots
  | 12 => mulLow
  | 13 => addParts
  | 14 => highParts
  | 15 => addFixed
  | 16 => highFixed
  | 17 => field 13 2 0
  | 18 => regOp .SUBS .xzr (r 13) (r 12)
  | 19 => .bCond .CC 76
  | 20 => field 13 1 0
  | 21 => publish (r 13) 2 8
  | 22 => publish (r 13) 2 16
  | 23 => movZ 11 64
  | 24 => publish (r 11) 2 24
  | 25 => field 13 0 0
  | 26 => publish (r 13) 2 32
  | 27 => immOp .ADD 10 10 64
  | 28 => publish (r 10) 2 40
  | 29 => publish (r 9) 2 48
  | 30 => immOp .ADD 10 2 56
  | 31 => immOp .SUB 12 12 56
  | 32 => publish .xzr 10 0
  | 33 => immOp .ADD 10 10 8
  | 34 => immOp .SUB 12 12 8
  | 35 => .cbz .W64 true (r 12) (-12)
  | 36 => movZ 0 0
  | 37 => retInst
  | 38 => movZ 0 1
  | 39 => retInst
  | 40 => movZ 0 4
  | 41 => retInst
  | _ => retInst

theorem decoded (p : Shape) (i : Fin (lengthOf p)) : decode (words p)[i.val]! = some (instruction p i.val) := by
  cases p <;> decide +revert

def program (e : Env) (p : Shape) : Program := .ofWords e.base (words p).toList

structure Image (e : Env) (p : Shape) : Prop where
  offset : e.entryOffset = 0
  size : e.textBytes = 4 * lengthOf p
  prog : e.prog = program e p
  mkEvent : e.mkEvent = event

def admitted (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Prop :=
  Image e (shape a) ∧ Admissible (argsList a) 0 (spec.readable m a) (spec.writable m a) e m

def floatingState (s : State) := (s.vregs, s.fpsr)

def machine : Lantern.Contract.Machine Args where
  Env := Env
  Final := State
  admissible := admitted
  stack := stack
  exec := Exec
  returned e f := Returned e f ∧ floatingState f = floatingState e.state
  samePublic := SamePublic

private theorem fetch {e : Env} {p : Shape} (h : Image e p) {s : State}
    (placed : e.prog.CodeLoaded s.mem) {i : Fin (lengthOf p)} (pc : s.pc = pcAt e i.val) :
    e.prog.fetchMem s.mem s.pc = some (instruction p i.val) := by
  rw [h.prog] at placed ⊢
  rw [pc, pcAt, program, fetch_word_at _ _ _ placed ⟨i.val, by cases p <;> exact i.isLt⟩]
  have ix : i.val < (words p).size := by cases p <;> exact i.isLt
  simpa only [getElem!_pos (words p) i.val ix] using decoded p i

private theorem getPS (s : State) (p : PState) (i : Nat) : get (s.setPState p) i = get s i := rfl

private theorem loadField (p : Program) (s : State) (dst base : Nat) (off : BitVec 64)
    (hc : s.mem.canRead (get s base + off) 8 = true) :
    p.evalInst (field dst base off) s =
      (put s dst (s.mem.read64 (get s base + off))).advancePC := by
  change s.mem.canRead (s.readReg64 (.gpr (BitVec.ofNat 5 base)) + off) 8 = true at hc
  simp [Program.evalInst, execInstWithSvc, execLdr, checkAddrSPAligned, checkRegSPAligned,
    evalAddrMode, AddrMode.baseReg, MemWidth.bytes, Memory.readSized, argReg, hc]
  rfl

private theorem codeAfterStore {e : Env} {p : Shape} (h : Image e p) {mem : Arm64.Memory} {out : Nat}
    (hf : Fits out 8) (v : BitVec 64) (apart : ∀ p, Within out 8 p → ¬image e p)
    (hc : e.prog.CodeLoaded mem) : e.prog.CodeLoaded (mem.write64 (addr out) v) := by
  rw [Program.CodeLoaded] at hc ⊢
  obtain ⟨hal, hfit, hcells⟩ := hc
  refine ⟨hal, hfit, fun i hi => ?_⟩
  obtain ⟨hread, hp, hl⟩ := hcells i hi
  have hsize : e.prog.code.length = 4 * lengthOf p := by
    rw [h.prog, program, ofWords_code_length]
    cases p <;> decide
  have hbase : e.prog.base = e.base := by rw [h.prog, program]; rfl
  have hout : ¬Within out 8 (e.prog.base + addr i) := fun hw => by
    apply apart _ hw
    rw [hbase, hsize] at hfit
    have hi' : i < 4 * lengthOf p := hsize ▸ hi
    unfold image Within
    rw [h.size, hbase, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
    omega
  refine ⟨?_, ?_, ?_⟩
  · rwa [read8_write64_outside _ out hf v _ hout]
  · rwa [perm_write64]
  · exact isLazyFree_write64_false _ _ _ _ hl

local instance : Inhabited Event := ⟨⟨0, 0, [], none⟩⟩

private abbrev Fragment (e : Env) (s t : State) (ev : Event) : Prop :=
  ∀ f events, DWalk e.prog e.mkEvent 0 t f events → DWalk e.prog e.mkEvent 0 s f (ev :: events)

private theorem one {e : Env} {s t : State} {ev : Event} {p : Shape} {i : Fin (lengthOf p)}
    (hi : Image e p) (hc : e.prog.CodeLoaded s.mem) (hr : s.status = .Running)
    (hp : s.pc = pcAt e i.val) (noRet : isReturn (instruction p i.val) = false)
    (noCall : isCall (instruction p i.val) = false)
    (step : e.prog.evalInst (instruction p i.val) s = t)
    (observed : event (instruction p i.val) s = ev) : Fragment e s t ev := by
  intro f events walk
  have hw := dwalk_flat_step (prog := e.prog) (mkEv := e.mkEvent) (t := f) (evs := events)
    hr (fetch hi hc hp) noRet noCall
  rw [step, show e.mkEvent (instruction p i.val) s = ev by rw [hi.mkEvent, observed]] at hw
  exact hw walk

private theorem canRead_of_perm_mono {m1 m2 : Arm64.Memory}
    (hp : ∀ p, m2.perm p = m1.perm p)
    (hl : ∀ p, m1.isLazyFree p = false → m2.isLazyFree p = false)
    (a : BitVec 64) (n : Nat) :
    m1.canRead a n = true → m2.canRead a n = true := by
  have hall : ∀ (f : Option Perm → Bool) (base : BitVec 64) (k : Nat),
      m2.allPerm f base k = m1.allPerm f base k := by
    intro f base k; induction k generalizing base with
    | zero => rfl
    | succ k ih => simp [Arm64.Memory.allPerm, hp, ih]
  have hallL : ∀ (base : BitVec 64) (k : Nat),
      m1.allNoLazyFree base k = true → m2.allNoLazyFree base k = true := by
    intro base k h1; induction k generalizing base with
    | zero => rfl
    | succ k ih =>
      simp only [Arm64.Memory.allNoLazyFree, Bool.and_eq_true, Bool.not_eq_true'] at h1 ⊢
      exact ⟨hl base h1.1, ih (base + 1#64) h1.2⟩
  intro h1; simp only [Arm64.Memory.canRead, Bool.and_eq_true] at h1 ⊢
  exact ⟨(hall _ _ _).trans h1.1, hallL a n h1.2⟩

private structure Stable (e : Env) (b : Arm64.Memory) : Prop where
  loaded : e.prog.CodeLoaded b
  perm : ∀ q, b.perm q = e.state.mem.perm q
  lazyOk : ∀ q, e.state.mem.isLazyFree q = false → b.isLazyFree q = false

private theorem uintRead (b : Arm64.Memory) (p : Nat) :
    b.read64 (addr p) = addr (u64At b.read8 p) := by
  apply BitVec.eq_of_toNat_eq
  rw [read64_toNat_eq_u64At b b.read8 (fun _ => rfl), BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (DbSize.u64At_lt b.read8 p)]

private structure Ready (e : Env) (_a : Args) (i : Nat) (s : State) : Prop where
  pc : s.pc = pcAt e i
  running : s.status = .Running
  mem : Stable e s.mem
  sp : s.sp = e.state.sp
  fp : floatingState s = floatingState e.state
  saved : ∀ k, 18 ≤ k → k ≤ 30 → get s k = get e.state k

def quiet (e : Env) (i : Nat) : Event := ⟨pcAt e i, e.state.sp, [], none⟩

def writeLog (e : Env) (i p : Nat) : Event :=
  ⟨pcAt e i,e.state.sp,[⟨true,addr p,8⟩],none⟩

def Runs (e : Env) (m : Lantern.Reference.Memory) (a : Args) (s : State)
    (log : List Event) : Prop :=
  ∃ f, DWalk e.prog e.mkEvent 0 s f log ∧ (machine.returned e f ∧ f.status = .Running ∧
      (∀ x, f.mem.perm x = e.state.mem.perm x) ∧
      (∀ x, e.state.mem.isLazyFree x = false → f.mem.isLazyFree x = false)) ∧
    Post m a (get f 0).toNat f.mem.read8

private theorem apartReg {k j : Nat} (lo : 18 ≤ k) (hi : k ≤ 30) (small : j < 18) :
    BitVec.ofNat 5 k ≠ BitVec.ofNat 5 j := by
  intro heq
  have h := congrArg BitVec.toNat heq
  simp only [BitVec.toNat_ofNat] at h
  omega

private theorem condCC (x y : BitVec 64) :
    ConditionHolds .CC (AddWithCarry64 x (~~~y) true).2 = decide (x < y) := by
  change (!(AddWithCarry64 x (~~~y) true).2.c) = _
  rw [subC]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, BitVec.lt_def, Nat.not_le]

private theorem condEQ (x y : BitVec 64) :
    ConditionHolds .EQ (AddWithCarry64 x (~~~y) true).2 = decide (x = y) := by
  simp only [ConditionHolds, subZ]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  bv_omega

def readLog (e : Env) (i p : Nat) : Event :=
  ⟨pcAt e i,e.state.sp,[⟨false,addr p,8⟩],none⟩

private theorem readStep {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {s : State} {i : Nat} (h : Ready e a i s)
    (dst base off p : Nat) (small : dst < 18)
    (hi : i < lengthOf (shape a)) (op : instruction (shape a) i = field dst base (addr off))
    (loc : get s base + addr off = addr p)
    (permit : ∀ j : Nat, j < 8 → Readable a (addr p + addr j)) :
    let b := (put s dst (addr (u64At s.mem.read8 p))).advancePC
    Fragment e s b (readLog e i p) ∧ Ready e a (i+1) b := by
  intro b
  have perm : s.mem.canRead (get s base + addr off) 8 = true := by
    rw [loc]
    apply canRead_of_perm_mono h.mem.perm h.mem.lazyOk
    exact canRead8_of_canRead1 _ _ (fun j hj => ha.2.readPerm _ (permit j hj))
  constructor
  · apply one (i := ⟨i,hi⟩) ha.1 h.mem.loaded h.running h.pc
    all_goals simp only [op]
    · rfl
    · rfl
    · rw [loadField _ _ _ _ _ perm,loc,uintRead]
    · exact Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,congrArg (fun p => [DataAccess.mk false p 8]) loc,rfl⟩
  · refine ⟨advancePcAt (s := put s dst _) h.pc,h.running,h.mem,h.sp,h.fp,?_⟩
    · intro j lo up
      simp only [b,getNext,getPutOther _ _ _ _ (apartReg lo up (show dst < 18 by omega)),h.saved j lo up]


private theorem logicalStep {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {s : State} {i : Nat} (h : Ready e a i s)
    (dst : Nat) (v : BitVec 64) (small : dst < 18)
    (hi : i < lengthOf (shape a)) (op : Instr) (hw : instruction (shape a) i = op)
    (heval : e.prog.evalInst op s = (put s dst v).advancePC)
    (hQuiet : event op s = quiet e i) (hx : isReturn op = false) (hy : isCall op = false) :
    let b := (put s dst v).advancePC
    Fragment e s b (quiet e i) ∧ Ready e a (i+1) b := by
  intro b
  constructor
  · apply one (i := ⟨i,hi⟩) ha.1 h.mem.loaded h.running h.pc
    all_goals simp only [hw]
    · exact hx
    · exact hy
    · exact heval
    · exact hQuiet
  · refine ⟨advancePcAt (s := put s dst _) h.pc,h.running,h.mem,h.sp,h.fp,?_⟩
    · intro j lo up
      simp only [b,getNext,getPutOther _ _ _ _ (apartReg lo up (show dst < 18 by omega)),h.saved j lo up]

private theorem Ready.jump {e : Env} {a : Args} {i j : Nat} {s : State}
    (h : Ready e a i s) (off : BitVec 64) (hoff : addr (4*i) + off = addr (4*j)) :
    Ready e a j (s.setPC (s.pc + off)) :=
  ⟨pcForward h.pc off hoff,h.running,h.mem,h.sp,h.fp,h.saved⟩

private theorem Ready.follow {e : Env} {a : Args} {i : Nat} {s : State}
    (h : Ready e a i s) : Ready e a (i+1) s.advancePC :=
  ⟨advancePcAt h.pc,h.running,h.mem,h.sp,h.fp,h.saved⟩

private theorem Ready.flags {e : Env} {a : Args} {i : Nat} {s : State} (h : Ready e a i s)
    (p : PState) : Ready e a (i+1) (s.setPState p).advancePC :=
  ⟨advancePcAt (s := s.setPState p) h.pc,h.running,h.mem,h.sp,h.fp,h.saved⟩

private theorem condLS (x y : BitVec 64) :
    ConditionHolds .LS (AddWithCarry64 x (~~~y) true).2 = decide (x.toNat ≤ y.toNat) := by
  simp only [ConditionHolds, subC, subZ]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true,Bool.not_eq_true',Bool.and_eq_false_iff, Bool.not_eq_false',
    decide_eq_false_iff_not,decide_eq_true_eq, beq_iff_eq]
  bv_omega

private theorem storeStep (p : Program) (s : State) (src : Reg) (base : Nat) (off : BitVec 64)
    (hc : s.mem.canWrite (get s base + off) 8 = true) :
    p.evalInst (publish src base off) s =
      (s.setMem (s.mem.write64 (get s base + off) (s.readReg64 src))).advancePC := by
  change s.mem.canWrite (s.readReg64 (.gpr (BitVec.ofNat 5 base)) + off) 8 = true at hc
  simp [Program.evalInst, publish, execInstWithSvc, execStr, checkAddrSPAligned, checkRegSPAligned,
    evalAddrMode, AddrMode.baseReg, MemWidth.bytes, Memory.writeSized, argReg, hc]
  rfl

private theorem emit {e : Env} {a : Args} {m : Lantern.Reference.Memory} (ha : admitted e m a)
    {b : State} (loaded : e.prog.CodeLoaded b.mem) (run : b.status = .Running) (sp : b.sp = e.state.sp)
    (k : Nat) (src : Reg) (base off p n : Nat) (small : k < lengthOf (shape a)) (pc : b.pc = pcAt e k)
    (op : instruction (shape a) k = publish src base (addr off)) (ptr : get b base + addr off = addr p)
    (value : b.readReg64 src = addr n) (bound : n < 2^64) (hf : Fits p 8)
    (perm : ∀ q, Writable a q → b.mem.canWrite q 1 = true)
    (allow : ∀ q, Within p 8 q → Writable a q) :
    let c := (b.setMem (b.mem.write64 (addr p) (addr n))).advancePC
    Fragment e b c (writeLog e k p) ∧ e.prog.CodeLoaded c.mem ∧ Write b.mem.read8 p n c.mem.read8 := by
  intro c
  have store : e.prog.evalInst (publish src base (addr off)) b = c := by
    have hc : b.mem.canWrite (get b base + addr off) 8 = true := by
      rw [ptr]
      exact canWrite8_of_canWrite1 _ _ (fun _ hj => perm _
        (allow _ (addr_within_sub hf (by decide : 0 + 8 ≤ 8) hj)))
    rw [storeStep _ _ _ _ _ hc,ptr,value]
  refine ⟨?_,codeAfterStore ha.1 hf _ (fun q h => ha.2.dataApart q (allow q h)) loaded,?_,?_⟩
  · apply one (i := ⟨k,small⟩) ha.1 loaded run pc
    all_goals simp only [op]
    · rfl
    · rfl
    · exact store
    · exact Event.mk.injEq .. |>.mpr ⟨pc,sp,congrArg (fun p => [DataAccess.mk true p 8]) ptr,rfl⟩
  · exact ⟨bound,(readLE_write64 b.mem p (addr n) hf).trans (Nat.mod_eq_of_lt bound)⟩
  · exact read8_write64_outside _ _ hf _

private theorem storeNext {e : Env} {a : Args} {m : Lantern.Reference.Memory} (ha : admitted e m a)
    {s : State} {k : Nat} (h : Ready e a k s) (src : Reg) (base off p n : Nat) (small : k < lengthOf (shape a))
    (op : instruction (shape a) k = publish src base (addr off))
    (ptr : get s base + addr off = addr p)
    (val : s.readReg64 src = addr n) (bound : n < 2^64) (fit : Fits p 8)
    (allow : ∀ q, Within p 8 q → Writable a q) :
    ∃ t, Fragment e s t (writeLog e k p) ∧ Ready e a (k+1) t ∧
      Write s.mem.read8 p n t.mem.read8 ∧ ∀ j, get t j = get s j := by
  have perm (q) (hw : Writable a q) : s.mem.canWrite q 1 = true := by
    simpa [Arm64.Memory.canWrite,Arm64.Memory.allPerm,h.mem.perm] using (ha.2.writePerm q hw).2
  obtain ⟨st,loaded,w⟩ := emit ha (b := s) h.mem.loaded h.running h.sp k src base off p n
    small h.pc op ptr val bound fit perm allow
  let t := (s.setMem (s.mem.write64 (addr p) (addr n))).advancePC
  refine ⟨t,st,⟨advancePcAt (s := s.setMem _) h.pc,h.running,⟨loaded,?_,?_⟩,h.sp,h.fp,h.saved⟩,
    w,fun _ => rfl⟩
  · intro q
    exact (perm_write64 _ _ _ _).trans (h.mem.perm q)
  · intro q hq
    exact isLazyFree_write64_false _ _ _ _ (h.mem.lazyOk q hq)

private theorem single {e : Env} {s t : State} {ev : Event} {p : Shape} {k : Nat}
    (hi : Image e p) (hc : e.prog.CodeLoaded s.mem) (hr : s.status = .Running)
    (hp : s.pc = pcAt e k) (lim : k < lengthOf p) (op : Instr)
    (eq : instruction p k = op)
    (noRet : isReturn op = false) (noCall : isCall op = false)
    (step : e.prog.evalInst op s = t) (observed : event op s = ev) : Fragment e s t ev := by
  apply one (i := ⟨k,lim⟩) hi hc hr hp
  all_goals simp only [eq];assumption
private theorem addrIn {x n i : Nat} (fit : Fits x n) (h : i < n) :
    Within x n (addr (x+i)) := by
  unfold Fits at fit
  unfold Within
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega
private theorem natEq (x y : Nat) (hx : x < 2^64) (hy : y < 2^64) :
    addr x = addr y ↔ x = y := by
  rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy]

structure Safe (e : Env) (a : Args) (l : List Event) (fuel : Nat) : Prop where
  sp : ∀ ev ∈ l, ev.low = e.state.sp
  silent : calls e l = []
  accesses : ∀ x ∈ l.flatMap Event.accesses,
    (∃ p n, (∀ j, j < n → Writable a (addr p+addr j)) ∧ x = ⟨true,addr p,n⟩) ∨
      (∃ p n, (∀ j, j < n → Readable a (addr p+addr j)) ∧ x = ⟨false,addr p,n⟩)
  steps : l.length ≤ fuel

private theorem Safe.add {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i : Nat) (xs : List DataAccess)
    (ok : ∀ x ∈ xs, (∃ p n, (∀ j, j < n → Writable a (addr p+addr j)) ∧ x = ⟨true,addr p,n⟩) ∨
      (∃ p n, (∀ j, j < n → Readable a (addr p+addr j)) ∧ x = ⟨false,addr p,n⟩)) :
    Safe e a (⟨pcAt e i,e.state.sp,xs,none⟩ :: l) (fuel+1) := by
  refine ⟨?_,?_,?_,Nat.succ_le_succ h.steps⟩
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · rfl
    · exact h.sp x hx
  · exact h.silent
  · intro x hx
    rw [List.flatMap_cons,List.mem_append] at hx
    exact hx.elim (ok x) (h.accesses x)

private theorem Safe.skip {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i : Nat) : Safe e a (quiet e i :: l) (fuel+1) :=
  h.add i [] (by simp)
private theorem Safe.io {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i : Nat) (w : Bool) (p n : Nat)
    (perm : ∀ j, j < n → if w then Writable a (addr p + addr j) else Readable a (addr p + addr j)) :
    Safe e a (⟨pcAt e i,e.state.sp,[⟨w,addr p,n⟩],none⟩ :: l) (fuel+1) := by
  apply h.add
  intro x hx
  obtain rfl := List.mem_singleton.mp hx
  cases w
  · exact .inr ⟨p,n,perm,rfl⟩
  · exact .inl ⟨p,n,perm,rfl⟩
private theorem Safe.raise {e : Env} {a : Args} {l : List Event} {u v : Nat}
    (h : Safe e a l u) (le : u ≤ v) : Safe e a l v :=
  ⟨h.sp,h.silent,h.accesses,Nat.le_trans h.steps le⟩


private theorem finish36 {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (ha : admitted e m a) (b : State) (h : Ready e a 36 b)
    (ok : Post m a 0 b.mem.read8) : Runs e m a b [quiet e 36, quiet e 37] := by
  have pc := h.pc
  have loaded : e.prog.CodeLoaded b.mem := h.mem.loaded
  let d := (put b 0 0).advancePC
  let f := d.setPC (ret e)
  have pd : d.pc = pcAt e 37 := advancePcAt (s := put b 0 0) pc
  have saved (k : Nat) (lo : 18 ≤ k) (up : k ≤ 30) : get d k = get e.state k := by
    have same : get b k = get b k := rfl
    simp only [d,getNext,getPutOther _ _ _ _ (apartReg lo up (by decide : 0 < 18)),same]
    exact h.saved k lo up
  have last : e.prog.evalInst retInst d = f := by
    rw [retStep,saved 30 (by decide) (by decide)]
    rfl
  have fetched := fetch (s := d) (i := ⟨37,by unfold lengthOf;decide⟩) ha.1 loaded pd
  rw [show instruction (shape a) 37 = retInst by rfl] at fetched
  have done := DWalk.last (s := d) (prog := e.prog) (mkEv := e.mkEvent) h.running
    fetched (by rfl) (by rw [last]; exact h.running)
  have obs : e.mkEvent retInst d = quiet e 37 := by
    rw [ha.1.mkEvent]
    exact Event.mk.injEq .. |>.mpr ⟨pd,h.sp,rfl,rfl⟩
  rw [last,obs] at done

  have third : Fragment e b d (quiet e 36) :=
    single ha.1 loaded h.running pc (by unfold lengthOf;decide) (movZ 0 0)
      (by rfl) rfl rfl
      (movZStep e.prog b 0 0) (Event.mk.injEq .. |>.mpr ⟨pc,h.sp,rfl,rfl⟩)
  refine ⟨f,third _ _ done,⟨⟨⟨rfl,h.sp,?_,?_⟩,h.fp⟩,h.running,?_,?_⟩,?_⟩
  · intro j lo up
    exact saved j (by omega) (by omega)
  · exact saved 18 (by decide) (by decide)
  · exact h.mem.perm
  · exact h.mem.lazyOk
  · simp only [f,d,getPc,getNext,getPutSame _ 0 _ (by decide)]
    exact ok


private theorem finish38 {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (ha : admitted e m a) (b : State) (h : Ready e a 38 b)
    (ok : Post m a 1 b.mem.read8) : Runs e m a b [quiet e 38, quiet e 39] := by
  have pc := h.pc
  have loaded : e.prog.CodeLoaded b.mem := h.mem.loaded
  let d := (put b 0 1).advancePC
  let f := d.setPC (ret e)
  have pd : d.pc = pcAt e 39 := advancePcAt (s := put b 0 1) pc
  have saved (k : Nat) (lo : 18 ≤ k) (up : k ≤ 30) : get d k = get e.state k := by
    have same : get b k = get b k := rfl
    simp only [d,getNext,getPutOther _ _ _ _ (apartReg lo up (by decide : 0 < 18)),same]
    exact h.saved k lo up
  have last : e.prog.evalInst retInst d = f := by
    rw [retStep,saved 30 (by decide) (by decide)]
    rfl
  have fetched := fetch (s := d) (i := ⟨39,by unfold lengthOf;decide⟩) ha.1 loaded pd
  rw [show instruction (shape a) 39 = retInst by rfl] at fetched
  have done := DWalk.last (s := d) (prog := e.prog) (mkEv := e.mkEvent) h.running
    fetched (by rfl) (by rw [last]; exact h.running)
  have obs : e.mkEvent retInst d = quiet e 39 := by
    rw [ha.1.mkEvent]
    exact Event.mk.injEq .. |>.mpr ⟨pd,h.sp,rfl,rfl⟩
  rw [last,obs] at done

  have third : Fragment e b d (quiet e 38) :=
    single ha.1 loaded h.running pc (by unfold lengthOf;decide) (movZ 0 1)
      (by rfl) rfl rfl
      (movZStep e.prog b 0 1) (Event.mk.injEq .. |>.mpr ⟨pc,h.sp,rfl,rfl⟩)
  refine ⟨f,third _ _ done,⟨⟨⟨rfl,h.sp,?_,?_⟩,h.fp⟩,h.running,?_,?_⟩,?_⟩
  · intro j lo up
    exact saved j (by omega) (by omega)
  · exact saved 18 (by decide) (by decide)
  · exact h.mem.perm
  · exact h.mem.lazyOk
  · simp only [f,d,getPc,getNext,getPutSame _ 0 _ (by decide)]
    exact ok


private theorem finish40 {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (ha : admitted e m a) (b : State) (h : Ready e a 40 b)
    (ok : Post m a 4 b.mem.read8) : Runs e m a b [quiet e 40, quiet e 41] := by
  have pc := h.pc
  have loaded : e.prog.CodeLoaded b.mem := h.mem.loaded
  let d := (put b 0 4).advancePC
  let f := d.setPC (ret e)
  have pd : d.pc = pcAt e 41 := advancePcAt (s := put b 0 4) pc
  have saved (k : Nat) (lo : 18 ≤ k) (up : k ≤ 30) : get d k = get e.state k := by
    have same : get b k = get b k := rfl
    simp only [d,getNext,getPutOther _ _ _ _ (apartReg lo up (by decide : 0 < 18)),same]
    exact h.saved k lo up
  have last : e.prog.evalInst retInst d = f := by
    rw [retStep,saved 30 (by decide) (by decide)]
    rfl
  have fetched := fetch (s := d) (i := ⟨41,by unfold lengthOf;decide⟩) ha.1 loaded pd
  rw [show instruction (shape a) 41 = retInst by rfl] at fetched
  have done := DWalk.last (s := d) (prog := e.prog) (mkEv := e.mkEvent) h.running
    fetched (by rfl) (by rw [last]; exact h.running)
  have obs : e.mkEvent retInst d = quiet e 41 := by
    rw [ha.1.mkEvent]
    exact Event.mk.injEq .. |>.mpr ⟨pd,h.sp,rfl,rfl⟩
  rw [last,obs] at done

  have third : Fragment e b d (quiet e 40) :=
    single ha.1 loaded h.running pc (by unfold lengthOf;decide) (movZ 0 4)
      (by rfl) rfl rfl
      (movZStep e.prog b 0 4) (Event.mk.injEq .. |>.mpr ⟨pc,h.sp,rfl,rfl⟩)
  refine ⟨f,third _ _ done,⟨⟨⟨rfl,h.sp,?_,?_⟩,h.fp⟩,h.running,?_,?_⟩,?_⟩
  · intro j lo up
    exact saved j (by omega) (by omega)
  · exact saved 18 (by decide) (by decide)
  · exact h.mem.perm
  · exact h.mem.lazyOk
  · simp only [f,d,getPc,getNext,getPutSame _ 0 _ (by decide)]
    exact ok


theorem zeroBranch (p : Program) (s : State) (nz : Bool) (reg : Nat) (disp : BitVec 64)
    (take : Bool) (hc : ((s.readReg64 (r reg) != 0) == nz) = take) :
    p.evalInst (.cbz .W64 nz (r reg) disp) s =
      s.setPC (if take then s.pc + disp else s.pc + 4) := by
  cases take <;> cases nz <;> simp_all [Program.evalInst, execInstWithSvc,
    State.readReg, State.advancePC, State.setPC, beq_iff_eq, bne_iff_ne]

theorem condBranch (p : Program) (s : State) (cc : CondCode) (disp : BitVec 64)
    (take : Bool) (hc : ConditionHolds cc s.pstate = take) :
    p.evalInst (.bCond cc disp) s = s.setPC (if take then s.pc + disp else s.pc + 4) := by
  cases take <;> simp [put,State.writeReg,Program.evalInst, execInstWithSvc, State.advancePC, State.setPC, hc]

theorem priorRootStep (p : Program) (s : State) :
    p.evalInst priorRoot s = (put s 10 (s.readReg64 (r 9) - 1)).advancePC := by
  have hh (v : BitVec 64) : (AddWithCarry64 v 18446744073709551614#64 true).1 = v - 1#64 := by
    simp only [AddWithCarry64, BitVec.truncate, BitVec.zeroExtend, ite_true]
    bv_omega
  simp [put,State.writeReg,Program.evalInst, execInstWithSvc, evalAddSub, State.readReg, hh]

theorem testAndStep (p : Program) (s : State) :
    p.evalInst testAnd s =
      (s.setPState ((evalLogical .W64 .ANDS (s.readReg64 (r 9)) (s.readReg64 (r 10)) s.pstate).2.getD
        s.pstate)).advancePC := by
  simp [put,State.writeReg,Program.evalInst, execInstWithSvc, shiftVal, shift64, evalLogical, State.readReg, State.writeReg, State.writeReg64]

theorem testZero (x y : BitVec 64) (p : PState) :
    ((evalLogical .W64 .ANDS x y p).2.getD p).z = decide (x &&& y = 0#64) := by
  by_cases h : x &&& y = 0#64 <;> simp [evalLogical, h]

theorem shiftHighStep (p : Program) (s : State) :
    p.evalInst shiftHigh s = (put s 10 (s.readReg64 (r 9) >>> 61)).advancePC := by
  have h (a b : BitVec 64) : evalBitfield .W64 .UBFM a b 61 63 = b >>> 61 := by
    simp [evalBitfield, show (BitfieldOp.UBFM == BitfieldOp.UBFM) = true from rfl]
  simp [put,State.writeReg,Program.evalInst, execInstWithSvc, State.readReg, h]

theorem shiftLowStep (p : Program) (s : State) :
    p.evalInst shiftLow s = (put s 12 (s.readReg64 (r 9) <<< 3)).advancePC := by
  have h (a b : BitVec 64) : evalBitfield .W64 .UBFM a b 61 60 = b <<< 3 := by
    simp [evalBitfield, show (BitfieldOp.UBFM == BitfieldOp.UBFM) = true from rfl]
  simp [put,State.writeReg,Program.evalInst, execInstWithSvc, State.readReg, h]

theorem moveStep (p : Program) (s : State) (reg : Nat) (v : BitVec 16) :
    p.evalInst (movZ reg v) s = (put s reg (v.zeroExtend 64)).advancePC := by
  simp [put,State.writeReg,Program.evalInst, execInstWithSvc]

theorem highStep (p : Program) (s : State) :
    p.evalInst mulHigh s = (put s 13
      ((((s.readReg64 (r 10)).zeroExtend 128 * (s.readReg64 (r 11)).zeroExtend 128) >>> 64).truncate 64)).advancePC := by
  simp [put,State.writeReg,Program.evalInst, execInstWithSvc]

theorem lowStep (p : Program) (s : State) :
    p.evalInst mulLow s = (put s 10 (s.readReg64 (r 10) * s.readReg64 (r 11))).advancePC := by
  simp [put,State.writeReg,Program.evalInst, execInstWithSvc, State.readReg64]

theorem addPartsStep (p : Program) (s : State) :
    p.evalInst addParts s =
      ((put s 12 (s.readReg64 (r 12) + s.readReg64 (r 10))).setPState
        (AddWithCarry64 (s.readReg64 (r 12)) (s.readReg64 (r 10)) false).2).advancePC := by
  simp [put,State.writeReg,Program.evalInst, execInstWithSvc, shiftVal, shift64, State.readReg, evalAddSub, addWithCarry64_false_res]

theorem addFixedStep (p : Program) (s : State) :
    p.evalInst addFixed s =
      ((put s 12 (s.readReg64 (r 12) + 64)).setPState
        (AddWithCarry64 (s.readReg64 (r 12)) 64 false).2).advancePC := by
  simp [put,State.writeReg,Program.evalInst, execInstWithSvc, State.readReg, evalAddSub, addWithCarry64_false_res]


private theorem roomPermissions (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : Entry m a) (ha : admitted e m a) {off : Nat} (hoff : off + 8 ≤ 16) :
    e.state.mem.canRead (addr (a.room + off)) 8 = true := by
  apply canRead8_of_canRead1
  intro j hj
  apply ha.2.readPerm
  rw [← BitVec.ofNat_add, Nat.add_assoc]
  exact Or.inl (addrIn he.roomFit (by omega))

def wipe (e : Env) (a : Args) (i : Nat) : Nat → List Event
  | 0 => [quiet e 36,quiet e 37]
  | n+1 => writeLog e 32 (base a+i) :: quiet e 33 :: quiet e 34 :: quiet e 35 :: wipe e a (i+8) n

def check (e : Env) (a : Args) :=
  readLog e 17 (a.db) :: quiet e 18 :: quiet e 19 :: if a.extent < need a then [quiet e 38,quiet e 39] else
  readLog e 20 (a.slot) :: writeLog e 21 (a.db+8) :: writeLog e 22 (a.db+16) :: quiet e 23 :: writeLog e 24 (a.db+24) :: readLog e 25 (a.room) :: writeLog e 26 (a.db+32) :: quiet e 27 :: writeLog e 28 (a.db+40) :: writeLog e 29 (a.db+48) :: quiet e 30 :: quiet e 31 :: wipe e a 0 (DbInit.words a)

def trace (e : Env) (a : Args) : Exit → List Event
  | .zeroRoots => readLog e 0 (a.room+8) :: quiet e 1 :: [quiet e 40,quiet e 41]
  | .invalidRoots => readLog e 0 (a.room+8) :: quiet e 1 :: quiet e 2 :: quiet e 3 :: quiet e 4 :: [quiet e 40,quiet e 41]
  | .rootOverflow => readLog e 0 (a.room+8) :: quiet e 1 :: quiet e 2 :: quiet e 3 :: quiet e 4 :: quiet e 5 :: quiet e 6 :: [quiet e 40,quiet e 41]
  | .slotOverflow => readLog e 0 (a.room+8) :: quiet e 1 :: quiet e 2 :: quiet e 3 :: quiet e 4 :: quiet e 5 :: quiet e 6 :: quiet e 7 :: readLog e 8 (a.room) :: quiet e 9 :: quiet e 10 :: quiet e 11 :: [quiet e 40,quiet e 41]
  | .partsOverflow => readLog e 0 (a.room+8) :: quiet e 1 :: quiet e 2 :: quiet e 3 :: quiet e 4 :: quiet e 5 :: quiet e 6 :: quiet e 7 :: readLog e 8 (a.room) :: quiet e 9 :: quiet e 10 :: quiet e 11 :: quiet e 12 :: quiet e 13 :: quiet e 14 :: [quiet e 40,quiet e 41]
  | .fixedOverflow => readLog e 0 (a.room+8) :: quiet e 1 :: quiet e 2 :: quiet e 3 :: quiet e 4 :: quiet e 5 :: quiet e 6 :: quiet e 7 :: readLog e 8 (a.room) :: quiet e 9 :: quiet e 10 :: quiet e 11 :: quiet e 12 :: quiet e 13 :: quiet e 14 :: quiet e 15 :: quiet e 16 :: [quiet e 40,quiet e 41]
  | .success => readLog e 0 (a.room+8) :: quiet e 1 :: quiet e 2 :: quiet e 3 :: quiet e 4 :: quiet e 5 :: quiet e 6 :: quiet e 7 :: readLog e 8 (a.room) :: quiet e 9 :: quiet e 10 :: quiet e 11 :: quiet e 12 :: quiet e 13 :: quiet e 14 :: quiet e 15 :: quiet e 16 :: check e a

def footprint (e : Env) (_m : Lantern.Reference.Memory) (a : Args) := trace e a (exitFor a.slots a.roots)

theorem safety (e : Env) (m : Lantern.Reference.Memory) (a : Args) (he : Entry m a) :
    Safe e a (footprint e m a) (stepBound m a) := by
  have nil : Safe e a [] 0 := ⟨by simp,rfl,by simp,by simp⟩
  have hb := he.bounds
  have hz := sizes a
  have ok (n i : Nat) (len : i+8*n = bytes a) (fit : need a ≤ a.extent) :
      Safe e a (wipe e a i n) (2+4*n) := by
    induction n generalizing i with
    | zero => exact (nil.skip 37).skip 36
    | succ n ih =>
      have tail := ih (i+8) (by omega)
      exact ((((tail.skip 35).skip 34).skip 33).io 32 true (base a+i) 8 (fun j hj => by change Writable a _;rw [← BitVec.ofNat_add];unfold Writable Within;unfold base;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega)).raise (by omega)
  have tail : Safe e a (check e a) (17+4*DbInit.words a) := by
    unfold check
    split
    · exact (((((nil.skip 39).skip 38).skip 19).skip 18).io 17 false (a.db) 8 (fun j hj => by change Readable a _;rw [← BitVec.ofNat_add];unfold Readable Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega)).raise (by omega)
    · have rest := ok (DbInit.words a) 0 (by omega) (by omega)
      exact (((((((((((((((rest.skip 31).skip 30).io 29 true (a.db+48) 8 (fun j hj => by change Writable a _;rw [← BitVec.ofNat_add];unfold Writable Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega)).io 28 true (a.db+40) 8 (fun j hj => by change Writable a _;rw [← BitVec.ofNat_add];unfold Writable Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega)).skip 27).io 26 true (a.db+32) 8 (fun j hj => by change Writable a _;rw [← BitVec.ofNat_add];unfold Writable Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega)).io 25 false (a.room) 8 (fun j hj => by change Readable a _;rw [← BitVec.ofNat_add];unfold Readable Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega)).io 24 true (a.db+24) 8 (fun j hj => by change Writable a _;rw [← BitVec.ofNat_add];unfold Writable Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega)).skip 23).io 22 true (a.db+16) 8 (fun j hj => by change Writable a _;rw [← BitVec.ofNat_add];unfold Writable Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega)).io 21 true (a.db+8) 8 (fun j hj => by change Writable a _;rw [← BitVec.ofNat_add];unfold Writable Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega)).io 20 false (a.slot) 8 (fun j hj => by change Readable a _;rw [← BitVec.ofNat_add];unfold Readable Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega)).skip 19).skip 18).io 17 false (a.db) 8 (fun j hj => by change Readable a _;rw [← BitVec.ofNat_add];unfold Readable Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega)).raise (by omega)
  unfold footprint stepBound
  cases exitFor a.slots a.roots with
  | zeroRoots => exact ((((nil.skip 41).skip 40).skip 1).io 0 false (a.room+8) 8 (fun j hj => by change Readable a _;rw [← BitVec.ofNat_add];unfold Readable Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega)).raise (by omega)
  | invalidRoots => exact (((((((nil.skip 41).skip 40).skip 4).skip 3).skip 2).skip 1).io 0 false (a.room+8) 8 (fun j hj => by change Readable a _;rw [← BitVec.ofNat_add];unfold Readable Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega)).raise (by omega)
  | rootOverflow => exact (((((((((nil.skip 41).skip 40).skip 6).skip 5).skip 4).skip 3).skip 2).skip 1).io 0 false (a.room+8) 8 (fun j hj => by change Readable a _;rw [← BitVec.ofNat_add];unfold Readable Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega)).raise (by omega)
  | slotOverflow => exact ((((((((((((((nil.skip 41).skip 40).skip 11).skip 10).skip 9).io 8 false (a.room) 8 (fun j hj => by change Readable a _;rw [← BitVec.ofNat_add];unfold Readable Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega)).skip 7).skip 6).skip 5).skip 4).skip 3).skip 2).skip 1).io 0 false (a.room+8) 8 (fun j hj => by change Readable a _;rw [← BitVec.ofNat_add];unfold Readable Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega)).raise (by omega)
  | partsOverflow => exact (((((((((((((((((nil.skip 41).skip 40).skip 14).skip 13).skip 12).skip 11).skip 10).skip 9).io 8 false (a.room) 8 (fun j hj => by change Readable a _;rw [← BitVec.ofNat_add];unfold Readable Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega)).skip 7).skip 6).skip 5).skip 4).skip 3).skip 2).skip 1).io 0 false (a.room+8) 8 (fun j hj => by change Readable a _;rw [← BitVec.ofNat_add];unfold Readable Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega)).raise (by omega)
  | fixedOverflow => exact (((((((((((((((((((nil.skip 41).skip 40).skip 16).skip 15).skip 14).skip 13).skip 12).skip 11).skip 10).skip 9).io 8 false (a.room) 8 (fun j hj => by change Readable a _;rw [← BitVec.ofNat_add];unfold Readable Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega)).skip 7).skip 6).skip 5).skip 4).skip 3).skip 2).skip 1).io 0 false (a.room+8) 8 (fun j hj => by change Readable a _;rw [← BitVec.ofNat_add];unfold Readable Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega)).raise (by omega)
  | success => exact (((((((((((((((((tail.skip 16).skip 15).skip 14).skip 13).skip 12).skip 11).skip 10).skip 9).io 8 false (a.room) 8 (fun j hj => by change Readable a _;rw [← BitVec.ofNat_add];unfold Readable Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega)).skip 7).skip 6).skip 5).skip 4).skip 3).skip 2).skip 1).io 0 false (a.room+8) 8 (fun j hj => by change Readable a _;rw [← BitVec.ofNat_add];unfold Readable Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega)).raise (by omega)

private theorem thenRun {e : Env} {a : Args} {m : Lantern.Reference.Memory} {b t : State}
    {ev : Event} {l : List Event} (st : Fragment e b t ev) (rest : Runs e m a t l) :
    Runs e m a b (ev :: l) := by
  obtain ⟨f,walk,post⟩ := rest
  exact ⟨f,st _ _ walk,post⟩

private theorem clearLoop {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (ha : admitted e m a) (he : Entry m a) (ok : valid a) (fit : need a ≤ a.extent)
    (n i : Nat) (len : i+8*(n+1) = bytes a)
    (s32 : State) (H32 : Ready e a 32 s32) (done : Cleared m a i s32.mem.read8)
    (ptr : get s32 10 = addr (base a+i)) (cnt : get s32 12 = addr (8*(n+1))) :
    Runs e m a s32 (wipe e a i (n+1)) := by
  have hb := he.bounds
  have hz := sizes a
  obtain ⟨s33,step32,H33,wr,x⟩ := storeNext ha H32 .xzr 10 0 (base a+i) 0
    (by unfold lengthOf;decide) rfl (by rw [ptr];exact BitVec.add_zero _) rfl (by decide)
    (by unfold Fits base;omega) (by intro q hq;unfold Within base at hq;unfold Writable Within;omega)
  have next := done.word he fit wr
  let s34 := (put s33 10 (addr (base a+(i+8)))).advancePC
  obtain ⟨step33,H34⟩ := logicalStep ha (s := s33) H33 10 (addr (base a+(i+8)))
    (by decide) (by unfold lengthOf;decide) (immOp .ADD 10 10 8) rfl (by
      change (put s33 10 (AddWithCarry64 (get s33 10) 8 false).1).advancePC = _
      rw [addWithCarry64_false_res,x,ptr,← Nat.add_assoc];change (put s33 10 (addr (base a+i) + addr 8)).advancePC = _;rw [← BitVec.ofNat_add])
    (Event.mk.injEq .. |>.mpr ⟨H33.pc,H33.sp,rfl,rfl⟩) rfl rfl
  let s35 := (put s34 12 (addr (8*n))).advancePC
  obtain ⟨step34,H35⟩ := logicalStep ha (s := s34) H34 12 (addr (8*n))
    (by decide) (by unfold lengthOf;decide) (immOp .SUB 12 12 8) rfl (by
      change (put s34 12 (AddWithCarry64 (get s34 12) (~~~8) true).1).advancePC = _
      rw [subResult,show get s34 12 = addr (8*(n+1)) from (x 12).trans cnt,
        show 8*(n+1) = 8*n+8 by omega];unfold addr;rw [BitVec.ofNat_add];simp [BitVec.add_sub_cancel])
    (Event.mk.injEq .. |>.mpr ⟨H34.pc,H34.sp,rfl,rfl⟩) rfl rfl
  have step35 : Fragment e s35 (s35.setPC (s35.pc + if n = 0 then 4 else -12)) (quiet e 35) :=
    single ha.1 H35.mem.loaded H35.running H35.pc (by unfold lengthOf;decide)
      (.cbz .W64 true (r 12) (-12)) rfl rfl rfl (by
        have eq : ((s35.readReg64 (r 12) != 0) == true) = decide (n ≠ 0) := by
          change ((addr (8*n) != 0) == true) = _
          apply Bool.eq_iff_iff.mpr; simp [bne_iff_ne, addr_zero_iff (show 8*n < 2^64 by omega)];omega
        rw [zeroBranch _ _ _ _ _ _ eq]
        by_cases hn : n = 0 <;> simp [hn]) (Event.mk.injEq .. |>.mpr ⟨H35.pc,H35.sp,rfl,rfl⟩)
  rw [wipe]
  refine thenRun step32 (thenRun step33 (thenRun step34 (thenRun step35 ?_)))
  cases n with
  | zero =>
    rw [ite_eq_left rfl]
    rw [show i+8 = bytes a by omega] at next
    exact finish36 ha _ (H35.jump 4 rfl) (next.done he ok fit)
  | succ n =>
    rw [ite_eq_right (by omega)]
    exact clearLoop ha he ok fit n (i+8) (by omega) _ (H35.jump (-12) rfl) next rfl rfl
termination_by n
private theorem fill {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (ha : admitted e m a) (he : Entry m a) (ok : valid a) (fit : need a ≤ a.extent)
    (s20 : State) (H20 : Ready e a 20 s20) (mem : s20.mem.read8 = m)
    (room : get s20 0 = addr a.room) (slot : get s20 1 = addr a.slot)
    (db : get s20 2 = addr a.db) (roots : get s20 9 = addr a.roots)
    (part : get s20 10 = addr (a.slots*104)) (sz : get s20 12 = addr (need a)) :
    Runs e m a s20 (readLog e 20 (a.slot) :: writeLog e 21 (a.db+8) :: writeLog e 22 (a.db+16) :: quiet e 23 :: writeLog e 24 (a.db+24) :: readLog e 25 (a.room) :: writeLog e 26 (a.db+32) :: quiet e 27 :: writeLog e 28 (a.db+40) :: writeLog e 29 (a.db+48) :: quiet e 30 :: quiet e 31 :: wipe e a 0 (DbInit.words a)) := by
  have hb := he.bounds
  have hz := sizes a
  have h8 : Filled m a 8 s20.mem.read8 := mem.symm ▸ DbInit.initial m a
  let s21 := (put s20 13 (addr (u64At s20.mem.read8 a.slot))).advancePC
  obtain ⟨step20,H21⟩ := readStep ha (s := s20) H20 13 1 0 a.slot (by decide)
    (by unfold lengthOf;decide) rfl (by rw [show get s20 1 = addr a.slot from slot];exact BitVec.add_zero _)
    (by intro j hj;rw [← BitVec.ofNat_add];unfold Readable Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega)
  have val21 : u64At s20.mem.read8 a.slot = a.first := by rw [mem,he.firstEq]
  obtain ⟨s22,step21,H22,wr21,x21⟩ := storeNext ha (s := s21) H21 (r 13) 2 8 (a.db+8) (a.first)
    (by unfold lengthOf;decide) rfl (by rw [show get s21 2 = addr a.db from db,← BitVec.ofNat_add])
    (congrArg addr val21) (by omega) (by unfold Fits;omega) (by intro q hq;unfold Within at hq;unfold Writable Within;omega)
  have h16 := h8.write he fit (by decide) (by decide) (by decide) wr21
  obtain ⟨s23,step22,H23,wr22,x22⟩ := storeNext ha (s := s22) H22 (r 13) 2 16 (a.db+16) (a.first)
    (by unfold lengthOf;decide) rfl (by rw [show get s22 2 = addr a.db from (x21 2).trans (db),← BitVec.ofNat_add])
    ((x21 13).trans (congrArg addr val21)) (by omega) (by unfold Fits;omega) (by intro q hq;unfold Within at hq;unfold Writable Within;omega)
  have h24 := h16.write he fit (by decide) (by decide) (by decide) wr22
  let s24 := (put s23 11 (addr 64)).advancePC
  obtain ⟨step23,H24⟩ := logicalStep ha (s := s23) H23 11 (addr 64)
    (by decide) (by unfold lengthOf;decide) (movZ 11 64) rfl (by
      exact movZStep e.prog s23 11 64)
    (Event.mk.injEq .. |>.mpr ⟨H23.pc,H23.sp,rfl,rfl⟩) rfl rfl
  obtain ⟨s25,step24,H25,wr24,x24⟩ := storeNext ha (s := s24) H24 (r 11) 2 24 (a.db+24) (64)
    (by unfold lengthOf;decide) rfl (by rw [show get s24 2 = addr a.db from (x22 2).trans ((x21 2).trans (db)),← BitVec.ofNat_add])
    (rfl) (by omega) (by unfold Fits;omega) (by intro q hq;unfold Within at hq;unfold Writable Within;omega)
  have h32 := h24.write he fit (by decide) (by decide) (by decide) wr24
  let s26 := (put s25 13 (addr (u64At s25.mem.read8 a.room))).advancePC
  obtain ⟨step25,H26⟩ := readStep ha (s := s25) H25 13 0 0 a.room (by decide)
    (by unfold lengthOf;decide) rfl (by rw [show get s25 0 = addr a.room from (x24 0).trans ((x22 0).trans ((x21 0).trans (room)))];exact BitVec.add_zero _)
    (by intro j hj;rw [← BitVec.ofNat_add];unfold Readable Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega)
  have val26 : u64At s25.mem.read8 a.room = a.slots := (roomRead he (h32.unchanged fit (by decide))).1
  obtain ⟨s27,step26,H27,wr26,x26⟩ := storeNext ha (s := s26) H26 (r 13) 2 32 (a.db+32) (a.slots)
    (by unfold lengthOf;decide) rfl (by rw [show get s26 2 = addr a.db from (x24 2).trans ((x22 2).trans ((x21 2).trans (db))),← BitVec.ofNat_add])
    (congrArg addr val26) (by omega) (by unfold Fits;omega) (by intro q hq;unfold Within at hq;unfold Writable Within;omega)
  have h40 := h32.write he fit (by decide) (by decide) (by decide) wr26
  let s28 := (put s27 10 (addr (rootAt a))).advancePC
  obtain ⟨step27,H28⟩ := logicalStep ha (s := s27) H27 10 (addr (rootAt a))
    (by decide) (by unfold lengthOf;decide) (immOp .ADD 10 10 64) rfl (by
      change (put s27 10 (AddWithCarry64 (get s27 10) 64 false).1).advancePC = _
      rw [addWithCarry64_false_res,show get s27 10 = addr (a.slots*104) from (x26 10).trans ((x24 10).trans ((x22 10).trans ((x21 10).trans (part))))]
      unfold rootAt addr;rw [BitVec.ofNat_add];rfl)
    (Event.mk.injEq .. |>.mpr ⟨H27.pc,H27.sp,rfl,rfl⟩) rfl rfl
  obtain ⟨s29,step28,H29,wr28,x28⟩ := storeNext ha (s := s28) H28 (r 10) 2 40 (a.db+40) (rootAt a)
    (by unfold lengthOf;decide) rfl (by rw [show get s28 2 = addr a.db from (x26 2).trans ((x24 2).trans ((x22 2).trans ((x21 2).trans (db)))),← BitVec.ofNat_add])
    (rfl) (by omega) (by unfold Fits;omega) (by intro q hq;unfold Within at hq;unfold Writable Within;omega)
  have h48 := h40.write he fit (by decide) (by decide) (by decide) wr28
  obtain ⟨s30,step29,H30,wr29,x29⟩ := storeNext ha (s := s29) H29 (r 9) 2 48 (a.db+48) (a.roots)
    (by unfold lengthOf;decide) rfl (by rw [show get s29 2 = addr a.db from (x28 2).trans ((x26 2).trans ((x24 2).trans ((x22 2).trans ((x21 2).trans (db))))),← BitVec.ofNat_add])
    ((x28 9).trans ((x26 9).trans ((x24 9).trans ((x22 9).trans ((x21 9).trans (roots)))))) (by omega) (by unfold Fits;omega) (by intro q hq;unfold Within at hq;unfold Writable Within;omega)
  have h56 := h48.write he fit (by decide) (by decide) (by decide) wr29
  let s31 := (put s30 10 (addr (base a))).advancePC
  obtain ⟨step30,H31⟩ := logicalStep ha (s := s30) H30 10 (addr (base a))
    (by decide) (by unfold lengthOf;decide) (immOp .ADD 10 2 56) rfl (by
      change (put s30 10 (AddWithCarry64 (get s30 2) 56 false).1).advancePC = _
      rw [addWithCarry64_false_res,show get s30 2 = addr a.db from (x29 2).trans ((x28 2).trans ((x26 2).trans ((x24 2).trans ((x22 2).trans ((x21 2).trans (db))))))]
      unfold base addr;rw [BitVec.ofNat_add];rfl)
    (Event.mk.injEq .. |>.mpr ⟨H30.pc,H30.sp,rfl,rfl⟩) rfl rfl
  let s32 := (put s31 12 (addr (bytes a))).advancePC
  obtain ⟨step31,H32⟩ := logicalStep ha (s := s31) H31 12 (addr (bytes a))
    (by decide) (by unfold lengthOf;decide) (immOp .SUB 12 12 56) rfl (by
      change (put s31 12 (AddWithCarry64 (get s31 12) (~~~56) true).1).advancePC = _
      rw [subResult,show get s31 12 = addr (need a) from (x29 12).trans ((x28 12).trans ((x26 12).trans ((x24 12).trans ((x22 12).trans ((x21 12).trans (sz)))))),show need a = bytes a+56 by omega]
      unfold addr;rw [BitVec.ofNat_add];simp [BitVec.add_sub_cancel])
    (Event.mk.injEq .. |>.mpr ⟨H31.pc,H31.sp,rfl,rfl⟩) rfl rfl
  have run : Runs e m a s32 (wipe e a 0 (DbInit.words a)) := by
    generalize hh : DbInit.words a = n
    cases n with
    | zero => omega
    | succ n =>
      exact clearLoop ha he ok fit n 0 (by omega) s32 H32 (h56.ready he) rfl
        (by rw [show 8*(n+1) = bytes a by omega];rfl)
  exact thenRun step20 (thenRun step21 (thenRun step22 (thenRun step23 (thenRun step24 (thenRun step25 (thenRun step26 (thenRun step27 (thenRun step28 (thenRun step29 (thenRun step30 (thenRun step31 (run))))))))))))

private theorem capacityCheck {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (ha : admitted e m a) (he : Entry m a) (ok : valid a)
    (s17 : State) (H17 : Ready e a 17 s17) (mem : s17.mem.read8 = m)
    (room : get s17 0 = addr a.room) (slot : get s17 1 = addr a.slot)
    (db : get s17 2 = addr a.db) (roots : get s17 9 = addr a.roots)
    (part : get s17 10 = addr (a.slots*104)) (sz : get s17 12 = addr (need a)) :
    Runs e m a s17 (check e a) := by
  have hb := he.bounds
  have bound : need a < 2^64 := ok.2
  let s18 := (put s17 13 (addr (u64At s17.mem.read8 a.db))).advancePC
  obtain ⟨step17,H18⟩ := readStep ha (s := s17) H17 13 2 0 a.db (by decide)
    (by unfold lengthOf;decide) rfl (by rw [show get s17 2 = addr a.db from db];exact BitVec.add_zero _)
    (by intro j hj;rw [← BitVec.ofNat_add];unfold Readable Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega)
  have val18 : u64At s17.mem.read8 a.db = a.extent := by rw [mem,he.sizeEq]
  let flags := (AddWithCarry64 (addr a.extent) (~~~addr (need a)) true).2
  let s19 := (s18.setPState flags).advancePC
  have step18 : Fragment e s18 s19 (quiet e 18) :=
    single ha.1 H18.mem.loaded H18.running H18.pc (by unfold lengthOf;decide)
      (regOp .SUBS .xzr (r 13) (r 12)) rfl rfl rfl (by
        rw [cmpStep,show get s18 13 = addr a.extent from congrArg addr val18,
          show get s18 12 = addr (need a) from sz] <;> rfl) (Event.mk.injEq .. |>.mpr ⟨H18.pc,H18.sp,rfl,rfl⟩)
  have H19 : Ready e a 19 s19 := H18.flags flags
  have step19 : Fragment e s19 (if a.extent < need a then s19.setPC (s19.pc+76) else s19.advancePC) (quiet e 19) :=
    single ha.1 H19.mem.loaded H19.running H19.pc (by unfold lengthOf;decide)
      (.bCond .CC 76) rfl rfl rfl (by
        change (if ConditionHolds .CC flags then s19.setPC (s19.pc+76) else s19.advancePC) = _
        simp only [flags,condCC,BitVec.lt_def,decide_eq_true_eq,addr_exact bound,addr_exact (show a.extent < 2^64 by omega)]) (Event.mk.injEq .. |>.mpr ⟨H19.pc,H19.sp,rfl,rfl⟩)
  unfold check
  refine thenRun step17 (thenRun step18 (thenRun step19 ?_))
  by_cases h : a.extent < need a
  · rw [ite_eq_left h,ite_eq_left h]
    apply finish38 ha _ (H19.jump 76 rfl)
    change Post m a 1 s17.mem.read8
    rw [mem];exact tooSmall he ok h
  · rw [ite_eq_right h,ite_eq_right h]
    exact fill ha he ok (by omega) _ H19.follow mem room slot db roots part sz

def atOffset (e : Env) (a : Args) (off : Nat) : Event :=
  ⟨e.base + addr off, e.state.sp,
    match off with
    | 0 => [⟨false, addr (a.room + 8), 8⟩]
    | 32 => [⟨false, addr a.room, 8⟩]
    | _ => [], none⟩


set_option maxHeartbeats 8000000 in
theorem execution (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : Entry m a) (ha : admitted e m a) : Runs e m a e.state (footprint e m a) := by
  have mem : e.state.mem.read8 = m := funext ha.2.memory
  have hb := he.bounds
  have h₁ : get e.state 1 = addr a.slot := ha.2.argRegs 1 (by simp [argsList])
  have h₂ : get e.state 2 = addr a.db := ha.2.argRegs 2 (by simp [argsList])
  have hm := ha.1
  have hav := ha.2
  let b := e.state
  let slots := a.slots
  let roots := a.roots
  have hs : slots < 2 ^ 64 := by unfold slots;omega
  have hr : roots < 2 ^ 64 := by unfold roots;omega
  let rootWord := addr roots
  let slotWord := addr slots
  have hin : b.readReg64 (r 0) = addr a.room := hav.argRegs 0 (by simp [argsList])
  have hadd : b.readReg64 (r 0) + 8#64 = addr (a.room + 8) := by
    rw [hin, ← show addr 8 = 8#64 by rfl, ← BitVec.ofNat_add]
  have hRootRead : b.mem.read64 (addr (a.room + 8)) = rootWord := by
    apply BitVec.eq_of_toNat_eq
    rw [read64_toNat_eq_u64At _ _ hav.memory, he.rootsEq, addr_exact hr]
  have hSlotRead : b.mem.read64 (addr a.room) = slotWord := by
    apply BitVec.eq_of_toNat_eq
    rw [read64_toNat_eq_u64At _ _ hav.memory, he.slotsEq, addr_exact hs]
  have hRootPerm : b.mem.canRead (b.readReg64 (r 0) + 8#64) 8 = true := by
    rw [hadd]
    exact roomPermissions e m a he ⟨hm, hav⟩ (by decide)
  have hSlotPerm : b.mem.canRead (b.readReg64 (r 0) + 0#64) 8 = true := by
    rw [BitVec.add_zero, hin, ← Nat.add_zero a.room]
    exact roomPermissions e m a he ⟨hm, hav⟩ (by decide)
  have hcode := hav.loaded
  let s0 := b
  have pc0 : s0.pc = e.base + addr 0 := by rw [hav.pc, hm.offset]

  let s4 := (put s0 9 rootWord).advancePC
  have st0 : e.prog.evalInst loadRoots s0 = s4 := by
    rw [loadField e.prog s0 9 0 8 hRootPerm]
    change (put s0 9 (b.mem.read64 (b.readReg64 (r 0) + 8#64))).advancePC = s4
    rw [hadd, hRootRead]
  have pc4 : s4.pc = e.base + addr 4 := by
    change s0.pc + 4#64 = _
    rw [pc0, BitVec.add_assoc]
    rfl
  have ev0 : event loadRoots s0 = atOffset e a 0 := by
    change Event.mk s0.pc b.sp [⟨false, b.readReg64 (r 0) + 8#64, 8⟩] none = _
    rw [pc0, hadd]; rfl
  have step0 : Fragment e s0 s4 (atOffset e a 0) :=
    single (k := 0) (s := s0) hm hcode hav.running pc0 (by unfold lengthOf;decide) (loadRoots) rfl rfl rfl st0 ev0
  have ev4 : event zeroRoots s4 = atOffset e a 4 := by
    change Event.mk s4.pc b.sp [] none = _
    rw [pc4]; rfl
  by_cases hz : roots = 0
  · let f := s4.setPC (e.base + addr 160)
    have hb : ((s4.readReg64 (r 9) != 0#64) == false) = true := by
      change ((rootWord != 0#64) == false) = _
      simp [rootWord, addr_zero_iff hr, hz]
    have hst : e.prog.evalInst zeroRoots s4 = f := by
      rw [zeroBranch e.prog s4 false 9 156 true hb]
      change s4.setPC (s4.pc + 156#64) = _
      rw [pc4, BitVec.add_assoc]; rfl
    have step1 : Fragment e s4 f (atOffset e a 4) :=
      single (k := 1) (s := s4) hm hcode hav.running pc4 (by unfold lengthOf;decide) (zeroRoots) rfl rfl rfl hst ev4
    have hexit : exitFor a.slots a.roots = .zeroRoots := by
      change exitFor slots roots = _
      simp [exitFor, hz]
    have bad : ¬valid a := by
      intro ok
      have h := (exitSuccess_iff a.slots a.roots).2 ok
      rw [hexit] at h
      contradiction
    have H : Ready e a 40 f := by
      refine ⟨rfl,hav.running,⟨hcode,fun _ => rfl,fun _ h => h⟩,rfl,rfl,?_⟩
      intro k hmin hmax
      have hk : k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 ∨ k = 24 ∨ k = 25 ∨ k = 26 ∨ k = 27 ∨ k = 28 ∨ k = 29 ∨ k = 30 := by omega
      rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    have last := finish40 ⟨hm,hav⟩ f H (by
      change Post m a 4 e.state.mem.read8;rw [mem];exact overflow he bad)
    unfold footprint
    rw [hexit]
    exact thenRun step0 (thenRun step1 (last))
  let s8 := s4.setPC (e.base + addr 8)
  have hb4 : ((s4.readReg64 (r 9) != 0#64) == false) = false := by
    change ((rootWord != 0#64) == false) = _
    simp [rootWord, addr_zero_iff hr, hz]
  have st4 : e.prog.evalInst zeroRoots s4 = s8 := by
    rw [zeroBranch e.prog s4 false 9 156 false hb4]
    change s4.setPC (s4.pc + 4#64) = _
    rw [pc4, BitVec.add_assoc]; rfl
  have pc8 : s8.pc = e.base + addr 8 := rfl
  have step1 : Fragment e s4 s8 (atOffset e a 4) :=
    single (k := 1) (s := s4) hm hcode hav.running pc4 (by unfold lengthOf;decide) (zeroRoots) rfl rfl rfl st4 ev4
  let s12 := (put s8 10 (rootWord - 1#64)).advancePC
  have st8 : e.prog.evalInst priorRoot s8 = s12 := priorRootStep e.prog s8
  have pc12 : s12.pc = e.base + addr 12 := by
    change s8.pc + 4#64 = _
    rw [pc8, BitVec.add_assoc]
    rfl
  have ev8 : event priorRoot s8 = atOffset e a 8 := by
    change Event.mk s8.pc b.sp [] none = _
    rw [pc8]; rfl
  have step2 : Fragment e s8 s12 (atOffset e a 8) :=
    single (k := 2) (s := s8) hm hcode hav.running pc8 (by unfold lengthOf;decide) (priorRoot) rfl rfl rfl st8 ev8
  let s16 := (s12.setPState ((evalLogical .W64 .ANDS rootWord (rootWord - 1#64) s12.pstate).2.getD s12.pstate)).advancePC
  have st12 : e.prog.evalInst testAnd s12 = s16 := testAndStep e.prog s12
  have pc16 : s16.pc = e.base + addr 16 := by
    change s12.pc + 4#64 = _
    rw [pc12, BitVec.add_assoc]
    rfl
  have ev12 : event testAnd s12 = atOffset e a 12 := by
    change Event.mk s12.pc b.sp [] none = _
    rw [pc12]; rfl
  have step3 : Fragment e s12 s16 (atOffset e a 12) :=
    single (k := 3) (s := s12) hm hcode hav.running pc12 (by unfold lengthOf;decide) (testAnd) rfl rfl rfl st12 ev12
  have ev16 : event invalidRoots s16 = atOffset e a 16 := by
    change Event.mk s16.pc b.sp [] none = _
    rw [pc16]; rfl
  by_cases hp : ¬roots.isPowerOfTwo
  · let f := s16.setPC (e.base + addr 160)
    have hb : ConditionHolds .NE s16.pstate = true := by
      change (!((evalLogical .W64 .ANDS rootWord (rootWord - 1#64) s12.pstate).2.getD s12.pstate).z) = _
      rw [testZero]
      simp [rootWord, rootsTest hr hz, hp]
    have hst : e.prog.evalInst invalidRoots s16 = f := by
      rw [condBranch e.prog s16 .NE 144 true hb]
      change s16.setPC (s16.pc + 144#64) = _
      rw [pc16, BitVec.add_assoc]; rfl
    have step4 : Fragment e s16 f (atOffset e a 16) :=
      single (k := 4) (s := s16) hm hcode hav.running pc16 (by unfold lengthOf;decide) (invalidRoots) rfl rfl rfl hst ev16
    have hexit : exitFor a.slots a.roots = .invalidRoots := by
      change exitFor slots roots = _
      simp [exitFor, hz, hp]
    have bad : ¬valid a := by
      intro ok
      have h := (exitSuccess_iff a.slots a.roots).2 ok
      rw [hexit] at h
      contradiction
    have H : Ready e a 40 f := by
      refine ⟨rfl,hav.running,⟨hcode,fun _ => rfl,fun _ h => h⟩,rfl,rfl,?_⟩
      intro k hmin hmax
      have hk : k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 ∨ k = 24 ∨ k = 25 ∨ k = 26 ∨ k = 27 ∨ k = 28 ∨ k = 29 ∨ k = 30 := by omega
      rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    have last := finish40 ⟨hm,hav⟩ f H (by
      change Post m a 4 e.state.mem.read8;rw [mem];exact overflow he bad)
    unfold footprint
    rw [hexit]
    exact thenRun step0 (thenRun step1 (thenRun step2 (thenRun step3 (thenRun step4 (last)))))
  have hp : roots.isPowerOfTwo := Classical.not_not.mp hp
  let s20 := s16.setPC (e.base + addr 20)
  have hb16 : ConditionHolds .NE s16.pstate = false := by
    change (!((evalLogical .W64 .ANDS rootWord (rootWord - 1#64) s12.pstate).2.getD s12.pstate).z) = _
    rw [testZero]
    simp [rootWord, rootsTest hr hz, hp]
  have st16 : e.prog.evalInst invalidRoots s16 = s20 := by
    rw [condBranch e.prog s16 .NE 144 false hb16]
    change s16.setPC (s16.pc + 4#64) = _
    rw [pc16, BitVec.add_assoc]; rfl
  have pc20 : s20.pc = e.base + addr 20 := rfl
  have step4 : Fragment e s16 s20 (atOffset e a 16) :=
    single (k := 4) (s := s16) hm hcode hav.running pc16 (by unfold lengthOf;decide) (invalidRoots) rfl rfl rfl st16 ev16
  let s24 := (put s20 10 (rootWord >>> 61)).advancePC
  have st20 : e.prog.evalInst shiftHigh s20 = s24 := shiftHighStep e.prog s20
  have pc24 : s24.pc = e.base + addr 24 := by
    change s20.pc + 4#64 = _
    rw [pc20, BitVec.add_assoc]
    rfl
  have ev20 : event shiftHigh s20 = atOffset e a 20 := by
    change Event.mk s20.pc b.sp [] none = _
    rw [pc20]; rfl
  have step5 : Fragment e s20 s24 (atOffset e a 20) :=
    single (k := 5) (s := s20) hm hcode hav.running pc20 (by unfold lengthOf;decide) (shiftHigh) rfl rfl rfl st20 ev20
  have ev24 : event highRoots s24 = atOffset e a 24 := by
    change Event.mk s24.pc b.sp [] none = _
    rw [pc24]; rfl
  by_cases hbRoot : 2 ^ 64 ≤ roots * 8
  · let f := s24.setPC (e.base + addr 160)
    have hb : ((s24.readReg64 (r 10) != 0#64) == true) = true := by
      change ((rootWord >>> 61 != 0#64) == true) = _
      simp [rootWord, rootBytesHigh hr, Nat.not_lt.mpr hbRoot]
    have hst : e.prog.evalInst highRoots s24 = f := by
      rw [zeroBranch e.prog s24 true 10 136 true hb]
      change s24.setPC (s24.pc + 136#64) = _
      rw [pc24, BitVec.add_assoc]; rfl
    have step6 : Fragment e s24 f (atOffset e a 24) :=
      single (k := 6) (s := s24) hm hcode hav.running pc24 (by unfold lengthOf;decide) (highRoots) rfl rfl rfl hst ev24
    have hexit : exitFor a.slots a.roots = .rootOverflow := by
      change exitFor slots roots = _
      simp [exitFor, hz, hp, hbRoot]
    have bad : ¬valid a := by
      intro ok
      have h := (exitSuccess_iff a.slots a.roots).2 ok
      rw [hexit] at h
      contradiction
    have H : Ready e a 40 f := by
      refine ⟨rfl,hav.running,⟨hcode,fun _ => rfl,fun _ h => h⟩,rfl,rfl,?_⟩
      intro k hmin hmax
      have hk : k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 ∨ k = 24 ∨ k = 25 ∨ k = 26 ∨ k = 27 ∨ k = 28 ∨ k = 29 ∨ k = 30 := by omega
      rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    have last := finish40 ⟨hm,hav⟩ f H (by
      change Post m a 4 e.state.mem.read8;rw [mem];exact overflow he bad)
    unfold footprint
    rw [hexit]
    exact thenRun step0 (thenRun step1 (thenRun step2 (thenRun step3 (thenRun step4 (thenRun step5 (thenRun step6 (last)))))))
  let s28 := s24.setPC (e.base + addr 28)
  have hb24 : ((s24.readReg64 (r 10) != 0#64) == true) = false := by
    change ((rootWord >>> 61 != 0#64) == true) = _
    simp [rootWord, rootBytesHigh hr, Nat.lt_of_not_ge hbRoot]
  have st24 : e.prog.evalInst highRoots s24 = s28 := by
    rw [zeroBranch e.prog s24 true 10 136 false hb24]
    change s24.setPC (s24.pc + 4#64) = _
    rw [pc24, BitVec.add_assoc]; rfl
  have pc28 : s28.pc = e.base + addr 28 := rfl
  have step6 : Fragment e s24 s28 (atOffset e a 24) :=
    single (k := 6) (s := s24) hm hcode hav.running pc24 (by unfold lengthOf;decide) (highRoots) rfl rfl rfl st24 ev24
  let s32 := (put s28 12 (addr (roots * 8))).advancePC
  have st28 : e.prog.evalInst shiftLow s28 = s32 := by
    rw [shiftLowStep e.prog s28]
    change (put s28 12 (rootWord <<< 3)).advancePC = _
    rw [rootBytesLow]
  have pc32 : s32.pc = e.base + addr 32 := by
    change s28.pc + 4#64 = _
    rw [pc28, BitVec.add_assoc]
    rfl
  have ev28 : event shiftLow s28 = atOffset e a 28 := by
    change Event.mk s28.pc b.sp [] none = _
    rw [pc28]; rfl
  have step7 : Fragment e s28 s32 (atOffset e a 28) :=
    single (k := 7) (s := s28) hm hcode hav.running pc28 (by unfold lengthOf;decide) (shiftLow) rfl rfl rfl st28 ev28
  let s36 := (put s32 10 slotWord).advancePC
  have st32 : e.prog.evalInst loadSlots s32 = s36 := by
    rw [loadField e.prog s32 10 0 0 hSlotPerm]
    change (put s32 10 (b.mem.read64 (b.readReg64 (r 0) + 0#64))).advancePC = _
    rw [BitVec.add_zero, hin, hSlotRead]
  have pc36 : s36.pc = e.base + addr 36 := by
    change s32.pc + 4#64 = _
    rw [pc32, BitVec.add_assoc]
    rfl
  have ev32 : event loadSlots s32 = atOffset e a 32 := by
    change Event.mk s32.pc b.sp [⟨false, b.readReg64 (r 0) + 0#64, 8⟩] none = _
    rw [pc32, BitVec.add_zero, hin]; rfl
  have step8 : Fragment e s32 s36 (atOffset e a 32) :=
    single (k := 8) (s := s32) hm hcode hav.running pc32 (by unfold lengthOf;decide) (loadSlots) rfl rfl rfl st32 ev32
  let s40 := (put s36 11 104#64).advancePC
  have st36 : e.prog.evalInst loadStride s36 = s40 := moveStep e.prog s36 11 104
  have pc40 : s40.pc = e.base + addr 40 := by
    change s36.pc + 4#64 = _
    rw [pc36, BitVec.add_assoc]
    rfl
  have ev36 : event loadStride s36 = atOffset e a 36 := by
    change Event.mk s36.pc b.sp [] none = _
    rw [pc36]; rfl
  have step9 : Fragment e s36 s40 (atOffset e a 36) :=
    single (k := 9) (s := s36) hm hcode hav.running pc36 (by unfold lengthOf;decide) (loadStride) rfl rfl rfl st36 ev36
  let slotHigh := (((slotWord.zeroExtend 128 * 104#128) >>> 64).truncate 64)
  let s44 := (put s40 13 slotHigh).advancePC
  have st40 : e.prog.evalInst mulHigh s40 = s44 := highStep e.prog s40
  have pc44 : s44.pc = e.base + addr 44 := by
    change s40.pc + 4#64 = _
    rw [pc40, BitVec.add_assoc]
    rfl
  have ev40 : event mulHigh s40 = atOffset e a 40 := by
    change Event.mk s40.pc b.sp [] none = _
    rw [pc40]; rfl
  have step10 : Fragment e s40 s44 (atOffset e a 40) :=
    single (k := 10) (s := s40) hm hcode hav.running pc40 (by unfold lengthOf;decide) (mulHigh) rfl rfl rfl st40 ev40
  have ev44 : event highSlots s44 = atOffset e a 44 := by
    change Event.mk s44.pc b.sp [] none = _
    rw [pc44]; rfl
  by_cases hbSlot : 2 ^ 64 ≤ slots * 104
  · let f := s44.setPC (e.base + addr 160)
    have hb : ((s44.readReg64 (r 13) != 0#64) == true) = true := by
      change ((slotHigh != 0#64) == true) = _
      simp [slotHigh, slotWord, highProductTest hs, Nat.not_lt.mpr hbSlot]
    have hst : e.prog.evalInst highSlots s44 = f := by
      rw [zeroBranch e.prog s44 true 13 116 true hb]
      change s44.setPC (s44.pc + 116#64) = _
      rw [pc44, BitVec.add_assoc]; rfl
    have step11 : Fragment e s44 f (atOffset e a 44) :=
      single (k := 11) (s := s44) hm hcode hav.running pc44 (by unfold lengthOf;decide) (highSlots) rfl rfl rfl hst ev44
    have hexit : exitFor a.slots a.roots = .slotOverflow := by
      change exitFor slots roots = _
      simp [exitFor, hz, hp, hbRoot, hbSlot]
    have bad : ¬valid a := by
      intro ok
      have h := (exitSuccess_iff a.slots a.roots).2 ok
      rw [hexit] at h
      contradiction
    have H : Ready e a 40 f := by
      refine ⟨rfl,hav.running,⟨hcode,fun _ => rfl,fun _ h => h⟩,rfl,rfl,?_⟩
      intro k hmin hmax
      have hk : k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 ∨ k = 24 ∨ k = 25 ∨ k = 26 ∨ k = 27 ∨ k = 28 ∨ k = 29 ∨ k = 30 := by omega
      rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    have last := finish40 ⟨hm,hav⟩ f H (by
      change Post m a 4 e.state.mem.read8;rw [mem];exact overflow he bad)
    unfold footprint
    rw [hexit]
    exact thenRun step0 (thenRun step1 (thenRun step2 (thenRun step3 (thenRun step4 (thenRun step5 (thenRun step6 (thenRun step7 (thenRun step8 (thenRun step9 (thenRun step10 (thenRun step11 (last))))))))))))
  let s48 := s44.setPC (e.base + addr 48)
  have hb44 : ((s44.readReg64 (r 13) != 0#64) == true) = false := by
    change ((slotHigh != 0#64) == true) = _
    simp [slotHigh, slotWord, highProductTest hs, Nat.lt_of_not_ge hbSlot]
  have st44 : e.prog.evalInst highSlots s44 = s48 := by
    rw [zeroBranch e.prog s44 true 13 116 false hb44]
    change s44.setPC (s44.pc + 4#64) = _
    rw [pc44, BitVec.add_assoc]; rfl
  have pc48 : s48.pc = e.base + addr 48 := rfl
  have step11 : Fragment e s44 s48 (atOffset e a 44) :=
    single (k := 11) (s := s44) hm hcode hav.running pc44 (by unfold lengthOf;decide) (highSlots) rfl rfl rfl st44 ev44
  let s52 := (put s48 10 (addr (slots * 104))).advancePC
  have st48 : e.prog.evalInst mulLow s48 = s52 := by
    rw [lowStep e.prog s48]
    change (put s48 10 (slotWord * addr 104)).advancePC = _
    rw [← BitVec.ofNat_mul]
  have pc52 : s52.pc = e.base + addr 52 := by
    change s48.pc + 4#64 = _
    rw [pc48, BitVec.add_assoc]
    rfl
  have ev48 : event mulLow s48 = atOffset e a 48 := by
    change Event.mk s48.pc b.sp [] none = _
    rw [pc48]; rfl
  have step12 : Fragment e s48 s52 (atOffset e a 48) :=
    single (k := 12) (s := s48) hm hcode hav.running pc48 (by unfold lengthOf;decide) (mulLow) rfl rfl rfl st48 ev48
  let prWord := addr (roots * 8)
  let psWord := addr (slots * 104)
  let parts := roots * 8 + slots * 104
  let partsWord := addr parts
  let s56 := ((put s52 12 partsWord).setPState (AddWithCarry64 prWord psWord false).2).advancePC
  have st52 : e.prog.evalInst addParts s52 = s56 := by
    rw [addPartsStep e.prog s52]
    change ((put s52 12 (prWord + psWord)).setPState (AddWithCarry64 prWord psWord false).2).advancePC = _
    rw [← BitVec.ofNat_add]
  have pc56 : s56.pc = e.base + addr 56 := by
    change s52.pc + 4#64 = _
    rw [pc52, BitVec.add_assoc]
    rfl
  have ev52 : event addParts s52 = atOffset e a 52 := by
    change Event.mk s52.pc b.sp [] none = _
    rw [pc52]; rfl
  have step13 : Fragment e s52 s56 (atOffset e a 52) :=
    single (k := 13) (s := s52) hm hcode hav.running pc52 (by unfold lengthOf;decide) (addParts) rfl rfl rfl st52 ev52
  have ev56 : event highParts s56 = atOffset e a 56 := by
    change Event.mk s56.pc b.sp [] none = _
    rw [pc56]; rfl
  by_cases hbParts : 2 ^ 64 ≤ parts
  · let f := s56.setPC (e.base + addr 160)
    have hb : ConditionHolds .CS s56.pstate = true := by
      change (AddWithCarry64 prWord psWord false).2.c = _
      rw [addWithCarry64_false_c, addr_exact (Nat.lt_of_not_ge hbRoot), addr_exact (Nat.lt_of_not_ge hbSlot)]
      change decide (2 ^ 64 ≤ parts) = _
      simp [hbParts]
    have hst : e.prog.evalInst highParts s56 = f := by
      rw [condBranch e.prog s56 .CS 104 true hb]
      change s56.setPC (s56.pc + 104#64) = _
      rw [pc56, BitVec.add_assoc]; rfl
    have step14 : Fragment e s56 f (atOffset e a 56) :=
      single (k := 14) (s := s56) hm hcode hav.running pc56 (by unfold lengthOf;decide) (highParts) rfl rfl rfl hst ev56
    have hexit : exitFor a.slots a.roots = .partsOverflow := by
      change exitFor slots roots = _
      simp [exitFor, hz, hp, hbRoot, hbSlot, parts, hbParts]
    have bad : ¬valid a := by
      intro ok
      have h := (exitSuccess_iff a.slots a.roots).2 ok
      rw [hexit] at h
      contradiction
    have H : Ready e a 40 f := by
      refine ⟨rfl,hav.running,⟨hcode,fun _ => rfl,fun _ h => h⟩,rfl,rfl,?_⟩
      intro k hmin hmax
      have hk : k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 ∨ k = 24 ∨ k = 25 ∨ k = 26 ∨ k = 27 ∨ k = 28 ∨ k = 29 ∨ k = 30 := by omega
      rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    have last := finish40 ⟨hm,hav⟩ f H (by
      change Post m a 4 e.state.mem.read8;rw [mem];exact overflow he bad)
    unfold footprint
    rw [hexit]
    exact thenRun step0 (thenRun step1 (thenRun step2 (thenRun step3 (thenRun step4 (thenRun step5 (thenRun step6 (thenRun step7 (thenRun step8 (thenRun step9 (thenRun step10 (thenRun step11 (thenRun step12 (thenRun step13 (thenRun step14 (last)))))))))))))))
  let s60 := s56.setPC (e.base + addr 60)
  have hb56 : ConditionHolds .CS s56.pstate = false := by
    change (AddWithCarry64 prWord psWord false).2.c = _
    rw [addWithCarry64_false_c, addr_exact (Nat.lt_of_not_ge hbRoot), addr_exact (Nat.lt_of_not_ge hbSlot)]
    change decide (2 ^ 64 ≤ parts) = _
    simp [hbParts]
  have st56 : e.prog.evalInst highParts s56 = s60 := by
    rw [condBranch e.prog s56 .CS 104 false hb56]
    change s56.setPC (s56.pc + 4#64) = _
    rw [pc56, BitVec.add_assoc]; rfl
  have pc60 : s60.pc = e.base + addr 60 := rfl
  have step14 : Fragment e s56 s60 (atOffset e a 56) :=
    single (k := 14) (s := s56) hm hcode hav.running pc56 (by unfold lengthOf;decide) (highParts) rfl rfl rfl st56 ev56
  let sizeWord := addr (DbSize.exactSize slots roots)
  let s64 := ((put s60 12 sizeWord).setPState (AddWithCarry64 partsWord 64 false).2).advancePC
  have st60 : e.prog.evalInst addFixed s60 = s64 := by
    rw [addFixedStep e.prog s60]
    change ((put s60 12 (partsWord + addr 64)).setPState (AddWithCarry64 partsWord 64 false).2).advancePC = _
    rw [← BitVec.ofNat_add]
    rfl
  have pc64 : s64.pc = e.base + addr 64 := by
    change s60.pc + 4#64 = _
    rw [pc60, BitVec.add_assoc]
    rfl
  have ev60 : event addFixed s60 = atOffset e a 60 := by
    change Event.mk s60.pc b.sp [] none = _
    rw [pc60]; rfl
  have step15 : Fragment e s60 s64 (atOffset e a 60) :=
    single (k := 15) (s := s60) hm hcode hav.running pc60 (by unfold lengthOf;decide) (addFixed) rfl rfl rfl st60 ev60
  have ev64 : event highFixed s64 = atOffset e a 64 := by
    change Event.mk s64.pc b.sp [] none = _
    rw [pc64]; rfl
  by_cases hbFixed : 2 ^ 64 ≤ DbSize.exactSize slots roots
  · let f := s64.setPC (e.base + addr 160)
    have hb : ConditionHolds .CS s64.pstate = true := by
      change (AddWithCarry64 partsWord 64 false).2.c = _
      rw [addWithCarry64_false_c, addr_exact (Nat.lt_of_not_ge hbParts)]
      change decide (2 ^ 64 ≤ DbSize.exactSize slots roots) = _
      simp [hbFixed]
    have hst : e.prog.evalInst highFixed s64 = f := by
      rw [condBranch e.prog s64 .CS 96 true hb]
      change s64.setPC (s64.pc + 96#64) = _
      rw [pc64, BitVec.add_assoc]; rfl
    have step16 : Fragment e s64 f (atOffset e a 64) :=
      single (k := 16) (s := s64) hm hcode hav.running pc64 (by unfold lengthOf;decide) (highFixed) rfl rfl rfl hst ev64
    have hexit : exitFor a.slots a.roots = .fixedOverflow := by
      change exitFor slots roots = _
      simp [exitFor, hz, hp, hbRoot, hbSlot, parts, hbParts, hbFixed]
    have bad : ¬valid a := by
      intro ok
      have h := (exitSuccess_iff a.slots a.roots).2 ok
      rw [hexit] at h
      contradiction
    have H : Ready e a 40 f := by
      refine ⟨rfl,hav.running,⟨hcode,fun _ => rfl,fun _ h => h⟩,rfl,rfl,?_⟩
      intro k hmin hmax
      have hk : k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 ∨ k = 24 ∨ k = 25 ∨ k = 26 ∨ k = 27 ∨ k = 28 ∨ k = 29 ∨ k = 30 := by omega
      rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    have last := finish40 ⟨hm,hav⟩ f H (by
      change Post m a 4 e.state.mem.read8;rw [mem];exact overflow he bad)
    unfold footprint
    rw [hexit]
    exact thenRun step0 (thenRun step1 (thenRun step2 (thenRun step3 (thenRun step4 (thenRun step5 (thenRun step6 (thenRun step7 (thenRun step8 (thenRun step9 (thenRun step10 (thenRun step11 (thenRun step12 (thenRun step13 (thenRun step14 (thenRun step15 (thenRun step16 (last)))))))))))))))))
  let s68 := s64.setPC (e.base + addr 68)
  have hb64 : ConditionHolds .CS s64.pstate = false := by
    change (AddWithCarry64 partsWord 64 false).2.c = _
    rw [addWithCarry64_false_c, addr_exact (Nat.lt_of_not_ge hbParts)]
    change decide (2 ^ 64 ≤ DbSize.exactSize slots roots) = _
    simp [hbFixed]
  have st64 : e.prog.evalInst highFixed s64 = s68 := by
    rw [condBranch e.prog s64 .CS 96 false hb64]
    change s64.setPC (s64.pc + 4#64) = _
    rw [pc64, BitVec.add_assoc]; rfl
  have pc68 : s68.pc = e.base + addr 68 := rfl
  have step16 : Fragment e s64 s68 (atOffset e a 64) :=
    single (k := 16) (s := s64) hm hcode hav.running pc64 (by unfold lengthOf;decide) (highFixed) rfl rfl rfl st64 ev64
  have hexit : exitFor a.slots a.roots = .success := by
    change exitFor slots roots = _
    simp [exitFor, hz, hp, hbRoot, hbSlot, parts, hbParts, hbFixed]
  have H : Ready e a 17 s68 := by
    refine ⟨pc68,hav.running,⟨hcode,fun _ => rfl,fun _ h => h⟩,rfl,rfl,?_⟩
    intro k hmin hmax
    have hk : k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 ∨ k = 24 ∨ k = 25 ∨ k = 26 ∨ k = 27 ∨ k = 28 ∨ k = 29 ∨ k = 30 := by omega
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have last := capacityCheck ⟨hm,hav⟩ he ((exitSuccess_iff _ _).1 hexit) s68 H mem hin h₁ h₂ rfl rfl rfl
  unfold footprint
  rw [hexit]
  exact thenRun step0 (thenRun step1 (thenRun step2 (thenRun step3 (thenRun step4 (thenRun step5 (thenRun step6 (thenRun step7 (thenRun step8 (thenRun step9 (thenRun step10 (thenRun step11 (thenRun step12 (thenRun step13 (thenRun step14 (thenRun step15 (thenRun step16 (last)))))))))))))))))
private theorem access {e : Env} {m : Lantern.Reference.Memory} {a : Args} (_he : Entry m a)
    {l : List Event} (hs : Safe e a l (stepBound m a))
    (w : Bool) (q : Lantern.Reference.Address) (h : q ∈ dataBytes e w l) :
    if w then contract.writable m a q else contract.readable m a q := by
  obtain ⟨x,hx,hq⟩ := List.mem_flatMap.mp (List.mem_filter.mp h).1
  obtain ⟨hx,hw⟩ := List.mem_filter.mp hx
  rw [← beq_iff_eq.mp hw]
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  rcases hs.accesses _ hx with ⟨d,n,hd,rfl⟩ | ⟨d,n,hd,rfl⟩
  · exact hd _ (List.mem_range.mp hj)
  · exact hd _ (List.mem_range.mp hj)

theorem equal : spec.Equal .arm64 stepBound machine := by
  intro e m a he ha
  have hs := safety e m a he
  have runOK := execution e m a he ha
  generalize footprint e m a = l at hs runOK
  obtain ⟨t,walk,retOk,out,frame⟩ := runOK
  refine ⟨⟨t, project e t l, l, walk, rfl⟩, ?_⟩
  intro f run ex
  obtain ⟨trace, hw, rfl⟩ := ex
  obtain ⟨rfl,rfl⟩ := DWalk.unique hw walk
  refine ⟨⟨out, fun q hq => Or.inl (access (e := e) he hs true q hq),
    fun q hq => Or.inl (access (e := e) he hs false q hq), fun q hq _ _ => frame q hq,
    fun _ _ h => h.elim, fun _ => rfl, ?_, ?_, hs.steps, rfl⟩, retOk.1⟩
  · intro c hc
    change c ∈ calls e trace at hc
    rw [hs.silent] at hc
    exact (List.not_mem_nil hc).elim
  · exact Nat.le_of_eq (stackUse_eq_zero_of_sp e _ hs.sp)

private theorem sameLog {e₁ e₂ : Env} {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    (_he : Entry m₁ a) (hp : SamePublic e₁ e₂)
    (_hm : ∀ p, contract.readable m₁ a p → ¬contract.secret m₁ a p → m₁ p = m₂ p) :
    footprint e₁ m₁ a = footprint e₂ m₂ a := by
  have same (i n : Nat) : wipe e₁ a i n = wipe e₂ a i n := by
    induction n generalizing i with
    | zero => simp only [wipe,quiet,pcAt,hp.1,hp.2.2.2.2.2.1]
    | succ n ih =>
      rw [wipe,wipe,ih]
      simp only [quiet,writeLog,pcAt,hp.1,hp.2.2.2.2.2.1]
  unfold footprint
  cases exitFor a.slots a.roots <;>
    simp only [trace,check,same,readLog,writeLog,quiet,pcAt,hp.1,hp.2.2.2.2.2.1]

theorem publicTrace : contract.PublicTrace (machine) := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ run₁ run₂ he₁ he₂ ha₁ ha₂ hp hm ex₁ ex₂
  obtain ⟨_, hw₁, _⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨_, hw₂, _⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨t₁, hx₁, rfl⟩ := ex₁
  obtain ⟨t₂, hx₂, rfl⟩ := ex₂
  rw [(DWalk.unique hx₁ hw₁).2, (DWalk.unique hx₂ hw₂).2]

  have same := sameLog he₁ hp hm
  have hs := (safety e₁ m₁ a he₁).silent
  have ht := (safety e₂ m₂ a he₂).silent
  generalize footprint e₁ m₁ a = l at hs same ⊢
  generalize footprint e₂ m₂ a = t at ht same ⊢
  have hd (w : Bool) : dataBytes e₁ w l = dataBytes e₂ w t := by
    simp only [same,dataBytes,stack,image,hp.1,hp.2.1,hp.2.2.2.1,hp.2.2.2.2.2.1]
  exact ⟨hd false,hd true,hs.trans ht.symm,
    rfl,congrArg List.length same⟩

def controlExecution (e : Env) (f : State) (pcs : List Lantern.Reference.Address) : Prop :=
  ∃ trace, DWalk e.prog e.mkEvent 0 e.state f trace ∧ pcs = trace.map Event.pc

abbrev ControlTrace := Lantern.Reference.DbInit.ControlTrace machine controlExecution

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hp hm ex₁ ex₂
  obtain ⟨_, hw₁, _⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨_, hw₂, _⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨t₁, hx₁, rfl⟩ := ex₁
  obtain ⟨t₂, hx₂, rfl⟩ := ex₂
  rw [(DWalk.unique hx₁ hw₁).2, (DWalk.unique hx₂ hw₂).2]
  exact congrArg (List.map Event.pc) (sameLog he₁ hp hm)
private def sampleArgs : Args :=
  ⟨.minimal,0x2000000,0x2010000,0x2011000,72,0,1,0⟩
private def sampleBase : Lantern.Reference.Address := 0x37b040
private def sampleProg : Program := .ofWords sampleBase (words .minimal).toList
private def sampleData (p : Lantern.Reference.Address) : BitVec 8 :=
  if p = 0x2000008 then 1 else if p = 0x2011000 then 72 else 0
private def sampleMem : Arm64.Memory := {
  cells := fun p => if sampleBase.toNat ≤ p.toNat ∧ p.toNat < sampleBase.toNat + 168 then
    some (some Perm.rx, (sampleProg).code[(p - sampleBase).toNat]!)
    else some (some Perm.rw, sampleData p)
}
private def sampleEnv : Env := {
  state := {
    pc := sampleBase
    sp := 0x3000000
    regs := ((RegFile.empty.write 0 (addr sampleArgs.room)).write 1 (addr sampleArgs.slot)).write 2 (addr sampleArgs.db)
    mem := (sampleMem)
    status := .Running
  }
  prog := (sampleProg)
  base := sampleBase
  textBytes := 168
  calleeName := fun _ => ""
  mkEvent := event
  stackBytes := 0
  entryOffset := 0
}

private theorem sampleLoaded : (sampleProg).CodeLoaded (sampleMem) := by
  unfold Program.CodeLoaded
  refine ⟨by decide, by decide, ?_⟩
  intro i hi
  change i < 168 at hi
  have hp : (sampleBase + addr i).toNat = 0x37b040 + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show sampleBase.toNat = 0x37b040 from rfl,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  have hi' : (sampleBase + addr i - sampleBase).toNat = i := by
    rw [show sampleBase + addr i - sampleBase = addr i by bv_omega]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hc : (sampleMem).cells (sampleBase + addr i) = some (some Perm.rx, (sampleProg).code[i]) := by
    simp only [sampleMem, hp, show sampleBase.toNat = 0x37b040 from rfl, hi']
    rw [ite_eq_left (by omega : 0x37b040 ≤ 0x37b040 + i ∧ 0x37b040 + i < 0x37b040 + 168),
      getElem!_pos (sampleProg).code i hi]
  change (sampleMem).read8 (sampleBase + addr i) = _ ∧ (sampleMem).perm (sampleBase + addr i) = some Perm.rx ∧
    (sampleMem).isLazyFree (sampleBase + addr i) = false
  simp [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc] <;> exact ⟨rfl, rfl⟩

private theorem samplePerm (q : Lantern.Reference.Address) (hq : 0x37b040 + 168 ≤ q.toNat) :
    (sampleMem).canRead q 1 = true ∧ (sampleMem).canWrite q 1 = true := by
  have hc : (sampleMem).cells q = some (some Perm.rw, sampleData q) := by
    change (if 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 168 then _ else _) = _
    rw [ite_eq_right (by omega : ¬(0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 168))]
  simp only [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
    Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc]
  exact ⟨rfl, rfl⟩

theorem nonVacuity : ∃ e m a, contract.entry m a ∧ (machine).admissible e m a := by
  have ent : Entry (sampleMem).read8 sampleArgs := by
    constructor
    all_goals first
      | (unfold Fits; decide)
      | (unfold Apart; decide)
      | (intro i hi;change i < 0 at hi;omega)
      | (decide +kernel)
  refine ⟨(sampleEnv), (sampleMem).read8, sampleArgs, ent, ?_⟩
  · refine ⟨⟨rfl, rfl, rfl, rfl⟩,
      { loaded := (sampleLoaded)
        placed := by decide
        running := rfl
        pc := rfl
        memory := fun _ => rfl
        argCount := by decide
        argRegs := ?_
        argFit := by decide
        spAligned := by decide
        stackBytes := rfl
        stackRoom := by decide
        stackApart := ?_
        dataApart := ?_
        stackPerm := ?_
        readPerm := ?_
        writePerm := ?_ }⟩
    · intro i hi
      match i with
      | 0 | 1 | 2 => rfl
      | _ + 3 => change _ < 3 at hi; omega
    · intro q hq
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega
    · intro q hq h
      change Writable sampleArgs q at hq
      have hw : Within 0x2011000 72 q := hq
      unfold Within at hw
      change 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 168 at h
      omega
    · intro q hq
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega
    · intro q hq
      change Within 0x2000000 16 q ∨ Within 0x2010000 8 q ∨ Within 0x2011000 8 q at hq
      unfold Within at hq
      exact ((samplePerm) q (by omega)).1
    · intro q hq
      change Writable sampleArgs q at hq
      have hw : Within 0x2011000 72 q := hq
      unfold Within at hw
      exact (samplePerm) q (by omega)

end Lantern.Proofs.ARM64.lantern_db_init

namespace Lantern.ARM64.lantern_db_init

abbrev machine := Lantern.Proofs.ARM64.lantern_db_init.machine
abbrev stepBound := Lantern.Proofs.ARM64.lantern_db_init.stepBound

theorem equal : Lantern.Reference.DbInit.spec.Equal .arm64 stepBound machine :=
  Lantern.Proofs.ARM64.lantern_db_init.equal

theorem publicTrace : Lantern.Reference.DbInit.spec.PublicTrace machine :=
  Lantern.Proofs.ARM64.lantern_db_init.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.DbInit.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.ARM64.lantern_db_init.nonVacuity

theorem controlTrace : Lantern.Proofs.ARM64.lantern_db_init.ControlTrace :=
  Lantern.Proofs.ARM64.lantern_db_init.controlTrace

end Lantern.ARM64.lantern_db_init
