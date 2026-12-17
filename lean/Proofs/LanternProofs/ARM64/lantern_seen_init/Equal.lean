import LanternProofs.ARM64.lantern_seen_size.TailOps
import LanternProofs.ARM64.lantern_store_size.Execution
import LanternReference.GetMaxPayloadGasLimit
import LanternProofs.SeenInit
import LanternModels.ARM64.lantern_seen_initImage
import LanternProofs.ARM64.lantern_app_store_slot.Loop

namespace Lantern.Proofs.ARM64.lantern_seen_init

open Lantern.Proofs.SeenSize (Exit loopCount loopCount_spec addr_exact)
open Lantern.Proofs.ARM64.lantern_seen_size (lsr lsl add adds cbnz)
open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.SeenInit
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3800000
set_option maxRecDepth 6144

private abbrev contract := spec

abbrev stepBound (_ : Lantern.Reference.Memory) (a : Args) := 69+4*(loopCount a.keys+SeenInit.words a+tail a)
abbrev Shape := Preset
abbrev shape (a : Args) := a.preset
def words (_ : Shape) := lantern_seen_init.words0
def lengthOf (_ : Shape) := 69

private abbrev field (dst base : Nat) (off : BitVec 64) : Instr :=
  .ldr .W64 .X64 false (r dst) (.Offset (r base) off)

private abbrev publish (src : Reg) (base : Nat) (off : BitVec 64) : Instr :=
  .str .X64 src (.Offset (r base) off)

def instruction (_ : Shape) : Nat → Instr
  | 0 => field 2 0 0
  | 1 => lsr 3 2 31
  | 2 => cbnz 3 260
  | 3 => lsl 3 2 1
  | 4 => movZ 4 1
  | 5 => .addSubShift .W64 .SUBS .xzr (r 4) (r 3) .LSL 0
  | 6 => .bCond .CS 12
  | 7 => lsl 4 4 1
  | 8 => .b (-12)
  | 9 => lsl 5 4 2
  | 10 => immOp .ADD 5 5 119
  | 11 => .logicalImm .W64 .AND (r 5) (r 5) (-8)
  | 12 => add 6 5 2 5
  | 13 => field 2 0 8
  | 14 => movZ 3 320
  | 15 => .dataProc3 .W64 .UMULH (r 7) (r 2) (r 3) .xzr
  | 16 => cbnz 7 204
  | 17 => .dataProc3 .W64 .MADD (r 7) (r 2) (r 3) .xzr
  | 18 => adds 7 6 7 0
  | 19 => .bCond .CS 192
  | 20 => field 2 0 16
  | 21 => movZ 3 48
  | 22 => .dataProc3 .W64 .UMULH (r 8) (r 2) (r 3) .xzr
  | 23 => cbnz 8 176
  | 24 => .dataProc3 .W64 .MADD (r 8) (r 2) (r 3) .xzr
  | 25 => adds 8 7 8 0
  | 26 => .bCond .CS 164
  | 27 => field 2 0 32
  | 28 => lsr 3 2 57
  | 29 => cbnz 3 152
  | 30 => adds 9 8 2 7
  | 31 => .bCond .CS 144
  | 32 => field 2 0 24
  | 33 => adds 2 9 2 0
  | 34 => .bCond .CS 132
  | 35 => field 11 1 0
  | 36 => .addSubShift .W64 .SUBS .xzr (r 11) (r 2) .LSL 0
  | 37 => .bCond .CC 120
  | 38 => movZ 3 112
  | 39 => publish (r 5) 1 8
  | 40 => publish .xzr 1 16
  | 41 => publish (r 6) 1 24
  | 42 => publish .xzr 1 32
  | 43 => publish (r 7) 1 40
  | 44 => publish .xzr 1 48
  | 45 => publish (r 9) 1 56
  | 46 => publish .xzr 1 64
  | 47 => publish .xzr 1 72
  | 48 => publish (r 3) 1 80
  | 49 => publish (r 4) 1 88
  | 50 => publish (r 8) 1 96
  | 51 => publish .xzr 1 104
  | 52 => immOp .ADD 10 1 112
  | 53 => immOp .SUB 11 11 112
  | 54 => .logicalImm .W64 .AND (r 12) (r 11) 7
  | 55 => .logicalImm .W64 .AND (r 11) (r 11) (-8)
  | 56 => publish .xzr 10 0
  | 57 => immOp .ADD 10 10 8
  | 58 => immOp .SUB 11 11 8
  | 59 => cbnz 11 (-12)
  | 60 => .cbz .W64 false (r 12) 20
  | 61 => .str .B8 .xzr (.Offset (r 10) 0)
  | 62 => immOp .ADD 10 10 1
  | 63 => immOp .SUB 12 12 1
  | 64 => cbnz 12 (-12)
  | 65 => movZ 0 0
  | 66 => retInst
  | 67 => movZ 0 1
  | 68 => retInst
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
    Nat.mod_eq_of_lt (SeenSize.u64At_lt b.read8 p)]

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



private theorem finish65 {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (ha : admitted e m a) (b : State) (h : Ready e a 65 b)
    (ok : Post m a 0 b.mem.read8) : Runs e m a b [quiet e 65, quiet e 66] := by
  have pc := h.pc
  have loaded : e.prog.CodeLoaded b.mem := h.mem.loaded
  let d := (put b 0 0).advancePC
  let f := d.setPC (ret e)
  have pd : d.pc = pcAt e 66 := advancePcAt (s := put b 0 0) pc
  have saved (k : Nat) (lo : 18 ≤ k) (up : k ≤ 30) : get d k = get e.state k := by
    have same : get b k = get b k := rfl
    simp only [d,getNext,getPutOther _ _ _ _ (apartReg lo up (by decide : 0 < 18)),same]
    exact h.saved k lo up
  have last : e.prog.evalInst retInst d = f := by
    rw [retStep,saved 30 (by decide) (by decide)]
    rfl
  have fetched := fetch (s := d) (i := ⟨66,by unfold lengthOf;decide⟩) ha.1 loaded pd
  rw [show instruction (shape a) 66 = retInst by rfl] at fetched
  have done := DWalk.last (s := d) (prog := e.prog) (mkEv := e.mkEvent) h.running
    fetched (by rfl) (by rw [last]; exact h.running)
  have obs : e.mkEvent retInst d = quiet e 66 := by
    rw [ha.1.mkEvent]
    exact Event.mk.injEq .. |>.mpr ⟨pd,h.sp,rfl,rfl⟩
  rw [last,obs] at done

  have third : Fragment e b d (quiet e 65) :=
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



private theorem finish67 {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (ha : admitted e m a) (b : State) (h : Ready e a 67 b)
    (ok : Post m a 1 b.mem.read8) : Runs e m a b [quiet e 67, quiet e 68] := by
  have pc := h.pc
  have loaded : e.prog.CodeLoaded b.mem := h.mem.loaded
  let d := (put b 0 1).advancePC
  let f := d.setPC (ret e)
  have pd : d.pc = pcAt e 68 := advancePcAt (s := put b 0 1) pc
  have saved (k : Nat) (lo : 18 ≤ k) (up : k ≤ 30) : get d k = get e.state k := by
    have same : get b k = get b k := rfl
    simp only [d,getNext,getPutOther _ _ _ _ (apartReg lo up (by decide : 0 < 18)),same]
    exact h.saved k lo up
  have last : e.prog.evalInst retInst d = f := by
    rw [retStep,saved 30 (by decide) (by decide)]
    rfl
  have fetched := fetch (s := d) (i := ⟨68,by unfold lengthOf;decide⟩) ha.1 loaded pd
  rw [show instruction (shape a) 68 = retInst by rfl] at fetched
  have done := DWalk.last (s := d) (prog := e.prog) (mkEv := e.mkEvent) h.running
    fetched (by rfl) (by rw [last]; exact h.running)
  have obs : e.mkEvent retInst d = quiet e 68 := by
    rw [ha.1.mkEvent]
    exact Event.mk.injEq .. |>.mpr ⟨pd,h.sp,rfl,rfl⟩
  rw [last,obs] at done

  have third : Fragment e b d (quiet e 67) :=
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


private theorem thenRun {e : Env} {a : Args} {m : Lantern.Reference.Memory} {b t : State}
    {ev : Event} {l : List Event} (st : Fragment e b t ev) (rest : Runs e m a t l) :
    Runs e m a b (ev :: l) := by
  obtain ⟨f,walk,post⟩ := rest
  exact ⟨f,st _ _ walk,post⟩


private theorem codeAfterByte {e : Env} {p : Shape} (h : Image e p) {mem : Arm64.Memory} {out : Nat}
    (v : BitVec 8) (apart : ¬image e (addr out))
    (hc : e.prog.CodeLoaded mem) : e.prog.CodeLoaded (mem.write8 (addr out) v) := by
  rw [Program.CodeLoaded] at hc ⊢
  obtain ⟨hal, hfit, hcells⟩ := hc
  refine ⟨hal, hfit, fun i hi => ?_⟩
  obtain ⟨hread, hp, hl⟩ := hcells i hi
  have hsize : e.prog.code.length = 4 * lengthOf p := by
    rw [h.prog, program, ofWords_code_length]
    cases p <;> decide
  have hbase : e.prog.base = e.base := by rw [h.prog, program]; rfl
  have hout : e.prog.base + addr i ≠ addr out := fun hw => by
    apply apart;rw [← hw]
    rw [hbase, hsize] at hfit
    have hi' : i < 4 * lengthOf p := hsize ▸ hi
    unfold image Within
    rw [h.size, hbase, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
    omega
  refine ⟨?_, ?_, ?_⟩
  · rwa [read8_write8_ne _ v hout]
  · rwa [perm_write8]
  · exact isLazyFree_write8_false _ _ _ _ hl


def byteLog (e : Env) (p : Nat) : Event :=
  ⟨pcAt e 61,e.state.sp,[⟨true,addr p,1⟩],none⟩

private theorem byteNext {e : Env} {a : Args} {m : Lantern.Reference.Memory} (ha : admitted e m a)
    (he : Entry m a) (fit : need a ≤ a.extent) {s : State} (h : Ready e a 61 s)
    {i : Nat} (lt : i < bytes a) (done : Cleared m a i s.mem.read8)
    (ptr : get s 10 = addr (base a+i)) :
    ∃ t, Fragment e s t (byteLog e (base a+i)) ∧ Ready e a 62 t ∧
      Cleared m a (i+1) t.mem.read8 ∧ ∀ j, get t j = get s j := by
  have hb := he.bounds
  have hz := sizes fit
  let p := base a+i
  have lim : p < 2^64 := by unfold p base;omega
  have w : Writable a (addr p) := by
    unfold Writable Within;rw [addr_exact lim];unfold p base;omega
  have can : s.mem.canWrite (get s 10) 1 = true := by
    rw [ptr]
    simpa [Arm64.Memory.canWrite,Arm64.Memory.allPerm,h.mem.perm] using (ha.2.writePerm _ w).2
  let t := (s.setMem (s.mem.write8 (addr p) 0)).advancePC
  have op : e.prog.evalInst (.str .B8 .xzr (.Offset (r 10) 0)) s = t := by
    change s.mem.canWrite (s.readReg64 (.gpr 10#5)) 1 = true at can
    change s.readReg64 (.gpr 10#5) = addr p at ptr
    simp [Program.evalInst,execInstWithSvc,execStr,checkAddrSPAligned,checkRegSPAligned,
      evalAddrMode,AddrMode.baseReg,MemWidth.bytes,Memory.writeSized,argReg,can,t]
    rw [ptr];rfl
  refine ⟨t,single ha.1 h.mem.loaded h.running h.pc (by unfold lengthOf;decide)
    (.str .B8 .xzr (.Offset (r 10) 0)) rfl rfl rfl op ?_,⟨advancePcAt (s := s.setMem _) h.pc,
    h.running,⟨codeAfterByte ha.1 0 (ha.2.dataApart _ w) h.mem.loaded,?_,?_⟩,h.sp,h.fp,h.saved⟩,
    done.step he fit ?_ ?_,fun _ => rfl⟩
  · exact Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,congrArg (fun p => [DataAccess.mk true p 1])
      ((BitVec.add_zero _).trans ptr),rfl⟩
  · intro x;exact (perm_write8 ..).trans (h.mem.perm x)
  · intro x hx;exact isLazyFree_write8_false _ _ _ _ (h.mem.lazyOk x hx)
  · intro x hx
    have ex : x = addr p := BitVec.eq_of_toNat_eq (by rw [addr_exact lim];unfold Within at hx;unfold p;omega)
    rw [ex];exact read8_write8_eq ..
  · intro x hx
    apply read8_write8_ne
    intro hq
    apply hx
    rw [hq];unfold Within;rw [addr_exact lim];unfold p;omega

private theorem zeroIFF {n : Nat} (hn : n < 2^64) : addr n = 0#64 ↔ n = 0 :=
  natEq n 0 hn (by decide)

def suffix (e : Env) (a : Args) (i : Nat) : Nat → List Event
  | 0 => [quiet e 65,quiet e 66]
  | n+1 => byteLog e (base a+i) :: quiet e 62 :: quiet e 63 :: quiet e 64 :: suffix e a (i+1) n

def wipe (e : Env) (a : Args) (i : Nat) : Nat → List Event
  | 0 => quiet e 60 :: suffix e a i (tail a)
  | n+1 => writeLog e 56 (base a+i) :: quiet e 57 :: quiet e 58 :: quiet e 59 :: wipe e a (i+8) n

private theorem byteLoop {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (ha : admitted e m a) (he : Entry m a) (ok : valid a) (fit : need a ≤ a.extent)
    (n i : Nat) (len : i+1*(n+1) = bytes a)
    (s61 : State) (H61 : Ready e a 61 s61) (done : Cleared m a i s61.mem.read8)
    (ptr : get s61 10 = addr (base a+i)) (cnt : get s61 12 = addr (1*(n+1))) :
    Runs e m a s61 (suffix e a i (n+1)) := by
  have hb := he.bounds
  have hz := sizes fit
  obtain ⟨s62,step61,H62,next,x⟩ := byteNext ha he fit H61 (by omega) done ptr
  let s63 := (put s62 10 (addr (base a+(i+1)))).advancePC
  obtain ⟨step62,H63⟩ := logicalStep ha (s := s62) H62 10 (addr (base a+(i+1)))
    (by decide) (by unfold lengthOf;decide) (immOp .ADD 10 10 1) rfl (by
      change (put s62 10 (AddWithCarry64 (get s62 10) 1 false).1).advancePC = _
      rw [addWithCarry64_false_res,x,ptr,← Nat.add_assoc];change (put s62 10 (addr (base a+i) + addr 1)).advancePC = _;rw [← BitVec.ofNat_add])
    (Event.mk.injEq .. |>.mpr ⟨H62.pc,H62.sp,rfl,rfl⟩) rfl rfl
  let s64 := (put s63 12 (addr (1*n))).advancePC
  obtain ⟨step63,H64⟩ := logicalStep ha (s := s63) H63 12 (addr (1*n))
    (by decide) (by unfold lengthOf;decide) (immOp .SUB 12 12 1) rfl (by
      change (put s63 12 (AddWithCarry64 (get s63 12) (~~~1) true).1).advancePC = _
      rw [subResult,show get s63 12 = addr (1*(n+1)) from (x 12).trans cnt,
        show 1*(n+1) = 1*n+1 by omega];unfold addr;rw [BitVec.ofNat_add];simp [BitVec.add_sub_cancel])
    (Event.mk.injEq .. |>.mpr ⟨H63.pc,H63.sp,rfl,rfl⟩) rfl rfl
  have step64 : Fragment e s64 (s64.setPC (s64.pc + if n = 0 then 4 else -12)) (quiet e 64) :=
    single ha.1 H64.mem.loaded H64.running H64.pc (by unfold lengthOf;decide)
      (.cbz .W64 true (r 12) (-12)) rfl rfl rfl (by
        have eq : ((s64.readReg64 (r 12) != 0) == true) = decide (n ≠ 0) := by
          change ((addr (1*n) != 0) == true) = _
          apply Bool.eq_iff_iff.mpr; simp [bne_iff_ne, zeroIFF (show n < 2^64 by omega)]
        rw [zeroBranch _ _ _ _ _ _ eq]
        by_cases hn : n = 0 <;> simp [hn]) (Event.mk.injEq .. |>.mpr ⟨H64.pc,H64.sp,rfl,rfl⟩)
  rw [suffix]
  refine thenRun step61 (thenRun step62 (thenRun step63 (thenRun step64 ?_)))
  cases n with
  | zero =>
    rw [ite_eq_left rfl]
    rw [show i+1 = bytes a by omega] at next
    exact finish65 ha _ (H64.jump 4 rfl) (next.done he ok fit)
  | succ n =>
    rw [ite_eq_right (by omega)]
    exact byteLoop ha he ok fit n (i+1) (by omega) _ (H64.jump (-12) rfl) next rfl rfl
termination_by n

private theorem remainder {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (ha : admitted e m a) (he : Entry m a) (ok : valid a) (fit : need a ≤ a.extent)
    {i : Nat} (len : i+tail a = bytes a)
    {s : State} (h : Ready e a 60 s) (done : Cleared m a i s.mem.read8)
    (ptr : get s 10 = addr (base a+i)) (cnt : get s 12 = addr (tail a)) :
    Runs e m a s (wipe e a i 0) := by
  have hz := sizes fit
  have st : Fragment e s (s.setPC (s.pc + if tail a = 0 then 20 else 4)) (quiet e 60) :=
    single ha.1 h.mem.loaded h.running h.pc (by unfold lengthOf;decide)
      (.cbz .W64 false (r 12) 20) rfl rfl rfl (by
        have eq : ((s.readReg64 (r 12) != 0) == false) = decide (tail a = 0) := by
          change ((get s 12 != 0) == false) = _
          rw [cnt]
          apply Bool.eq_iff_iff.mpr; simp [zeroIFF (show tail a < 2^64 by omega)]
        rw [zeroBranch _ _ _ _ _ _ eq]
        by_cases hn : tail a = 0 <;> simp [hn]) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  rw [wipe]
  refine thenRun st ?_
  cases ht : tail a with
  | zero =>
    rw [ite_eq_left rfl]
    rw [show i = bytes a by omega] at done
    exact finish65 ha _ (h.jump 20 rfl) (done.done he ok fit)
  | succ n =>
    rw [ite_eq_right (by omega)]
    exact byteLoop ha he ok fit n i (by omega) _ (h.jump 4 rfl) done ptr
      (by rw [Nat.one_mul,← ht];exact cnt)

private theorem clearLoop {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (ha : admitted e m a) (he : Entry m a) (ok : valid a) (fit : need a ≤ a.extent)
    (n i : Nat) (len : i+8*(n+1)+tail a = bytes a)
    (s56 : State) (H56 : Ready e a 56 s56) (done : Cleared m a i s56.mem.read8)
    (ptr : get s56 10 = addr (base a+i)) (cnt : get s56 11 = addr (8*(n+1))) (rem : get s56 12 = addr (tail a)) :
    Runs e m a s56 (wipe e a i (n+1)) := by
  have hb := he.bounds
  have hz := sizes fit
  obtain ⟨s57,step56,H57,wr,x⟩ := storeNext ha H56 .xzr 10 0 (base a+i) 0
    (by unfold lengthOf;decide) rfl (by rw [ptr];exact BitVec.add_zero _) rfl (by decide)
    (by unfold Fits base;omega) (by intro q hq;unfold Within base at hq;unfold Writable Within;omega)
  have next := done.word he fit wr
  let s58 := (put s57 10 (addr (base a+(i+8)))).advancePC
  obtain ⟨step57,H58⟩ := logicalStep ha (s := s57) H57 10 (addr (base a+(i+8)))
    (by decide) (by unfold lengthOf;decide) (immOp .ADD 10 10 8) rfl (by
      change (put s57 10 (AddWithCarry64 (get s57 10) 8 false).1).advancePC = _
      rw [addWithCarry64_false_res,x,ptr,← Nat.add_assoc];change (put s57 10 (addr (base a+i) + addr 8)).advancePC = _;rw [← BitVec.ofNat_add])
    (Event.mk.injEq .. |>.mpr ⟨H57.pc,H57.sp,rfl,rfl⟩) rfl rfl
  let s59 := (put s58 11 (addr (8*n))).advancePC
  obtain ⟨step58,H59⟩ := logicalStep ha (s := s58) H58 11 (addr (8*n))
    (by decide) (by unfold lengthOf;decide) (immOp .SUB 11 11 8) rfl (by
      change (put s58 11 (AddWithCarry64 (get s58 11) (~~~8) true).1).advancePC = _
      rw [subResult,show get s58 11 = addr (8*(n+1)) from (x 11).trans cnt,
        show 8*(n+1) = 8*n+8 by omega];unfold addr;rw [BitVec.ofNat_add];simp [BitVec.add_sub_cancel])
    (Event.mk.injEq .. |>.mpr ⟨H58.pc,H58.sp,rfl,rfl⟩) rfl rfl
  have step59 : Fragment e s59 (s59.setPC (s59.pc + if n = 0 then 4 else -12)) (quiet e 59) :=
    single ha.1 H59.mem.loaded H59.running H59.pc (by unfold lengthOf;decide)
      (.cbz .W64 true (r 11) (-12)) rfl rfl rfl (by
        have eq : ((s59.readReg64 (r 11) != 0) == true) = decide (n ≠ 0) := by
          change ((addr (8*n) != 0) == true) = _
          apply Bool.eq_iff_iff.mpr; simp [bne_iff_ne, zeroIFF (show 8*n < 2^64 by omega)];omega
        rw [zeroBranch _ _ _ _ _ _ eq]
        by_cases hn : n = 0 <;> simp [hn]) (Event.mk.injEq .. |>.mpr ⟨H59.pc,H59.sp,rfl,rfl⟩)
  have rem2 : get s59 12 = addr (tail a) := (x 12).trans rem
  rw [wipe]
  refine thenRun step56 (thenRun step57 (thenRun step58 (thenRun step59 ?_)))
  cases n with
  | zero =>
    rw [ite_eq_left rfl]
    exact remainder ha he ok fit (by omega) (H59.jump 4 rfl) next rfl (by rw [getPc];exact rem2)
  | succ n =>
    rw [ite_eq_right (by omega)]
    exact clearLoop ha he ok fit n (i+8) (by omega) _ (H59.jump (-12) rfl) next
      (by rw [getPc];change get s59 10 = _;simp only [s59,s58,getNext,getPutOther _ _ _ _ (by decide : BitVec.ofNat 5 10 ≠ BitVec.ofNat 5 11),getPutSame _ 10 _ (by decide)])
      (by rw [getPc];simp only [s59,getNext,getPutSame _ 11 _ (by decide)]) (by rw [getPc];exact rem2)
termination_by n

private theorem lowBits {n : Nat} (h : n < 2^64) :
    addr n &&& 7#64 = addr (n%8) := by
  rw [BitVec.toNat_eq,BitVec.toNat_and,addr_exact h,addr_exact (show n%8 < 2^64 by omega)]
  exact Nat.and_two_pow_sub_one_eq_mod n 3

private theorem maskBits {n : Nat} (h : n < 2^64) :
    addr n &&& (-8#64) = addr (n/8*8) := by
  have mask (x : BitVec 64) : x &&& (-8#64) = (x >>> 3) <<< 3 :=
    (BitVec.shiftLeft_ushiftRight (n := 3) (x := x)).symm
  rw [mask,BitVec.toNat_eq,BitVec.toNat_shiftLeft,BitVec.toNat_ushiftRight,
    addr_exact h,Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,BitVec.toNat_ofNat]

def success (e : Env) (a : Args) :=
  quiet e 38 :: writeLog e 39 (a.seen+8) :: writeLog e 40 (a.seen+16) :: writeLog e 41 (a.seen+24) :: writeLog e 42 (a.seen+32) :: writeLog e 43 (a.seen+40) :: writeLog e 44 (a.seen+48) :: writeLog e 45 (a.seen+56) :: writeLog e 46 (a.seen+64) :: writeLog e 47 (a.seen+72) :: writeLog e 48 (a.seen+80) :: writeLog e 49 (a.seen+88) :: writeLog e 50 (a.seen+96) :: writeLog e 51 (a.seen+104) :: quiet e 52 :: quiet e 53 :: quiet e 54 :: quiet e 55 :: wipe e a 0 (SeenInit.words a)

private theorem fill {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (ha : admitted e m a) (he : Entry m a) (ok : valid a) (fit : need a ≤ a.extent)
    (s38 : State) (H38 : Ready e a 38 s38) (mem : s38.mem.read8 = m)
    (v1 : get s38 1 = addr (a.seen))
    (v4 : get s38 4 = addr (SeenSize.indexSlots a.keys))
    (v5 : get s38 5 = addr (keysAt a))
    (v6 : get s38 6 = addr (bitsAt a))
    (v7 : get s38 7 = addr (blocksAt a))
    (v8 : get s38 8 = addr (rootsAt a))
    (v9 : get s38 9 = addr (headersAt a))
    (v11 : get s38 11 = addr (a.extent))
    : Runs e m a s38 (success e a) := by
  have hb := he.bounds
  have hz := sizes fit
  have hp := parts a
  have h8 : Filled m a 8 s38.mem.read8 := mem.symm ▸ SeenInit.initial m a
  let s39 := (put s38 3 (addr 112)).advancePC
  obtain ⟨step38,H39⟩ := logicalStep ha (s := s38) H38 3 (addr 112)
    (by decide) (by unfold lengthOf;decide) (movZ 3 112) rfl (by
      exact movZStep e.prog s38 3 112)
    (Event.mk.injEq .. |>.mpr ⟨H38.pc,H38.sp,rfl,rfl⟩) rfl rfl
  obtain ⟨s40,step39,H40,wr39,x39⟩ := storeNext ha (s := s39) H39 (r 5) 1 8 (a.seen+8) (keysAt a)
    (by unfold lengthOf;decide) rfl (by rw [show get s39 1 = addr a.seen from v1,← BitVec.ofNat_add])
    (v5) (by omega) (by unfold Fits;omega) (by intro q hq;unfold Within at hq;unfold Writable Within;omega)
  have h16 := h8.write he fit (by decide) (by decide) (by decide) wr39
  obtain ⟨s41,step40,H41,wr40,x40⟩ := storeNext ha (s := s40) H40 .xzr 1 16 (a.seen+16) (0)
    (by unfold lengthOf;decide) rfl (by rw [show get s40 1 = addr a.seen from (x39 1).trans (v1),← BitVec.ofNat_add])
    (rfl) (by omega) (by unfold Fits;omega) (by intro q hq;unfold Within at hq;unfold Writable Within;omega)
  have h24 := h16.write he fit (by decide) (by decide) (by decide) wr40
  obtain ⟨s42,step41,H42,wr41,x41⟩ := storeNext ha (s := s41) H41 (r 6) 1 24 (a.seen+24) (bitsAt a)
    (by unfold lengthOf;decide) rfl (by rw [show get s41 1 = addr a.seen from (x40 1).trans ((x39 1).trans (v1)),← BitVec.ofNat_add])
    ((x40 6).trans ((x39 6).trans (v6))) (by omega) (by unfold Fits;omega) (by intro q hq;unfold Within at hq;unfold Writable Within;omega)
  have h32 := h24.write he fit (by decide) (by decide) (by decide) wr41
  obtain ⟨s43,step42,H43,wr42,x42⟩ := storeNext ha (s := s42) H42 .xzr 1 32 (a.seen+32) (0)
    (by unfold lengthOf;decide) rfl (by rw [show get s42 1 = addr a.seen from (x41 1).trans ((x40 1).trans ((x39 1).trans (v1))),← BitVec.ofNat_add])
    (rfl) (by omega) (by unfold Fits;omega) (by intro q hq;unfold Within at hq;unfold Writable Within;omega)
  have h40 := h32.write he fit (by decide) (by decide) (by decide) wr42
  obtain ⟨s44,step43,H44,wr43,x43⟩ := storeNext ha (s := s43) H43 (r 7) 1 40 (a.seen+40) (blocksAt a)
    (by unfold lengthOf;decide) rfl (by rw [show get s43 1 = addr a.seen from (x42 1).trans ((x41 1).trans ((x40 1).trans ((x39 1).trans (v1)))),← BitVec.ofNat_add])
    ((x42 7).trans ((x41 7).trans ((x40 7).trans ((x39 7).trans (v7))))) (by omega) (by unfold Fits;omega) (by intro q hq;unfold Within at hq;unfold Writable Within;omega)
  have h48 := h40.write he fit (by decide) (by decide) (by decide) wr43
  obtain ⟨s45,step44,H45,wr44,x44⟩ := storeNext ha (s := s44) H44 .xzr 1 48 (a.seen+48) (0)
    (by unfold lengthOf;decide) rfl (by rw [show get s44 1 = addr a.seen from (x43 1).trans ((x42 1).trans ((x41 1).trans ((x40 1).trans ((x39 1).trans (v1))))),← BitVec.ofNat_add])
    (rfl) (by omega) (by unfold Fits;omega) (by intro q hq;unfold Within at hq;unfold Writable Within;omega)
  have h56 := h48.write he fit (by decide) (by decide) (by decide) wr44
  obtain ⟨s46,step45,H46,wr45,x45⟩ := storeNext ha (s := s45) H45 (r 9) 1 56 (a.seen+56) (headersAt a)
    (by unfold lengthOf;decide) rfl (by rw [show get s45 1 = addr a.seen from (x44 1).trans ((x43 1).trans ((x42 1).trans ((x41 1).trans ((x40 1).trans ((x39 1).trans (v1)))))),← BitVec.ofNat_add])
    ((x44 9).trans ((x43 9).trans ((x42 9).trans ((x41 9).trans ((x40 9).trans ((x39 9).trans (v9))))))) (by omega) (by unfold Fits;omega) (by intro q hq;unfold Within at hq;unfold Writable Within;omega)
  have h64 := h56.write he fit (by decide) (by decide) (by decide) wr45
  obtain ⟨s47,step46,H47,wr46,x46⟩ := storeNext ha (s := s46) H46 .xzr 1 64 (a.seen+64) (0)
    (by unfold lengthOf;decide) rfl (by rw [show get s46 1 = addr a.seen from (x45 1).trans ((x44 1).trans ((x43 1).trans ((x42 1).trans ((x41 1).trans ((x40 1).trans ((x39 1).trans (v1))))))),← BitVec.ofNat_add])
    (rfl) (by omega) (by unfold Fits;omega) (by intro q hq;unfold Within at hq;unfold Writable Within;omega)
  have h72 := h64.write he fit (by decide) (by decide) (by decide) wr46
  obtain ⟨s48,step47,H48,wr47,x47⟩ := storeNext ha (s := s47) H47 .xzr 1 72 (a.seen+72) (0)
    (by unfold lengthOf;decide) rfl (by rw [show get s47 1 = addr a.seen from (x46 1).trans ((x45 1).trans ((x44 1).trans ((x43 1).trans ((x42 1).trans ((x41 1).trans ((x40 1).trans ((x39 1).trans (v1)))))))),← BitVec.ofNat_add])
    (rfl) (by omega) (by unfold Fits;omega) (by intro q hq;unfold Within at hq;unfold Writable Within;omega)
  have h80 := h72.write he fit (by decide) (by decide) (by decide) wr47
  obtain ⟨s49,step48,H49,wr48,x48⟩ := storeNext ha (s := s48) H48 (r 3) 1 80 (a.seen+80) (112)
    (by unfold lengthOf;decide) rfl (by rw [show get s48 1 = addr a.seen from (x47 1).trans ((x46 1).trans ((x45 1).trans ((x44 1).trans ((x43 1).trans ((x42 1).trans ((x41 1).trans ((x40 1).trans ((x39 1).trans (v1))))))))),← BitVec.ofNat_add])
    ((x47 3).trans ((x46 3).trans ((x45 3).trans ((x44 3).trans ((x43 3).trans ((x42 3).trans ((x41 3).trans ((x40 3).trans ((x39 3).trans (rfl)))))))))) (by omega) (by unfold Fits;omega) (by intro q hq;unfold Within at hq;unfold Writable Within;omega)
  have h88 := h80.write he fit (by decide) (by decide) (by decide) wr48
  obtain ⟨s50,step49,H50,wr49,x49⟩ := storeNext ha (s := s49) H49 (r 4) 1 88 (a.seen+88) (SeenSize.indexSlots a.keys)
    (by unfold lengthOf;decide) rfl (by rw [show get s49 1 = addr a.seen from (x48 1).trans ((x47 1).trans ((x46 1).trans ((x45 1).trans ((x44 1).trans ((x43 1).trans ((x42 1).trans ((x41 1).trans ((x40 1).trans ((x39 1).trans (v1)))))))))),← BitVec.ofNat_add])
    ((x48 4).trans ((x47 4).trans ((x46 4).trans ((x45 4).trans ((x44 4).trans ((x43 4).trans ((x42 4).trans ((x41 4).trans ((x40 4).trans ((x39 4).trans (v4))))))))))) (by omega) (by unfold Fits;omega) (by intro q hq;unfold Within at hq;unfold Writable Within;omega)
  have h96 := h88.write he fit (by decide) (by decide) (by decide) wr49
  obtain ⟨s51,step50,H51,wr50,x50⟩ := storeNext ha (s := s50) H50 (r 8) 1 96 (a.seen+96) (rootsAt a)
    (by unfold lengthOf;decide) rfl (by rw [show get s50 1 = addr a.seen from (x49 1).trans ((x48 1).trans ((x47 1).trans ((x46 1).trans ((x45 1).trans ((x44 1).trans ((x43 1).trans ((x42 1).trans ((x41 1).trans ((x40 1).trans ((x39 1).trans (v1))))))))))),← BitVec.ofNat_add])
    ((x49 8).trans ((x48 8).trans ((x47 8).trans ((x46 8).trans ((x45 8).trans ((x44 8).trans ((x43 8).trans ((x42 8).trans ((x41 8).trans ((x40 8).trans ((x39 8).trans (v8)))))))))))) (by omega) (by unfold Fits;omega) (by intro q hq;unfold Within at hq;unfold Writable Within;omega)
  have h104 := h96.write he fit (by decide) (by decide) (by decide) wr50
  obtain ⟨s52,step51,H52,wr51,x51⟩ := storeNext ha (s := s51) H51 .xzr 1 104 (a.seen+104) (0)
    (by unfold lengthOf;decide) rfl (by rw [show get s51 1 = addr a.seen from (x50 1).trans ((x49 1).trans ((x48 1).trans ((x47 1).trans ((x46 1).trans ((x45 1).trans ((x44 1).trans ((x43 1).trans ((x42 1).trans ((x41 1).trans ((x40 1).trans ((x39 1).trans (v1)))))))))))),← BitVec.ofNat_add])
    (rfl) (by omega) (by unfold Fits;omega) (by intro q hq;unfold Within at hq;unfold Writable Within;omega)
  have h112 := h104.write he fit (by decide) (by decide) (by decide) wr51
  let s53 := (put s52 10 (addr (base a))).advancePC
  obtain ⟨step52,H53⟩ := logicalStep ha (s := s52) H52 10 (addr (base a))
    (by decide) (by unfold lengthOf;decide) (immOp .ADD 10 1 112) rfl (by
      change (put s52 10 (AddWithCarry64 (get s52 1) 112 false).1).advancePC = _
      rw [addWithCarry64_false_res,show get s52 1 = addr a.seen from (x51 1).trans ((x50 1).trans ((x49 1).trans ((x48 1).trans ((x47 1).trans ((x46 1).trans ((x45 1).trans ((x44 1).trans ((x43 1).trans ((x42 1).trans ((x41 1).trans ((x40 1).trans ((x39 1).trans (v1)))))))))))))]
      change (put s52 10 (addr a.seen + addr 112)).advancePC = _
      rw [← BitVec.ofNat_add];rfl)
    (Event.mk.injEq .. |>.mpr ⟨H52.pc,H52.sp,rfl,rfl⟩) rfl rfl
  let s54 := (put s53 11 (addr (bytes a))).advancePC
  obtain ⟨step53,H54⟩ := logicalStep ha (s := s53) H53 11 (addr (bytes a))
    (by decide) (by unfold lengthOf;decide) (immOp .SUB 11 11 112) rfl (by
      change (put s53 11 (AddWithCarry64 (get s53 11) (~~~112) true).1).advancePC = _
      rw [subResult,show get s53 11 = addr a.extent from (x51 11).trans ((x50 11).trans ((x49 11).trans ((x48 11).trans ((x47 11).trans ((x46 11).trans ((x45 11).trans ((x44 11).trans ((x43 11).trans ((x42 11).trans ((x41 11).trans ((x40 11).trans ((x39 11).trans (v11))))))))))))),show a.extent = bytes a+112 by omega]
      unfold addr;rw [BitVec.ofNat_add];simp [BitVec.add_sub_cancel])
    (Event.mk.injEq .. |>.mpr ⟨H53.pc,H53.sp,rfl,rfl⟩) rfl rfl
  let s55 := (put s54 12 (addr (tail a))).advancePC
  obtain ⟨step54,H55⟩ := logicalStep ha (s := s54) H54 12 (addr (tail a))
    (by decide) (by unfold lengthOf;decide) (.logicalImm .W64 .AND (r 12) (r 11) 7) rfl (by
      change (put s54 12 (addr (bytes a) &&& 7#64)).advancePC = _
      rw [lowBits (by omega)];rfl)
    (Event.mk.injEq .. |>.mpr ⟨H54.pc,H54.sp,rfl,rfl⟩) rfl rfl
  let s56 := (put s55 11 (addr (8*SeenInit.words a))).advancePC
  obtain ⟨step55,H56⟩ := logicalStep ha (s := s55) H55 11 (addr (8*SeenInit.words a))
    (by decide) (by unfold lengthOf;decide) (.logicalImm .W64 .AND (r 11) (r 11) (-8)) rfl (by
      change (put s55 11 (addr (bytes a) &&& (-8#64))).advancePC = _
      rw [maskBits (by omega),Nat.mul_comm 8];rfl)
    (Event.mk.injEq .. |>.mpr ⟨H55.pc,H55.sp,rfl,rfl⟩) rfl rfl
  have run : Runs e m a s56 (wipe e a 0 (SeenInit.words a)) := by
    generalize hh : SeenInit.words a = n
    cases n with
    | zero => omega
    | succ n =>
      exact clearLoop ha he ok fit n 0 (by omega) s56 H56 (h112.ready he fit) rfl
        (by rw [← hh];rfl) rfl
  exact thenRun step38 (thenRun step39 (thenRun step40 (thenRun step41 (thenRun step42 (thenRun step43 (thenRun step44 (thenRun step45 (thenRun step46 (thenRun step47 (thenRun step48 (thenRun step49 (thenRun step50 (thenRun step51 (thenRun step52 (thenRun step53 (thenRun step54 (thenRun step55 (run))))))))))))))))))
def failure (e : Env) := [quiet e 67,quiet e 68]

def scan (e : Env) (rest : List Event) : Nat → List Event
  | 0 => quiet e 5 :: quiet e 6 :: rest
  | i+1 => quiet e 5 :: quiet e 6 :: quiet e 7 :: quiet e 8 :: scan e rest i

def path35 (e : Env) (a : Args) :=
  readLog e 35 (a.seen) :: quiet e 36 :: quiet e 37 :: (if a.extent < need a then failure e else success e a)

def path32 (e : Env) (a : Args) :=
  readLog e 32 (a.room+24) :: quiet e 33 :: quiet e 34 :: (if 2^64 ≤ need a then failure e else path35 e a)

def path27 (e : Env) (a : Args) :=
  readLog e 27 (a.room+32) :: quiet e 28 :: quiet e 29 :: (if 2^64 ≤ a.roots*128 then failure e else quiet e 30 :: quiet e 31 :: (if 2^64 ≤ headersAt a then failure e else path32 e a))

def path20 (e : Env) (a : Args) :=
  readLog e 20 (a.room+16) :: quiet e 21 :: quiet e 22 :: quiet e 23 :: (if 2^64 ≤ a.blocks*48 then failure e else quiet e 24 :: quiet e 25 :: quiet e 26 :: (if 2^64 ≤ rootsAt a then failure e else path27 e a))

def path9 (e : Env) (a : Args) :=
  quiet e 9 :: quiet e 10 :: quiet e 11 :: quiet e 12 :: readLog e 13 (a.room+8) :: quiet e 14 :: quiet e 15 :: quiet e 16 :: (if 2^64 ≤ a.bits*320 then failure e else quiet e 17 :: quiet e 18 :: quiet e 19 :: (if 2^64 ≤ blocksAt a then failure e else path20 e a))

def footprint (e : Env) (_m : Lantern.Reference.Memory) (a : Args) :=
  readLog e 0 (a.room) :: quiet e 1 :: quiet e 2 :: (if 2^31 ≤ a.keys then failure e else quiet e 3 :: quiet e 4 :: scan e (path9 e a) (loopCount a.keys))

private theorem followBranch {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (ha : admitted e m a) {s : State} {i : Nat} (h : Ready e a i s)
    (small : i < lengthOf (shape a)) (op : Instr) (hw : instruction (shape a) i = op)
    (flag : Prop) [Decidable flag] (d : BitVec 64) (off : addr (4*i) + d = addr (4*67))
    (step : e.prog.evalInst op s = s.setPC (if decide flag then s.pc + d else s.pc + 4))
    (noRet : isReturn op = false) (noCall : isCall op = false) (obs : event op s = quiet e i)
    (fail : flag → Post m a 1 s.mem.read8)
    (l : List Event) (next : ¬flag → Ready e a (i+1) s.advancePC → Runs e m a s.advancePC l) :
    Runs e m a s (quiet e i :: if flag then failure e else l) := by
  have st := single ha.1 h.mem.loaded h.running h.pc small op hw noRet noCall step obs
  refine thenRun st ?_
  by_cases bad : flag
  · simp only [bad,decide_true,ite_true];exact finish67 ha _ (h.jump d off) (fail bad)
  · simp only [bad,decide_false,ite_false];exact next bad h.follow

private theorem flagsNext {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (ha : admitted e m a) {s : State} {i : Nat} (h : Ready e a i s)
    (dst : Nat) (v : BitVec 64) (flags : PState) (small : dst < 18)
    (hi : i < lengthOf (shape a)) (op : Instr) (hw : instruction (shape a) i = op)
    (heval : e.prog.evalInst op s = ((put s dst v).setPState flags).advancePC)
    (hQuiet : event op s = quiet e i) (hx : isReturn op = false) (hy : isCall op = false) :
    let b := ((put s dst v).setPState flags).advancePC
    Fragment e s b (quiet e i) ∧ Ready e a (i+1) b := by
  intro b
  refine ⟨single ha.1 h.mem.loaded h.running h.pc hi op hw hx hy heval hQuiet,
    ⟨advancePcAt (s := (put s dst v).setPState flags) h.pc,h.running,h.mem,h.sp,h.fp,?_⟩⟩
  intro j lo up
  simp only [b,getNext,getPS,getPutOther _ _ _ _ (apartReg lo up small),h.saved j lo up]

private theorem slotsBound (k : Nat) (hk : k < 2^31) :
    addr (SeenSize.indexSlots k*4+119) &&& (-8#64) = addr (112 + SeenSize.indexBytes k) := by
  have b := Lantern.Proofs.SeenSize.indexSlots_bound hk
  rw [maskBits (by omega)]
  congr 1
  unfold SeenSize.indexBytes SeenSize.indexStride roundUp8
  omega

private theorem stage35 {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (ha : admitted e m a) (he : Entry m a) (ok : valid a)
    (s35 : State) (H35 : Ready e a 35 s35) (mem : s35.mem.read8 = m)
    (v1 : get s35 1 = addr (a.seen))
    (v4 : get s35 4 = addr (SeenSize.indexSlots a.keys))
    (v5 : get s35 5 = addr (keysAt a))
    (v6 : get s35 6 = addr (bitsAt a))
    (v7 : get s35 7 = addr (blocksAt a))
    (v8 : get s35 8 = addr (rootsAt a))
    (v9 : get s35 9 = addr (headersAt a))
    (v2 : get s35 2 = addr (need a))
    : Runs e m a s35 (path35 e a) := by
  have hb := he.bounds
  have hp := parts a
  let s36 := (put s35 11 (addr (u64At s35.mem.read8 (a.seen)))).advancePC
  obtain ⟨step35,H36⟩ := readStep ha (s := s35) H35 11 1 0 (a.seen) (by decide)
    (by unfold lengthOf;decide) rfl (by rw [show get s35 1 = addr a.seen from v1,← BitVec.ofNat_add] <;> rfl)
    (by intro j hj;rw [← BitVec.ofNat_add];unfold Readable Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega)
  have val36 : get s36 11 = addr a.extent := by
    rw [show get s36 11 = addr (u64At s35.mem.read8 (a.seen)) from rfl,show s35.mem.read8 = m from mem,he.sizeEq]
  have value : get s36 2 = addr (need a) := by exact v2
  let s37 := (s36.setPState (AddWithCarry64 (get s36 11) (~~~(get s36 2)) true).2).advancePC
  have H37 := H36.flags (AddWithCarry64 (get s36 11) (~~~(get s36 2)) true).2
  have step36 : Fragment e s36 s37 (quiet e 36) :=
    single ha.1 H36.mem.loaded H36.running H36.pc (by unfold lengthOf;decide)
      (.addSubShift .W64 .SUBS .xzr (r 11) (r 2) .LSL 0) rfl rfl rfl
      (cmpStep _ _ _ _) (Event.mk.injEq .. |>.mpr ⟨H36.pc,H36.sp,rfl,rfl⟩)
  unfold path35
  refine thenRun step35 (thenRun step36 (?_))
  refine followBranch ha (s := s37) H37 (by unfold lengthOf;decide) (.bCond .CC 120) rfl
    (a.extent < need a) 120 rfl (by
      apply condBranch
      change ConditionHolds .CC (AddWithCarry64 (get s36 11) (~~~(get s36 2)) true).2 = _
      rw [condCC,val36,value]
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq,BitVec.lt_def,addr_exact (show a.extent < 2^64 by omega),addr_exact (show need a < 2^64 from ok.2)]) rfl rfl (Event.mk.injEq .. |>.mpr ⟨H37.pc,H37.sp,rfl,rfl⟩) (fun fail => ?_) _ ?_
  · rw [show s37.mem.read8 = m from mem]; exact reject he (Or.inr fail)
  intro pass37 H38
  let s38 := s37.advancePC
  exact fill ha he ok (Nat.not_lt.mp pass37) s38 H38 mem v1 v4 v5 v6 v7 v8 v9 val36
private theorem badPart {a : Args} (ok : valid a) :
    a.bits*320 < 2^64 ∧ blocksAt a < 2^64 ∧ a.blocks*48 < 2^64 ∧ rootsAt a < 2^64 ∧
      a.roots*128 < 2^64 ∧ headersAt a < 2^64 ∧ need a < 2^64 := by
  have b : need a < 2^64 := ok.2
  have hp := parts a
  unfold headersAt rootsAt blocksAt at *
  omega

private theorem hiMul (p : Program) (s : State) (dst : Nat) :
    p.evalInst (.dataProc3 .W64 .UMULH (r dst) (r 2) (r 3) .xzr) s =
      (put s dst ((((get s 2).zeroExtend 128 * (get s 3).zeroExtend 128) >>> 64).truncate 64)).advancePC := by
  simp [Program.evalInst,execInstWithSvc,State.writeReg]

private theorem loMul (p : Program) (s : State) (dst : Nat) :
    p.evalInst (.dataProc3 .W64 .MADD (r dst) (r 2) (r 3) .xzr) s =
      (put s dst (get s 2 * get s 3)).advancePC := by
  simp [Program.evalInst,execInstWithSvc,State.readReg64,State.writeReg] <;> rfl

private theorem flagNonzero {x : BitVec 64} {n : Nat} (h : x = 0#64 ↔ n < 2^64) :
    ((x != 0) == true) = decide (2^64 ≤ n) := by
  apply Bool.eq_iff_iff.mpr
  simp [bne_iff_ne,h]


private theorem stage32 {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (ha : admitted e m a) (he : Entry m a) (small : a.keys < 2^31) (bound : headersAt a < 2^64)
    (s32 : State) (H32 : Ready e a 32 s32) (mem : s32.mem.read8 = m)
    (v0 : get s32 0 = addr (a.room))
    (v1 : get s32 1 = addr (a.seen))
    (v4 : get s32 4 = addr (SeenSize.indexSlots a.keys))
    (v5 : get s32 5 = addr (keysAt a))
    (v6 : get s32 6 = addr (bitsAt a))
    (v7 : get s32 7 = addr (blocksAt a))
    (v8 : get s32 8 = addr (rootsAt a))
    (v9 : get s32 9 = addr (headersAt a))
    : Runs e m a s32 (path32 e a) := by
  have hb := he.bounds
  have hp := parts a
  unfold path32
  let s33 := (put s32 2 (addr (u64At s32.mem.read8 (a.room+24)))).advancePC
  obtain ⟨step32,H33⟩ := readStep ha (s := s32) H32 2 0 24 (a.room+24) (by decide)
    (by unfold lengthOf;decide) rfl (by rw [show get s32 0 = addr a.room from v0,← BitVec.ofNat_add] <;> rfl)
    (by intro j hj;rw [← BitVec.ofNat_add];unfold Readable Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega)
  have val33 : get s33 2 = addr a.headers := by
    rw [show get s33 2 = addr (u64At s32.mem.read8 (a.room+24)) from rfl,show s32.mem.read8 = m from mem,he.headersEq]
  let s34 := ((put s33 2 (addr (need a))).setPState (AddWithCarry64 (addr (headersAt a)) (addr (a.headers) <<< (0:Nat)) false).2).advancePC
  obtain ⟨step33,H34⟩ := flagsNext ha (s := s33) H33 2 (addr (need a)) (AddWithCarry64 (addr (headersAt a)) (addr (a.headers) <<< (0:Nat)) false).2
    (by decide) (by unfold lengthOf;decide) (adds 2 9 2 0) rfl (by
      rw [lantern_seen_size.addsStep _ _ _ _ _ _ (by decide)]
      change ((put s33 2 (get s33 9 + (get s33 2 <<< (0:Nat)))).setPState
        (AddWithCarry64 (get s33 9) (get s33 2 <<< (0:Nat)) false).2).advancePC = _
      rw [show get s33 9 = addr (headersAt a) from v9,show get s33 2 = addr (a.headers) from val33,
        Lantern.Proofs.SeenSize.shiftLow (a.headers) 0,lantern_seen_size.wordAdd]
      have ht : headersAt a + (a.headers) * 2^0 = need a := by omega
      rw [ht]) (Event.mk.injEq .. |>.mpr ⟨H33.pc,H33.sp,rfl,rfl⟩) rfl rfl
  refine thenRun step32 (thenRun step33 (?_))
  refine followBranch ha (s := s34) H34 (by unfold lengthOf;decide) (.bCond .CS 132) rfl
    (2^64 ≤ need a) 132 rfl (by
      apply condBranch
      change (AddWithCarry64 (addr (headersAt a)) (addr (a.headers) <<< (0:Nat)) false).2.c = _
      rw [Lantern.Proofs.SeenSize.shiftLow (a.headers) 0,lantern_seen_size.sumCarryOfNat (by omega) (by omega)]
      have ht : headersAt a + (a.headers) * 2^0 = need a := by omega
      rw [ht]) rfl rfl (Event.mk.injEq .. |>.mpr ⟨H34.pc,H34.sp,rfl,rfl⟩) (fun fail => ?_) _ ?_
  · rw [show s34.mem.read8 = m from mem]; exact reject he (Or.inl (fun ok => by have hv := badPart ok;omega))
  intro pass34 H35
  let s35 := s34.advancePC
  exact stage35 ha he ⟨small,Nat.lt_of_not_ge pass34⟩ s35 H35 mem v1 v4 v5 v6 v7 v8 v9 rfl
private theorem stage27 {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (ha : admitted e m a) (he : Entry m a) (small : a.keys < 2^31) (bound : rootsAt a < 2^64)
    (s27 : State) (H27 : Ready e a 27 s27) (mem : s27.mem.read8 = m)
    (v0 : get s27 0 = addr (a.room))
    (v1 : get s27 1 = addr (a.seen))
    (v4 : get s27 4 = addr (SeenSize.indexSlots a.keys))
    (v5 : get s27 5 = addr (keysAt a))
    (v6 : get s27 6 = addr (bitsAt a))
    (v7 : get s27 7 = addr (blocksAt a))
    (v8 : get s27 8 = addr (rootsAt a))
    : Runs e m a s27 (path27 e a) := by
  have hb := he.bounds
  have hp := parts a
  unfold path27
  let s28 := (put s27 2 (addr (u64At s27.mem.read8 (a.room+32)))).advancePC
  obtain ⟨step27,H28⟩ := readStep ha (s := s27) H27 2 0 32 (a.room+32) (by decide)
    (by unfold lengthOf;decide) rfl (by rw [show get s27 0 = addr a.room from v0,← BitVec.ofNat_add] <;> rfl)
    (by intro j hj;rw [← BitVec.ofNat_add];unfold Readable Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega)
  have val28 : get s28 2 = addr a.roots := by
    rw [show get s28 2 = addr (u64At s27.mem.read8 (a.room+32)) from rfl,show s27.mem.read8 = m from mem,he.rootsEq]
  let s29 := (put s28 3 (addr a.roots >>> (57:Nat))).advancePC
  obtain ⟨step28,H29⟩ := logicalStep ha (s := s28) H28 3 (addr a.roots >>> (57:Nat))
    (by decide) (by unfold lengthOf;decide) (lsr 3 2 57) rfl (by
      rw [lantern_seen_size.lsrStep _ _ _ _ _ (by decide)]
      change (put s28 3 (get s28 2 >>> (57:Nat))).advancePC = _
      rw [val28])
    (Event.mk.injEq .. |>.mpr ⟨H28.pc,H28.sp,rfl,rfl⟩) rfl rfl
  refine thenRun step27 (thenRun step28 (?_))
  refine followBranch ha (s := s29) H29 (by unfold lengthOf;decide) (cbnz 3 152) rfl
    (2^64 ≤ a.roots*128) 152 rfl (by
      apply zeroBranch
      apply flagNonzero
      exact Lantern.Proofs.SeenSize.highRootTest (by omega : a.roots < 2^64)) rfl rfl (Event.mk.injEq .. |>.mpr ⟨H29.pc,H29.sp,rfl,rfl⟩) (fun fail => ?_) _ ?_
  · rw [show s29.mem.read8 = m from mem]; exact reject he (Or.inl (fun ok => by have hv := badPart ok;omega))
  intro pass29 H30
  let s30 := s29.advancePC
  let s31 := ((put s30 9 (addr (headersAt a))).setPState (AddWithCarry64 (addr (rootsAt a)) (addr (a.roots) <<< (7:Nat)) false).2).advancePC
  obtain ⟨step30,H31⟩ := flagsNext ha (s := s30) H30 9 (addr (headersAt a)) (AddWithCarry64 (addr (rootsAt a)) (addr (a.roots) <<< (7:Nat)) false).2
    (by decide) (by unfold lengthOf;decide) (adds 9 8 2 7) rfl (by
      rw [lantern_seen_size.addsStep _ _ _ _ _ _ (by decide)]
      change ((put s30 9 (get s30 8 + (get s30 2 <<< (7:Nat)))).setPState
        (AddWithCarry64 (get s30 8) (get s30 2 <<< (7:Nat)) false).2).advancePC = _
      rw [show get s30 8 = addr (rootsAt a) from v8,show get s30 2 = addr (a.roots) from val28,
        Lantern.Proofs.SeenSize.shiftLow (a.roots) 7,lantern_seen_size.wordAdd]
      have ht : rootsAt a + (a.roots) * 2^7 = headersAt a := by rfl
      rw [ht]) (Event.mk.injEq .. |>.mpr ⟨H30.pc,H30.sp,rfl,rfl⟩) rfl rfl
  refine thenRun step30 (?_)
  refine followBranch ha (s := s31) H31 (by unfold lengthOf;decide) (.bCond .CS 144) rfl
    (2^64 ≤ headersAt a) 144 rfl (by
      apply condBranch
      change (AddWithCarry64 (addr (rootsAt a)) (addr (a.roots) <<< (7:Nat)) false).2.c = _
      rw [Lantern.Proofs.SeenSize.shiftLow (a.roots) 7,lantern_seen_size.sumCarryOfNat (by omega) (by omega)]
      have ht : rootsAt a + (a.roots) * 2^7 = headersAt a := by rfl
      rw [ht]) rfl rfl (Event.mk.injEq .. |>.mpr ⟨H31.pc,H31.sp,rfl,rfl⟩) (fun fail => ?_) _ ?_
  · rw [show s31.mem.read8 = m from mem]; exact reject he (Or.inl (fun ok => by have hv := badPart ok;omega))
  intro pass31 H32
  let s32 := s31.advancePC
  exact stage32 ha he small (Nat.lt_of_not_ge pass31) s32 H32 mem v0 v1 v4 v5 v6 v7 v8 rfl
private theorem stage20 {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (ha : admitted e m a) (he : Entry m a) (small : a.keys < 2^31) (bound : blocksAt a < 2^64)
    (s20 : State) (H20 : Ready e a 20 s20) (mem : s20.mem.read8 = m)
    (v0 : get s20 0 = addr (a.room))
    (v1 : get s20 1 = addr (a.seen))
    (v4 : get s20 4 = addr (SeenSize.indexSlots a.keys))
    (v5 : get s20 5 = addr (keysAt a))
    (v6 : get s20 6 = addr (bitsAt a))
    (v7 : get s20 7 = addr (blocksAt a))
    : Runs e m a s20 (path20 e a) := by
  have hb := he.bounds
  have hp := parts a
  unfold path20
  let s21 := (put s20 2 (addr (u64At s20.mem.read8 (a.room+16)))).advancePC
  obtain ⟨step20,H21⟩ := readStep ha (s := s20) H20 2 0 16 (a.room+16) (by decide)
    (by unfold lengthOf;decide) rfl (by rw [show get s20 0 = addr a.room from v0,← BitVec.ofNat_add] <;> rfl)
    (by intro j hj;rw [← BitVec.ofNat_add];unfold Readable Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega)
  have val21 : get s21 2 = addr a.blocks := by
    rw [show get s21 2 = addr (u64At s20.mem.read8 (a.room+16)) from rfl,show s20.mem.read8 = m from mem,he.blocksEq]
  let s22 := (put s21 3 (addr 48)).advancePC
  obtain ⟨step21,H22⟩ := logicalStep ha (s := s21) H21 3 (addr 48)
    (by decide) (by unfold lengthOf;decide) (movZ 3 48) rfl (by
      exact movZStep _ _ 3 48)
    (Event.mk.injEq .. |>.mpr ⟨H21.pc,H21.sp,rfl,rfl⟩) rfl rfl
  let s23 := (put s22 8 ((((addr a.blocks).zeroExtend 128 * (addr 48).zeroExtend 128) >>> 64).truncate 64)).advancePC
  obtain ⟨step22,H23⟩ := logicalStep ha (s := s22) H22 8 ((((addr a.blocks).zeroExtend 128 * (addr 48).zeroExtend 128) >>> 64).truncate 64)
    (by decide) (by unfold lengthOf;decide) (.dataProc3 .W64 .UMULH (r 8) (r 2) (r 3) .xzr) rfl (by
      rw [hiMul,show get s22 2 = addr a.blocks from val21,show get s22 3 = addr 48 from rfl])
    (Event.mk.injEq .. |>.mpr ⟨H22.pc,H22.sp,rfl,rfl⟩) rfl rfl
  refine thenRun step20 (thenRun step21 (thenRun step22 (?_)))
  refine followBranch ha (s := s23) H23 (by unfold lengthOf;decide) (cbnz 8 176) rfl
    (2^64 ≤ a.blocks*48) 176 rfl (by
      apply zeroBranch
      apply flagNonzero
      exact Lantern.Proofs.SeenSize.highProduct (by omega : a.blocks < 2^64) (by decide : 48 ≤ 320)) rfl rfl (Event.mk.injEq .. |>.mpr ⟨H23.pc,H23.sp,rfl,rfl⟩) (fun fail => ?_) _ ?_
  · rw [show s23.mem.read8 = m from mem]; exact reject he (Or.inl (fun ok => by have hv := badPart ok;omega))
  intro pass23 H24
  let s24 := s23.advancePC
  let s25 := (put s24 8 (addr (a.blocks*48))).advancePC
  obtain ⟨step24,H25⟩ := logicalStep ha (s := s24) H24 8 (addr (a.blocks*48))
    (by decide) (by unfold lengthOf;decide) (.dataProc3 .W64 .MADD (r 8) (r 2) (r 3) .xzr) rfl (by
      rw [loMul,show get s24 2 = addr a.blocks from val21,show get s24 3 = addr 48 from rfl,
        lantern_seen_size.wordMul])
    (Event.mk.injEq .. |>.mpr ⟨H24.pc,H24.sp,rfl,rfl⟩) rfl rfl
  let s26 := ((put s25 8 (addr (rootsAt a))).setPState (AddWithCarry64 (addr (blocksAt a)) (addr (a.blocks*48) <<< (0:Nat)) false).2).advancePC
  obtain ⟨step25,H26⟩ := flagsNext ha (s := s25) H25 8 (addr (rootsAt a)) (AddWithCarry64 (addr (blocksAt a)) (addr (a.blocks*48) <<< (0:Nat)) false).2
    (by decide) (by unfold lengthOf;decide) (adds 8 7 8 0) rfl (by
      rw [lantern_seen_size.addsStep _ _ _ _ _ _ (by decide)]
      change ((put s25 8 (get s25 7 + (get s25 8 <<< (0:Nat)))).setPState
        (AddWithCarry64 (get s25 7) (get s25 8 <<< (0:Nat)) false).2).advancePC = _
      rw [show get s25 7 = addr (blocksAt a) from v7,show get s25 8 = addr (a.blocks*48) from rfl,
        Lantern.Proofs.SeenSize.shiftLow (a.blocks*48) 0,lantern_seen_size.wordAdd]
      have ht : blocksAt a + (a.blocks*48) * 2^0 = rootsAt a := by rw [Nat.pow_zero,Nat.mul_one];rfl
      rw [ht]) (Event.mk.injEq .. |>.mpr ⟨H25.pc,H25.sp,rfl,rfl⟩) rfl rfl
  refine thenRun step24 (thenRun step25 (?_))
  refine followBranch ha (s := s26) H26 (by unfold lengthOf;decide) (.bCond .CS 164) rfl
    (2^64 ≤ rootsAt a) 164 rfl (by
      apply condBranch
      change (AddWithCarry64 (addr (blocksAt a)) (addr (a.blocks*48) <<< (0:Nat)) false).2.c = _
      rw [Lantern.Proofs.SeenSize.shiftLow (a.blocks*48) 0,lantern_seen_size.sumCarryOfNat (by omega) (by omega)]
      have ht : blocksAt a + (a.blocks*48) * 2^0 = rootsAt a := by rw [Nat.pow_zero,Nat.mul_one];rfl
      rw [ht]) rfl rfl (Event.mk.injEq .. |>.mpr ⟨H26.pc,H26.sp,rfl,rfl⟩) (fun fail => ?_) _ ?_
  · rw [show s26.mem.read8 = m from mem]; exact reject he (Or.inl (fun ok => by have hv := badPart ok;omega))
  intro pass26 H27
  let s27 := s26.advancePC
  exact stage27 ha he small (Nat.lt_of_not_ge pass26) s27 H27 mem v0 v1 v4 v5 v6 v7 rfl
private theorem stage9 {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (ha : admitted e m a) (he : Entry m a) (small : a.keys < 2^31)
    (s9 : State) (H9 : Ready e a 9 s9) (mem : s9.mem.read8 = m)
    (v0 : get s9 0 = addr (a.room))
    (v1 : get s9 1 = addr (a.seen))
    (v4 : get s9 4 = addr (SeenSize.indexSlots a.keys))
    (v2 : get s9 2 = addr (a.keys))
    : Runs e m a s9 (path9 e a) := by
  have hb := he.bounds
  have hp := parts a
  unfold path9
  have bound : bitsAt a < 2^64 := Lantern.Proofs.SeenSize.baseBound a.keys small
  let s10 := (put s9 5 (addr (SeenSize.indexSlots a.keys*4))).advancePC
  obtain ⟨step9,H10⟩ := logicalStep ha (s := s9) H9 5 (addr (SeenSize.indexSlots a.keys*4))
    (by decide) (by unfold lengthOf;decide) (lsl 5 4 2) rfl (by
      rw [lantern_seen_size.lslStep _ _ _ _ _ (by decide) (by decide)]
      change (put s9 5 (get s9 4 <<< (2:Nat))).advancePC = _
      rw [v4,Lantern.Proofs.SeenSize.shiftLow])
    (Event.mk.injEq .. |>.mpr ⟨H9.pc,H9.sp,rfl,rfl⟩) rfl rfl
  let s11 := (put s10 5 (addr (SeenSize.indexSlots a.keys*4+119))).advancePC
  obtain ⟨step10,H11⟩ := logicalStep ha (s := s10) H10 5 (addr (SeenSize.indexSlots a.keys*4+119))
    (by decide) (by unfold lengthOf;decide) (immOp .ADD 5 5 119) rfl (by
      change (put s10 5 (AddWithCarry64 (get s10 5) 119 false).1).advancePC = _
      rw [addWithCarry64_false_res]
      exact congrArg (fun v => (put s10 5 v).advancePC) (lantern_seen_size.wordAdd _ 119))
    (Event.mk.injEq .. |>.mpr ⟨H10.pc,H10.sp,rfl,rfl⟩) rfl rfl
  let s12 := (put s11 5 (addr (keysAt a))).advancePC
  obtain ⟨step11,H12⟩ := logicalStep ha (s := s11) H11 5 (addr (keysAt a))
    (by decide) (by unfold lengthOf;decide) (.logicalImm .W64 .AND (r 5) (r 5) (-8)) rfl (by
      change (put s11 5 (addr (SeenSize.indexSlots a.keys*4+119) &&& (-8#64))).advancePC = _
      rw [slotsBound _ small];rfl)
    (Event.mk.injEq .. |>.mpr ⟨H11.pc,H11.sp,rfl,rfl⟩) rfl rfl
  let s13 := (put s12 6 (addr (bitsAt a))).advancePC
  obtain ⟨step12,H13⟩ := logicalStep ha (s := s12) H12 6 (addr (bitsAt a))
    (by decide) (by unfold lengthOf;decide) (add 6 5 2 5) rfl (by
      rw [lantern_seen_size.addStep _ _ _ _ _ _ (by decide)]
      change (put s12 6 (addr (keysAt a) + (get s12 2 <<< (5:Nat)))).advancePC = _
      rw [show get s12 2 = addr a.keys from v2,Lantern.Proofs.SeenSize.shiftLow,lantern_seen_size.wordAdd];rfl)
    (Event.mk.injEq .. |>.mpr ⟨H12.pc,H12.sp,rfl,rfl⟩) rfl rfl
  let s14 := (put s13 2 (addr (u64At s13.mem.read8 (a.room+8)))).advancePC
  obtain ⟨step13,H14⟩ := readStep ha (s := s13) H13 2 0 8 (a.room+8) (by decide)
    (by unfold lengthOf;decide) rfl (by rw [show get s13 0 = addr a.room from v0,← BitVec.ofNat_add] <;> rfl)
    (by intro j hj;rw [← BitVec.ofNat_add];unfold Readable Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega)
  have val14 : get s14 2 = addr a.bits := by
    rw [show get s14 2 = addr (u64At s13.mem.read8 (a.room+8)) from rfl,show s13.mem.read8 = m from mem,he.bitsEq]
  let s15 := (put s14 3 (addr 320)).advancePC
  obtain ⟨step14,H15⟩ := logicalStep ha (s := s14) H14 3 (addr 320)
    (by decide) (by unfold lengthOf;decide) (movZ 3 320) rfl (by
      exact movZStep _ _ 3 320)
    (Event.mk.injEq .. |>.mpr ⟨H14.pc,H14.sp,rfl,rfl⟩) rfl rfl
  let s16 := (put s15 7 ((((addr a.bits).zeroExtend 128 * (addr 320).zeroExtend 128) >>> 64).truncate 64)).advancePC
  obtain ⟨step15,H16⟩ := logicalStep ha (s := s15) H15 7 ((((addr a.bits).zeroExtend 128 * (addr 320).zeroExtend 128) >>> 64).truncate 64)
    (by decide) (by unfold lengthOf;decide) (.dataProc3 .W64 .UMULH (r 7) (r 2) (r 3) .xzr) rfl (by
      rw [hiMul,show get s15 2 = addr a.bits from val14,show get s15 3 = addr 320 from rfl])
    (Event.mk.injEq .. |>.mpr ⟨H15.pc,H15.sp,rfl,rfl⟩) rfl rfl
  refine thenRun step9 (thenRun step10 (thenRun step11 (thenRun step12 (thenRun step13 (thenRun step14 (thenRun step15 (?_)))))))
  refine followBranch ha (s := s16) H16 (by unfold lengthOf;decide) (cbnz 7 204) rfl
    (2^64 ≤ a.bits*320) 204 rfl (by
      apply zeroBranch
      apply flagNonzero
      exact Lantern.Proofs.SeenSize.highProduct (by omega : a.bits < 2^64) (by decide : 320 ≤ 320)) rfl rfl (Event.mk.injEq .. |>.mpr ⟨H16.pc,H16.sp,rfl,rfl⟩) (fun fail => ?_) _ ?_
  · rw [show s16.mem.read8 = m from mem]; exact reject he (Or.inl (fun ok => by have hv := badPart ok;omega))
  intro pass16 H17
  let s17 := s16.advancePC
  let s18 := (put s17 7 (addr (a.bits*320))).advancePC
  obtain ⟨step17,H18⟩ := logicalStep ha (s := s17) H17 7 (addr (a.bits*320))
    (by decide) (by unfold lengthOf;decide) (.dataProc3 .W64 .MADD (r 7) (r 2) (r 3) .xzr) rfl (by
      rw [loMul,show get s17 2 = addr a.bits from val14,show get s17 3 = addr 320 from rfl,
        lantern_seen_size.wordMul])
    (Event.mk.injEq .. |>.mpr ⟨H17.pc,H17.sp,rfl,rfl⟩) rfl rfl
  let s19 := ((put s18 7 (addr (blocksAt a))).setPState (AddWithCarry64 (addr (bitsAt a)) (addr (a.bits*320) <<< (0:Nat)) false).2).advancePC
  obtain ⟨step18,H19⟩ := flagsNext ha (s := s18) H18 7 (addr (blocksAt a)) (AddWithCarry64 (addr (bitsAt a)) (addr (a.bits*320) <<< (0:Nat)) false).2
    (by decide) (by unfold lengthOf;decide) (adds 7 6 7 0) rfl (by
      rw [lantern_seen_size.addsStep _ _ _ _ _ _ (by decide)]
      change ((put s18 7 (get s18 6 + (get s18 7 <<< (0:Nat)))).setPState
        (AddWithCarry64 (get s18 6) (get s18 7 <<< (0:Nat)) false).2).advancePC = _
      rw [show get s18 6 = addr (bitsAt a) from rfl,show get s18 7 = addr (a.bits*320) from rfl,
        Lantern.Proofs.SeenSize.shiftLow (a.bits*320) 0,lantern_seen_size.wordAdd]
      have ht : bitsAt a + (a.bits*320) * 2^0 = blocksAt a := by rw [Nat.pow_zero,Nat.mul_one];rfl
      rw [ht]) (Event.mk.injEq .. |>.mpr ⟨H18.pc,H18.sp,rfl,rfl⟩) rfl rfl
  refine thenRun step17 (thenRun step18 (?_))
  refine followBranch ha (s := s19) H19 (by unfold lengthOf;decide) (.bCond .CS 192) rfl
    (2^64 ≤ blocksAt a) 192 rfl (by
      apply condBranch
      change (AddWithCarry64 (addr (bitsAt a)) (addr (a.bits*320) <<< (0:Nat)) false).2.c = _
      rw [Lantern.Proofs.SeenSize.shiftLow (a.bits*320) 0,lantern_seen_size.sumCarryOfNat (by omega) (by omega)]
      have ht : bitsAt a + (a.bits*320) * 2^0 = blocksAt a := by rw [Nat.pow_zero,Nat.mul_one];rfl
      rw [ht]) rfl rfl (Event.mk.injEq .. |>.mpr ⟨H19.pc,H19.sp,rfl,rfl⟩) (fun fail => ?_) _ ?_
  · rw [show s19.mem.read8 = m from mem]; exact reject he (Or.inl (fun ok => by have hv := badPart ok;omega))
  intro pass19 H20
  let s20 := s19.advancePC
  exact stage20 ha he small (Nat.lt_of_not_ge pass19) s20 H20 mem v0 v1 v4 rfl rfl rfl

private theorem search {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (ha : admitted e m a) (he : Entry m a) (small : a.keys < 2^31)
    (n i : Nat) (len : i+n = loopCount a.keys) (s5 : State) (H5 : Ready e a 5 s5)
    (mem : s5.mem.read8 = m) (v0 : get s5 0 = addr a.room) (v1 : get s5 1 = addr a.seen)
    (v2 : get s5 2 = addr a.keys) (v3 : get s5 3 = addr (2*a.keys)) (v4 : get s5 4 = addr (2^i)) :
    Runs e m a s5 (scan e (path9 e a) n) := by
  induction n generalizing i s5 with
  | zero =>
    obtain ⟨lim,eq⟩ := loopCount_spec small
    have hi := Lantern.Proofs.SeenSize.slots_approx_lt (show i ≤ 32 by omega)
    let s6 := (s5.setPState (AddWithCarry64 (get s5 4) (~~~(get s5 3)) true).2).advancePC
    have H6 := H5.flags (AddWithCarry64 (get s5 4) (~~~(get s5 3)) true).2
    have step5 : Fragment e s5 s6 (quiet e 5) :=
      single ha.1 H5.mem.loaded H5.running H5.pc (by unfold lengthOf;decide)
        (.addSubShift .W64 .SUBS .xzr (r 4) (r 3) .LSL 0) rfl rfl rfl
        (cmpStep _ _ _ _) (Event.mk.injEq .. |>.mpr ⟨H5.pc,H5.sp,rfl,rfl⟩)
    have step6 : Fragment e s6 (s6.setPC (s6.pc + if (0:Nat) = 0 then 12 else 4)) (quiet e 6) :=
      single ha.1 H6.mem.loaded H6.running H6.pc (by unfold lengthOf;decide)
        (.bCond .CS 12) rfl rfl rfl (by
          have eqb : ConditionHolds .CS s6.pstate = decide ((0:Nat) = 0) := by
            change (AddWithCarry64 (get s5 4) (~~~(get s5 3)) true).2.c = _
            rw [v4,v3,lantern_seen_size.cmpCarry,addr_exact hi,addr_exact (by omega)]
            have le : 2*a.keys ≤ 2^i := by rw [show i = loopCount a.keys by omega];exact Lantern.Proofs.SeenSize.slots_done eq
            simp [le]
          rw [condBranch _ _ _ _ _ eqb]
          simp) (Event.mk.injEq .. |>.mpr ⟨H6.pc,H6.sp,rfl,rfl⟩)
    rw [scan]
    refine thenRun step5 (thenRun step6 ?_)
    rw [ite_eq_left rfl]
    exact stage9 ha he small _ (H6.jump 12 rfl) mem v0 v1 (by rw [eq,← len];exact v4) v2
  | succ n ih =>
    obtain ⟨lim,eq⟩ := loopCount_spec small
    have hi := Lantern.Proofs.SeenSize.slots_approx_lt (show i ≤ 32 by omega)
    let s6 := (s5.setPState (AddWithCarry64 (get s5 4) (~~~(get s5 3)) true).2).advancePC
    have H6 := H5.flags (AddWithCarry64 (get s5 4) (~~~(get s5 3)) true).2
    have step5 : Fragment e s5 s6 (quiet e 5) :=
      single ha.1 H5.mem.loaded H5.running H5.pc (by unfold lengthOf;decide)
        (.addSubShift .W64 .SUBS .xzr (r 4) (r 3) .LSL 0) rfl rfl rfl
        (cmpStep _ _ _ _) (Event.mk.injEq .. |>.mpr ⟨H5.pc,H5.sp,rfl,rfl⟩)
    have step6 : Fragment e s6 (s6.setPC (s6.pc + if n+1 = 0 then 12 else 4)) (quiet e 6) :=
      single ha.1 H6.mem.loaded H6.running H6.pc (by unfold lengthOf;decide)
        (.bCond .CS 12) rfl rfl rfl (by
          have eqb : ConditionHolds .CS s6.pstate = decide (n+1 = 0) := by
            change (AddWithCarry64 (get s5 4) (~~~(get s5 3)) true).2.c = _
            rw [v4,v3,lantern_seen_size.cmpCarry,addr_exact hi,addr_exact (by omega)]
            have lt := Lantern.Proofs.SeenSize.slots_continue eq (show i < loopCount a.keys by omega)
            simp [Nat.not_le.mpr lt]
          rw [condBranch _ _ _ _ _ eqb]
          simp) (Event.mk.injEq .. |>.mpr ⟨H6.pc,H6.sp,rfl,rfl⟩)
    rw [scan]
    refine thenRun step5 (thenRun step6 ?_)
    rw [ite_eq_right (by omega)]
    let s7 := s6.advancePC
    have H7 := H6.follow
    let s8 := (put s7 4 (addr (2^(i+1)))).advancePC
    obtain ⟨step7,H8⟩ := logicalStep ha (s := s7) H7 4 (addr (2^(i+1)))
      (by decide) (by unfold lengthOf;decide) (lsl 4 4 1) rfl (by
        rw [lantern_seen_size.lslStep _ _ _ _ _ (by decide) (by decide)]
        change (put s7 4 (get s7 4 <<< (1:Nat))).advancePC = _
        rw [show get s7 4 = addr (2^i) from v4,Lantern.Proofs.SeenSize.shiftLow,Nat.pow_succ 2 i])
      (Event.mk.injEq .. |>.mpr ⟨H7.pc,H7.sp,rfl,rfl⟩) rfl rfl
    have step8 : Fragment e s8 (s8.setPC (s8.pc + (-12#64))) (quiet e 8) :=
      single ha.1 H8.mem.loaded H8.running H8.pc (by unfold lengthOf;decide)
        (.b (-12)) rfl rfl rfl (lantern_seen_size.jumpStep _ _) (Event.mk.injEq .. |>.mpr ⟨H8.pc,H8.sp,rfl,rfl⟩)
    refine thenRun step7 (thenRun step8 ?_)
    exact ih (i+1) (by omega) _ (H8.jump (-12) rfl) mem v0 v1 v2 v3 rfl

theorem execution (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : Entry m a) (ha : admitted e m a) : Runs e m a e.state (footprint e m a) := by
  let s0 := e.state
  have mem : s0.mem.read8 = m := funext ha.2.memory
  have hb := he.bounds
  have v0 : get s0 0 = addr a.room := ha.2.argRegs 0 (by simp [argsList])
  have v1 : get s0 1 = addr a.seen := ha.2.argRegs 1 (by simp [argsList])
  have H0 : Ready e a 0 s0 := by
    refine ⟨?_,ha.2.running,⟨ha.2.loaded,fun _ => rfl,fun _ h => h⟩,rfl,rfl,fun _ _ _ => rfl⟩
    unfold s0 pcAt;rw [ha.2.pc,ha.1.offset]
  unfold footprint
  let s1 := (put s0 2 (addr (u64At s0.mem.read8 (a.room)))).advancePC
  obtain ⟨step0,H1⟩ := readStep ha (s := s0) H0 2 0 0 (a.room) (by decide)
    (by unfold lengthOf;decide) rfl (by rw [show get s0 0 = addr a.room from v0,← BitVec.ofNat_add] <;> rfl)
    (by intro j hj;rw [← BitVec.ofNat_add];unfold Readable Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega)
  have val1 : get s1 2 = addr a.keys := by
    rw [show get s1 2 = addr (u64At s0.mem.read8 (a.room)) from rfl,show s0.mem.read8 = m from mem,he.keysEq]
  let s2 := (put s1 3 (addr a.keys >>> (31:Nat))).advancePC
  obtain ⟨step1,H2⟩ := logicalStep ha (s := s1) H1 3 (addr a.keys >>> (31:Nat))
    (by decide) (by unfold lengthOf;decide) (lsr 3 2 31) rfl (by
      rw [lantern_seen_size.lsrStep _ _ _ _ _ (by decide)]
      change (put s1 3 (get s1 2 >>> (31:Nat))).advancePC = _
      rw [val1])
    (Event.mk.injEq .. |>.mpr ⟨H1.pc,H1.sp,rfl,rfl⟩) rfl rfl
  refine thenRun step0 (thenRun step1 (?_))
  refine followBranch ha (s := s2) H2 (by unfold lengthOf;decide) (cbnz 3 260) rfl
    (2^31 ≤ a.keys) 260 rfl (by
      apply zeroBranch
      change ((addr a.keys >>> (31:Nat) != 0) == true) = _
      apply Bool.eq_iff_iff.mpr
      simp [bne_iff_ne,Lantern.Proofs.SeenSize.highKeyTest (show a.keys < 2^64 by omega)]) rfl rfl (Event.mk.injEq .. |>.mpr ⟨H2.pc,H2.sp,rfl,rfl⟩) (fun fail => ?_) _ ?_
  · rw [show s2.mem.read8 = m from mem]; exact reject he (Or.inl (fun ok => Nat.not_le.mpr ok.1 fail))
  intro pass2 H3
  let s3 := s2.advancePC
  let s4 := (put s3 3 (addr (2*a.keys))).advancePC
  obtain ⟨step3,H4⟩ := logicalStep ha (s := s3) H3 3 (addr (2*a.keys))
    (by decide) (by unfold lengthOf;decide) (lsl 3 2 1) rfl (by
      rw [lantern_seen_size.lslStep _ _ _ _ _ (by decide) (by decide)]
      change (put s3 3 (get s3 2 <<< (1:Nat))).advancePC = _
      rw [show get s3 2 = addr a.keys from val1,Lantern.Proofs.SeenSize.shiftLow,Nat.mul_comm 2])
    (Event.mk.injEq .. |>.mpr ⟨H3.pc,H3.sp,rfl,rfl⟩) rfl rfl
  let s5 := (put s4 4 (addr 1)).advancePC
  obtain ⟨step4,H5⟩ := logicalStep ha (s := s4) H4 4 (addr 1)
    (by decide) (by unfold lengthOf;decide) (movZ 4 1) rfl (by
      exact movZStep _ _ _ _)
    (Event.mk.injEq .. |>.mpr ⟨H4.pc,H4.sp,rfl,rfl⟩) rfl rfl
  refine thenRun step3 (thenRun step4 ?_)
  exact search ha he (Nat.lt_of_not_ge pass2) (loopCount a.keys) 0 (by omega) s5 H5 mem v0 v1 val1 rfl rfl
private theorem Safe.choose {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (bad : Safe e a (failure e) 2) (cond : Prop) [Decidable cond]
    (le : 2 ≤ fuel) : Safe e a (if cond then failure e else l) fuel := by
  split
  · exact bad.raise le
  · exact h

set_option maxHeartbeats 8000000 in
theorem safety (e : Env) (m : Lantern.Reference.Memory) (a : Args) (he : Entry m a) :
    Safe e a (footprint e m a) (stepBound m a) := by
  have nil : Safe e a [] 0 := ⟨by simp,rfl,by simp,by simp⟩
  have bad : Safe e a (failure e) 2 := (nil.skip 68).skip 67
  have hb := he.bounds
  have rd (p : Nat) (hp : a.room ≤ p ∧ p+8 ≤ a.room+40 ∨ p = a.seen) :
      ∀ j, j < 8 → if false then Writable a (addr p + addr j) else Readable a (addr p + addr j) := by
    intro j hj;change Readable a _;rw [← BitVec.ofNat_add]
    unfold Readable Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega
  have out : Safe e a (path35 e a) (24+4*(SeenInit.words a+tail a)) := by
    unfold path35
    split
    · exact (((bad.skip 37).skip 36).io 35 false a.seen 8 (rd _ (by omega))).raise (by omega)
    rename_i fit
    have hz := sizes (Nat.not_lt.mp fit)
    have wr (p n : Nat) (hp : a.seen ≤ p ∧ p+n ≤ a.seen+a.extent) :
        ∀ j, j < n → if true then Writable a (addr p + addr j) else Readable a (addr p + addr j) := by
      intro j hj;change Writable a _;rw [← BitVec.ofNat_add]
      unfold Writable Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega
    have last (n i : Nat) (len : i+n = bytes a) : Safe e a (suffix e a i n) (2+4*n) := by
      induction n generalizing i with
      | zero => exact (nil.skip 66).skip 65
      | succ n ih =>
        have t := ih (i+1) (by omega)
        exact ((((t.skip 64).skip 63).skip 62).io 61 true (base a+i) 1
          (wr _ _ (by unfold base;omega))).raise (by omega)
    have full (n i : Nat) (len : i+8*n+tail a = bytes a) :
        Safe e a (wipe e a i n) (3+4*(n+tail a)) := by
      induction n generalizing i with
      | zero => exact ((last (tail a) i (by omega)).skip 60).raise (by omega)
      | succ n ih =>
        have t := ih (i+8) (by omega)
        exact ((((t.skip 59).skip 58).skip 57).io 56 true (base a+i) 8
          (wr _ _ (by unfold base;omega))).raise (by omega)
    have t56 := full (SeenInit.words a) 0 (by omega)
    have t55 := t56.skip 55
    have t54 := t55.skip 54
    have t53 := t54.skip 53
    have t52 := t53.skip 52
    have t51 := t52.io 51 true (a.seen+104) 8 (wr _ _ (by omega))
    have t50 := t51.io 50 true (a.seen+96) 8 (wr _ _ (by omega))
    have t49 := t50.io 49 true (a.seen+88) 8 (wr _ _ (by omega))
    have t48 := t49.io 48 true (a.seen+80) 8 (wr _ _ (by omega))
    have t47 := t48.io 47 true (a.seen+72) 8 (wr _ _ (by omega))
    have t46 := t47.io 46 true (a.seen+64) 8 (wr _ _ (by omega))
    have t45 := t46.io 45 true (a.seen+56) 8 (wr _ _ (by omega))
    have t44 := t45.io 44 true (a.seen+48) 8 (wr _ _ (by omega))
    have t43 := t44.io 43 true (a.seen+40) 8 (wr _ _ (by omega))
    have t42 := t43.io 42 true (a.seen+32) 8 (wr _ _ (by omega))
    have t41 := t42.io 41 true (a.seen+24) 8 (wr _ _ (by omega))
    have t40 := t41.io 40 true (a.seen+16) 8 (wr _ _ (by omega))
    have t39 := t40.io 39 true (a.seen+8) 8 (wr _ _ (by omega))
    have t38 := t39.skip 38
    have t37 := t38.skip 37
    have t36 := t37.skip 36
    have t35 := t36.io 35 false (a.seen) 8 (rd _ (by omega))
    exact t35.raise (by omega)
  have t34 := (out.choose bad (2^64 ≤ need a) (by omega)).skip 34
  have t33 := t34.skip 33
  have t32 := t33.io 32 false (a.room+24) 8 (rd _ (by omega))
  have t31 := (t32.choose bad (2^64 ≤ headersAt a) (by omega)).skip 31
  have t30 := t31.skip 30
  have t29 := (t30.choose bad (2^64 ≤ a.roots*128) (by omega)).skip 29
  have t28 := t29.skip 28
  have t27 := t28.io 27 false (a.room+32) 8 (rd _ (by omega))
  have t26 := (t27.choose bad (2^64 ≤ rootsAt a) (by omega)).skip 26
  have t25 := t26.skip 25
  have t24 := t25.skip 24
  have t23 := (t24.choose bad (2^64 ≤ a.blocks*48) (by omega)).skip 23
  have t22 := t23.skip 22
  have t21 := t22.skip 21
  have t20 := t21.io 20 false (a.room+16) 8 (rd _ (by omega))
  have t19 := (t20.choose bad (2^64 ≤ blocksAt a) (by omega)).skip 19
  have t18 := t19.skip 18
  have t17 := t18.skip 17
  have t16 := (t17.choose bad (2^64 ≤ a.bits*320) (by omega)).skip 16
  have t15 := t16.skip 15
  have t14 := t15.skip 14
  have t13 := t14.io 13 false (a.room+8) 8 (rd _ (by omega))
  have t12 := t13.skip 12
  have t11 := t12.skip 11
  have t10 := t11.skip 10
  have t9 := t10.skip 9
  have scans (n : Nat) : Safe e a (scan e (path9 e a) n)
      (52+4*(n+SeenInit.words a+tail a)) := by
    induction n with
    | zero => exact ((t9.skip 6).skip 5).raise (by omega)
    | succ n ih => exact ((((ih.skip 8).skip 7).skip 6).skip 5).raise (by omega)
  have top := scans (loopCount a.keys)
  have t4 := top.skip 4
  have t3 := t4.skip 3
  have t2 := (t3.choose bad (2^31 ≤ a.keys) (by omega)).skip 2
  have t1 := t2.skip 1
  have t0 := t1.io 0 false (a.room) 8 (rd _ (by omega))
  exact t0.raise (by unfold stepBound;omega)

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

  have last (i n : Nat) : suffix e₁ a i n = suffix e₂ a i n := by
    induction n generalizing i with
    | zero => simp only [suffix,quiet,pcAt,hp.1,hp.2.2.2.2.2.1]
    | succ n ih =>
      rw [suffix,suffix,ih]
      simp only [quiet,byteLog,pcAt,hp.1,hp.2.2.2.2.2.1]
  have same (i n : Nat) : wipe e₁ a i n = wipe e₂ a i n := by
    induction n generalizing i with
    | zero => simp only [wipe,last,quiet,pcAt,hp.1,hp.2.2.2.2.2.1]
    | succ n ih =>
      rw [wipe,wipe,ih]
      simp only [quiet,writeLog,pcAt,hp.1,hp.2.2.2.2.2.1]
  have loop (l : List Event) (n : Nat) : scan e₁ l n = scan e₂ l n := by
    induction n with
    | zero => simp only [scan,quiet,pcAt,hp.1,hp.2.2.2.2.2.1]
    | succ n ih =>
      rw [scan,scan,ih]
      simp only [quiet,pcAt,hp.1,hp.2.2.2.2.2.1]
  simp only [footprint,path9,path20,path27,path32,path35,failure,success,loop,same,readLog,writeLog,quiet,pcAt,hp.1,hp.2.2.2.2.2.1]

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

abbrev ControlTrace := Lantern.Reference.SeenInit.ControlTrace machine controlExecution

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hp hm ex₁ ex₂
  obtain ⟨_, hw₁, _⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨_, hw₂, _⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨t₁, hx₁, rfl⟩ := ex₁
  obtain ⟨t₂, hx₂, rfl⟩ := ex₂
  rw [(DWalk.unique hx₁ hw₁).2, (DWalk.unique hx₂ hw₂).2]
  exact congrArg (List.map Event.pc) (sameLog he₁ hp hm)
private def sampleArgs : Args :=
  ⟨.minimal,0x2000000,0x2011000,121,0,0,0,0,0⟩
private def sampleBase : Lantern.Reference.Address := 0x37b040
private def sampleProg : Program := .ofWords sampleBase (words .minimal).toList
private def sampleData (p : Lantern.Reference.Address) : BitVec 8 :=
  if p = 0x2011000 then 121 else 0
private def sampleMem : Arm64.Memory := {
  cells := fun p => if sampleBase.toNat ≤ p.toNat ∧ p.toNat < sampleBase.toNat + 276 then
    some (some Perm.rx, (sampleProg).code[(p - sampleBase).toNat]!)
    else some (some Perm.rw, sampleData p)
}
private def sampleEnv : Env := {
  state := {
    pc := sampleBase
    sp := 0x3000000
    regs := (RegFile.empty.write 0 (addr sampleArgs.room)).write 1 (addr sampleArgs.seen)
    mem := (sampleMem)
    status := .Running
  }
  prog := (sampleProg)
  base := sampleBase
  textBytes := 276
  calleeName := fun _ => ""
  mkEvent := event
  stackBytes := 0
  entryOffset := 0
}

private theorem sampleLoaded : (sampleProg).CodeLoaded (sampleMem) := by
  unfold Program.CodeLoaded
  refine ⟨by decide, by decide, ?_⟩
  intro i hi
  change i < 276 at hi
  have hp : (sampleBase + addr i).toNat = 0x37b040 + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show sampleBase.toNat = 0x37b040 from rfl,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  have hi' : (sampleBase + addr i - sampleBase).toNat = i := by
    rw [show sampleBase + addr i - sampleBase = addr i by bv_omega]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hc : (sampleMem).cells (sampleBase + addr i) = some (some Perm.rx, (sampleProg).code[i]) := by
    simp only [sampleMem, hp, show sampleBase.toNat = 0x37b040 from rfl, hi']
    rw [ite_eq_left (by omega : 0x37b040 ≤ 0x37b040 + i ∧ 0x37b040 + i < 0x37b040 + 276),
      getElem!_pos (sampleProg).code i hi]
  change (sampleMem).read8 (sampleBase + addr i) = _ ∧ (sampleMem).perm (sampleBase + addr i) = some Perm.rx ∧
    (sampleMem).isLazyFree (sampleBase + addr i) = false
  simp [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc] <;> exact ⟨rfl, rfl⟩

private theorem samplePerm (q : Lantern.Reference.Address) (hq : 0x37b040 + 276 ≤ q.toNat) :
    (sampleMem).canRead q 1 = true ∧ (sampleMem).canWrite q 1 = true := by
  have hc : (sampleMem).cells q = some (some Perm.rw, sampleData q) := by
    change (if 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 276 then _ else _) = _
    rw [ite_eq_right (by omega : ¬(0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 276))]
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
      | 0 | 1 => rfl
      | _ + 2 => change _ < 2 at hi; omega
    · intro q hq
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega
    · intro q hq h
      change Writable sampleArgs q at hq
      have hw : Within 0x2011000 121 q := hq
      unfold Within at hw
      change 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 276 at h
      omega
    · intro q hq
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega
    · intro q hq
      change Within 0x2000000 40 q ∨ Within 0x2011000 8 q at hq
      unfold Within at hq
      exact ((samplePerm) q (by omega)).1
    · intro q hq
      change Writable sampleArgs q at hq
      have hw : Within 0x2011000 121 q := hq
      unfold Within at hw
      exact (samplePerm) q (by omega)

end Lantern.Proofs.ARM64.lantern_seen_init

namespace Lantern.ARM64.lantern_seen_init

abbrev machine := Lantern.Proofs.ARM64.lantern_seen_init.machine
abbrev stepBound := Lantern.Proofs.ARM64.lantern_seen_init.stepBound

theorem equal : Lantern.Reference.SeenInit.spec.Equal .arm64 stepBound machine :=
  Lantern.Proofs.ARM64.lantern_seen_init.equal

theorem publicTrace : Lantern.Reference.SeenInit.spec.PublicTrace machine :=
  Lantern.Proofs.ARM64.lantern_seen_init.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.SeenInit.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.ARM64.lantern_seen_init.nonVacuity

theorem controlTrace : Lantern.Proofs.ARM64.lantern_seen_init.ControlTrace :=
  Lantern.Proofs.ARM64.lantern_seen_init.controlTrace

end Lantern.ARM64.lantern_seen_init
