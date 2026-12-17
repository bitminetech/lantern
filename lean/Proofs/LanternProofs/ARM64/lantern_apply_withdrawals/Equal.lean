import LanternProofs.ARM64.lantern_seen_size.TailOps
import LanternProofs.ARM64.lantern_store_size.Execution
import LanternReference.GetMaxPayloadGasLimit
import LanternProofs.ApplyWithdrawals
import LanternModels.ARM64.lantern_apply_withdrawalsImage
import LanternProofs.ARM64.lantern_app_store_slot.Loop

namespace Lantern.Proofs.ARM64.lantern_apply_withdrawals

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.ApplyWithdrawals
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6144

private abbrev contract := spec

abbrev stepBound (_ : Lantern.Reference.Memory) (a : Args) := 40+40*a.count

def words (p : Shape) := match p with
  | .mainnetE => lantern_apply_withdrawals.words0
  | .mainnetG => lantern_apply_withdrawals.words1
  | .minimalE => lantern_apply_withdrawals.words2
  | .minimalG => lantern_apply_withdrawals.words3

def lengthOf (p : Shape) := if p.active then 46 else 28

private abbrev field (dst base : Nat) (off : BitVec 64) : Instr :=
  .ldr .W64 .X64 false (r dst) (.Offset (r base) off)

private abbrev publish (src : Reg) (base : Nat) (off : BitVec 64) : Instr :=
  .str .X64 src (.Offset (r base) off)
private abbrev high (dst n : Nat) : Instr :=
  .addSubImm .W64 .ADD (r dst) (r 0) (BitVec.ofNat 12 (n/4096)) true

def opLegacy (p : Shape) : Nat → Instr
  | 0 => field 2 1 16
  | 1 => .cbz .W64 false (r 2) 92
  | 2 => high 5 (balRef p)
  | 3 => field 8 5 320
  | 4 => field 9 5 312
  | 5 => regOp .ADD (r 9) (r 0) (r 9)
  | 6 => .logicalShift .W64 .ORR (r 3) .xzr (r 1) .LSL 0
  | 7 => field 6 3 32
  | 8 => regOp .SUBS .xzr (r 6) (r 8)
  | 9 => .bCond .CS 68
  | 10 => immOp .ADD 3 3 48
  | 11 => immOp .SUB 2 2 1
  | 12 => .cbz .W64 true (r 2) (-20)
  | 13 => field 2 1 16
  | 14 => field 6 1 32
  | 15 => .addSubShift .W64 .ADD (r 6) (r 9) (r 6) .LSL 3
  | 16 => field 7 6 0
  | 17 => field 13 1 64
  | 18 => regOp .SUBS (r 7) (r 7) (r 13)
  | 19 => .condSelect .W64 .CSEL (r 7) (r 7) .xzr .CS
  | 20 => publish (r 7) 6 0
  | 21 => immOp .ADD 1 1 48
  | 22 => immOp .SUB 2 2 1
  | 23 => .cbz .W64 true (r 2) (-36)
  | 24 => movZ 0 0
  | 25 => retInst
  | 26 => movZ 0 31
  | 27 => retInst
  | _ => retInst
def opGloas (p : Shape) : Nat → Instr
  | 0 => field 2 1 16
  | 1 => .cbz .W64 false (r 2) 136
  | 2 => high 5 (balRef p)
  | 3 => field 8 5 320
  | 4 => field 9 5 312
  | 5 => regOp .ADD (r 9) (r 0) (r 9)
  | 6 => high 5 (buildRef p)
  | 7 => field 12 5 (addr (buildRef p%4096+8))
  | 8 => field 11 5 (addr (buildRef p%4096))
  | 9 => regOp .ADD (r 11) (r 0) (r 11)
  | 10 => immOp .ADD 11 11 72
  | 11 => .moveWide .W64 .MOVZ (r 10) 256 32
  | 12 => movZ 14 96
  | 13 => .logicalShift .W64 .ORR (r 3) .xzr (r 1) .LSL 0
  | 14 => field 6 3 32
  | 15 => .logicalShift .W64 .AND (r 7) (r 6) (r 10) .LSL 0
  | 16 => .cbz .W64 true (r 7) 92
  | 17 => regOp .SUBS .xzr (r 6) (r 8)
  | 18 => .bCond .CS 76
  | 19 => immOp .ADD 3 3 48
  | 20 => immOp .SUB 2 2 1
  | 21 => .cbz .W64 true (r 2) (-28)
  | 22 => field 2 1 16
  | 23 => field 6 1 32
  | 24 => .logicalShift .W64 .AND (r 7) (r 6) (r 10) .LSL 0
  | 25 => .cbz .W64 true (r 7) 72
  | 26 => .addSubShift .W64 .ADD (r 6) (r 9) (r 6) .LSL 3
  | 27 => field 7 6 0
  | 28 => field 13 1 64
  | 29 => regOp .SUBS (r 7) (r 7) (r 13)
  | 30 => .condSelect .W64 .CSEL (r 7) (r 7) .xzr .CS
  | 31 => publish (r 7) 6 0
  | 32 => immOp .ADD 1 1 48
  | 33 => immOp .SUB 2 2 1
  | 34 => .cbz .W64 true (r 2) (-44)
  | 35 => movZ 0 0
  | 36 => retInst
  | 37 => movZ 0 31
  | 38 => retInst
  | 39 => regOp .SUB (r 6) (r 6) (r 10)
  | 40 => regOp .SUBS .xzr (r 6) (r 12)
  | 41 => .bCond .CC (-88)
  | 42 => .b (-20)
  | 43 => regOp .SUB (r 6) (r 6) (r 10)
  | 44 => .dataProc3 .W64 .MADD (r 6) (r 6) (r 14) (r 11)
  | 45 => .b (-72)
  | _ => retInst
def instruction (p : Shape) (k : Nat) := if p.active then opGloas p k else opLegacy p k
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
    Nat.mod_eq_of_lt (u64At_lt b.read8 p)]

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
private theorem subsStep (p : Program) (s : State) :
    p.evalInst (regOp .SUBS (r 7) (r 7) (r 13)) s =
      ((put s 7 (get s 7 - get s 13)).setPState (AddWithCarry64 (get s 7) (~~~get s 13) true).2).advancePC := by
  simp [Program.evalInst, execInstWithSvc, evalAddSub, shiftVal, shift64,
    State.readReg, State.writeReg, subResult]
  <;> rfl

private theorem sat (x y : Nat) (hx : x < 2^64) (hy : y < 2^64) :
    (if ConditionHolds .CS (AddWithCarry64 (addr x) (~~~addr y) true).2 then addr x - addr y else 0) =
      addr (x-y) := by
  simp only [ConditionHolds, subC, BitVec.toNat_ofNat,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy,decide_eq_true_eq]
  split
  · next h =>
    have eq : x = (x-y)+y := by omega
    conv => lhs;lhs;rw [eq]
    unfold addr;rw [BitVec.ofNat_add,BitVec.add_sub_cancel]
  · rw [Nat.sub_eq_zero_of_le (by omega)];rfl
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
namespace Legacy
private theorem finish24 {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (hg : ¬active a) (ha : admitted e m a) (b : State) (h : Ready e a 24 b)
    (ok : Post m a 0 b.mem.read8) : Runs e m a b [quiet e 24, quiet e 25] := by
  have pc := h.pc
  have loaded : e.prog.CodeLoaded b.mem := h.mem.loaded
  let d := (put b 0 0).advancePC
  let f := d.setPC (ret e)
  have pd : d.pc = pcAt e 25 := advancePcAt (s := put b 0 0) pc
  have saved (k : Nat) (lo : 18 ≤ k) (up : k ≤ 30) : get d k = get e.state k := by
    have same : get b k = get b k := rfl
    simp only [d,getNext,getPutOther _ _ _ _ (apartReg lo up (by decide : 0 < 18)),same]
    exact h.saved k lo up
  have last : e.prog.evalInst retInst d = f := by
    rw [retStep,saved 30 (by decide) (by decide)]
    rfl
  have fetched := fetch (s := d) (i := ⟨25,by unfold lengthOf;unfold active at hg;rw [ite_eq_right hg];decide⟩) ha.1 loaded pd
  rw [show instruction (shape a) 25 = retInst by unfold instruction;unfold active at hg;rw [ite_eq_right hg];rfl] at fetched
  have done := DWalk.last (s := d) (prog := e.prog) (mkEv := e.mkEvent) h.running
    fetched (by rfl) (by rw [last]; exact h.running)
  have obs : e.mkEvent retInst d = quiet e 25 := by
    rw [ha.1.mkEvent]
    exact Event.mk.injEq .. |>.mpr ⟨pd,h.sp,rfl,rfl⟩
  rw [last,obs] at done

  have third : Fragment e b d (quiet e 24) :=
    single ha.1 loaded h.running pc (by unfold lengthOf;unfold active at hg;rw [ite_eq_right hg];decide) (movZ 0 0)
      (by unfold instruction;unfold active at hg;rw [ite_eq_right hg];rfl) rfl rfl
      (movZStep e.prog b 0 0) (Event.mk.injEq .. |>.mpr ⟨pc,h.sp,rfl,rfl⟩)
  refine ⟨f,third _ _ done,⟨⟨⟨rfl,h.sp,?_,?_⟩,h.fp⟩,h.running,?_,?_⟩,?_⟩
  · intro j lo up
    exact saved j (by omega) (by omega)
  · exact saved 18 (by decide) (by decide)
  · exact h.mem.perm
  · exact h.mem.lazyOk
  · simp only [f,d,getPc,getNext,getPutSame _ 0 _ (by decide)]
    exact ok
private theorem finish26 {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (hg : ¬active a) (ha : admitted e m a) (b : State) (h : Ready e a 26 b)
    (ok : Post m a 31 b.mem.read8) : Runs e m a b [quiet e 26, quiet e 27] := by
  have pc := h.pc
  have loaded : e.prog.CodeLoaded b.mem := h.mem.loaded
  let d := (put b 0 31).advancePC
  let f := d.setPC (ret e)
  have pd : d.pc = pcAt e 27 := advancePcAt (s := put b 0 31) pc
  have saved (k : Nat) (lo : 18 ≤ k) (up : k ≤ 30) : get d k = get e.state k := by
    have same : get b k = get b k := rfl
    simp only [d,getNext,getPutOther _ _ _ _ (apartReg lo up (by decide : 0 < 18)),same]
    exact h.saved k lo up
  have last : e.prog.evalInst retInst d = f := by
    rw [retStep,saved 30 (by decide) (by decide)]
    rfl
  have fetched := fetch (s := d) (i := ⟨27,by unfold lengthOf;unfold active at hg;rw [ite_eq_right hg];decide⟩) ha.1 loaded pd
  rw [show instruction (shape a) 27 = retInst by unfold instruction;unfold active at hg;rw [ite_eq_right hg];rfl] at fetched
  have done := DWalk.last (s := d) (prog := e.prog) (mkEv := e.mkEvent) h.running
    fetched (by rfl) (by rw [last]; exact h.running)
  have obs : e.mkEvent retInst d = quiet e 27 := by
    rw [ha.1.mkEvent]
    exact Event.mk.injEq .. |>.mpr ⟨pd,h.sp,rfl,rfl⟩
  rw [last,obs] at done

  have third : Fragment e b d (quiet e 26) :=
    single ha.1 loaded h.running pc (by unfold lengthOf;unfold active at hg;rw [ite_eq_right hg];decide) (movZ 0 31)
      (by unfold instruction;unfold active at hg;rw [ite_eq_right hg];rfl) rfl rfl
      (movZStep e.prog b 0 31) (Event.mk.injEq .. |>.mpr ⟨pc,h.sp,rfl,rfl⟩)
  refine ⟨f,third _ _ done,⟨⟨⟨rfl,h.sp,?_,?_⟩,h.fp⟩,h.running,?_,?_⟩,?_⟩
  · intro j lo up
    exact saved j (by omega) (by omega)
  · exact saved 18 (by decide) (by decide)
  · exact h.mem.perm
  · exact h.mem.lazyOk
  · simp only [f,d,getPc,getNext,getPutSame _ 0 _ (by decide)]
    exact ok

def payLog (e : Env) (a : Args) (i : Nat) : Nat → List Event
  | 0 => [quiet e 24,quiet e 25]
  | n+1 => readLog e 14 (cursor a i+32) ::
    quiet e 15 ::
    (readLog e 16 (cell a i) :: readLog e 17 (cursor a i+64) :: quiet e 18 :: quiet e 19 :: writeLog e 20 (cell a i) :: quiet e 21 :: quiet e 22 :: quiet e 23 :: payLog e a (i+1) n)
def badLog (e : Env) := quiet e 26 :: quiet e 27 :: []
def checkLog (e : Env) (a : Args) (i : Nat) : Nat → List Event
  | 0 => readLog e 13 (a.list+16) :: payLog e a 0 a.count
  | n+1 =>
    let rest := if valid a i then quiet e 10 :: quiet e 11 :: quiet e 12 :: checkLog e a (i+1) n else badLog e
    readLog e 7 (cursor a i+32) ::
    quiet e 8 :: quiet e 9 :: rest
def trace (e : Env) (a : Args) := readLog e 0 (a.list+16) :: quiet e 1 ::
  (if a.count = 0 then payLog e a 0 0 else quiet e 2 :: readLog e 3 (balHead a+8) :: readLog e 4 (balHead a) :: quiet e 5 :: quiet e 6 :: checkLog e a 0 a.count)
private structure Paying (m : Lantern.Reference.Memory) (a : Args) (i n : Nat) (s : State) : Prop where
  paid : Paid m a i s.mem.read8
  cur : get s 1 = addr (cursor a i)
  rem : get s 2 = addr n
  vals : get s 9 = addr (valBase a)
private structure Checking (m : Lantern.Reference.Memory) (a : Args) (i n : Nat) (s : State) : Prop where
  mem : s.mem.read8 = m
  src : get s 1 = addr a.list
  rem : get s 2 = addr n
  cur : get s 3 = addr (cursor a i)
  len : get s 8 = addr a.vals
  vals : get s 9 = addr (valBase a)

private theorem debit {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (hg : ¬active a) (he : Entry m a) (ha : admitted e m a)
    {i n : Nat} (count : i+(n+1) = a.count)
    (s16 : State) (H16 : Ready e a 16 s16) (u : Paying m a i (n+1) s16)
    (ptr : get s16 6 = addr (cell a i)) (ok : valid a i)
    (cont : ∀ s, Ready e a (if n = 0 then 24 else 14) s →
      Paying m a (i+1) n s → Runs e m a s (payLog e a (i+1) n)) :
    Runs e m a s16 (readLog e 16 (cell a i) :: readLog e 17 (cursor a i+64) :: quiet e 18 :: quiet e 19 :: writeLog e 20 (cell a i) :: quiet e 21 :: quiet e 22 :: quiet e 23 :: payLog e a (i+1) n) := by
  have hi : i < a.count := by omega
  have hb := he.bounds
  have hc := he.cellBounds ok
  have hu := he.cursorBounds hi
  obtain ⟨step16,H17⟩ := readStep ha (s := s16) H16 7 6 0 (cell a i)
    (by decide) (by unfold lengthOf;unfold active at hg;rw [ite_eq_right hg];decide) (by unfold instruction;unfold active at hg;rw [ite_eq_right hg];rfl) (by rw [ptr,← BitVec.ofNat_add,Nat.add_zero]) (fun j hj => (by left;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))
  let s17 := (put s16 7 (addr (u64At s16.mem.read8 (cell a i)))).advancePC
  obtain ⟨step17,H18⟩ := readStep ha (s := s17) H17 13 1 64 (cursor a i+64)
    (by decide) (by unfold lengthOf;unfold active at hg;rw [ite_eq_right hg];decide) (by unfold instruction;unfold active at hg;rw [ite_eq_right hg];rfl) (by have h : get s17 1 = addr (cursor a i) := u.cur;rw [h,← BitVec.ofNat_add]) (fun j hj => (by right;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))
  have val17 : u64At s17.mem.read8 (cursor a i+64) = amount a i := by
    exact u.paid.amountEq he hi
  rw [val17] at step17 H18
  let s18 := (put s17 13 (addr (amount a i))).advancePC
  let val := u64At s16.mem.read8 (cell a i)
  let flags := AddWithCarry64 (addr val) (~~~(addr (amount a i))) true
  let s19 := ((put s18 7 (addr val-addr (amount a i))).setPState flags.2).advancePC
  have step18 : Fragment e s18 (s19) (quiet e 18) :=
    single ha.1 H18.mem.loaded H18.running H18.pc (by unfold lengthOf;unfold active at hg;rw [ite_eq_right hg];decide)
      (regOp .SUBS (r 7) (r 7) (r 13)) (by unfold instruction;unfold active at hg;rw [ite_eq_right hg];rfl) rfl rfl (by
        rw [subsStep];rfl) (Event.mk.injEq .. |>.mpr ⟨H18.pc,H18.sp,rfl,rfl⟩)
  have H19 : Ready e a 19 s19 := by
    refine ⟨advancePcAt (s := (put s18 7 (addr val-addr (amount a i))).setPState flags.2) H18.pc,H18.running,H18.mem,H18.sp,H18.fp,?_⟩
    intro z lo up
    simp only [s19,getNext,getPS,getPutOther _ _ _ _ (apartReg lo up (by decide : 7 < 18))]
    exact H18.saved z lo up
  let s20 := (put s19 7 (addr (after s16.mem.read8 a i))).advancePC
  obtain ⟨step19,H20⟩ := logicalStep ha (s := s19) H19 7 (addr (after s16.mem.read8 a i))
    (by decide) (by unfold lengthOf;unfold active at hg;rw [ite_eq_right hg];decide) (.condSelect .W64 .CSEL (r 7) (r 7) .xzr .CS) (by unfold instruction;unfold active at hg;rw [ite_eq_right hg];rfl) (by
      change (put s19 7 (if ConditionHolds .CS flags.2 then addr val - addr (amount a i) else 0)).advancePC = _
      unfold flags;rw [sat _ _ (u64At_lt _ _) (values a i).2.2];rfl)
    (Event.mk.injEq .. |>.mpr ⟨H19.pc,H19.sp,rfl,rfl⟩) rfl rfl
  obtain ⟨s21,step20,H21,wr,keep⟩ := storeNext ha (s := s20) H20 (r 7) 6 0 (cell a i)
    (after s16.mem.read8 a i) (by unfold lengthOf;unfold active at hg;rw [ite_eq_right hg];decide) (by unfold instruction;unfold active at hg;rw [ite_eq_right hg];rfl)
    (by have h : get s20 6 = addr (cell a i) := ptr;rw [h,← BitVec.ofNat_add,Nat.add_zero]) rfl (afterBound ..)
    (by unfold Fits;omega) (fun _ h => ⟨i,hi,ok,h⟩)
  have paid := u.paid.step he hi ok wr
  let s22 := (put s21 1 (addr (cursor a (i+1)))).advancePC
  obtain ⟨step21,H22⟩ := logicalStep ha (s := s21) H21 1 (addr (cursor a (i+1)))
    (by decide) (by unfold lengthOf;unfold active at hg;rw [ite_eq_right hg];decide) (immOp .ADD 1 1 48) (by unfold instruction;unfold active at hg;rw [ite_eq_right hg];rfl) (by
      change (put s21 1 (AddWithCarry64 (get s21 1) 48 false).1).advancePC = _
      rw [addWithCarry64_false_res,keep,show get s20 1 = addr (cursor a i) from u.cur,show cursor a (i+1) = cursor a i+48 by unfold cursor;omega]
      unfold addr;rw [BitVec.ofNat_add];rfl)
    (Event.mk.injEq .. |>.mpr ⟨H21.pc,H21.sp,rfl,rfl⟩) rfl rfl
  let s23 := (put s22 2 (addr n)).advancePC
  obtain ⟨step22,H23⟩ := logicalStep ha (s := s22) H22 2 (addr n)
    (by decide) (by unfold lengthOf;unfold active at hg;rw [ite_eq_right hg];decide) (immOp .SUB 2 2 1) (by unfold instruction;unfold active at hg;rw [ite_eq_right hg];rfl) (by
      change (put s22 2 (AddWithCarry64 (get s22 2) (~~~1) true).1).advancePC = _
      have rem : get s22 2 = addr (n+1) := (keep 2).trans u.rem
      rw [subResult,rem];unfold addr;rw [BitVec.ofNat_add];simp [BitVec.add_sub_cancel])
    (Event.mk.injEq .. |>.mpr ⟨H22.pc,H22.sp,rfl,rfl⟩) rfl rfl
  have step23 : Fragment e s23 (if n = 0 then s23.advancePC else s23.setPC (s23.pc+(-36))) (quiet e 23) :=
    single ha.1 H23.mem.loaded H23.running H23.pc (by unfold lengthOf;unfold active at hg;rw [ite_eq_right hg];decide)
      (.cbz .W64 true (r 2) (-36)) (by unfold instruction;unfold active at hg;rw [ite_eq_right hg];rfl) rfl rfl (by
        change (if !(addr n == 0) then s23.setPC (s23.pc+(-36)) else s23.advancePC) = _
        have zero : addr n = 0 ↔ n = 0 := natEq n 0 (by omega) (by decide)
        simp only [Bool.not_eq_true',beq_eq_false_iff_ne,ne_eq,zero,ite_not]) (Event.mk.injEq .. |>.mpr ⟨H23.pc,H23.sp,rfl,rfl⟩)
  have rest : Runs e m a (if n = 0 then s23.advancePC else s23.setPC (s23.pc+(-36))) (payLog e a (i+1) n) := by
    apply cont
    · split
      · exact H23.follow
      · exact H23.jump (-36) (by decide)
    · split <;> exact ⟨paid,rfl,rfl,(keep 9).trans u.vals⟩
  obtain ⟨f,walk,post⟩ := rest
  exact ⟨f,step16 _ _ (step17 _ _ (step18 _ _ (step19 _ _ (step20 _ _ (step21 _ _ (step22 _ _ (step23 _ _ (walk)))))))),post⟩

private theorem advance {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (hg : ¬active a) (he : Entry m a) (ha : admitted e m a)
    {i n : Nat} (count : i+(n+1) = a.count)
    (s10 : State) (H10 : Ready e a 10 s10) (u : Checking m a i (n+1) s10)
    (cont : ∀ s, Ready e a (if n = 0 then 13 else 7) s →
      Checking m a (i+1) n s → Runs e m a s (checkLog e a (i+1) n)) :
    Runs e m a s10 (quiet e 10 :: quiet e 11 :: quiet e 12 :: checkLog e a (i+1) n) := by
  have hi : i < a.count := by omega
  have hb := he.bounds
  let s11 := (put s10 3 (addr (cursor a (i+1)))).advancePC
  obtain ⟨step10,H11⟩ := logicalStep ha (s := s10) H10 3 (addr (cursor a (i+1)))
    (by decide) (by unfold lengthOf;unfold active at hg;rw [ite_eq_right hg];decide) (immOp .ADD 3 3 48) (by unfold instruction;unfold active at hg;rw [ite_eq_right hg];rfl) (by
      change (put s10 3 (AddWithCarry64 (get s10 3) 48 false).1).advancePC = _
      rw [addWithCarry64_false_res,show get s10 3 = addr (cursor a i) from u.cur,show cursor a (i+1) = cursor a i+48 by unfold cursor;omega]
      unfold addr;rw [BitVec.ofNat_add];rfl)
    (Event.mk.injEq .. |>.mpr ⟨H10.pc,H10.sp,rfl,rfl⟩) rfl rfl
  let s12 := (put s11 2 (addr n)).advancePC
  obtain ⟨step11,H12⟩ := logicalStep ha (s := s11) H11 2 (addr n)
    (by decide) (by unfold lengthOf;unfold active at hg;rw [ite_eq_right hg];decide) (immOp .SUB 2 2 1) (by unfold instruction;unfold active at hg;rw [ite_eq_right hg];rfl) (by
      change (put s11 2 (AddWithCarry64 (get s11 2) (~~~1) true).1).advancePC = _
      have rem : get s11 2 = addr (n+1) := u.rem
      rw [subResult,rem];unfold addr;rw [BitVec.ofNat_add];simp [BitVec.add_sub_cancel])
    (Event.mk.injEq .. |>.mpr ⟨H11.pc,H11.sp,rfl,rfl⟩) rfl rfl
  have step12 : Fragment e s12 (if n = 0 then s12.advancePC else s12.setPC (s12.pc+(-20))) (quiet e 12) :=
    single ha.1 H12.mem.loaded H12.running H12.pc (by unfold lengthOf;unfold active at hg;rw [ite_eq_right hg];decide)
      (.cbz .W64 true (r 2) (-20)) (by unfold instruction;unfold active at hg;rw [ite_eq_right hg];rfl) rfl rfl (by
        change (if !(addr n == 0) then s12.setPC (s12.pc+(-20)) else s12.advancePC) = _
        have zero : addr n = 0 ↔ n = 0 := natEq n 0 (by omega) (by decide)
        simp only [Bool.not_eq_true',beq_eq_false_iff_ne,ne_eq,zero,ite_not]) (Event.mk.injEq .. |>.mpr ⟨H12.pc,H12.sp,rfl,rfl⟩)
  have rest : Runs e m a (if n = 0 then s12.advancePC else s12.setPC (s12.pc+(-20))) (checkLog e a (i+1) n) := by
    apply cont
    · split
      · exact H12.follow
      · exact H12.jump (-20) (by decide)
    · split <;> exact ⟨u.mem,u.src,rfl,rfl,u.len,u.vals⟩
  obtain ⟨f,walk,post⟩ := rest
  exact ⟨f,step10 _ _ (step11 _ _ (step12 _ _ (walk))),post⟩

private theorem payVal {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (hg : ¬active a) (he : Entry m a) (ha : admitted e m a)
    {i n : Nat} (count : i+(n+1) = a.count)
    (s15 : State) (H15 : Ready e a 15 s15) (u : Paying m a i (n+1) s15)
    (idx : get s15 6 = addr (raw a i)) (ok : valid a i)
    (sel : ¬isBuild a i) (cont : ∀ s, Ready e a (if n = 0 then 24 else 14) s →
      Paying m a (i+1) n s → Runs e m a s (payLog e a (i+1) n)) :
    Runs e m a s15 (quiet e 15 :: readLog e 16 (cell a i) :: readLog e 17 (cursor a i+64) :: quiet e 18 :: quiet e 19 :: writeLog e 20 (cell a i) :: quiet e 21 :: quiet e 22 :: quiet e 23 :: payLog e a (i+1) n) := by
  have hi : i < a.count := by omega
  have hb := he.bounds
  let s16 := (put s15 6 (addr (cell a i))).advancePC
  obtain ⟨step15,H16⟩ := logicalStep ha (s := s15) H15 6 (addr (cell a i))
    (by decide) (by unfold lengthOf;unfold active at hg;rw [ite_eq_right hg];decide) (.addSubShift .W64 .ADD (r 6) (r 9) (r 6) .LSL 3) (by unfold instruction;unfold active at hg;rw [ite_eq_right hg];rfl) (by
      have effect : e.prog.evalInst (.addSubShift .W64 .ADD (r 6) (r 9) (r 6) .LSL 3) s15 =
          (put s15 6 (get s15 9 + (get s15 6 <<< 3))).advancePC := by
        simp [Program.evalInst,execInstWithSvc,evalAddSub,State.writeReg,State.readReg,addWithCarry64_false_res] <;> rfl
      have shifted : addr (raw a i) <<< 3 = addr (raw a i*8) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (values a i).1,Nat.shiftLeft_eq];rfl
      rw [effect,idx,shifted,u.vals,← BitVec.ofNat_add,cellVal sel,valCell,Nat.mul_comm 8])
    (Event.mk.injEq .. |>.mpr ⟨H15.pc,H15.sp,rfl,rfl⟩) rfl rfl
  have rest := debit hg he ha count s16 H16 ⟨u.paid,u.cur,u.rem,u.vals⟩ rfl ok cont
  obtain ⟨f,walk,post⟩ := rest
  exact ⟨f,step15 _ _ (walk),post⟩

private theorem pay {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (hg : ¬active a) (he : Entry m a) (ha : admitted e m a) (all : allValid a)
    (n i : Nat) (count : i+n = a.count)
    (s14 : State) (H14 : Ready e a (if n = 0 then 24 else 14) s14) (u : Paying m a i n s14) :
    Runs e m a s14 (payLog e a i n) := by
  induction n generalizing i s14 with
  | zero =>
    have eq : i = a.count := by omega
    subst i
    exact finish24 hg ha _ H14 (u.paid.toApplied.finish all)
  | succ n ih =>
    have hi : i < a.count := by omega
    have hu := he.cursorBounds hi
    have hb := he.bounds
    have H14 : Ready e a 14 s14 := H14
    have cont := ih (i+1) (by omega)
    rw [payLog]
    obtain ⟨step14,H15⟩ := readStep ha (s := s14) H14 6 1 32 (cursor a i+32)
      (by decide) (by unfold lengthOf;unfold active at hg;rw [ite_eq_right hg];decide) (by unfold instruction;unfold active at hg;rw [ite_eq_right hg];rfl) (by rw [u.cur,← BitVec.ofNat_add]) (fun j hj => (by right;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))
    have val14 : u64At s14.mem.read8 (cursor a i+32) = raw a i := by
      exact u.paid.rawEq he hi
    rw [val14] at step14 H15
    let s15 := (put s14 6 (addr (raw a i))).advancePC
    have rest := payVal hg he ha count s15 H15 ⟨u.paid,u.cur,u.rem,u.vals⟩ rfl
      (all i hi) (fun h => hg h.1) cont
    obtain ⟨f,walk,post⟩ := rest
    exact ⟨f,step14 _ _ (walk),post⟩

private theorem checkVal {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (hg : ¬active a) (he : Entry m a) (ha : admitted e m a)
    {i n : Nat} (count : i+(n+1) = a.count)
    (s8 : State) (H8 : Ready e a 8 s8) (u : Checking m a i (n+1) s8)
    (idx : get s8 6 = addr (raw a i))
    (sel : ¬isBuild a i) (cont : valid a i → ∀ s, Ready e a 10 s →
      Checking m a i (n+1) s → Runs e m a s (quiet e 10 :: quiet e 11 :: quiet e 12 :: checkLog e a (i+1) n)) :
    Runs e m a s8 (quiet e 8 :: quiet e 9 :: (if valid a i then quiet e 10 :: quiet e 11 :: quiet e 12 :: checkLog e a (i+1) n else badLog e)) := by
  have hi : i < a.count := by omega
  have hb := he.bounds
  have hr := values a i
  have len : get s8 8 = addr a.vals := u.len
  have lo : raw a i < 2^64 := by omega
  have up : a.vals < 2^64 := by omega
  have validEq : valid a i ↔ raw a i < a.vals := by unfold valid;rw [ite_eq_right sel]
  let flags := (AddWithCarry64 (addr (raw a i)) (~~~(addr a.vals)) true).2
  let s9 := (s8.setPState flags).advancePC
  have step8 : Fragment e s8 (s9) (quiet e 8) :=
    single ha.1 H8.mem.loaded H8.running H8.pc (by unfold lengthOf;unfold active at hg;rw [ite_eq_right hg];decide)
      (regOp .SUBS .xzr (r 6) (r 8)) (by unfold instruction;unfold active at hg;rw [ite_eq_right hg];rfl) rfl rfl (by
        rw [cmpStep,len,idx] <;> rfl) (Event.mk.injEq .. |>.mpr ⟨H8.pc,H8.sp,rfl,rfl⟩)
  have H9 : Ready e a 9 s9 := H8.flags flags
  have step9 : Fragment e s9 (if valid a i then s9.advancePC else s9.setPC (s9.pc+68)) (quiet e 9) :=
    single ha.1 H9.mem.loaded H9.running H9.pc (by unfold lengthOf;unfold active at hg;rw [ite_eq_right hg];decide)
      (.bCond .CS 68) (by unfold instruction;unfold active at hg;rw [ite_eq_right hg];rfl) rfl rfl (by
        change (if ConditionHolds .CS flags then s9.setPC (s9.pc+68) else s9.advancePC) = _
        unfold flags
        simp only [ConditionHolds,subC,decide_eq_true_eq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt lo,Nat.mod_eq_of_lt up,validEq,← Nat.not_lt,ite_not]) (Event.mk.injEq .. |>.mpr ⟨H9.pc,H9.sp,rfl,rfl⟩)
  have rest : Runs e m a (if valid a i then s9.advancePC else s9.setPC (s9.pc+68)) (if valid a i then quiet e 10 :: quiet e 11 :: quiet e 12 :: checkLog e a (i+1) n else badLog e) := by
    by_cases ok : valid a i
    · simp only [ite_eq_left ok]
      exact cont ok _ H9.follow ⟨u.mem,u.src,u.rem,u.cur,u.len,u.vals⟩
    · simp only [ite_eq_right ok]
      apply finish26 hg ha _ (H9.jump 68 (by decide))
      have mem : (s9.setPC (s9.pc+68)).mem.read8 = m := u.mem
      rw [mem];exact postError (fun h => ok (h i hi))
  obtain ⟨f,walk,post⟩ := rest
  exact ⟨f,step8 _ _ (step9 _ _ (walk)),post⟩

private theorem scan {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (hg : ¬active a) (he : Entry m a) (ha : admitted e m a) (pos : a.count ≠ 0)
    (n i : Nat) (count : i+n = a.count)
    (s : State) (h : Ready e a (if n = 0 then 13 else 7) s) (u : Checking m a i n s)
    (checked : validThrough a i) : Runs e m a s (checkLog e a i n) := by
  have hb := he.bounds
  induction n generalizing i s with
  | zero =>
    have eq : i = a.count := by omega
    subst i
    let s13 := s
    have H13 : Ready e a 13 s13 := h
    obtain ⟨step13,H14⟩ := readStep ha (s := s13) H13 2 1 16 (a.list+16)
      (by decide) (by unfold lengthOf;unfold active at hg;rw [ite_eq_right hg];decide) (by unfold instruction;unfold active at hg;rw [ite_eq_right hg];rfl) (by rw [u.src,← BitVec.ofNat_add]) (fun j hj => (by right;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))
    have val13 : u64At s13.mem.read8 (a.list+16) = a.count := by
      change u64At s.mem.read8 _ = _;rw [u.mem,he.countEq]
    rw [val13] at step13 H14
    let s14 := (put s13 2 (addr (a.count))).advancePC
    have rest := pay hg he ha checked a.count 0 (by omega) s14
      (by rw [ite_eq_right pos];exact H14) ⟨by change Paid m a 0 s.mem.read8;rw [u.mem];exact beginPay m a,
        u.src,rfl,u.vals⟩
    obtain ⟨f,walk,post⟩ := rest
    exact ⟨f,step13 _ _ (walk),post⟩
  | succ n ih =>
    have hi : i < a.count := by omega
    have hu := he.cursorBounds hi
    let s7 := s
    have H7 : Ready e a 7 s7 := h
    have cont (ok : valid a i) (w : State) (hw : Ready e a 10 w) (l : Checking m a i (n+1) w) :
        Runs e m a w (quiet e 10 :: quiet e 11 :: quiet e 12 :: checkLog e a (i+1) n) :=
      advance hg he ha count w hw l (fun z hz q => ih (i+1) (by omega) z hz q (checkedNext checked ok))
    rw [checkLog]
    obtain ⟨step7,H8⟩ := readStep ha (s := s7) H7 6 3 32 (cursor a i+32)
      (by decide) (by unfold lengthOf;unfold active at hg;rw [ite_eq_right hg];decide) (by unfold instruction;unfold active at hg;rw [ite_eq_right hg];rfl) (by rw [u.cur,← BitVec.ofNat_add]) (fun j hj => (by right;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))
    have val7 : u64At s7.mem.read8 (cursor a i+32) = raw a i := by
      change u64At s.mem.read8 _ = _;rw [u.mem,he.rawEq hi]
    rw [val7] at step7 H8
    let s8 := (put s7 6 (addr (raw a i))).advancePC
    have rest := checkVal hg he ha count s8 H8 ⟨u.mem,u.src,u.rem,u.cur,u.len,u.vals⟩ rfl
      (fun h => hg h.1) cont
    obtain ⟨f,walk,post⟩ := rest
    exact ⟨f,step7 _ _ (walk),post⟩
private theorem prepare {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (hg : ¬active a) (he : Entry m a) (ha : admitted e m a)
    (s2 : State) (H2 : Ready e a 2 s2) (mem : s2.mem.read8 = m) (x0 : get s2 0 = addr a.state)
    (x1 : get s2 1 = addr a.list) (x2 : get s2 2 = addr a.count) (pos : a.count ≠ 0) :
    Runs e m a s2 (quiet e 2 :: readLog e 3 (balHead a+8) :: readLog e 4 (balHead a) :: quiet e 5 :: quiet e 6 :: checkLog e a 0 a.count) := by
  have hb := he.bounds
  let s3 := (put s2 5 (addr (a.state+balRef (shape a)/4096*4096))).advancePC
  obtain ⟨step2,H3⟩ := logicalStep ha (s := s2) H2 5 (addr (a.state+balRef (shape a)/4096*4096))
    (by decide) (by unfold lengthOf;unfold active at hg;rw [ite_eq_right hg];decide) (high 5 (balRef (shape a))) (by unfold instruction;unfold active at hg;rw [ite_eq_right hg];rfl) (by
      have eq : ∀ p, e.prog.evalInst (high 5 (balRef p)) s2 =
          (put s2 5 (get s2 0 + addr (balRef p/4096*4096))).advancePC := by
        intro p; cases p <;> simp [Program.evalInst,execInstWithSvc,evalAddSub,State.writeReg,
          State.readReg,addWithCarry64_false_res] <;> rfl
      have state : get s2 0 = addr a.state := x0
      rw [eq,state,← BitVec.ofNat_add])
    (Event.mk.injEq .. |>.mpr ⟨H2.pc,H2.sp,rfl,rfl⟩) rfl rfl
  obtain ⟨step3,H4⟩ := readStep ha (s := s3) H3 8 5 320 (balHead a+8)
    (by decide) (by unfold lengthOf;unfold active at hg;rw [ite_eq_right hg];decide) (by unfold instruction;unfold active at hg;rw [ite_eq_right hg];rfl) (by
      have ptr : get s3 5 = addr (a.state+balRef (shape a)/4096*4096) := rfl
      rw [ptr,← BitVec.ofNat_add]
      unfold balHead;cases (shape a) <;> simp [Nat.add_assoc,balRef]) (fun j hj => (by left;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))
  have val3 : u64At s3.mem.read8 (balHead a+8) = a.vals := by
    change u64At s2.mem.read8 _ = _;rw [mem];exact he.valsEq
  rw [val3] at step3 H4
  let s4 := (put s3 8 (addr (a.vals))).advancePC
  obtain ⟨step4,H5⟩ := readStep ha (s := s4) H4 9 5 312 (balHead a)
    (by decide) (by unfold lengthOf;unfold active at hg;rw [ite_eq_right hg];decide) (by unfold instruction;unfold active at hg;rw [ite_eq_right hg];rfl) (by
      have ptr : get s4 5 = addr (a.state+balRef (shape a)/4096*4096) := rfl
      rw [ptr,← BitVec.ofNat_add]
      unfold balHead;cases (shape a) <;> simp [Nat.add_assoc,balRef]) (fun j hj => (by left;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))
  have val4 : u64At s4.mem.read8 (balHead a) = a.bals := by
    change u64At s2.mem.read8 _ = _;rw [mem];exact he.balEq
  rw [val4] at step4 H5
  let s5 := (put s4 9 (addr (a.bals))).advancePC
  let s6 := (put s5 9 (addr (a.state+a.bals))).advancePC
  obtain ⟨step5,H6⟩ := logicalStep ha (s := s5) H5 9 (addr (a.state+a.bals))
    (by decide) (by unfold lengthOf;unfold active at hg;rw [ite_eq_right hg];decide) (regOp .ADD (r 9) (r 0) (r 9)) (by unfold instruction;unfold active at hg;rw [ite_eq_right hg];rfl) (by
      rw [addRegStep,show get s5 0 = addr a.state from x0,show get s5 9 = addr a.bals from rfl,← BitVec.ofNat_add])
    (Event.mk.injEq .. |>.mpr ⟨H5.pc,H5.sp,rfl,rfl⟩) rfl rfl
  let s7 := (put s6 3 (addr a.list)).advancePC
  obtain ⟨step6,H7⟩ := logicalStep ha (s := s6) H6 3 (addr a.list)
    (by decide) (by unfold lengthOf;unfold active at hg;rw [ite_eq_right hg];decide) (.logicalShift .W64 .ORR (r 3) .xzr (r 1) .LSL 0) (by unfold instruction;unfold active at hg;rw [ite_eq_right hg];rfl) (by
      have eq : e.prog.evalInst (.logicalShift .W64 .ORR (r 3) .xzr (r 1) .LSL 0) s6 =
          (put s6 3 (get s6 1)).advancePC := by
        change (put s6 3 ((0 : BitVec 64) ||| (get s6 1 <<< 0))).advancePC = _
        simp
      rw [eq,show get s6 1 = addr a.list from x1])
    (Event.mk.injEq .. |>.mpr ⟨H6.pc,H6.sp,rfl,rfl⟩) rfl rfl
  have rest := scan hg he ha pos a.count 0 (by omega) s7 (by rw [ite_eq_right pos];exact H7)
    ⟨mem,x1,x2,rfl,rfl,rfl⟩ (by intro i hi;omega)
  obtain ⟨f,walk,post⟩ := rest
  exact ⟨f,step2 _ _ (step3 _ _ (step4 _ _ (step5 _ _ (step6 _ _ (walk))))),post⟩
theorem run (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hg : ¬active a) (he : Entry m a) (ha : admitted e m a) :
    Runs e m a e.state (trace e a) := by
  let s0 := e.state
  have H0 : Ready e a 0 s0 :=
    ⟨by simpa [s0,pcAt,ha.1.offset] using ha.2.pc,ha.2.running,
      ⟨ha.2.loaded,fun _ => rfl,fun _ h => h⟩,rfl,rfl,fun _ _ _ => rfl⟩
  have mem : s0.mem.read8 = m := funext ha.2.memory
  have x0 : get s0 0 = addr a.state := ha.2.argRegs 0 (by simp [argsList])
  have x1 : get s0 1 = addr a.list := ha.2.argRegs 1 (by simp [argsList])
  have hb := he.bounds
  obtain ⟨step0,H1⟩ := readStep ha (s := s0) H0 2 1 16 (a.list+16)
    (by decide) (by unfold lengthOf;unfold active at hg;rw [ite_eq_right hg];decide) (by unfold instruction;unfold active at hg;rw [ite_eq_right hg];rfl) (by rw [x1,← BitVec.ofNat_add]) (fun j hj => (by right;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))
  have val0 : u64At s0.mem.read8 (a.list+16) = a.count := by
    rw [mem,he.countEq]
  rw [val0] at step0 H1
  let s1 := (put s0 2 (addr (a.count))).advancePC
  have step1 : Fragment e s1 (if a.count = 0 then s1.setPC (s1.pc+92) else s1.advancePC) (quiet e 1) :=
    single ha.1 H1.mem.loaded H1.running H1.pc (by unfold lengthOf;unfold active at hg;rw [ite_eq_right hg];decide)
      (.cbz .W64 false (r 2) 92) (by unfold instruction;unfold active at hg;rw [ite_eq_right hg];rfl) rfl rfl (by
        change (if addr a.count == 0 then s1.setPC (s1.pc+92) else s1.advancePC) = _
        have zero : addr a.count = 0 ↔ a.count = 0 := natEq a.count 0 (by omega) (by decide)
        simp only [beq_iff_eq,zero]) (Event.mk.injEq .. |>.mpr ⟨H1.pc,H1.sp,rfl,rfl⟩)
  have rest : Runs e m a (if a.count = 0 then s1.setPC (s1.pc+92) else s1.advancePC) (if a.count = 0 then payLog e a 0 0 else quiet e 2 :: readLog e 3 (balHead a+8) :: readLog e 4 (balHead a) :: quiet e 5 :: quiet e 6 :: checkLog e a 0 a.count) := by
    split
    · next hz =>
      apply finish24 hg ha _ (H1.jump 92 (by decide))
      change Post m a 0 s0.mem.read8
      rw [mem]
      exact Applied.finish (by rw [hz];exact start m a) (by unfold allValid;rw [hz];intro i hi;omega)
    · next pos => exact prepare hg he ha _ H1.follow mem x0 x1 rfl pos
  obtain ⟨f,walk,post⟩ := rest
  exact ⟨f,step0 _ _ (step1 _ _ (walk)),post⟩
theorem safe (e : Env) (m : Lantern.Reference.Memory) (a : Args) (_hg : ¬active a) (he : Entry m a) :
    Safe e a (trace e a) (stepBound m a) := by
  have nil : Safe e a [] 0 := ⟨by simp,rfl,by simp,by simp⟩
  have hb := he.bounds
  have done : Safe e a (payLog e a 0 0) 2 := ((nil.skip 25).skip 24)
  have paySafe (all : allValid a) (n i : Nat) (ct : i+n = a.count) :
      Safe e a (payLog e a i n) (2+16*n) := by
    induction n generalizing i with
    | zero => exact ((nil.skip 25).skip 24)
    | succ n ih =>
      have hi : i < a.count := by omega
      have hu := he.cursorBounds hi
      have ok := all i hi
      have hc := he.cellBounds ok
      have rest := ih (i+1) (by omega)
      have debitSafe := ((((((((rest.skip 23).skip 22).skip 21).io 20 true (cell a i) 8 (fun j hj => ⟨i,hi,ok,addr_within_sub (show Fits (cell a i) 8 by unfold Fits;omega) (by decide : 0+8 ≤ 8) hj⟩)).skip 19).skip 18).io 17 false (cursor a i+64) 8 (fun j hj => (by right;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).io 16 false (cell a i) 8 (fun j hj => (by left;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega)))
      rw [payLog]
      exact ((debitSafe.skip 15).io 14 false (cursor a i+32) 8 (fun j hj => (by right;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).raise (by omega)
  have bad : Safe e a (badLog e) 2 := ((nil.skip 27).skip 26)
  have scanSafe (n i : Nat) (ct : i+n = a.count) (checked : validThrough a i) :
      Safe e a (checkLog e a i n) (3+16*a.count+12*n) := by
    induction n generalizing i with
    | zero =>
      have eq : i = a.count := by omega
      subst i
      have paid := paySafe checked a.count 0 (by omega)
      exact (paid.io 13 false (a.list+16) 8 (fun j hj => (by right;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).raise (by omega)
    | succ n ih =>
      have hi : i < a.count := by omega
      have hu := he.cursorBounds hi
      rw [checkLog]
      by_cases ok : valid a i
      · have rest := ih (i+1) (by omega) (checkedNext checked ok)
        simp only [ite_eq_left ok]
        exact ((((((rest.skip 12).skip 11).skip 10).skip 9).skip 8).io 7 false (cursor a i+32) 8 (fun j hj => (by right;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).raise (by omega)
      · simp only [ite_eq_right ok]
        exact (((bad.skip 9).skip 8).io 7 false (cursor a i+32) 8 (fun j hj => (by right;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).raise (by omega)
  unfold trace stepBound
  split
  · exact ((done.skip 1).io 0 false (a.list+16) 8 (fun j hj => (by right;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).raise (by omega)
  · have path := scanSafe a.count 0 (by omega) (by intro i hi;omega)
    exact (((((((path.skip 6).skip 5).io 4 false (balHead a) 8 (fun j hj => (by left;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).io 3 false (balHead a+8) 8 (fun j hj => (by left;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).skip 2).skip 1).io 0 false (a.list+16) 8 (fun j hj => (by right;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).raise (by omega)

theorem same {e₁ e₂ : Env} (hp : SamePublic e₁ e₂) (a : Args) : trace e₁ a = trace e₂ a := by
  have p (n i : Nat) : payLog e₁ a i n = payLog e₂ a i n := by
    induction n generalizing i with
    | zero => simp only [payLog,quiet,pcAt,hp.1,hp.2.2.2.2.2.1]
    | succ n ih => rw [payLog,payLog,ih];simp only [quiet,readLog,writeLog,pcAt,hp.1,hp.2.2.2.2.2.1]
  have c (n i : Nat) : checkLog e₁ a i n = checkLog e₂ a i n := by
    induction n generalizing i with
    | zero => simp only [checkLog,p,readLog,pcAt,hp.1,hp.2.2.2.2.2.1]
    | succ n ih => rw [checkLog,checkLog,ih];simp only [badLog,quiet,readLog,pcAt,hp.1,hp.2.2.2.2.2.1]
  simp only [trace,p,c,quiet,readLog,pcAt,hp.1,hp.2.2.2.2.2.1]
end Legacy
namespace Gloas
private theorem finish35 {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (hg : active a) (ha : admitted e m a) (b : State) (h : Ready e a 35 b)
    (ok : Post m a 0 b.mem.read8) : Runs e m a b [quiet e 35, quiet e 36] := by
  have pc := h.pc
  have loaded : e.prog.CodeLoaded b.mem := h.mem.loaded
  let d := (put b 0 0).advancePC
  let f := d.setPC (ret e)
  have pd : d.pc = pcAt e 36 := advancePcAt (s := put b 0 0) pc
  have saved (k : Nat) (lo : 18 ≤ k) (up : k ≤ 30) : get d k = get e.state k := by
    have same : get b k = get b k := rfl
    simp only [d,getNext,getPutOther _ _ _ _ (apartReg lo up (by decide : 0 < 18)),same]
    exact h.saved k lo up
  have last : e.prog.evalInst retInst d = f := by
    rw [retStep,saved 30 (by decide) (by decide)]
    rfl
  have fetched := fetch (s := d) (i := ⟨36,by unfold lengthOf;unfold active at hg;rw [ite_eq_left hg];decide⟩) ha.1 loaded pd
  rw [show instruction (shape a) 36 = retInst by unfold instruction;unfold active at hg;rw [ite_eq_left hg];rfl] at fetched
  have done := DWalk.last (s := d) (prog := e.prog) (mkEv := e.mkEvent) h.running
    fetched (by rfl) (by rw [last]; exact h.running)
  have obs : e.mkEvent retInst d = quiet e 36 := by
    rw [ha.1.mkEvent]
    exact Event.mk.injEq .. |>.mpr ⟨pd,h.sp,rfl,rfl⟩
  rw [last,obs] at done

  have third : Fragment e b d (quiet e 35) :=
    single ha.1 loaded h.running pc (by unfold lengthOf;unfold active at hg;rw [ite_eq_left hg];decide) (movZ 0 0)
      (by unfold instruction;unfold active at hg;rw [ite_eq_left hg];rfl) rfl rfl
      (movZStep e.prog b 0 0) (Event.mk.injEq .. |>.mpr ⟨pc,h.sp,rfl,rfl⟩)
  refine ⟨f,third _ _ done,⟨⟨⟨rfl,h.sp,?_,?_⟩,h.fp⟩,h.running,?_,?_⟩,?_⟩
  · intro j lo up
    exact saved j (by omega) (by omega)
  · exact saved 18 (by decide) (by decide)
  · exact h.mem.perm
  · exact h.mem.lazyOk
  · simp only [f,d,getPc,getNext,getPutSame _ 0 _ (by decide)]
    exact ok
private theorem finish37 {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (hg : active a) (ha : admitted e m a) (b : State) (h : Ready e a 37 b)
    (ok : Post m a 31 b.mem.read8) : Runs e m a b [quiet e 37, quiet e 38] := by
  have pc := h.pc
  have loaded : e.prog.CodeLoaded b.mem := h.mem.loaded
  let d := (put b 0 31).advancePC
  let f := d.setPC (ret e)
  have pd : d.pc = pcAt e 38 := advancePcAt (s := put b 0 31) pc
  have saved (k : Nat) (lo : 18 ≤ k) (up : k ≤ 30) : get d k = get e.state k := by
    have same : get b k = get b k := rfl
    simp only [d,getNext,getPutOther _ _ _ _ (apartReg lo up (by decide : 0 < 18)),same]
    exact h.saved k lo up
  have last : e.prog.evalInst retInst d = f := by
    rw [retStep,saved 30 (by decide) (by decide)]
    rfl
  have fetched := fetch (s := d) (i := ⟨38,by unfold lengthOf;unfold active at hg;rw [ite_eq_left hg];decide⟩) ha.1 loaded pd
  rw [show instruction (shape a) 38 = retInst by unfold instruction;unfold active at hg;rw [ite_eq_left hg];rfl] at fetched
  have done := DWalk.last (s := d) (prog := e.prog) (mkEv := e.mkEvent) h.running
    fetched (by rfl) (by rw [last]; exact h.running)
  have obs : e.mkEvent retInst d = quiet e 38 := by
    rw [ha.1.mkEvent]
    exact Event.mk.injEq .. |>.mpr ⟨pd,h.sp,rfl,rfl⟩
  rw [last,obs] at done

  have third : Fragment e b d (quiet e 37) :=
    single ha.1 loaded h.running pc (by unfold lengthOf;unfold active at hg;rw [ite_eq_left hg];decide) (movZ 0 31)
      (by unfold instruction;unfold active at hg;rw [ite_eq_left hg];rfl) rfl rfl
      (movZStep e.prog b 0 31) (Event.mk.injEq .. |>.mpr ⟨pc,h.sp,rfl,rfl⟩)
  refine ⟨f,third _ _ done,⟨⟨⟨rfl,h.sp,?_,?_⟩,h.fp⟩,h.running,?_,?_⟩,?_⟩
  · intro j lo up
    exact saved j (by omega) (by omega)
  · exact saved 18 (by decide) (by decide)
  · exact h.mem.perm
  · exact h.mem.lazyOk
  · simp only [f,d,getPc,getNext,getPutSame _ 0 _ (by decide)]
    exact ok

def payLog (e : Env) (a : Args) (i : Nat) : Nat → List Event
  | 0 => [quiet e 35,quiet e 36]
  | n+1 => readLog e 23 (cursor a i+32) :: quiet e 24 :: quiet e 25 ::
    (if isBuild a i then quiet e 43 :: quiet e 44 :: quiet e 45 :: [] else [quiet e 26]) ++
    (readLog e 27 (cell a i) :: readLog e 28 (cursor a i+64) :: quiet e 29 :: quiet e 30 :: writeLog e 31 (cell a i) :: quiet e 32 :: quiet e 33 :: quiet e 34 :: payLog e a (i+1) n)
def badLog (e : Env) := quiet e 37 :: quiet e 38 :: []
def checkLog (e : Env) (a : Args) (i : Nat) : Nat → List Event
  | 0 => readLog e 22 (a.list+16) :: payLog e a 0 a.count
  | n+1 =>
    let rest := if valid a i then quiet e 19 :: quiet e 20 :: quiet e 21 :: checkLog e a (i+1) n else badLog e
    readLog e 14 (cursor a i+32) :: quiet e 15 :: quiet e 16 ::
    (if isBuild a i then quiet e 39 :: quiet e 40 :: quiet e 41 :: (if valid a i then rest else quiet e 42 :: badLog e) else quiet e 17 :: quiet e 18 :: rest)
def trace (e : Env) (a : Args) := readLog e 0 (a.list+16) :: quiet e 1 ::
  (if a.count = 0 then payLog e a 0 0 else quiet e 2 :: readLog e 3 (balHead a+8) :: readLog e 4 (balHead a) :: quiet e 5 :: quiet e 6 :: readLog e 7 (buildHead a+8) :: readLog e 8 (buildHead a) :: quiet e 9 :: quiet e 10 :: quiet e 11 :: quiet e 12 :: quiet e 13 :: checkLog e a 0 a.count)
private structure Paying (m : Lantern.Reference.Memory) (a : Args) (i n : Nat) (s : State) : Prop where
  paid : Paid m a i s.mem.read8
  cur : get s 1 = addr (cursor a i)
  rem : get s 2 = addr n
  vals : get s 9 = addr (valBase a)
  mask : get s 10 = addr flag
  builders : get s 11 = addr (buildBase a)
  stride : get s 14 = addr 96
private structure Checking (m : Lantern.Reference.Memory) (a : Args) (i n : Nat) (s : State) : Prop where
  mem : s.mem.read8 = m
  src : get s 1 = addr a.list
  rem : get s 2 = addr n
  cur : get s 3 = addr (cursor a i)
  len : get s 8 = addr a.vals
  vals : get s 9 = addr (valBase a)
  mask : get s 10 = addr flag
  builders : get s 11 = addr (buildBase a)
  size : get s 12 = addr a.size
  stride : get s 14 = addr 96

private theorem debit {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (hg : active a) (he : Entry m a) (ha : admitted e m a)
    {i n : Nat} (count : i+(n+1) = a.count)
    (s27 : State) (H27 : Ready e a 27 s27) (u : Paying m a i (n+1) s27)
    (ptr : get s27 6 = addr (cell a i)) (ok : valid a i)
    (cont : ∀ s, Ready e a (if n = 0 then 35 else 23) s →
      Paying m a (i+1) n s → Runs e m a s (payLog e a (i+1) n)) :
    Runs e m a s27 (readLog e 27 (cell a i) :: readLog e 28 (cursor a i+64) :: quiet e 29 :: quiet e 30 :: writeLog e 31 (cell a i) :: quiet e 32 :: quiet e 33 :: quiet e 34 :: payLog e a (i+1) n) := by
  have hi : i < a.count := by omega
  have hb := he.bounds
  have hc := he.cellBounds ok
  have hu := he.cursorBounds hi
  obtain ⟨step27,H28⟩ := readStep ha (s := s27) H27 7 6 0 (cell a i)
    (by decide) (by unfold lengthOf;unfold active at hg;rw [ite_eq_left hg];decide) (by unfold instruction;unfold active at hg;rw [ite_eq_left hg];rfl) (by rw [ptr,← BitVec.ofNat_add,Nat.add_zero]) (fun j hj => (by left;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))
  let s28 := (put s27 7 (addr (u64At s27.mem.read8 (cell a i)))).advancePC
  obtain ⟨step28,H29⟩ := readStep ha (s := s28) H28 13 1 64 (cursor a i+64)
    (by decide) (by unfold lengthOf;unfold active at hg;rw [ite_eq_left hg];decide) (by unfold instruction;unfold active at hg;rw [ite_eq_left hg];rfl) (by have h : get s28 1 = addr (cursor a i) := u.cur;rw [h,← BitVec.ofNat_add]) (fun j hj => (by right;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))
  have val28 : u64At s28.mem.read8 (cursor a i+64) = amount a i := by
    exact u.paid.amountEq he hi
  rw [val28] at step28 H29
  let s29 := (put s28 13 (addr (amount a i))).advancePC
  let val := u64At s27.mem.read8 (cell a i)
  let flags := AddWithCarry64 (addr val) (~~~(addr (amount a i))) true
  let s30 := ((put s29 7 (addr val-addr (amount a i))).setPState flags.2).advancePC
  have step29 : Fragment e s29 (s30) (quiet e 29) :=
    single ha.1 H29.mem.loaded H29.running H29.pc (by unfold lengthOf;unfold active at hg;rw [ite_eq_left hg];decide)
      (regOp .SUBS (r 7) (r 7) (r 13)) (by unfold instruction;unfold active at hg;rw [ite_eq_left hg];rfl) rfl rfl (by
        rw [subsStep];rfl) (Event.mk.injEq .. |>.mpr ⟨H29.pc,H29.sp,rfl,rfl⟩)
  have H30 : Ready e a 30 s30 := by
    refine ⟨advancePcAt (s := (put s29 7 (addr val-addr (amount a i))).setPState flags.2) H29.pc,H29.running,H29.mem,H29.sp,H29.fp,?_⟩
    intro z lo up
    simp only [s30,getNext,getPS,getPutOther _ _ _ _ (apartReg lo up (by decide : 7 < 18))]
    exact H29.saved z lo up
  let s31 := (put s30 7 (addr (after s27.mem.read8 a i))).advancePC
  obtain ⟨step30,H31⟩ := logicalStep ha (s := s30) H30 7 (addr (after s27.mem.read8 a i))
    (by decide) (by unfold lengthOf;unfold active at hg;rw [ite_eq_left hg];decide) (.condSelect .W64 .CSEL (r 7) (r 7) .xzr .CS) (by unfold instruction;unfold active at hg;rw [ite_eq_left hg];rfl) (by
      change (put s30 7 (if ConditionHolds .CS flags.2 then addr val - addr (amount a i) else 0)).advancePC = _
      unfold flags;rw [sat _ _ (u64At_lt _ _) (values a i).2.2];rfl)
    (Event.mk.injEq .. |>.mpr ⟨H30.pc,H30.sp,rfl,rfl⟩) rfl rfl
  obtain ⟨s32,step31,H32,wr,keep⟩ := storeNext ha (s := s31) H31 (r 7) 6 0 (cell a i)
    (after s27.mem.read8 a i) (by unfold lengthOf;unfold active at hg;rw [ite_eq_left hg];decide) (by unfold instruction;unfold active at hg;rw [ite_eq_left hg];rfl)
    (by have h : get s31 6 = addr (cell a i) := ptr;rw [h,← BitVec.ofNat_add,Nat.add_zero]) rfl (afterBound ..)
    (by unfold Fits;omega) (fun _ h => ⟨i,hi,ok,h⟩)
  have paid := u.paid.step he hi ok wr
  let s33 := (put s32 1 (addr (cursor a (i+1)))).advancePC
  obtain ⟨step32,H33⟩ := logicalStep ha (s := s32) H32 1 (addr (cursor a (i+1)))
    (by decide) (by unfold lengthOf;unfold active at hg;rw [ite_eq_left hg];decide) (immOp .ADD 1 1 48) (by unfold instruction;unfold active at hg;rw [ite_eq_left hg];rfl) (by
      change (put s32 1 (AddWithCarry64 (get s32 1) 48 false).1).advancePC = _
      rw [addWithCarry64_false_res,keep,show get s31 1 = addr (cursor a i) from u.cur,show cursor a (i+1) = cursor a i+48 by unfold cursor;omega]
      unfold addr;rw [BitVec.ofNat_add];rfl)
    (Event.mk.injEq .. |>.mpr ⟨H32.pc,H32.sp,rfl,rfl⟩) rfl rfl
  let s34 := (put s33 2 (addr n)).advancePC
  obtain ⟨step33,H34⟩ := logicalStep ha (s := s33) H33 2 (addr n)
    (by decide) (by unfold lengthOf;unfold active at hg;rw [ite_eq_left hg];decide) (immOp .SUB 2 2 1) (by unfold instruction;unfold active at hg;rw [ite_eq_left hg];rfl) (by
      change (put s33 2 (AddWithCarry64 (get s33 2) (~~~1) true).1).advancePC = _
      have rem : get s33 2 = addr (n+1) := (keep 2).trans u.rem
      rw [subResult,rem];unfold addr;rw [BitVec.ofNat_add];simp [BitVec.add_sub_cancel])
    (Event.mk.injEq .. |>.mpr ⟨H33.pc,H33.sp,rfl,rfl⟩) rfl rfl
  have step34 : Fragment e s34 (if n = 0 then s34.advancePC else s34.setPC (s34.pc+(-44))) (quiet e 34) :=
    single ha.1 H34.mem.loaded H34.running H34.pc (by unfold lengthOf;unfold active at hg;rw [ite_eq_left hg];decide)
      (.cbz .W64 true (r 2) (-44)) (by unfold instruction;unfold active at hg;rw [ite_eq_left hg];rfl) rfl rfl (by
        change (if !(addr n == 0) then s34.setPC (s34.pc+(-44)) else s34.advancePC) = _
        have zero : addr n = 0 ↔ n = 0 := natEq n 0 (by omega) (by decide)
        simp only [Bool.not_eq_true',beq_eq_false_iff_ne,ne_eq,zero,ite_not]) (Event.mk.injEq .. |>.mpr ⟨H34.pc,H34.sp,rfl,rfl⟩)
  have rest : Runs e m a (if n = 0 then s34.advancePC else s34.setPC (s34.pc+(-44))) (payLog e a (i+1) n) := by
    apply cont
    · split
      · exact H34.follow
      · exact H34.jump (-44) (by decide)
    · split <;> exact ⟨paid,rfl,rfl,(keep 9).trans u.vals,(keep 10).trans u.mask,(keep 11).trans u.builders,(keep 14).trans u.stride⟩
  obtain ⟨f,walk,post⟩ := rest
  exact ⟨f,step27 _ _ (step28 _ _ (step29 _ _ (step30 _ _ (step31 _ _ (step32 _ _ (step33 _ _ (step34 _ _ (walk)))))))),post⟩

private theorem advance {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (hg : active a) (he : Entry m a) (ha : admitted e m a)
    {i n : Nat} (count : i+(n+1) = a.count)
    (s19 : State) (H19 : Ready e a 19 s19) (u : Checking m a i (n+1) s19)
    (cont : ∀ s, Ready e a (if n = 0 then 22 else 14) s →
      Checking m a (i+1) n s → Runs e m a s (checkLog e a (i+1) n)) :
    Runs e m a s19 (quiet e 19 :: quiet e 20 :: quiet e 21 :: checkLog e a (i+1) n) := by
  have hi : i < a.count := by omega
  have hb := he.bounds
  let s20 := (put s19 3 (addr (cursor a (i+1)))).advancePC
  obtain ⟨step19,H20⟩ := logicalStep ha (s := s19) H19 3 (addr (cursor a (i+1)))
    (by decide) (by unfold lengthOf;unfold active at hg;rw [ite_eq_left hg];decide) (immOp .ADD 3 3 48) (by unfold instruction;unfold active at hg;rw [ite_eq_left hg];rfl) (by
      change (put s19 3 (AddWithCarry64 (get s19 3) 48 false).1).advancePC = _
      rw [addWithCarry64_false_res,show get s19 3 = addr (cursor a i) from u.cur,show cursor a (i+1) = cursor a i+48 by unfold cursor;omega]
      unfold addr;rw [BitVec.ofNat_add];rfl)
    (Event.mk.injEq .. |>.mpr ⟨H19.pc,H19.sp,rfl,rfl⟩) rfl rfl
  let s21 := (put s20 2 (addr n)).advancePC
  obtain ⟨step20,H21⟩ := logicalStep ha (s := s20) H20 2 (addr n)
    (by decide) (by unfold lengthOf;unfold active at hg;rw [ite_eq_left hg];decide) (immOp .SUB 2 2 1) (by unfold instruction;unfold active at hg;rw [ite_eq_left hg];rfl) (by
      change (put s20 2 (AddWithCarry64 (get s20 2) (~~~1) true).1).advancePC = _
      have rem : get s20 2 = addr (n+1) := u.rem
      rw [subResult,rem];unfold addr;rw [BitVec.ofNat_add];simp [BitVec.add_sub_cancel])
    (Event.mk.injEq .. |>.mpr ⟨H20.pc,H20.sp,rfl,rfl⟩) rfl rfl
  have step21 : Fragment e s21 (if n = 0 then s21.advancePC else s21.setPC (s21.pc+(-28))) (quiet e 21) :=
    single ha.1 H21.mem.loaded H21.running H21.pc (by unfold lengthOf;unfold active at hg;rw [ite_eq_left hg];decide)
      (.cbz .W64 true (r 2) (-28)) (by unfold instruction;unfold active at hg;rw [ite_eq_left hg];rfl) rfl rfl (by
        change (if !(addr n == 0) then s21.setPC (s21.pc+(-28)) else s21.advancePC) = _
        have zero : addr n = 0 ↔ n = 0 := natEq n 0 (by omega) (by decide)
        simp only [Bool.not_eq_true',beq_eq_false_iff_ne,ne_eq,zero,ite_not]) (Event.mk.injEq .. |>.mpr ⟨H21.pc,H21.sp,rfl,rfl⟩)
  have rest : Runs e m a (if n = 0 then s21.advancePC else s21.setPC (s21.pc+(-28))) (checkLog e a (i+1) n) := by
    apply cont
    · split
      · exact H21.follow
      · exact H21.jump (-28) (by decide)
    · split <;> exact ⟨u.mem,u.src,rfl,rfl,u.len,u.vals,u.mask,u.builders,u.size,u.stride⟩
  obtain ⟨f,walk,post⟩ := rest
  exact ⟨f,step19 _ _ (step20 _ _ (step21 _ _ (walk))),post⟩

private theorem payVal {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (hg : active a) (he : Entry m a) (ha : admitted e m a)
    {i n : Nat} (count : i+(n+1) = a.count)
    (s26 : State) (H26 : Ready e a 26 s26) (u : Paying m a i (n+1) s26)
    (idx : get s26 6 = addr (raw a i)) (ok : valid a i)
    (sel : ¬isBuild a i) (cont : ∀ s, Ready e a (if n = 0 then 35 else 23) s →
      Paying m a (i+1) n s → Runs e m a s (payLog e a (i+1) n)) :
    Runs e m a s26 (quiet e 26 :: readLog e 27 (cell a i) :: readLog e 28 (cursor a i+64) :: quiet e 29 :: quiet e 30 :: writeLog e 31 (cell a i) :: quiet e 32 :: quiet e 33 :: quiet e 34 :: payLog e a (i+1) n) := by
  have hi : i < a.count := by omega
  have hb := he.bounds
  let s27 := (put s26 6 (addr (cell a i))).advancePC
  obtain ⟨step26,H27⟩ := logicalStep ha (s := s26) H26 6 (addr (cell a i))
    (by decide) (by unfold lengthOf;unfold active at hg;rw [ite_eq_left hg];decide) (.addSubShift .W64 .ADD (r 6) (r 9) (r 6) .LSL 3) (by unfold instruction;unfold active at hg;rw [ite_eq_left hg];rfl) (by
      have effect : e.prog.evalInst (.addSubShift .W64 .ADD (r 6) (r 9) (r 6) .LSL 3) s26 =
          (put s26 6 (get s26 9 + (get s26 6 <<< 3))).advancePC := by
        simp [Program.evalInst,execInstWithSvc,evalAddSub,State.writeReg,State.readReg,addWithCarry64_false_res] <;> rfl
      have shifted : addr (raw a i) <<< 3 = addr (raw a i*8) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (values a i).1,Nat.shiftLeft_eq];rfl
      rw [effect,idx,shifted,u.vals,← BitVec.ofNat_add,cellVal sel,valCell,Nat.mul_comm 8])
    (Event.mk.injEq .. |>.mpr ⟨H26.pc,H26.sp,rfl,rfl⟩) rfl rfl
  have rest := debit hg he ha count s27 H27 ⟨u.paid,u.cur,u.rem,u.vals,u.mask,u.builders,u.stride⟩ rfl ok cont
  obtain ⟨f,walk,post⟩ := rest
  exact ⟨f,step26 _ _ (walk),post⟩

private theorem payBuilder {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (hg : active a) (he : Entry m a) (ha : admitted e m a)
    {i n : Nat} (count : i+(n+1) = a.count)
    (s43 : State) (H43 : Ready e a 43 s43) (u : Paying m a i (n+1) s43)
    (idx : get s43 6 = addr (raw a i)) (ok : valid a i)
    (sel : isBuild a i) (cont : ∀ s, Ready e a (if n = 0 then 35 else 23) s →
      Paying m a (i+1) n s → Runs e m a s (payLog e a (i+1) n)) :
    Runs e m a s43 (quiet e 43 :: quiet e 44 :: quiet e 45 :: readLog e 27 (cell a i) :: readLog e 28 (cursor a i+64) :: quiet e 29 :: quiet e 30 :: writeLog e 31 (cell a i) :: quiet e 32 :: quiet e 33 :: quiet e 34 :: payLog e a (i+1) n) := by
  have hi : i < a.count := by omega
  have hb := he.bounds
  let s44 := (put s43 6 (addr (builder a i))).advancePC
  obtain ⟨step43,H44⟩ := logicalStep ha (s := s43) H43 6 (addr (builder a i))
    (by decide) (by unfold lengthOf;unfold active at hg;rw [ite_eq_left hg];decide) (regOp .SUB (r 6) (r 6) (r 10)) (by unfold instruction;unfold active at hg;rw [ite_eq_left hg];rfl) (by rw [subRegStep,idx,u.mask,clear sel.2])
    (Event.mk.injEq .. |>.mpr ⟨H43.pc,H43.sp,rfl,rfl⟩) rfl rfl
  let s45 := (put s44 6 (addr (cell a i))).advancePC
  obtain ⟨step44,H45⟩ := logicalStep ha (s := s44) H44 6 (addr (cell a i))
    (by decide) (by unfold lengthOf;unfold active at hg;rw [ite_eq_left hg];decide) (.dataProc3 .W64 .MADD (r 6) (r 6) (r 14) (r 11)) (by unfold instruction;unfold active at hg;rw [ite_eq_left hg];rfl) (by
      change (put s44 6 (get s44 11 + get s44 6 * get s44 14)).advancePC = _
      rw [show get s44 11 = addr (buildBase a) from u.builders,show get s44 6 = addr (builder a i) from rfl,
        show get s44 14 = addr 96 from u.stride,cellBuild sel,buildCell,Nat.mul_comm 96]
      simp only [addr,BitVec.ofNat_add,BitVec.ofNat_mul])
    (Event.mk.injEq .. |>.mpr ⟨H44.pc,H44.sp,rfl,rfl⟩) rfl rfl
  have step45 : Fragment e s45 (s45.setPC (s45.pc+(-72))) (quiet e 45) :=
    single ha.1 H45.mem.loaded H45.running H45.pc (by unfold lengthOf;unfold active at hg;rw [ite_eq_left hg];decide)
      (.b (-72)) (by unfold instruction;unfold active at hg;rw [ite_eq_left hg];rfl) rfl rfl (by
        rfl) (Event.mk.injEq .. |>.mpr ⟨H45.pc,H45.sp,rfl,rfl⟩)
  have rest : Runs e m a (s45.setPC (s45.pc+(-72))) (readLog e 27 (cell a i) :: readLog e 28 (cursor a i+64) :: quiet e 29 :: quiet e 30 :: writeLog e 31 (cell a i) :: quiet e 32 :: quiet e 33 :: quiet e 34 :: payLog e a (i+1) n) :=
    debit hg he ha count _ (H45.jump (-72) (by decide)) ⟨u.paid,u.cur,u.rem,u.vals,u.mask,u.builders,u.stride⟩ rfl ok cont
  obtain ⟨f,walk,post⟩ := rest
  exact ⟨f,step43 _ _ (step44 _ _ (step45 _ _ (walk))),post⟩

private theorem pay {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (hg : active a) (he : Entry m a) (ha : admitted e m a) (all : allValid a)
    (n i : Nat) (count : i+n = a.count)
    (s23 : State) (H23 : Ready e a (if n = 0 then 35 else 23) s23) (u : Paying m a i n s23) :
    Runs e m a s23 (payLog e a i n) := by
  induction n generalizing i s23 with
  | zero =>
    have eq : i = a.count := by omega
    subst i
    exact finish35 hg ha _ H23 (u.paid.toApplied.finish all)
  | succ n ih =>
    have hi : i < a.count := by omega
    have hu := he.cursorBounds hi
    have hb := he.bounds
    have H23 : Ready e a 23 s23 := H23
    have cont := ih (i+1) (by omega)
    rw [payLog]
    obtain ⟨step23,H24⟩ := readStep ha (s := s23) H23 6 1 32 (cursor a i+32)
      (by decide) (by unfold lengthOf;unfold active at hg;rw [ite_eq_left hg];decide) (by unfold instruction;unfold active at hg;rw [ite_eq_left hg];rfl) (by rw [u.cur,← BitVec.ofNat_add]) (fun j hj => (by right;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))
    have val23 : u64At s23.mem.read8 (cursor a i+32) = raw a i := by
      exact u.paid.rawEq he hi
    rw [val23] at step23 H24
    let s24 := (put s23 6 (addr (raw a i))).advancePC
    let s25 := (put s24 7 (addr (raw a i) &&& addr flag)).advancePC
    obtain ⟨step24,H25⟩ := logicalStep ha (s := s24) H24 7 (addr (raw a i) &&& addr flag)
      (by decide) (by unfold lengthOf;unfold active at hg;rw [ite_eq_left hg];decide) (.logicalShift .W64 .AND (r 7) (r 6) (r 10) .LSL 0) (by unfold instruction;unfold active at hg;rw [ite_eq_left hg];rfl) (by
        have effect : e.prog.evalInst (.logicalShift .W64 .AND (r 7) (r 6) (r 10) .LSL 0) s24 =
            (put s24 7 (get s24 6 &&& (get s24 10 <<< 0))).advancePC := by rfl
        rw [effect,show get s24 10 = addr flag from u.mask,BitVec.shiftLeft_zero];rfl)
      (Event.mk.injEq .. |>.mpr ⟨H24.pc,H24.sp,rfl,rfl⟩) rfl rfl
    have step25 : Fragment e s25 (if isBuild a i then s25.setPC (s25.pc+72) else s25.advancePC) (quiet e 25) :=
      single ha.1 H25.mem.loaded H25.running H25.pc (by unfold lengthOf;unfold active at hg;rw [ite_eq_left hg];decide)
        (.cbz .W64 true (r 7) 72) (by unfold instruction;unfold active at hg;rw [ite_eq_left hg];rfl) rfl rfl (by
          change (if !((addr (raw a i) &&& addr flag) == 0) then s25.setPC (s25.pc+72) else s25.advancePC) = _
          simp only [Bool.not_eq_true',beq_eq_false_iff_ne,isBuild,hg,true_and,markedIff]) (Event.mk.injEq .. |>.mpr ⟨H25.pc,H25.sp,rfl,rfl⟩)
    have rest : Runs e m a (if isBuild a i then s25.setPC (s25.pc+72) else s25.advancePC)
        ((if isBuild a i then [quiet e 43,quiet e 44,quiet e 45] else [quiet e 26]) ++
          (readLog e 27 (cell a i) :: readLog e 28 (cursor a i+64) :: quiet e 29 :: quiet e 30 :: writeLog e 31 (cell a i) :: quiet e 32 :: quiet e 33 :: quiet e 34 :: payLog e a (i+1) n)) := by
      split
      · next sel =>
        exact payBuilder hg he ha count _ (H25.jump 72 (by decide))
          ⟨u.paid,u.cur,u.rem,u.vals,u.mask,u.builders,u.stride⟩ rfl (all i hi) sel cont
      · next sel =>
        exact payVal hg he ha count _ H25.follow
          ⟨u.paid,u.cur,u.rem,u.vals,u.mask,u.builders,u.stride⟩ rfl (all i hi) sel cont
    obtain ⟨f,walk,post⟩ := rest
    exact ⟨f,step23 _ _ (step24 _ _ (step25 _ _ (walk))),post⟩

private theorem checkVal {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (hg : active a) (he : Entry m a) (ha : admitted e m a)
    {i n : Nat} (count : i+(n+1) = a.count)
    (s17 : State) (H17 : Ready e a 17 s17) (u : Checking m a i (n+1) s17)
    (idx : get s17 6 = addr (raw a i))
    (sel : ¬isBuild a i) (cont : valid a i → ∀ s, Ready e a 19 s →
      Checking m a i (n+1) s → Runs e m a s (quiet e 19 :: quiet e 20 :: quiet e 21 :: checkLog e a (i+1) n)) :
    Runs e m a s17 (quiet e 17 :: quiet e 18 :: (if valid a i then quiet e 19 :: quiet e 20 :: quiet e 21 :: checkLog e a (i+1) n else badLog e)) := by
  have hi : i < a.count := by omega
  have hb := he.bounds
  have hr := values a i
  have len : get s17 8 = addr a.vals := u.len
  have lo : raw a i < 2^64 := by omega
  have up : a.vals < 2^64 := by omega
  have validEq : valid a i ↔ raw a i < a.vals := by unfold valid;rw [ite_eq_right sel]
  let flags := (AddWithCarry64 (addr (raw a i)) (~~~(addr a.vals)) true).2
  let s18 := (s17.setPState flags).advancePC
  have step17 : Fragment e s17 (s18) (quiet e 17) :=
    single ha.1 H17.mem.loaded H17.running H17.pc (by unfold lengthOf;unfold active at hg;rw [ite_eq_left hg];decide)
      (regOp .SUBS .xzr (r 6) (r 8)) (by unfold instruction;unfold active at hg;rw [ite_eq_left hg];rfl) rfl rfl (by
        rw [cmpStep,len,idx] <;> rfl) (Event.mk.injEq .. |>.mpr ⟨H17.pc,H17.sp,rfl,rfl⟩)
  have H18 : Ready e a 18 s18 := H17.flags flags
  have step18 : Fragment e s18 (if valid a i then s18.advancePC else s18.setPC (s18.pc+76)) (quiet e 18) :=
    single ha.1 H18.mem.loaded H18.running H18.pc (by unfold lengthOf;unfold active at hg;rw [ite_eq_left hg];decide)
      (.bCond .CS 76) (by unfold instruction;unfold active at hg;rw [ite_eq_left hg];rfl) rfl rfl (by
        change (if ConditionHolds .CS flags then s18.setPC (s18.pc+76) else s18.advancePC) = _
        unfold flags
        simp only [ConditionHolds,subC,decide_eq_true_eq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt lo,Nat.mod_eq_of_lt up,validEq,← Nat.not_lt,ite_not]) (Event.mk.injEq .. |>.mpr ⟨H18.pc,H18.sp,rfl,rfl⟩)
  have rest : Runs e m a (if valid a i then s18.advancePC else s18.setPC (s18.pc+76)) (if valid a i then quiet e 19 :: quiet e 20 :: quiet e 21 :: checkLog e a (i+1) n else badLog e) := by
    by_cases ok : valid a i
    · simp only [ite_eq_left ok]
      exact cont ok _ H18.follow ⟨u.mem,u.src,u.rem,u.cur,u.len,u.vals,u.mask,u.builders,u.size,u.stride⟩
    · simp only [ite_eq_right ok]
      apply finish37 hg ha _ (H18.jump 76 (by decide))
      have mem : (s18.setPC (s18.pc+76)).mem.read8 = m := u.mem
      rw [mem];exact postError (fun h => ok (h i hi))
  obtain ⟨f,walk,post⟩ := rest
  exact ⟨f,step17 _ _ (step18 _ _ (walk)),post⟩

private theorem checkBuilder {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (hg : active a) (he : Entry m a) (ha : admitted e m a)
    {i n : Nat} (count : i+(n+1) = a.count)
    (s39 : State) (H39 : Ready e a 39 s39) (u : Checking m a i (n+1) s39)
    (idx : get s39 6 = addr (raw a i))
    (sel : isBuild a i) (cont : valid a i → ∀ s, Ready e a 19 s →
      Checking m a i (n+1) s → Runs e m a s (quiet e 19 :: quiet e 20 :: quiet e 21 :: checkLog e a (i+1) n)) :
    Runs e m a s39 (quiet e 39 :: quiet e 40 :: quiet e 41 :: (if valid a i then (if valid a i then quiet e 19 :: quiet e 20 :: quiet e 21 :: checkLog e a (i+1) n else badLog e) else quiet e 42 :: badLog e)) := by
  have hi : i < a.count := by omega
  have hb := he.bounds
  let s40 := (put s39 6 (addr (builder a i))).advancePC
  obtain ⟨step39,H40⟩ := logicalStep ha (s := s39) H39 6 (addr (builder a i))
    (by decide) (by unfold lengthOf;unfold active at hg;rw [ite_eq_left hg];decide) (regOp .SUB (r 6) (r 6) (r 10)) (by unfold instruction;unfold active at hg;rw [ite_eq_left hg];rfl) (by rw [subRegStep,idx,u.mask,clear sel.2])
    (Event.mk.injEq .. |>.mpr ⟨H39.pc,H39.sp,rfl,rfl⟩) rfl rfl
  have hd := he.bBounds hg
  have hr := values a i
  have len : get s40 12 = addr a.size := u.size
  have lo : builder a i < 2^64 := by omega
  have up : a.size < 2^64 := by omega
  have validEq : valid a i ↔ builder a i < a.size := by unfold valid;rw [ite_eq_left sel]
  let flags := (AddWithCarry64 (addr (builder a i)) (~~~(addr a.size)) true).2
  let s41 := (s40.setPState flags).advancePC
  have step40 : Fragment e s40 (s41) (quiet e 40) :=
    single ha.1 H40.mem.loaded H40.running H40.pc (by unfold lengthOf;unfold active at hg;rw [ite_eq_left hg];decide)
      (regOp .SUBS .xzr (r 6) (r 12)) (by unfold instruction;unfold active at hg;rw [ite_eq_left hg];rfl) rfl rfl (by
        rw [cmpStep,len] <;> rfl) (Event.mk.injEq .. |>.mpr ⟨H40.pc,H40.sp,rfl,rfl⟩)
  have H41 : Ready e a 41 s41 := H40.flags flags
  have step41 : Fragment e s41 (if valid a i then s41.setPC (s41.pc+(-88)) else s41.advancePC) (quiet e 41) :=
    single ha.1 H41.mem.loaded H41.running H41.pc (by unfold lengthOf;unfold active at hg;rw [ite_eq_left hg];decide)
      (.bCond .CC (-88)) (by unfold instruction;unfold active at hg;rw [ite_eq_left hg];rfl) rfl rfl (by
        change (if ConditionHolds .CC flags then s41.setPC (s41.pc+(-88)) else s41.advancePC) = _
        unfold flags
        simp only [condCC,BitVec.lt_def,decide_eq_true_eq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt lo,Nat.mod_eq_of_lt up,validEq]) (Event.mk.injEq .. |>.mpr ⟨H41.pc,H41.sp,rfl,rfl⟩)
  have rest : Runs e m a (if valid a i then s41.setPC (s41.pc+(-88)) else s41.advancePC) (if valid a i then (if valid a i then quiet e 19 :: quiet e 20 :: quiet e 21 :: checkLog e a (i+1) n else badLog e) else quiet e 42 :: badLog e) := by
    by_cases ok : valid a i
    · simp only [ite_eq_left ok]
      exact cont ok _ (H41.jump (-88) (by decide)) ⟨u.mem,u.src,u.rem,u.cur,u.len,u.vals,u.mask,u.builders,u.size,u.stride⟩
    · simp only [ite_eq_right ok]
      let s42 := s41.advancePC
      have H42 : Ready e a 42 s42 := H41.follow
      have step42 : Fragment e s42 (s42.setPC (s42.pc+(-20))) (quiet e 42) :=
        single ha.1 H42.mem.loaded H42.running H42.pc (by unfold lengthOf;unfold active at hg;rw [ite_eq_left hg];decide)
          (.b (-20)) (by unfold instruction;unfold active at hg;rw [ite_eq_left hg];rfl) rfl rfl (by
            rfl) (Event.mk.injEq .. |>.mpr ⟨H42.pc,H42.sp,rfl,rfl⟩)
      have mem : (s42.setPC (s42.pc+(-20))).mem.read8 = m := u.mem
      have rest := finish37 hg ha _ (H42.jump (-20) (by decide)) (by rw [mem];exact postError (fun h => ok (h i hi)))
      obtain ⟨f,walk,post⟩ := rest
      exact ⟨f,step42 _ _ (walk),post⟩
  obtain ⟨f,walk,post⟩ := rest
  exact ⟨f,step39 _ _ (step40 _ _ (step41 _ _ (walk))),post⟩

private theorem scan {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (hg : active a) (he : Entry m a) (ha : admitted e m a) (pos : a.count ≠ 0)
    (n i : Nat) (count : i+n = a.count)
    (s : State) (h : Ready e a (if n = 0 then 22 else 14) s) (u : Checking m a i n s)
    (checked : validThrough a i) : Runs e m a s (checkLog e a i n) := by
  have hb := he.bounds
  induction n generalizing i s with
  | zero =>
    have eq : i = a.count := by omega
    subst i
    let s22 := s
    have H22 : Ready e a 22 s22 := h
    obtain ⟨step22,H23⟩ := readStep ha (s := s22) H22 2 1 16 (a.list+16)
      (by decide) (by unfold lengthOf;unfold active at hg;rw [ite_eq_left hg];decide) (by unfold instruction;unfold active at hg;rw [ite_eq_left hg];rfl) (by rw [u.src,← BitVec.ofNat_add]) (fun j hj => (by right;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))
    have val22 : u64At s22.mem.read8 (a.list+16) = a.count := by
      change u64At s.mem.read8 _ = _;rw [u.mem,he.countEq]
    rw [val22] at step22 H23
    let s23 := (put s22 2 (addr (a.count))).advancePC
    have rest := pay hg he ha checked a.count 0 (by omega) s23
      (by rw [ite_eq_right pos];exact H23) ⟨by change Paid m a 0 s.mem.read8;rw [u.mem];exact beginPay m a,
        u.src,rfl,u.vals,u.mask,u.builders,u.stride⟩
    obtain ⟨f,walk,post⟩ := rest
    exact ⟨f,step22 _ _ (walk),post⟩
  | succ n ih =>
    have hi : i < a.count := by omega
    have hu := he.cursorBounds hi
    let s14 := s
    have H14 : Ready e a 14 s14 := h
    have cont (ok : valid a i) (w : State) (hw : Ready e a 19 w) (l : Checking m a i (n+1) w) :
        Runs e m a w (quiet e 19 :: quiet e 20 :: quiet e 21 :: checkLog e a (i+1) n) :=
      advance hg he ha count w hw l (fun z hz q => ih (i+1) (by omega) z hz q (checkedNext checked ok))
    rw [checkLog]
    obtain ⟨step14,H15⟩ := readStep ha (s := s14) H14 6 3 32 (cursor a i+32)
      (by decide) (by unfold lengthOf;unfold active at hg;rw [ite_eq_left hg];decide) (by unfold instruction;unfold active at hg;rw [ite_eq_left hg];rfl) (by rw [u.cur,← BitVec.ofNat_add]) (fun j hj => (by right;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))
    have val14 : u64At s14.mem.read8 (cursor a i+32) = raw a i := by
      change u64At s.mem.read8 _ = _;rw [u.mem,he.rawEq hi]
    rw [val14] at step14 H15
    let s15 := (put s14 6 (addr (raw a i))).advancePC
    let s16 := (put s15 7 (addr (raw a i) &&& addr flag)).advancePC
    obtain ⟨step15,H16⟩ := logicalStep ha (s := s15) H15 7 (addr (raw a i) &&& addr flag)
      (by decide) (by unfold lengthOf;unfold active at hg;rw [ite_eq_left hg];decide) (.logicalShift .W64 .AND (r 7) (r 6) (r 10) .LSL 0) (by unfold instruction;unfold active at hg;rw [ite_eq_left hg];rfl) (by
        have effect : e.prog.evalInst (.logicalShift .W64 .AND (r 7) (r 6) (r 10) .LSL 0) s15 =
            (put s15 7 (get s15 6 &&& (get s15 10 <<< 0))).advancePC := by rfl
        rw [effect,show get s15 10 = addr flag from u.mask,BitVec.shiftLeft_zero];rfl)
      (Event.mk.injEq .. |>.mpr ⟨H15.pc,H15.sp,rfl,rfl⟩) rfl rfl
    have step16 : Fragment e s16 (if isBuild a i then s16.setPC (s16.pc+92) else s16.advancePC) (quiet e 16) :=
      single ha.1 H16.mem.loaded H16.running H16.pc (by unfold lengthOf;unfold active at hg;rw [ite_eq_left hg];decide)
        (.cbz .W64 true (r 7) 92) (by unfold instruction;unfold active at hg;rw [ite_eq_left hg];rfl) rfl rfl (by
          change (if !((addr (raw a i) &&& addr flag) == 0) then s16.setPC (s16.pc+92) else s16.advancePC) = _
          simp only [Bool.not_eq_true',beq_eq_false_iff_ne,isBuild,hg,true_and,markedIff]) (Event.mk.injEq .. |>.mpr ⟨H16.pc,H16.sp,rfl,rfl⟩)
    let next := if valid a i then quiet e 19 :: quiet e 20 :: quiet e 21 :: checkLog e a (i+1) n else badLog e
    have rest : Runs e m a (if isBuild a i then s16.setPC (s16.pc+92) else s16.advancePC)
        (if isBuild a i then quiet e 39 :: quiet e 40 :: quiet e 41 :: (if valid a i then next else quiet e 42 :: badLog e) else quiet e 17 :: quiet e 18 :: next) := by
      split
      · next sel =>
        exact checkBuilder hg he ha count _ (H16.jump 92 (by decide))
          ⟨u.mem,u.src,u.rem,u.cur,u.len,u.vals,u.mask,u.builders,u.size,u.stride⟩ rfl sel cont
      · next sel =>
        exact checkVal hg he ha count _ H16.follow
          ⟨u.mem,u.src,u.rem,u.cur,u.len,u.vals,u.mask,u.builders,u.size,u.stride⟩ rfl sel cont
    obtain ⟨f,walk,post⟩ := rest
    exact ⟨f,step14 _ _ (step15 _ _ (step16 _ _ (walk))),post⟩
private theorem prepare {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (hg : active a) (he : Entry m a) (ha : admitted e m a)
    (s2 : State) (H2 : Ready e a 2 s2) (mem : s2.mem.read8 = m) (x0 : get s2 0 = addr a.state)
    (x1 : get s2 1 = addr a.list) (x2 : get s2 2 = addr a.count) (pos : a.count ≠ 0) :
    Runs e m a s2 (quiet e 2 :: readLog e 3 (balHead a+8) :: readLog e 4 (balHead a) :: quiet e 5 :: quiet e 6 :: readLog e 7 (buildHead a+8) :: readLog e 8 (buildHead a) :: quiet e 9 :: quiet e 10 :: quiet e 11 :: quiet e 12 :: quiet e 13 :: checkLog e a 0 a.count) := by
  have hb := he.bounds
  have hd := he.bBounds hg
  let s3 := (put s2 5 (addr (a.state+balRef (shape a)/4096*4096))).advancePC
  obtain ⟨step2,H3⟩ := logicalStep ha (s := s2) H2 5 (addr (a.state+balRef (shape a)/4096*4096))
    (by decide) (by unfold lengthOf;unfold active at hg;rw [ite_eq_left hg];decide) (high 5 (balRef (shape a))) (by unfold instruction;unfold active at hg;rw [ite_eq_left hg];rfl) (by
      have eq : ∀ p, e.prog.evalInst (high 5 (balRef p)) s2 =
          (put s2 5 (get s2 0 + addr (balRef p/4096*4096))).advancePC := by
        intro p; cases p <;> simp [Program.evalInst,execInstWithSvc,evalAddSub,State.writeReg,
          State.readReg,addWithCarry64_false_res] <;> rfl
      have state : get s2 0 = addr a.state := x0
      rw [eq,state,← BitVec.ofNat_add])
    (Event.mk.injEq .. |>.mpr ⟨H2.pc,H2.sp,rfl,rfl⟩) rfl rfl
  obtain ⟨step3,H4⟩ := readStep ha (s := s3) H3 8 5 320 (balHead a+8)
    (by decide) (by unfold lengthOf;unfold active at hg;rw [ite_eq_left hg];decide) (by unfold instruction;unfold active at hg;rw [ite_eq_left hg];rfl) (by
      have ptr : get s3 5 = addr (a.state+balRef (shape a)/4096*4096) := rfl
      rw [ptr,← BitVec.ofNat_add]
      unfold balHead;cases (shape a) <;> simp [Nat.add_assoc,balRef]) (fun j hj => (by left;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))
  have val3 : u64At s3.mem.read8 (balHead a+8) = a.vals := by
    change u64At s2.mem.read8 _ = _;rw [mem];exact he.valsEq
  rw [val3] at step3 H4
  let s4 := (put s3 8 (addr (a.vals))).advancePC
  obtain ⟨step4,H5⟩ := readStep ha (s := s4) H4 9 5 312 (balHead a)
    (by decide) (by unfold lengthOf;unfold active at hg;rw [ite_eq_left hg];decide) (by unfold instruction;unfold active at hg;rw [ite_eq_left hg];rfl) (by
      have ptr : get s4 5 = addr (a.state+balRef (shape a)/4096*4096) := rfl
      rw [ptr,← BitVec.ofNat_add]
      unfold balHead;cases (shape a) <;> simp [Nat.add_assoc,balRef]) (fun j hj => (by left;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))
  have val4 : u64At s4.mem.read8 (balHead a) = a.bals := by
    change u64At s2.mem.read8 _ = _;rw [mem];exact he.balEq
  rw [val4] at step4 H5
  let s5 := (put s4 9 (addr (a.bals))).advancePC
  let s6 := (put s5 9 (addr (a.state+a.bals))).advancePC
  obtain ⟨step5,H6⟩ := logicalStep ha (s := s5) H5 9 (addr (a.state+a.bals))
    (by decide) (by unfold lengthOf;unfold active at hg;rw [ite_eq_left hg];decide) (regOp .ADD (r 9) (r 0) (r 9)) (by unfold instruction;unfold active at hg;rw [ite_eq_left hg];rfl) (by
      rw [addRegStep,show get s5 0 = addr a.state from x0,show get s5 9 = addr a.bals from rfl,← BitVec.ofNat_add])
    (Event.mk.injEq .. |>.mpr ⟨H5.pc,H5.sp,rfl,rfl⟩) rfl rfl
  let s7 := (put s6 5 (addr (a.state+buildRef (shape a)/4096*4096))).advancePC
  obtain ⟨step6,H7⟩ := logicalStep ha (s := s6) H6 5 (addr (a.state+buildRef (shape a)/4096*4096))
    (by decide) (by unfold lengthOf;unfold active at hg;rw [ite_eq_left hg];decide) (high 5 (buildRef (shape a))) (by unfold instruction;unfold active at hg;rw [ite_eq_left hg];rfl) (by
      have eq : ∀ p, e.prog.evalInst (high 5 (buildRef p)) s6 =
          (put s6 5 (get s6 0 + addr (buildRef p/4096*4096))).advancePC := by
        intro p; cases p <;> simp [Program.evalInst,execInstWithSvc,evalAddSub,State.writeReg,
          State.readReg,addWithCarry64_false_res] <;> rfl
      have state : get s6 0 = addr a.state := x0
      rw [eq,state,← BitVec.ofNat_add])
    (Event.mk.injEq .. |>.mpr ⟨H6.pc,H6.sp,rfl,rfl⟩) rfl rfl
  obtain ⟨step7,H8⟩ := readStep ha (s := s7) H7 12 5 (buildRef (shape a)%4096+8) (buildHead a+8)
    (by decide) (by unfold lengthOf;unfold active at hg;rw [ite_eq_left hg];decide) (by unfold instruction;unfold active at hg;rw [ite_eq_left hg];rfl) (by
      have ptr : get s7 5 = addr (a.state+buildRef (shape a)/4096*4096) := rfl
      rw [ptr,← BitVec.ofNat_add]
      unfold buildHead;cases (shape a) <;> simp [Nat.add_assoc,buildRef]) (fun j hj => (by left;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))
  have val7 : u64At s7.mem.read8 (buildHead a+8) = a.size := by
    change u64At s2.mem.read8 _ = _;rw [mem];exact he.lenEq hg
  rw [val7] at step7 H8
  let s8 := (put s7 12 (addr (a.size))).advancePC
  obtain ⟨step8,H9⟩ := readStep ha (s := s8) H8 11 5 (buildRef (shape a)%4096) (buildHead a)
    (by decide) (by unfold lengthOf;unfold active at hg;rw [ite_eq_left hg];decide) (by unfold instruction;unfold active at hg;rw [ite_eq_left hg];rfl) (by
      have ptr : get s8 5 = addr (a.state+buildRef (shape a)/4096*4096) := rfl
      rw [ptr,← BitVec.ofNat_add]
      unfold buildHead;cases (shape a) <;> simp [Nat.add_assoc,buildRef]) (fun j hj => (by left;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))
  have val8 : u64At s8.mem.read8 (buildHead a) = a.builders := by
    change u64At s2.mem.read8 _ = _;rw [mem];exact he.buildEq hg
  rw [val8] at step8 H9
  let s9 := (put s8 11 (addr (a.builders))).advancePC
  let s10 := (put s9 11 (addr (a.state+a.builders))).advancePC
  obtain ⟨step9,H10⟩ := logicalStep ha (s := s9) H9 11 (addr (a.state+a.builders))
    (by decide) (by unfold lengthOf;unfold active at hg;rw [ite_eq_left hg];decide) (regOp .ADD (r 11) (r 0) (r 11)) (by unfold instruction;unfold active at hg;rw [ite_eq_left hg];rfl) (by
      rw [addRegStep,show get s9 0 = addr a.state from x0,show get s9 11 = addr a.builders from rfl,← BitVec.ofNat_add])
    (Event.mk.injEq .. |>.mpr ⟨H9.pc,H9.sp,rfl,rfl⟩) rfl rfl
  let s11 := (put s10 11 (addr (buildBase a))).advancePC
  obtain ⟨step10,H11⟩ := logicalStep ha (s := s10) H10 11 (addr (buildBase a))
    (by decide) (by unfold lengthOf;unfold active at hg;rw [ite_eq_left hg];decide) (immOp .ADD 11 11 72) (by unfold instruction;unfold active at hg;rw [ite_eq_left hg];rfl) (by
      change (put s10 11 (AddWithCarry64 (get s10 11) 72 false).1).advancePC = _
      rw [addWithCarry64_false_res,show get s10 11 = addr (a.state+a.builders) from rfl,buildBase]
      simp only [addr,BitVec.ofNat_add];rfl)
    (Event.mk.injEq .. |>.mpr ⟨H10.pc,H10.sp,rfl,rfl⟩) rfl rfl
  let s12 := (put s11 10 (addr flag)).advancePC
  obtain ⟨step11,H12⟩ := logicalStep ha (s := s11) H11 10 (addr flag)
    (by decide) (by unfold lengthOf;unfold active at hg;rw [ite_eq_left hg];decide) (.moveWide .W64 .MOVZ (r 10) 256 32) (by unfold instruction;unfold active at hg;rw [ite_eq_left hg];rfl) (by rfl)
    (Event.mk.injEq .. |>.mpr ⟨H11.pc,H11.sp,rfl,rfl⟩) rfl rfl
  let s13 := (put s12 14 (addr 96)).advancePC
  obtain ⟨step12,H13⟩ := logicalStep ha (s := s12) H12 14 (addr 96)
    (by decide) (by unfold lengthOf;unfold active at hg;rw [ite_eq_left hg];decide) (movZ 14 96) (by unfold instruction;unfold active at hg;rw [ite_eq_left hg];rfl) (by rw [movZStep];rfl)
    (Event.mk.injEq .. |>.mpr ⟨H12.pc,H12.sp,rfl,rfl⟩) rfl rfl
  let s14 := (put s13 3 (addr a.list)).advancePC
  obtain ⟨step13,H14⟩ := logicalStep ha (s := s13) H13 3 (addr a.list)
    (by decide) (by unfold lengthOf;unfold active at hg;rw [ite_eq_left hg];decide) (.logicalShift .W64 .ORR (r 3) .xzr (r 1) .LSL 0) (by unfold instruction;unfold active at hg;rw [ite_eq_left hg];rfl) (by
      have eq : e.prog.evalInst (.logicalShift .W64 .ORR (r 3) .xzr (r 1) .LSL 0) s13 =
          (put s13 3 (get s13 1)).advancePC := by
        change (put s13 3 ((0 : BitVec 64) ||| (get s13 1 <<< 0))).advancePC = _
        simp
      rw [eq,show get s13 1 = addr a.list from x1])
    (Event.mk.injEq .. |>.mpr ⟨H13.pc,H13.sp,rfl,rfl⟩) rfl rfl
  have rest := scan hg he ha pos a.count 0 (by omega) s14 (by rw [ite_eq_right pos];exact H14)
    ⟨mem,x1,x2,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ (by intro i hi;omega)
  obtain ⟨f,walk,post⟩ := rest
  exact ⟨f,step2 _ _ (step3 _ _ (step4 _ _ (step5 _ _ (step6 _ _ (step7 _ _ (step8 _ _ (step9 _ _ (step10 _ _ (step11 _ _ (step12 _ _ (step13 _ _ (walk)))))))))))),post⟩
theorem run (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hg : active a) (he : Entry m a) (ha : admitted e m a) :
    Runs e m a e.state (trace e a) := by
  let s0 := e.state
  have H0 : Ready e a 0 s0 :=
    ⟨by simpa [s0,pcAt,ha.1.offset] using ha.2.pc,ha.2.running,
      ⟨ha.2.loaded,fun _ => rfl,fun _ h => h⟩,rfl,rfl,fun _ _ _ => rfl⟩
  have mem : s0.mem.read8 = m := funext ha.2.memory
  have x0 : get s0 0 = addr a.state := ha.2.argRegs 0 (by simp [argsList])
  have x1 : get s0 1 = addr a.list := ha.2.argRegs 1 (by simp [argsList])
  have hb := he.bounds
  obtain ⟨step0,H1⟩ := readStep ha (s := s0) H0 2 1 16 (a.list+16)
    (by decide) (by unfold lengthOf;unfold active at hg;rw [ite_eq_left hg];decide) (by unfold instruction;unfold active at hg;rw [ite_eq_left hg];rfl) (by rw [x1,← BitVec.ofNat_add]) (fun j hj => (by right;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))
  have val0 : u64At s0.mem.read8 (a.list+16) = a.count := by
    rw [mem,he.countEq]
  rw [val0] at step0 H1
  let s1 := (put s0 2 (addr (a.count))).advancePC
  have step1 : Fragment e s1 (if a.count = 0 then s1.setPC (s1.pc+136) else s1.advancePC) (quiet e 1) :=
    single ha.1 H1.mem.loaded H1.running H1.pc (by unfold lengthOf;unfold active at hg;rw [ite_eq_left hg];decide)
      (.cbz .W64 false (r 2) 136) (by unfold instruction;unfold active at hg;rw [ite_eq_left hg];rfl) rfl rfl (by
        change (if addr a.count == 0 then s1.setPC (s1.pc+136) else s1.advancePC) = _
        have zero : addr a.count = 0 ↔ a.count = 0 := natEq a.count 0 (by omega) (by decide)
        simp only [beq_iff_eq,zero]) (Event.mk.injEq .. |>.mpr ⟨H1.pc,H1.sp,rfl,rfl⟩)
  have rest : Runs e m a (if a.count = 0 then s1.setPC (s1.pc+136) else s1.advancePC) (if a.count = 0 then payLog e a 0 0 else quiet e 2 :: readLog e 3 (balHead a+8) :: readLog e 4 (balHead a) :: quiet e 5 :: quiet e 6 :: readLog e 7 (buildHead a+8) :: readLog e 8 (buildHead a) :: quiet e 9 :: quiet e 10 :: quiet e 11 :: quiet e 12 :: quiet e 13 :: checkLog e a 0 a.count) := by
    split
    · next hz =>
      apply finish35 hg ha _ (H1.jump 136 (by decide))
      change Post m a 0 s0.mem.read8
      rw [mem]
      exact Applied.finish (by rw [hz];exact start m a) (by unfold allValid;rw [hz];intro i hi;omega)
    · next pos => exact prepare hg he ha _ H1.follow mem x0 x1 rfl pos
  obtain ⟨f,walk,post⟩ := rest
  exact ⟨f,step0 _ _ (step1 _ _ (walk)),post⟩
theorem safe (e : Env) (m : Lantern.Reference.Memory) (a : Args) (hg : active a) (he : Entry m a) :
    Safe e a (trace e a) (stepBound m a) := by
  have nil : Safe e a [] 0 := ⟨by simp,rfl,by simp,by simp⟩
  have hb := he.bounds
  have hd := he.bBounds hg
  have done : Safe e a (payLog e a 0 0) 2 := ((nil.skip 36).skip 35)
  have paySafe (all : allValid a) (n i : Nat) (ct : i+n = a.count) :
      Safe e a (payLog e a i n) (2+16*n) := by
    induction n generalizing i with
    | zero => exact ((nil.skip 36).skip 35)
    | succ n ih =>
      have hi : i < a.count := by omega
      have hu := he.cursorBounds hi
      have ok := all i hi
      have hc := he.cellBounds ok
      have rest := ih (i+1) (by omega)
      have debitSafe := ((((((((rest.skip 34).skip 33).skip 32).io 31 true (cell a i) 8 (fun j hj => ⟨i,hi,ok,addr_within_sub (show Fits (cell a i) 8 by unfold Fits;omega) (by decide : 0+8 ≤ 8) hj⟩)).skip 30).skip 29).io 28 false (cursor a i+64) 8 (fun j hj => (by right;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).io 27 false (cell a i) 8 (fun j hj => (by left;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega)))
      rw [payLog]
      split
      · exact ((((((debitSafe.skip 45).skip 44).skip 43).skip 25).skip 24).io 23 false (cursor a i+32) 8 (fun j hj => (by right;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).raise (by omega)
      · exact ((((debitSafe.skip 26).skip 25).skip 24).io 23 false (cursor a i+32) 8 (fun j hj => (by right;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).raise (by omega)
  have bad : Safe e a (badLog e) 2 := ((nil.skip 38).skip 37)
  have scanSafe (n i : Nat) (ct : i+n = a.count) (checked : validThrough a i) :
      Safe e a (checkLog e a i n) (3+16*a.count+12*n) := by
    induction n generalizing i with
    | zero =>
      have eq : i = a.count := by omega
      subst i
      have paid := paySafe checked a.count 0 (by omega)
      exact (paid.io 22 false (a.list+16) 8 (fun j hj => (by right;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).raise (by omega)
    | succ n ih =>
      have hi : i < a.count := by omega
      have hu := he.cursorBounds hi
      rw [checkLog]
      by_cases ok : valid a i
      · have rest := ih (i+1) (by omega) (checkedNext checked ok)
        simp only [ite_eq_left ok]
        split
        · exact (((((((((rest.skip 21).skip 20).skip 19).skip 41).skip 40).skip 39).skip 16).skip 15).io 14 false (cursor a i+32) 8 (fun j hj => (by right;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).raise (by omega)
        · exact ((((((((rest.skip 21).skip 20).skip 19).skip 18).skip 17).skip 16).skip 15).io 14 false (cursor a i+32) 8 (fun j hj => (by right;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).raise (by omega)
      · simp only [ite_eq_right ok]
        split
        · exact (((((((bad.skip 42).skip 41).skip 40).skip 39).skip 16).skip 15).io 14 false (cursor a i+32) 8 (fun j hj => (by right;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).raise (by omega)
        · exact (((((bad.skip 18).skip 17).skip 16).skip 15).io 14 false (cursor a i+32) 8 (fun j hj => (by right;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).raise (by omega)
  unfold trace stepBound
  split
  · exact ((done.skip 1).io 0 false (a.list+16) 8 (fun j hj => (by right;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).raise (by omega)
  · have path := scanSafe a.count 0 (by omega) (by intro i hi;omega)
    exact ((((((((((((((path.skip 13).skip 12).skip 11).skip 10).skip 9).io 8 false (buildHead a) 8 (fun j hj => (by left;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).io 7 false (buildHead a+8) 8 (fun j hj => (by left;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).skip 6).skip 5).io 4 false (balHead a) 8 (fun j hj => (by left;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).io 3 false (balHead a+8) 8 (fun j hj => (by left;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).skip 2).skip 1).io 0 false (a.list+16) 8 (fun j hj => (by right;rw [← BitVec.ofNat_add];unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).raise (by omega)

theorem same {e₁ e₂ : Env} (hp : SamePublic e₁ e₂) (a : Args) : trace e₁ a = trace e₂ a := by
  have p (n i : Nat) : payLog e₁ a i n = payLog e₂ a i n := by
    induction n generalizing i with
    | zero => simp only [payLog,quiet,pcAt,hp.1,hp.2.2.2.2.2.1]
    | succ n ih => rw [payLog,payLog,ih];simp only [quiet,readLog,writeLog,pcAt,hp.1,hp.2.2.2.2.2.1]
  have c (n i : Nat) : checkLog e₁ a i n = checkLog e₂ a i n := by
    induction n generalizing i with
    | zero => simp only [checkLog,p,readLog,pcAt,hp.1,hp.2.2.2.2.2.1]
    | succ n ih => rw [checkLog,checkLog,ih];simp only [badLog,quiet,readLog,pcAt,hp.1,hp.2.2.2.2.2.1]
  simp only [trace,p,c,quiet,readLog,pcAt,hp.1,hp.2.2.2.2.2.1]
end Gloas
def footprint (e : Env) (_m : Lantern.Reference.Memory) (a : Args) :=
  if active a then Gloas.trace e a else Legacy.trace e a

theorem execution (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : Entry m a) (ha : admitted e m a) : Runs e m a e.state (footprint e m a) := by
  unfold footprint;split
  · next hg => exact Gloas.run e m a hg he ha
  · next hg => exact Legacy.run e m a hg he ha

theorem safety (e : Env) (m : Lantern.Reference.Memory) (a : Args) (he : Entry m a) :
    Safe e a (footprint e m a) (stepBound m a) := by
  unfold footprint;split
  · next hg => exact Gloas.safe e m a hg he
  · next hg => exact Legacy.safe e m a hg he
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
    rollback ⟨out,frame⟩, fun _ => rfl, ?_, ?_, hs.steps, rfl⟩, retOk.1⟩
  · intro c hc
    change c ∈ calls e trace at hc
    rw [hs.silent] at hc
    exact (List.not_mem_nil hc).elim
  · exact Nat.le_of_eq (stackUse_eq_zero_of_sp e _ hs.sp)

private theorem sameLog {e₁ e₂ : Env} {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    (_he : Entry m₁ a) (hp : SamePublic e₁ e₂)
    (_hm : ∀ p, contract.readable m₁ a p → ¬contract.secret m₁ a p → m₁ p = m₂ p) :
    footprint e₁ m₁ a = footprint e₂ m₂ a := by
  unfold footprint;split
  · exact Gloas.same hp a
  · exact Legacy.same hp a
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

abbrev ControlTrace := Lantern.Reference.ApplyWithdrawals.ControlTrace machine controlExecution

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hp hm ex₁ ex₂
  obtain ⟨_, hw₁, _⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨_, hw₂, _⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨t₁, hx₁, rfl⟩ := ex₁
  obtain ⟨t₂, hx₂, rfl⟩ := ex₂
  rw [(DWalk.unique hx₁ hw₁).2, (DWalk.unique hx₂ hw₂).2]
  exact congrArg (List.map Event.pc) (sameLog he₁ hp hm)
private def sampleArgs : Args := ⟨.minimal,.capella,0x2000000,0x2010000,0x8000,24,0x4000,0,0,0,#[]⟩
private def sampleBase : Lantern.Reference.Address := 0x37b040
private def sampleProg : Program := .ofWords sampleBase (words .minimalE).toList
private def sampleData (p : Lantern.Reference.Address) : BitVec 8 :=
  if p = 0x2000001 then 128 else
  if p = 0x2001139 then 64 else
  if p = 0x2010000 then 24 else
  if p = 0x2010008 then 24 else
  0
private def sampleMem : Arm64.Memory := {
  cells := fun p => if sampleBase.toNat ≤ p.toNat ∧ p.toNat < sampleBase.toNat + 112 then
    some (some Perm.rx, (sampleProg).code[(p - sampleBase).toNat]!)
    else some (some Perm.rw, sampleData p)
}
private def sampleEnv : Env := {
  state := {
    pc := sampleBase
    sp := 0x3000000
    regs := (RegFile.empty.write 0 (addr sampleArgs.state)).write 1 (addr sampleArgs.list)
    mem := (sampleMem)
    status := .Running
  }
  prog := (sampleProg)
  base := sampleBase
  textBytes := 112
  calleeName := fun _ => ""
  mkEvent := event
  stackBytes := 0
  entryOffset := 0
}

private theorem sampleLoaded : (sampleProg).CodeLoaded (sampleMem) := by
  unfold Program.CodeLoaded
  refine ⟨by decide, by decide, ?_⟩
  intro i hi
  change i < 112 at hi
  have hp : (sampleBase + addr i).toNat = 0x37b040 + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show sampleBase.toNat = 0x37b040 from rfl,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  have hi' : (sampleBase + addr i - sampleBase).toNat = i := by
    rw [show sampleBase + addr i - sampleBase = addr i by bv_omega]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hc : (sampleMem).cells (sampleBase + addr i) = some (some Perm.rx, (sampleProg).code[i]) := by
    simp only [sampleMem, hp, show sampleBase.toNat = 0x37b040 from rfl, hi']
    rw [ite_eq_left (by omega : 0x37b040 ≤ 0x37b040 + i ∧ 0x37b040 + i < 0x37b040 + 112),
      getElem!_pos (sampleProg).code i hi]
  change (sampleMem).read8 (sampleBase + addr i) = _ ∧ (sampleMem).perm (sampleBase + addr i) = some Perm.rx ∧
    (sampleMem).isLazyFree (sampleBase + addr i) = false
  simp [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc] <;> exact ⟨rfl, rfl⟩

private theorem samplePerm (q : Lantern.Reference.Address) (hq : 0x37b040 + 112 ≤ q.toNat) :
    (sampleMem).canRead q 1 = true ∧ (sampleMem).canWrite q 1 = true := by
  have hc : (sampleMem).cells q = some (some Perm.rw, sampleData q) := by
    change (if 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 112 then _ else _) = _
    rw [ite_eq_right (by omega : ¬(0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 112))]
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
      have hw := ent.written hq
      change Within 0x2000000 0x8000 q at hw
      unfold Within at hw
      change 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 112 at h
      omega
    · intro q hq
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega
    · intro q hq
      change Within 0x2000000 0x8000 q ∨ Within 0x2010000 24 q at hq
      unfold Within at hq
      exact ((samplePerm) q (by omega)).1
    · intro q hq
      change Writable sampleArgs q at hq
      have hw := ent.written hq
      change Within 0x2000000 0x8000 q at hw
      unfold Within at hw
      exact (samplePerm) q (by omega)

end Lantern.Proofs.ARM64.lantern_apply_withdrawals

namespace Lantern.ARM64.lantern_apply_withdrawals

abbrev machine := Lantern.Proofs.ARM64.lantern_apply_withdrawals.machine
abbrev stepBound := Lantern.Proofs.ARM64.lantern_apply_withdrawals.stepBound

theorem equal : Lantern.Reference.ApplyWithdrawals.spec.Equal .arm64 stepBound machine :=
  Lantern.Proofs.ARM64.lantern_apply_withdrawals.equal

theorem publicTrace : Lantern.Reference.ApplyWithdrawals.spec.PublicTrace machine :=
  Lantern.Proofs.ARM64.lantern_apply_withdrawals.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.ApplyWithdrawals.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.ARM64.lantern_apply_withdrawals.nonVacuity

theorem controlTrace : Lantern.Proofs.ARM64.lantern_apply_withdrawals.ControlTrace :=
  Lantern.Proofs.ARM64.lantern_apply_withdrawals.controlTrace

end Lantern.ARM64.lantern_apply_withdrawals
